  // Franka Emika Panda from MuJoCo Menagerie (franka_ros, Apache 2.0).
  // The packed meshes retain each link's local frame and material groups.
  const motion=@@PANDA-PATH@@;
  const mm=3.5; // millimetres per display unit
  const jaw=6;  // each finger opens 6 mm around a 12 mm lug
  const finishPanda=[[233,236,241,35],[198,205,214,41],[21,25,33,31],
                     [84,215,159,48],[76,186,225,46]];
  let meshes;
  function unpackPanda() {
    const raw=atob(document.getElementById('panda-data').textContent);
    const data=new DataView(Uint8Array.from(raw,c=>c.charCodeAt(0)).buffer);
    let offset=0;
    return Array.from({length:11},()=>{
      const count=data.getUint32(offset,true), faces=data.getUint32(offset+4,true);
      offset+=8;
      const points=new Float32Array(7*count);
      for(let i=0;i<points.length;i+=7,offset+=10) {
        for(let j=0;j<3;j++) {
          points[i+j]=data.getInt16(offset+2*j,true)*.02;
          points[i+3+j]=data.getInt8(offset+6+j)/127;
        }
        points[i+6]=data.getUint8(offset+9);
      }
      const index=new Uint16Array(faces*3);
      for(let i=0;i<index.length;i++,offset+=2) index[i]=data.getUint16(offset,true);
      return {points,index,projected:Array.from({length:count},()=>[0,0,0,0,0,0])};
    });
  }

  // Interpolate joint angles, then compose the actual rigid link transforms.
  // Every keyframe stores seven angles followed by their interval tangents.
  function pandaPose(side,angle,direction,feed) {
    // The bend runs from trough through flat to arch. Its endpoints
    // are the first poses of the two straight feed paths.
    const bending=angle<bend;
    const path=bending?motion.bend:direction>0?motion.arch:motion.trough;
    const fraction=bending?(1+direction*angle/bend)/2:feed/(direction>0?fullFeed:firstContact);
    const step=fraction*(path.length-1);
    const i=min(path.length-2,Math.floor(step)), t=step-i, u=1-t;
    const a=path[i], b=path[i+1];
    const q=a.slice(0,7).map((v,j)=>u*u*((1+2*t)*v+t*a[j+7])+t*t*((1+2*u)*b[j]-u*b[j+7]));
    if(side<0) {
      for(let j=0;j<7;j+=2) q[j]=-q[j];
      q[6]+=PI/2; // flange-to-hand rotation is -pi/4 on both arms
    }
    q.push(-PI/4);
    const [bx,by,bz]=motion.base;
    let frame=[mul(X,-side),mul(Y,-side),Z,[side*bx,by,bz]];
    const frames=[frame];
    function local(x,y,z) {
      return add(frame[3],add(mul(frame[0],x),add(mul(frame[1],y),mul(frame[2],z))));
    }
    for(const [j,[x,y,z,turn]] of motion.links.entries()) {
      const [ex,ey,ez]=frame, c=cos(q[j]), s=sin(q[j]);
      const v=turn?mul(ez,turn):ey, w=turn?mul(ey,-turn):ez;
      frame=[add(mul(ex,c),mul(v,s)),sub(mul(v,c),mul(ex,s)),w,local(x,y,z)];
      frames.push(frame);
    }
    for(const f of [1,-1]) frames.push([mul(frame[0],f),mul(frame[1],f),frame[2],local(0,f*jaw,58.4)]);
    return frames;
  }

  function drawLink({points,index,projected},[u,v,w,o]) {
    for(let j=0,i=0;j<points.length;j+=7,i++) {
      const a=points[j],b=points[j+1],d=points[j+2];
      const x=(o[0]+a*u[0]+b*v[0]+d*w[0])/mm;
      const y=(o[1]+a*u[1]+b*v[1]+d*w[1])/mm;
      const z=(o[2]+a*u[2]+b*v[2]+d*w[2])/mm;
      const p=points[j+3],r=points[j+4],s=points[j+5];
      const nx=p*u[0]+r*v[0]+s*w[0], ny=p*u[1]+r*v[1]+s*w[1], nz=p*u[2]+r*v[2]+s*w[2];
      const m=finishPanda[points[j+6]], eye=max(0,nz*S-ny*C);
      const rim=max(0,.8*nx+.32*ny+.5*nz), key=max(0,-.47*nx-.48*ny+.74*nz);
      const light=(.46+.10*nz+.43*key+.19*rim)*min(1,.70+.012*(z-motion.base[2]/mm));
      const rx=2*eye*nx, ry=2*eye*ny+C, rz=2*eye*nz-S;
      const shine=m[3]*(.76*exp(-((rx+.5)**2)*13)+.63*exp(-((ry+.21)**2)*24)
                        +.77*exp(-((rx-.76)**2)*34)+.69*(1-eye)**4)*(.75+.25*rz);
      // A warm fill on the inward faces of the grippers, cool skylight in shadow.
      const warm=max(0,1-abs(abs(x)-span)/65-abs(z)/88)*max(0,-nx*Math.sign(x)-.6*nz);
      const cool=1-light;
      const pt=projected[i];
      pt[0]=W/2+scale*x; pt[1]=cy-scale*(S*y+C*z); pt[2]=-C*y+S*z;
      pt[3]=m[0]*light+shine+34*warm;
      pt[4]=m[1]*light+shine+12*warm+6*cool;
      pt[5]=m[2]*light+shine+18*cool;
    }
    for(let i=0;i<index.length;i+=3) {
      const a=projected[index[i]], p=projected[index[i+1]], q=projected[index[i+2]];
      if ((p[0]-a[0])*(q[1]-a[1])<(p[1]-a[1])*(q[0]-a[0])) triangle(a,p,q);
    }
  }

  // The hands pinch small tabs fixed to the trailing edge clamps. Each tab's
  // long axis follows the surface normal, so the flange offset changes sign in x.
  function robot(side,angle,direction,feed,reveal) {
    if (!meshes) meshes=unpackPanda();
    const frames=pandaPose(side,angle,direction,feed);
    const [x,y,z]=mul(frames[0][3],1/mm);
    const plate=x+12*side;
    footing(plate,y,39,33,reveal);
    // Project the moving elbow and wrist onto the bench. Higher links
    // cast softer shadows further from the key light.
    for(const i of [4,6,8]) {
      const [px,py,pz]=mul(frames[i][3],1/mm), h=pz-floor;
      const radius=42+.36*h;
      shadow(px+.16*h,py+.12*h,floor,radius,radius,.07*reveal);
    }
    box([plate,y,z-3.5],X,Y,Z,39,33,2,carbon);
    box([plate,y,z-.75],X,Y,Z,39,33,.75,alloy);
    for(const dx of [-34,34]) for (const dy of [-28,28]) screw([plate+dx,y+dy,z],Z,1.8);
    const tangent=[side*cos(angle),0,-direction*sin(angle)];
    const normal=[side*direction*sin(angle),0,cos(angle)];
    const edge=[side*L*sinc(angle),feed-60,0];
    const pt=(a,h)=>add(edge,add(mul(tangent,a/mm),mul(normal,h/mm)));
    const clamp=(a,h,l,r,t,m)=>box(pt(a,h),tangent,Y,normal,l/mm,r/mm,t/mm,m);
    clamp(1,5,23,39,5,graphite);
    clamp(1,-9,23,39,5,carbon);
    clamp(12,-2,12,39,4,steel);
    clamp(10,26,12,jaw,16,alloy);
    for(const sign of [-1,1]) screw(add(pt(-10,10),mul(Y,sign*8)),normal,1.25);
    for(let j=0;j<frames.length;j++) drawLink(meshes[j],frames[j]);
    return frames[8][3][0];
  }
