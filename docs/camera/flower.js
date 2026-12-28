function renderFlower(canvas, stretch, turn, marked, azimuth, elevation, quick=false) {
  const {sin,cos,sqrt,abs,min,max,PI}=Math, tau=2*PI;
  const clamp=t=>max(0,min(1,t));
  // A closed sweep for each petal. The cross section curls upwards at the
  // sides, twists along the midrib, and rounds over into its lower face.
  function makeFlower() {
    const rowCount=quick?8:17, columns=quick?12:24;
    const size=(104*(rowCount+1)*columns)+(quick?49*5*6+8*40:49*8*9+13*80);
    const xyz=new Float32Array(size*3), normal=new Float32Array(size*3);
    const pigment=new Float32Array(size*3), faces=new Uint32Array(size*6);
    let start=0, count=0;
    function patch(rows,cols,point) {
      for (let i=0;i<=rows;i++) {
        const a=PI*(i+.002)/(rows+.004);
        for (let j=0;j<cols;j++) {
          const id=(start+i*cols+j)*3;
          point(id,.5-.5*cos(a),sin(a),sin(tau*j/cols),cos(tau*j/cols));
        }
      }
      for (let i=0;i<=rows;i++) for (let j=0;j<cols;j++) {
        const p=start+i*cols+j, q=p+(j===cols-1?1-cols:1);
        const a=3*(p-(i?cols:0)), b=3*(p+(i===rows?0:cols)), d=q*3, e=3*(p+(j?-1:cols-1));
        const dx=xyz[b]-xyz[a], dy=xyz[b+1]-xyz[a+1], dz=xyz[b+2]-xyz[a+2];
        const ex=xyz[d]-xyz[e], ey=xyz[d+1]-xyz[e+1], ez=xyz[d+2]-xyz[e+2];
        const nx=dy*ez-dz*ey, ny=dz*ex-dx*ez, nz=dx*ey-dy*ex;
        const inv=1/(sqrt(nx*nx+ny*ny+nz*nz)||1);
        normal[3*p]=nx*inv; normal[3*p+1]=ny*inv; normal[3*p+2]=nz*inv;
        if (i===rows) continue;
        faces[count++]=p; faces[count++]=p+cols; faces[count++]=q;
        faces[count++]=q; faces[count++]=p+cols; faces[count++]=q+cols;
      }
      start+=(rows+1)*cols;
    }
    // Low, rounded backing underneath the relief.
    patch(quick?7:12,quick?40:80,(id,t,r,x,y)=>{
      xyz[id]=17*x*r; xyz[id+1]=17*y*r; xyz[id+2]=4*t;
      pigment[id]=178; pigment[id+1]=34; pigment[id+2]=39;
    });
    const layers=[[20,23.6,5.5],[18,20.6,9],[16,17.6,12.4],[15,14.7,15.3],
                  [13,11.6,17.8],[12,8.8,19.2],[10,6.5,20.1]];
    for(let layer=0;layer<layers.length;layer++) {
      const [n,radius,height]=layers[layer], l=layer/6;
      for(let j=0;j<n;j++) {
        const seed=11*j+layer*17.6, bend=sin(seed*3.1);
        const angle=tau*j/n+layer*.85+.023*bend;
        const x=cos(angle), y=sin(angle);
        const R=radius*(1+.017*cos(seed)), H=height+.31*bend;
        const Z=2.2+11.8*l, B=.35*R, arc=.72+1.04*l;
        const width=PI*R/n*1.01, tilt=.26+.09*sin(seed*4.2);
        patch(rowCount,columns,(id,t,r,v,h)=>{
          const w=r*(.50+.86*t), m=4*t*(1-t);
          const dz=H-Z+(1-2*t)*(2.8-4.1*l), dr=R-B+arc*4*(1-2*t);
          const inv=1/sqrt(dr*dr+dz*dz);
          const trough=w*width*(.4*v*v+.07*cos(2*PI*v)+v*tilt*(2*t-1));
          const offset=trough+r*h*(.95-.35*l-.39*t);
          const radial=B+(R-B)*t+arc*m-offset*dz*inv;
          const lateral=width*(w*v+.39*t*t+.15*bend*t);
          xyz[id]=x*radial-y*lateral;
          xyz[id+1]=y*radial+x*lateral;
          xyz[id+2]=Z+(H-Z)*t+(2.8-4.1*l)*t*(1-t)+offset*dr*inv;
          const tip=t*t*t, depth=.62+.38*t;
          const gold=.045+.21*l*l+.47*tip+.028*bend;
          pigment[id]=depth*(226+40*tip+16*l);
          pigment[id+1]=depth*(26+115*gold);
          pigment[id+2]=depth*(48+12*tip-26*l);
        });
      }
    }
    // A phyllotactic array of tiny cast florets around the boss.
    for(let i=0;i<49;i++) {
      const r=.61*sqrt(i), a=i*2.399963, x=cos(a), y=sin(a), h=19.8-.09*r*r+.2*cos(i*7.4);
      patch(quick?4:7,quick?6:9,(id,t,w,f,g)=>{
        const u=r*(.7+.3*t)+g*.52*w, v=-f*.52*w;
        xyz[id]=x*u-y*v; xyz[id+1]=x*v+y*u; xyz[id+2]=13+(h-13)*t;
        pigment[id]=255; pigment[id+1]=155+76*t*t+28*sin(a); pigment[id+2]=31+62*t*t*t;
      });
    }
    const light=new Float32Array(start);
    // Visibility towards a collection of area-light samples in the rest frame.
    const N=144, depth=new Float32Array(N*N);
    for(let j=0;j<10;j++) {
      const theta=j*2.399963, ca=cos(theta),sa=sin(theta), e=.05+.095*j, f=sqrt(1-e*e);
      for(let pass=0;pass<2;pass++) {
        if (!pass) depth.fill(-100);
        for(let p=0;p<start;p++) {
          const i=3*p, x=xyz[i], y=xyz[i+1], z=xyz[i+2]-10;
          const u=ca*x+sa*y, v=ca*y-sa*x, d=v*f+z*e;
          const k=(72+u*2.4|0)+(72+(v*e-z*f)*2.4|0)*N;
          if (!pass) {
            depth[k]=max(d,depth[k]); depth[k+1]=max(d,depth[k+1]);
            depth[k+N]=max(d,depth[k+N]); depth[k+N+1]=max(d,depth[k+N+1]);
          } else {
            const delta=depth[k]-d;
            light[p]+=.1*clamp(1.38-.58*delta);
          }
        }
      }
    }
    return {xyz,normal,pigment,faces,light,count,start,screen:new Float32Array(start*6)};
  }
  if(!renderFlower.halo) {
    const table=new Float32Array(2048);
    for(let i=0;i<1024;i++) {
      const a=max(0,sqrt(i)-14.5), b=max(0,sqrt(i)-18.5);
      table[i]=.5*Math.exp(-.084*a*a); table[i+1024]=.19*Math.exp(-.025*b*b);
    }
    renderFlower.halo=table;
  }
  const halo=renderFlower.halo;
  const key=quick?'motion':'still';
  const model=renderFlower[key]||(renderFlower[key]=makeFlower());
  const {xyz,normal,pigment,faces,light,count,start,screen}=model;
  const ctx=canvas.getContext('2d'), aa=quick?1:2;
  const W=canvas.width*aa,H=canvas.height*aa, scale=min(W/110,H/59), k=stretch;
  const c=cos(azimuth),s=sin(azimuth),e=sin(elevation),f=cos(elevation);
  const out=ctx.createImageData(W,H), pixels=out.data, zbuf=new Float32Array(W*H);
  pixels.fill(255); zbuf.fill(-100);
  // Orthographic projection of the backing's contact shadow and penumbra.
  const floor=H/2+scale*10*f, axis=1/max(.01,e*scale), invScale=1/scale, invStretch=1/k;
  for(let j=0;j<H;j++) {
    const v=(floor-j)*axis;
    if(abs(v)>66) continue;
    for(let i=0;i<W;i++) {
      const u=(i-W/2)*invScale, x=(c*u-s*v)*invStretch, y=s*u+c*v;
      const r=x*x+y*y;
      if (r>1023) continue;
      const shade=halo[r|0]+halo[1024+min(1023,((x-1.5)**2+(y-1.4)**2)|0)];
      const ix=4*(j*W+i);
      pixels[ix]=255-221*shade; pixels[ix+1]=255-250*shade; pixels[ix+2]=255-248*shade;
    }
  }
  for(let p=0;p<start;p++) {
    const i=p*3, j=2*i;
    const x=xyz[i]*k, y=xyz[i+1], z=xyz[i+2]-10, v=s*x-c*y;
    screen[j]=W/2+scale*(c*x+s*y);
    screen[j+1]=H/2+scale*(e*v-f*z);
    screen[j+2]=f*v+e*z;
    // Inverse transpose of the stretch takes the relief normals into the
    // current configuration. A broad strip light and a narrower rim lamp.
    const nx=normal[i]/k, ny=normal[i+1], nz=normal[i+2];
    const inv=1/sqrt(nx*nx+ny*ny+nz*nz);
    const X=(nx*c+ny*s)*inv, Y=(nx*s-ny*c)*inv, Z=nz*inv;
    const view=clamp(Y*f+Z*e), diffuse=clamp(.25-.48*X+.33*Y+.59*Z);
    const ao=light[p];
    const power=(.52+.54*diffuse+.17*Z)*(.55+.54*ao);
    const rx=2*view*X, ry=2*view*Y-f, rz=2*view*Z-e;
    const soft=1/(1+10*(rx+.53)**2+2.5*(ry+.29)**2+5*(rz-.82)**2);
    const rim=1/(1+50*(rx-.79)**2+9*(ry+.14)**2+6*(rz-.33)**2);
    const square=(1-view)*(1-view);
    const gloss=(61*soft+63*rim+68*square*square)*(.25+ao);
    screen[j+3]=min(255,pigment[i]*power+gloss);
    screen[j+4]=min(255,pigment[i+1]*power*power+gloss);
    screen[j+5]=min(255,pigment[i+2]*power+gloss);
  }
  // Scan convert and depth-test each triangle, including rolled-under rims.
  for(let t=count-3;t>=0;t-=3) {
    const a=6*faces[t], b=6*faces[t+1], d=6*faces[t+2];
    const x=screen[a], y=screen[a+1], dx=screen[b]-x, dy=screen[b+1]-y;
    const ex=screen[d]-x, ey=screen[d+1]-y, den=dx*ey-dy*ex;
    if(den>=0) continue;
    const inv=1/den;
    const x0=max(0,Math.ceil(min(x,x+dx,x+ex))), x1=min(W-1,Math.floor(max(x,x+dx,x+ex)));
    const y0=max(0,Math.ceil(min(y,y+dy,y+ey))), y1=min(H-1,Math.floor(max(y,y+dy,y+ey)));
    for(let j=y0;j<=y1;j++) for(let i=x0;i<=x1;i++) {
      const u=((i-x)*ey-(j-y)*ex)*inv;
      if(u<0||u>1) continue;
      const v=((j-y)*dx-(i-x)*dy)*inv;
      if(v<0||u+v>1) continue;
      const h=1-u-v, at=j*W+i;
      const depth=screen[a+2]*h+screen[b+2]*u+screen[d+2]*v;
      if(depth<=zbuf[at]) continue;
      zbuf[at]=depth;
      pixels[4*at]=screen[a+3]*h+screen[b+3]*u+screen[d+3]*v;
      pixels[4*at+1]=screen[a+4]*h+screen[b+4]*u+screen[d+4]*v;
      pixels[4*at+2]=screen[a+5]*h+screen[b+5]*u+screen[d+5]*v;
    }
  }
  if(quick) ctx.putImageData(out,0,0);
  else {
    const target=ctx.createImageData(canvas.width,canvas.height), data=target.data;
    for(let j=0;j<H;j+=2) for(let i=0;i<W;i+=2) {
      const idx=4*(j*W+i);
      for(let m=0;m<4;m++) {
        const a=idx+m;
        data[j*W+2*i+m]=(pixels[a]+pixels[a+4]+pixels[a+W*4]+pixels[a+W*4+4])*.25;
      }
    }
    ctx.putImageData(target,0,0);
  }
}
