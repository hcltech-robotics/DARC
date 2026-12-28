// The cast is in centimetres. The surface carries the selected patch.
// Particles in the mould's interior carry the forces. No external resources.
async function mountGel(root,refresh){
 'use strict';
 const $=name=>root.querySelector('#gel-'+name), abs=Math.abs,sqrt=Math.sqrt,min=Math.min,max=Math.max,pi=Math.PI,round=Math.round;
 const cap=(x,a=0,b=1)=>max(a,min(b,x)), sq=x=>x*x;
 const packed=Uint8Array.from(atob($('data').textContent.trim()),c=>c.charCodeAt(0));
 const bytes=await new Response(new Response(packed).body.pipeThrough(new DecompressionStream('deflate'))).arrayBuffer();
 const [nv,nt,n,spacing]=new Uint16Array(bytes,0,4),h=spacing/100;
 const words=new Int16Array(bytes,8,nv*3),faces=new Uint16Array(bytes,8+6*nv,nt*3);
 const cast=new Float32Array(nv*3),tri=new Uint16Array(nt*3);
 const dye=new Uint8Array(bytes,8+6*(nv+nt),nv),vox=new Int8Array(bytes,8+6*(nv+nt)+nv,3*n);
 for(let j=0;j<3;j++){let last=0;for(let i=0;i<nv;i++)cast[3*i+j]=(last+=words[j*nv+i])/4096}
 for(let k=0,v=0;k<nt;k++){
  v+=faces[k];tri[3*k]=v;tri[3*k+1]=v+faces[k+nt];tri[3*k+2]=v+faces[k+nt+nt]
 }
 const N=3*n,rest=new Float64Array(N),vel=new Float64Array(N),net=new Float64Array(N);
 const index=(x,y,z)=>x+16+32*(y+16+32*(z+16)),at=new Int16Array(32768).fill(-1);
 for(let i=0;i<n;i++){
  const j=i*3;at[index(vox[j],vox[j+1],vox[j+2])]=i;
  for(let a=0;a<3;a++)rest[j+a]=vox[j+a]*h
 }
 const pos=rest.slice(),deg=new Int16Array(n),owner=new Int16Array(n),tension=new Float32Array(n);
 // All axis, face-diagonal and body-diagonal links have the same stiffness.
 // |length - rest length| in cm times 10 converts to mm; 10 N/m = 10 mN/mm.
 const stiffness=10,mt=10*stiffness,aa=[],bb=[],ll=[];
 for(let i=0;i<n;i++){
  const u=i*3;
  for(let a=-1;a<=1;a++)for(let b=-1;b<=1;b++)for(let c=-1;c<=1;c++){
   const j=at[index(vox[u]+a,vox[u+1]+b,vox[u+2]+c)];
   if(j<=i)continue;
   aa.push(i);bb.push(j);ll.push(h*sqrt(a*a+b*b+c*c));deg[i]++;deg[j]++
  }
 }
 const start=Uint16Array.from(aa),end=Uint16Array.from(bb),length=Float64Array.from(ll);
 let peak=0;
 function springs(read){
  if(read){tension.fill(0);peak=0}
  net.fill(0);
  for(let j=0;j<length.length;j++){
   const a=start[j],b=end[j],u=a*3,v=b*3;
   const x=pos[v]-pos[u],y=pos[v+1]-pos[u+1],z=pos[v+2]-pos[u+2];
   const d=sqrt(x*x+y*y+z*z),dl=d-length[j],q=dl/max(d,1e-12);
   net[u]+=x*q;net[u+1]+=y*q;net[u+2]+=z*q;
   net[v]-=x*q;net[v+1]-=y*q;net[v+2]-=z*q;
   if(read && dl>1e-11){
    const f=dl*mt;
    if(f>tension[a])tension[a]=f;
    if(f>tension[b])tension[b]=f;
    if(f>peak)peak=f
   }
  }
 }
 // Positive, normalised weights interpolate displacements to the surface.
 function B(d){d=abs(d);return d<.5?.75-d*d:d<1.5?.5*sq(1.5-d):0}
 function kernel(x,y,z,ids,weights){
  const u=x/h,v=y/h,w=z/h,ix=Math.round(u),iy=Math.round(v),iz=Math.round(w),first=ids.length;
  let sum=0;
  for(let a=ix-1;a<=ix+1;a++)for(let b=iy-1;b<=iy+1;b++)for(let c=iz-1;c<=iz+1;c++){
   const l=at[index(a,b,c)];if(l<0)continue;
   const q=B(u-a)*B(v-b)*B(w-c);if(q<1e-6)continue;
   ids.push(l);weights.push(q);sum+=q
  }
  if(sum<=0){
   let nearest=-1,r=Infinity;
   for(let i=0;i<n;i++){
    const d=sq(rest[3*i]-x)+sq(rest[3*i+1]-y)+sq(rest[3*i+2]-z);
    if(d<r){nearest=i;r=d}
   }
   ids.push(nearest);weights.push(1);return
  }
  for(let l=first;l<ids.length;l++)weights[l]/=sum
 }
 function bind(){
  const offsets=new Uint32Array(nv+1),ids=[],weights=[];
  for(let i=0;i<nv;i++){
   const j=3*i;kernel(cast[j],cast[j+1],cast[j+2],ids,weights);offsets[i+1]=ids.length
  }
  return [offsets,Uint16Array.from(ids),Float32Array.from(weights)]
 }
 const [offsets,indices,weights]=bind();
 // Each particle stays in the 3D ball of radius 1 cm about its own rest
 // position. A small inward margin covers rounding in the surface binding.
 const limitMM=10,radius=limitMM/10-2e-6,radius2=radius*radius;
 let maxVertex=0;
 const moved=cast.slice(),delta=new Float64Array(N),load=new Float32Array(32*32);
 // The ghost is a projection in the original material coordinates. Its colour
 // shows the largest incident tensile force in each column through the cast.
 const cubic=(a,b,c,d,t)=>b+.5*t*(c-a+t*(2*a-5*b+4*c-d+t*(3*(b-c)+d-a)));
 function row(i,u){return cubic(load[i-1],load[i],load[i+1],load[i+2],u)}
 function projected(x,y){
  // Cubic interpolation, bounded by the four neighbouring samples.
  const a=x/h+16,b=y/h+16,X=Math.floor(a),Y=Math.floor(b),i=X+32*Y,u=a-X,v=b-Y;
  const s=cubic(row(i-32,u),row(i,u),row(i+32,u),row(i+64,u),v);
  return cap(s,min(load[i],load[i+1],load[i+32],load[i+33]),max(load[i],load[i+1],load[i+32],load[i+33]))
 }
 function transport(){
  load.fill(0);
  for(let i=0;i<n;i++){
   const k=vox[i*3]+16+32*(vox[i*3+1]+16);
   load[k]=max(load[k],tension[i])
  }
  for(let i=0;i<N;i++)delta[i]=pos[i]-rest[i];
  let furthest=0;
  for(let i=0;i<nv;i++){
   const j=3*i;let x=cast[j],y=cast[j+1],z=cast[j+2];
   for(let k=offsets[i];k<offsets[i+1];k++){
    const a=indices[k],b=a*3,w=weights[k];
    x+=w*delta[b];y+=w*delta[b+1];z+=w*delta[b+2]
   }
   // A convex combination of bounded displacements is bounded. Also
   // project explicitly before conversion to the Float32 surface buffer.
   const dx=x-cast[j],dy=y-cast[j+1],dz=z-cast[j+2],s=dx*dx+dy*dy+dz*dz;
   const k=s>radius2?radius/sqrt(s):1;
   moved[j]=cast[j]+dx*k;moved[j+1]=cast[j+1]+dy*k;moved[j+2]=cast[j+2]+dz*k;
   furthest=max(furthest,sq(moved[j]-cast[j])+sq(moved[j+1]-cast[j+1])+sq(moved[j+2]-cast[j+2]))
  }
  maxVertex=sqrt(furthest)*10
 }
 // A hit is a material point: the visible triangle and its two barycentric
 // coordinates. The same point is used on both surfaces, even after a turn.
 const xyz=(P,i)=>[P[3*i],P[3*i+1],P[3*i+2]];
 const sub=(a,b)=>[a[0]-b[0],a[1]-b[1],a[2]-b[2]];
 const mul=(a,s)=>[a[0]*s,a[1]*s,a[2]*s];
 const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
 const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
 const norm=a=>sqrt(dot(a,a)),unit=a=>mul(a,1/max(1e-12,norm(a)));
 function point(P,{k,b,c}){
  const i=3*tri[k],j=3*tri[k+1],l=3*tri[k+2];
  return [0,1,2].map(t=>(1-b-c)*P[i+t]+b*P[j+t]+c*P[l+t])
 }
 function onFace(P,k,x,y){
  const i=3*tri[k],j=3*tri[k+1],l=3*tri[k+2];
  const u=P[j]-P[i],v=P[j+1]-P[i+1],s=P[l]-P[i],t=P[l+1]-P[i+1],d=u*t-v*s;
  if(abs(d)<1e-12)return null;
  const X=x-P[i],Y=y-P[i+1],b=(X*t-Y*s)/d,c=(Y*u-X*v)/d;
  return min(1-b-c,b,c)<-.0001?null:{k,b,c}
 }
 function front(x,y){
  let q=null,z=-Infinity;
  for(let k=0;k<tri.length;k+=3){
   const hit=onFace(cast,k,x,y);
   if(hit&&point(cast,hit)[2]>z){q=hit;z=point(cast,hit)[2]}
  }
  return q
 }
 // The model Gaussian lives on the tangent plane of the selected patch.
 // Fit the same material offsets before and after the pull, with a 1.2 mm
 // Gaussian window and area weights. Discard normals facing away from A.
 const r=.12,area=new Float64Array(nv);
 function edges(P,k){
  const p=xyz(P,tri[k]);
  return [sub(xyz(P,tri[k+1]),p),sub(xyz(P,tri[k+2]),p)]
 }
 for(let k=0;k<tri.length;k+=3){
  const w=norm(cross(...edges(cast,k)))/6;
  for(let l=0;l<3;l++)area[tri[k+l]]+=w
 }
 function localMap(q){
  const centre=point(cast,q),n=unit(point(initialNormals,q));
  const axis=abs(n[0])<.95?[1,0,0]:[0,1,0],u=unit(sub(axis,mul(n,dot(axis,n)))),v=cross(n,u);
  const ids=[],wu=[],wv=[];
  let xx=0,xy=0,yy=0;
  for(let i=0;i<nv;i++){
   const j=3*i,d2=sq(cast[j]-centre[0])+sq(cast[j+1]-centre[1])+sq(cast[j+2]-centre[2]);
   if(d2>9*r*r)continue;
   const align=dot(n,xyz(initialNormals,i));if(align<.35)continue;
   const w=area[i]*align*Math.exp(-.5*d2/(r*r)),d=sub(xyz(cast,i),centre);
   const a=dot(u,d),b=dot(v,d);
   xx+=w*a*a;xy+=w*a*b;yy+=w*b*b;ids.push(j);wu.push(w*a);wv.push(w*b)
  }
  const det=xx*yy-xy*xy;
  function fit(P){
   if(det<=1e-14)return edges(P,q.k);
   const x=[0,0,0],y=[0,0,0],p=point(P,q);
   for(let i=0;i<ids.length;i++){
    const a=(wu[i]*yy-wv[i]*xy)/det,b=(wv[i]*xx-wu[i]*xy)/det;
    for(let j=0;j<3;j++){
     const d=P[ids[i]+j]-p[j];x[j]+=a*d;y[j]+=b*d
    }
   }
   return [x,y]
  }
  // Factor J0 = Q0 R0. U,V are the columns of J1 R0^{-1}, so F is
  // measured in orthonormal tangent frames. Viewing tilt never enters F.
  const [a,b]=fit(cast),u0=unit(a),ax=norm(a),bx=dot(b,u0);
  const y=sub(b,mul(u0,bx)),v0=unit(y),by=norm(y);
  const sign=Math.sign(dot(cross(u0,v0),cross(...edges(cast,q.k))));
  return ()=>{
   const [j,k]=fit(moved),U=mul(j,1/ax),V=mul(sub(k,mul(U,bx)),1/by);
   const w=cross(U,V),size=norm(U),div=max(1e-12,size);
   const orientation=sign*Math.sign(dot(w,cross(...edges(moved,q.k))));
   return {p0:centre,p:point(moved,q),u0,v0,U,V,sigma:r,
           F:[size,dot(U,V)/div,0,orientation*norm(w)/div]}
  }
 }
 // A rigid display rotation. The light rig and viewer stay fixed. Drag
 // deltas in the screen plane are pulled back to the material coordinates.
 function rotation(y,p){
  const c=Math.cos(y),s=Math.sin(y),a=Math.cos(p),b=Math.sin(p);
  return [c,0,s,b*s,a,-b*c,-a*s,b,a*c]
 }
 let yaw=0,pitch=0,O=rotation(0,0);
 const rotate=([x,y,z])=>[O[0]*x+O[2]*z,O[3]*x+O[4]*y+O[5]*z,O[6]*x+O[7]*y+O[8]*z];
 const unrotate=(x,y,z=0)=>[O[0]*x+O[3]*y+O[6]*z,O[4]*y+O[7]*z,O[2]*x+O[5]*y+O[8]*z];
 function look(y,p){
  yaw=y%(2*pi);pitch=cap(p,-pi/2,pi/2);O=rotation(yaw,pitch);
  inspect(null);dirty=true;wake()
 }
 // The two preset grips hold both paws through their depth. Additional
 // grips bind a local 3D neighbourhood of the surface actually touched.
 const grips=[];let serial=0,dirty=true,frames=0,settled=false;
 function place(g,x,y,z=g.z){
  // A new grip may already be displaced. Each held particle permits a
  // ball of translations. Intersect them along the requested drag.
  const dx=x-g.ox,dy=y-g.oy,dz=z-g.oz,d2=dx*dx+dy*dy+dz*dz;
  let t=1;
  for(let k=0;d2>0&&k<g.ids.length;k++){
   const j=g.ids[k],u=g.ox+g.shift[3*k]-rest[j],v=g.oy+g.shift[3*k+1]-rest[j+1];
   const w=g.oz+g.shift[3*k+2]-rest[j+2],dot=u*dx+v*dy+w*dz,room=max(0,radius2-u*u-v*v-w*w);
   if(d2+2*dot<=room)continue;
   const root=sqrt(dot*dot+d2*room);
   t=min(t,dot>0?room/(root+dot):(root-dot)/d2)
  }
  g.x=g.ox+t*dx;g.y=g.oy+t*dy;g.z=g.oz+t*dz;g.limit=t<1-1e-8;
  dirty=true;frames=0;settled=false
 }
 function grip(x,y,z=0,pin=null){
  let best=Infinity,cx,cy,cz;
  const [u,v,w]=pin?point(cast,pin):[x,y,0];
  for(let i=0;i<N;i+=3){
   if(owner[i/3])continue;
   const d=sq(rest[i]-u)+sq(rest[i+1]-v)+(pin?sq(rest[i+2]-w):0);
   if(d<best){best=d;cx=rest[i];cy=rest[i+1];cz=rest[i+2]}
  }
  if(best>.45*.45||grips.length>=8)return null;
  const g={i:++serial,ids:[],shift:[],x,y,z,ox:x,oy:y,oz:z,a:x,b:y,c:z,pin,limit:false};
  for(let i=0;i<n;i++){
   if(owner[i]||sq(rest[3*i]-cx)+sq(rest[3*i+1]-cy)+(pin?sq(rest[3*i+2]-cz):0)>.31*.31)continue;
   owner[i]=g.i;g.ids.push(3*i);
   g.shift.push(pos[i*3]-x,pos[i*3+1]-y,pos[i*3+2]-z)
  }
  grips.push(g);return g
 }
 const gripPoint=g=>g.pin?point(moved,g.pin):[g.a,g.b,g.c];
 function constrain(){
  let gap=0;
  for(const g of grips){
   const dx=g.x-g.a,dy=g.y-g.b,dz=g.z-g.c,d=sqrt(dx*dx+dy*dy+dz*dz);
   const s=d>.031?.031/d:1;
   g.a+=s*dx;g.b+=s*dy;g.c+=s*dz;gap=max(gap,d);
   for(let k=0;k<g.ids.length;k++){
    const j=g.ids[k];pos[j]=g.a+g.shift[k*3];pos[j+1]=g.b+g.shift[k*3+1];pos[j+2]=g.c+g.shift[k*3+2];
    vel[j]=vel[j+1]=vel[j+2]=0
   }
  }
  return gap
 }
 function advance(count){
  const momentum=sessions.size?.90:.965,threshold=.00005;
  let crit=Infinity;
  for(let s=0;s<count;s++){
   const gap=constrain();springs(false);crit=gap;
   for(let i=0;i<n;i++){
    if(owner[i])continue;
    const factor=.77/deg[i],j=3*i;
    const x=pos[j]-rest[j]+cap(momentum*vel[j]+factor*net[j],-.042,.042);
    const y=pos[j+1]-rest[j+1]+cap(momentum*vel[j+1]+factor*net[j+1],-.042,.042);
    const z=pos[j+2]-rest[j+2]+cap(momentum*vel[j+2]+factor*net[j+2],-.042,.042);
    const d2=x*x+y*y+z*z,k=d2>radius2?radius/sqrt(d2):1;
    // Keep the realised step as momentum. An outward force at a hard
    // boundary is a reaction and need not vanish to reach equilibrium.
    vel[j]=rest[j]+x*k-pos[j];vel[j+1]=rest[j+1]+y*k-pos[j+1];vel[j+2]=rest[j+2]+z*k-pos[j+2];
    pos[j]+=vel[j];pos[j+1]+=vel[j+1];pos[j+2]+=vel[j+2];
    crit=max(crit,abs(vel[j]),abs(vel[j+1]),abs(vel[j+2]));
    if(k===1)crit=max(crit,factor*abs(net[j]),factor*abs(net[j+1]),factor*abs(net[j+2]))
   }
   if(crit<threshold)break
  }
  settled=crit<threshold;
  springs(true);transport();
  return crit
 }

 // A closed 3D surface, orthographic camera, depth buffer and smooth normals.
 // Only an illustration. The optical compatibility test never reads its pixels.
 function normals(P){
  const out=new Float32Array(P.length);
  for(let i=0;i<tri.length;i+=3){
   const a=tri[i]*3,b=tri[i+1]*3,c=tri[i+2]*3;
   const x=P[b]-P[a],y=P[b+1]-P[a+1],z=P[b+2]-P[a+2];
   const u=P[c]-P[a],v=P[c+1]-P[a+1],w=P[c+2]-P[a+2];
   const X=y*w-z*v,Y=z*u-x*w,Z=x*v-y*u;
   const s=1/sqrt(max(1e-14,X*X+Y*Y+Z*Z)),weight=sqrt(s);
   out[a]+=X*weight;out[b]+=X*weight;out[c]+=X*weight;
   out[a+1]+=Y*weight;out[b+1]+=Y*weight;out[c+1]+=Y*weight;
   out[a+2]+=Z*weight;out[b+2]+=Z*weight;out[c+2]+=Z*weight
  }
  for(let j=0;j<out.length;j+=3){
   let f=1/sqrt(max(1e-10,sq(out[j])+sq(out[j+1])+sq(out[j+2])));
   out[j]*=f;out[j+1]*=f;out[j+2]*=f
  }
  return out
 }
 const initialNormals=normals(cast);
 const pawPins=[front(-1.12,-.425),front(1.12,-.425)];
 let anchor=front(0,-.53),tangent=localMap(anchor),selectedView=[0,0];
 function view(canvas,ghost){
  const c=canvas.getContext('2d'),V=new Float32Array(nv*3),N=new Float32Array(nv*3);
  let faceId,previous,marked=false,labelPoint=null;
  let w=0,H=0,sc=1,ox=0,oy=0,px=1,depth,far,ix,iy,iz,ink,pic,rayU,rayV,light,base,ready=false;
  function size(quick){
   const r=canvas.getBoundingClientRect();if(r.width<8||r.height<8)return;
   // While grips move, spend the frame budget on the numerical solve.
   // Settle on a supersampled frame. The force model is identical at both sizes.
   const bound=ghost?215:426;
   px=quick?min(1.45,bound/r.width,312/r.height):min(2.35,max(1.5,window.devicePixelRatio||1),965/r.width,710/r.height);
   const W=round(r.width*px),h=round(r.height*px);
   if(w===W&&H===h)return;
   w=canvas.width=W;H=canvas.height=h;
   const arr=()=>new Float32Array(w*H);
   faceId=new Int32Array(w*H);depth=arr();far=arr();ix=arr();iy=arr();iz=arr();ink=arr();ready=false;
   if(!ghost){rayU=arr();rayV=arr();light=arr();base=new Uint8ClampedArray(4*w*H)}
   pic=c.createImageData(w,H)
  }
  function raster(){
   if(!w)return;
   if(ghost&&ready&&previous===O){bake();return}
   const P=ghost?cast:moved,M=ghost?initialNormals:normals(P);
   let xMin=-1.54,xMax=1.54,yMin=-1.86,yMax=1.86;
   for(let j=0;j<P.length;j+=3){
    const a=P[j],b=P[j+1],c=P[j+2],u=M[j],v=M[j+1],l=M[j+2];
    const x=O[0]*a+O[2]*c,y=O[3]*a+O[4]*b+O[5]*c;
    V[j]=x;V[j+1]=y;V[j+2]=O[6]*a+O[7]*b+O[8]*c;
    N[j]=O[0]*u+O[2]*l;N[j+1]=O[3]*u+O[4]*v+O[5]*l;N[j+2]=O[6]*u+O[7]*v+O[8]*l;
    xMin=min(xMin,x);xMax=max(xMax,x);yMin=min(yMin,y);yMax=max(yMax,y)
   }
   sc=ghost?min(w/max(3.64,2*max(-xMin,xMax)+.24),H/max(5.25,2*max(-yMin,yMax)+.24)):
            min(w/max(4.88,xMax-xMin+.42),H/max(3.91,yMax-yMin+.25));
   // Leave the reference centred. Only reframe when the live shape
   // approaches an edge. Both panels share the same rigid rotation.
   ox=ghost?w*.5:cap(w*.5,sc*(.20-xMin),w-sc*(xMax+.20));
   oy=ghost?H*.5:cap(H*.5,sc*(.12+yMax),H+sc*(yMin-.12));
   for(let a=0;a<P.length;a+=3){
    V[a]=ox+V[a]*sc;V[a+1]=oy-V[a+1]*sc
   }
   depth.fill(-10);far.fill(10);faceId.fill(0);
   for(let k=0;k<tri.length;k+=3){
    const l=tri[k],m=tri[k+1],n=tri[k+2],a=l*3,b=m*3,d=n*3;
    const x=V[a],y=V[a+1],u=V[b]-x,v=V[b+1]-y,s=V[d]-x,t=V[d+1]-y,D=u*t-v*s;
    if(abs(D)<.00001)continue;
    const left=max(0,Math.ceil(x+min(0,u,s)-.5)),right=min(w-1,Math.floor(x+max(0,u,s)-.5));
    const top=max(0,Math.ceil(y+min(0,v,t)-.5)),bottom=min(H-1,Math.floor(y+max(0,v,t)-.5));
    for(let yy=top;yy<=bottom;yy++){
     const Y=yy+.5-y;
     for(let xx=left,off=yy*w+left;xx<=right;xx++,off++){
      const X=xx+.5-x,B=(X*t-Y*s)/D,C=(Y*u-X*v)/D,A=1-B-C;
      if(min(A,B,C)<-.0001)continue;
      const z=V[a+2]*A+V[b+2]*B+V[d+2]*C;
      if(far[off]>z)far[off]=z;
      if(depth[off]>=z)continue;
      depth[off]=z;faceId[off]=k+1;
      ix[off]=N[a]*A+N[b]*B+N[d]*C;
      iy[off]=N[a+1]*A+N[b+1]*B+N[d+1]*C;
      iz[off]=N[a+2]*A+N[b+2]*B+N[d+2]*C;
      ink[off]=dye[l]*A+dye[m]*B+dye[n]*C;
     }
    }
   }
   previous=O;ready=true;bake()
  }
  const bell=x=>Math.exp(-x*x);
  const palette=[[41,101,226],[18,193,241],[25,194,110],[228,211,39],[255,126,20],[220,24,62]];
  function bake(){
   const dst=ghost?pic.data:base;
   dst.fill(0);
   if(!ghost)light.fill(0);
   // Estimate local visibility by the depth of nearby surface points.
   const d=max(2,round(sc*.115)),dh=d*w;
   for(let j=0;j<depth.length;j++){
    if(depth[j]<-8)continue;
    const f=1/sqrt(max(.0001,ix[j]*ix[j]+iy[j]*iy[j]+iz[j]*iz[j]));
    const x=ix[j]*f,y=iy[j]*f,z=cap(abs(iz[j]*f)),t=depth[j]-far[j],pig=ink[j]/255;
    const id=j*4,tilt=cap(.57-.42*x+.58*y+.075*z);
    const ax=max(-.16,depth[j-d]-depth[j])+max(-.16,depth[j+d]-depth[j]);
    const ay=max(-.16,depth[j-dh]-depth[j])+max(-.16,depth[j+dh]-depth[j]);
    const occ=1/(1+max(0,(ax+ay)*4.7||0));
    const nx=2*x*z,ny=2*y*z,nz=2*z*z-1;
    const rim=1-z,gloss=bell((nx+.57-.36*(ny-.52))/.19)*bell((ny-.52)/.44)*cap(nz*2);
    if(ghost){
     // A translucent reference surface, carrying material-frame tension.
     const X=(j%w+.5-ox)/sc,Y=(oy-(Math.floor(j/w)+.5))/sc,Z=depth[j];
     const force=showTension?projected(O[0]*X+O[3]*Y+O[6]*Z,O[4]*Y+O[7]*Z):0;
     const level=cap(force/scaleN),hot=cap((level-.025)*5.5),idx=min(4,Math.floor(level*5)),m=level*5-idx;
     const a=palette[idx],b=palette[idx+1],guide=(.80+.14*tilt+.06*occ);
     const edge=cap(rim*1.45),spec=.59*gloss+.50*bell((z-.30)/.087)*tilt;
     for(let c=0;c<3;c++){
      const cold=(c===0?41:c===1?139:242)*(.74+.26*tilt);
      const col=cold*(1-hot)+((1-m)*a[c]+m*b[c])*hot;
      const p=col*(guide-.14*edge)*(.82+.18*occ);
      dst[id+c]=(p+(255-p)*spec)*(1-.60*pig)
     }
     dst[id+3]=255*cap(.105+.090*t+.44*edge+.55*hot+.22*pig+.17*(1-occ));
     continue
    }
    // Pale, translucent clay. The shading and thickness cues are illustrative.
    // The surface keeps one material colour, including under coloured lights.
    const trans=Math.exp(-1.14*max(0,t)),wrap=cap(.47-.27*x+.38*y+.19*z);
    const glow=.13*trans+.072*bell((z-.49)/.18);
    const soft=(.42+.53*wrap)*(.62+.38*occ)*(.68+.27*z)+.62*glow;
    const edge=bell((z-.24)/.13)*(.083+.105*tilt);
    const fill=.14*gloss+.10*bell((nx-.86)/.19)*bell((ny-.22)/.55)+edge;
    const shade=soft*(1-.53*pig);
    const white=fill*(.6+.4*occ)*(1-.65*pig);
    dst[id]=246*shade+246*white;
    dst[id+1]=232*shade+11*trans+246*white;
    dst[id+2]=219*shade+21*trans+250*white;
    dst[id+3]=255*cap(.69+.15*t+.19*rim);
    if(z>.47){
     // A specular ray towards the front camera has direction 2(N·V)N−V.
     // Its half-vector slope is (nx,ny)/(1+nz). The three centred strip
     // sources are defined in this angular chart, independent of the test.
     const u=nx/(1+nz),v=ny/(1+nz);
     rayU[j]=u;rayV[j]=v;
     light[j]=occ*(1-.94*pig)*Math.exp(-.94*(u*u+v*v))*cap((z-.47)*4)
    }
   }
   if(ghost){c.putImageData(pic,0,0);markSplat()}
  }
  function shine(){
   if(ghost||!w)return;
   const dst=pic.data;
   dst.set(base);
   for(let j=0;j<light.length;j++){
    if(light[j]<.002)continue;
    const u=rayU[j],v=rayV[j];
    const q=u*u+v*v;
    const a=v,b=.86602540378*u-.5*v,d=.86602540378*u+.5*v;
    // Cyan, amber and rose, each invariant under 180 degrees.
    const i=j*4;
    if(!colourLights){
     // One fixed white strip under the neutral studio lights.
     const fill=light[j]*.69*Math.exp(-32*a*a);
     dst[i]=base[i]+(255-base[i])*fill;
     dst[i+1]=base[i+1]+(255-base[i+1])*fill;
     dst[i+2]=base[i+2]+(255-base[i+2])*fill;
     continue
    }
    const C=Math.exp(-102*a*a),G=Math.exp(-102*b*b),P=Math.exp(-102*d*d),s=C+G+P;
    const k=light[j]*(.25+.75*cap(q*12))*s;
    if(k<.001)continue;
    const fade=cap(k*.91,0,.8),l=fade/s;
    dst[i]=base[i]*(1-fade)+(107*C+317*G+331*P)*l;
    dst[i+1]=base[i+1]*(1-fade)+(309*C+227*G+113*P)*l;
    dst[i+2]=base[i+2]*(1-fade)+(317*C+92*G+165*P)*l
   }
   c.putImageData(pic,0,0);markSplat()
  }
  function markSplat(){
   const centre=current&&(ghost?current.p0:current.p);
   marked=!!centre&&visibleAt(centre);
   if(!marked)return;
   const [x,y]=rotate(centre),[a,d]=rotate(ghost?current.u0:current.U),[b,e]=rotate(ghost?current.v0:current.V);
   const X=ox+x*sc,Y=oy-y*sc,rho=sc*current.sigma;
   // Only the label is sized in screen pixels. The radius, orientation and
   // aspect ratio follow the 3D projection of the tangent-plane 1σ contour.
   const purple='#5623a6',unit=px*(canvas.clientWidth<230?.86:1);
   const R=11*unit,pad=R+3*px;
   const smax=rho*(sqrt(sq(a+e)+sq(b-d))+sqrt(sq(a-e)+sq(b+d)))/2;
   const far=smax+min(41*unit,w*.27);
   let best=-Infinity,lx=X,ly=Y;
   for(const dir of [-.69,.69,-2.45,2.45,-1.51,1.51,0,pi]){
    const u=cap(X+far*Math.cos(dir),pad,w-pad),v=cap(Y+far*Math.sin(dir),pad,H-pad);
    let score=-abs(Math.hypot(u-X,v-Y)-far);
    if(!ghost)for(const g of grips){
     const [gx,gy]=rotate(gripPoint(g)),dist=Math.hypot(u-ox-sc*gx,v-oy+sc*gy);
     score-=max(0,29*px-dist)*2
    }
    if(score>best+.1){lx=u;ly=v;best=score}
   }
   c.save();
   const J=abs(a*e-b*d);
   if(J>1e-6){
    c.save();c.translate(X,Y);c.transform(rho*a,-rho*d,rho*b,-rho*e,0,0);
    const shade=c.createRadialGradient(0,0,0,0,0,3.5);
    for(let k=0;k<=28;k++)shade.addColorStop(k/28,'rgba(90,33,184,'+(.45*Math.exp(-.5*sq(k/8)))+')');
    c.fillStyle=shade;c.fillRect(-3.5,-3.5,7,7);c.restore()
   }
   c.lineCap='round';c.lineJoin='round';
   function outline(w){
    c.lineWidth=(w+2.2)*unit;c.strokeStyle='rgba(255,255,255,.96)';c.stroke();
    c.lineWidth=w*unit;c.strokeStyle=purple;c.stroke()
   }
   const dx=lx-X,dy=ly-Y;
   const start=J>1e-6?min(.85,rho*J/max(1e-7,Math.hypot(e*dx+b*dy,d*dx+a*dy))):0;
   c.beginPath();c.moveTo(X+dx*start,Y+dy*start);c.lineTo(lx,ly);outline(1.12);
   if(J>1e-6){
    c.beginPath();
    for(let k=0;k<=72;k++){
     const u=Math.cos(k*pi/36)*rho,v=Math.sin(k*pi/36)*rho;
     c.lineTo(X+a*u+b*v,Y-d*u-e*v)
    }
    c.closePath();outline(1.72)
   }
   c.beginPath();c.arc(X,Y,1.65*unit,0,2*pi);c.fillStyle=purple;c.fill();
   labelPoint=[lx/w,ly/H];
   c.beginPath();c.arc(lx,ly,R,0,2*pi);c.fill();c.strokeStyle='#fff';c.lineWidth=1.7*unit;c.stroke();
   c.font='600 '+(13*unit)+'px Geist,Arial,sans-serif';
   c.fillStyle='#fff';c.textAlign='center';c.textBaseline='middle';c.fillText('A',lx,ly+.32*unit);
   c.restore()
  }
  function project(p){
   const [x,y]=rotate(p);
   return [(ox+x*sc)/w,(oy-y*sc)/H]
  }
  function pick(u,v){
   if(!ready||u<0||u>=1||v<0||v>=1)return null;
   const x=Math.floor(u*w),y=Math.floor(v*H),k=faceId[y*w+x]-1;
   return k<0?null:onFace(V,k,x+.5,y+.5)
  }
  function visibleAt(p){
   if(!ready)return false;
   const [a,b,z]=rotate(p),x=Math.floor(ox+a*sc),y=Math.floor(oy-b*sc);
   // Sample the nearest pixel and its immediate neighbours. A steep
   // silhouette may move by a fraction of a pixel when the view resizes.
   for(let j=max(0,y-1);j<=min(y+1,H-1);j++)for(let i=max(0,x-1);i<=min(x+1,w-1);i++){
    const d=depth[j*w+i];if(d>-8&&d<=z+.016)return true
   }
   return false
  }
  return {raster,shine,size,project,pick,visibleAt,marked:()=>marked,label:()=>marked?labelPoint:null,scale:()=>sc/px}
 }

 const surface=$('body'),scene=$('stage'),overlay=$('pins'),hint=$('hint');
 const picture=view(surface,false),reference=view($('ghost'),true);
 const scaleN=30;
 let showTension=$('forces').checked,colourLights=$('lights').checked;
 let visible=true,loop=0,current=null,lastReading=null;
 const sessions=new Map(),handles=new Map();
 function layers(){
  showTension=$('forces').checked;colourLights=$('lights').checked;
  root.toggleAttribute('data-forces',showTension);
  $('scale').hidden=!showTension;
  if(current){reference.raster();picture.shine()}
 }
 $('forces').addEventListener('change',layers);
 $('lights').addEventListener('change',layers);
 layers();
 const ghost=$('ghost'),spot=$('spot'),reading=$('reading');
 let sample=null,lastTap=null;
 function inspect(position){
  sample=position;
  if(!sample){spot.hidden=reading.hidden=true;return}
  const [u,v]=sample,hit=reference.pick(u,v);
  if(!hit){spot.hidden=reading.hidden=true;return}
  const [x,y]=point(cast,hit);
  const w=ghost.clientWidth,H=ghost.clientHeight;
  spot.style.left=u*100+'%';spot.style.top=v*100+'%';
  reading.style.left=cap(u*w,38,w-38)+'px';
  const label=reference.label(),[a,b]=reference.project(current.p0);
  const near=label&&Math.hypot((u-a)*w,(v-b)*H)<8;
  const below=label&&label[1]<v&&abs(label[0]-u)*w<55&&(v-label[1])*H<55;
  reading.style.top=(v*H<42||below&&v*H+42<=H?v*H+40:v*H-12)+'px';
  const msg=projected(x,y).toFixed(1)+' mN';
  if(reading.textContent!==msg)reading.textContent=msg;
  spot.hidden=!!near;reading.hidden=false
 }
 function locate(e){
  if(!current)return;
  const box=ghost.getBoundingClientRect(),u=(e.clientX-box.left)/box.width,v=(e.clientY-box.top)/box.height;
  inspect(reference.pick(u,v)?[u,v]:null)
 }
 ghost.addEventListener('pointermove',e=>{if(!sessions.size)locate(e)});
 ghost.addEventListener('pointerdown',locate);
 ghost.addEventListener('pointerleave',e=>{if(e.pointerType!=='touch')inspect(null)});
 ghost.addEventListener('blur',()=>inspect(null));
 ghost.addEventListener('focus',()=>{if(current&&!sample)inspect(reference.marked()?reference.project(current.p0):[.5,.5])});
 ghost.addEventListener('keydown',e=>{
  if(e.key==='Escape'){inspect(null);return}
  if((e.key==='Enter'||e.key===' ')&&sample){
   e.preventDefault();const q=reference.pick(...sample);if(q)selectSplat(q);return
  }
  const d=e.shiftKey?.4:.1,m={ArrowLeft:[-d,0],ArrowRight:[d,0],ArrowUp:[0,-d],ArrowDown:[0,d]}[e.key];
  if(m){
   e.preventDefault();
   const [x,y]=sample||[.5,.5],p=[x+m[0]*reference.scale()/ghost.clientWidth,y+m[1]*reference.scale()/ghost.clientHeight];
   if(reference.pick(...p))inspect(p)
  }
 });
 function selectSplat(q){
  anchor=q;selectedView=[yaw,pitch];tangent=localMap(q);current=tangent();
  message();dirty=true;paint()
 }
 function moveGrip(g,x,y,z,u,v){
  const [dx,dy,dz]=unrotate(u,v);
  place(g,x+dx,y+dy,z+dz);wake()
 }
 function syncHandles(){
  for(const [g,b] of handles)if(!grips.includes(g)){b.remove();handles.delete(g)}
  for(const g of grips){
   if(!handles.has(g)){
    const b=document.createElement('button');
    b.type='button';b.className='gel-grip';b.setAttribute('aria-label','Grip '+g.i+'. Enter selects its splat. Arrow keys move the grip. Delete releases it.');
    b.addEventListener('keydown',e=>{
     const d=e.shiftKey?.20:.05;
     const motion={ArrowLeft:[-d,0],ArrowRight:[d,0],ArrowUp:[0,d],ArrowDown:[0,-d]}[e.key];
     if(motion){e.preventDefault();moveGrip(g,g.x,g.y,g.z,...motion)}
     else if(e.key==='Enter'||e.key===' '){e.preventDefault();selectSplat(g.pin)}
     else if(e.key==='Delete'||e.key==='Backspace'){e.preventDefault();release(g)}
    });
    overlay.append(b);handles.set(g,b)
   }
   const p=gripPoint(g),[x,y]=picture.project(p),b=handles.get(g);
   b.hidden=!picture.visibleAt(p);
   const [a,d]=picture.project(current.p);
   b.classList.toggle('at-splat',picture.marked()&&Math.hypot((a-x)*surface.clientWidth,(d-y)*surface.clientHeight)<12);
   b.style.left=x*100+'%';b.style.top=y*100+'%';
   b.classList.toggle('limited',g.limit);
   b.classList.toggle('gripped',Array.from(sessions.values()).some(s=>s.g===g))
  }
 }
 function release(g){
  if(!grips.includes(g))return;
  if(grips.length<2){hint.textContent='Keep one grip fixed. Drag elsewhere to add another.';return}
  for(const i of g.ids)owner[i/3]=0;
  grips.splice(grips.indexOf(g),1);
  dirty=true;settled=false;frames=0;syncHandles();message();wake()
 }
 function message(){
  if(grips.some(g=>g.limit)){hint.textContent='The grip has reached the 10 mm limit. Drag it back towards its starting position.';return}
  hint.textContent=grips.length>2?'Double-tap a grip to release it.':'Drag a ring to move a grip. Double-tap to release it.'
 }
 function paint(){
  if(!visible)return;
  if(!current)return;
  const quick=orbiting()||(!settled&&frames>0&&frames<145);
  reference.size(quick);picture.size(quick);
  reference.raster();picture.raster();picture.shine();
  $('occluded').hidden=picture.marked()&&reference.marked();
  $('which').textContent=!picture.marked()&&!reference.marked()?'A is out of view.':!picture.marked()?'A is hidden on the clay bear.':'A is hidden on the reference.';
  syncHandles();if(sample)inspect(sample);
  $('label').textContent=peak>.05?'Stretched':'At rest';
  $('peak').textContent=peak.toFixed(1)+' mN';
  $('max').textContent=maxVertex.toFixed(1)+' / '+limitMM+' mm';
  const limited=grips.some(g=>g.limit);
  if(limited!==root.hasAttribute('data-limited')){
   root.toggleAttribute('data-limited',limited);message()
  }
  $('top').textContent='≥'+scaleN+' mN';$('mid').textContent=(scaleN/2).toFixed(0);
  if(current!==lastReading){refresh(current);lastReading=current}
  dirty=false
 }
 function simulate(){
  loop=0;if(!visible)return;
  if(!settled&&frames<145){
   advance(sessions.size?16:frames<6?25:65);frames++;current=tangent();dirty=true
  }
  if(dirty)paint();
  if(!settled&&frames<145)wake()
 }
 function wake(){if(!loop&&visible)loop=requestAnimationFrame(simulate)}
 function preset(pull){
  inspect(null);sessions.clear();lastTap=null;owner.fill(0);pos.set(rest);vel.fill(0);grips.length=0;serial=0;
  const l=grip(-1.12,-.425),r=grip(1.12,-.425);
  l.pin=pawPins[0];r.pin=pawPins[1];
  if(pull){place(l,-1.90,-.30);place(r,1.90,-.30)}
  frames=0;settled=false;dirty=true;advance(pull?1280:1);
  current=tangent();message();paint();wake()
 }
 for(const [name,pull] of [['reset',false],['spread',true]])$(name).addEventListener('click',()=>preset(pull));
 const board=root.querySelector('.gel-scene');
 const orbiting=()=>Array.from(sessions.values()).some(a=>a.kind==='orbit'&&a.moved);
 $('front').addEventListener('click',()=>look(0,0));
 $('find').addEventListener('click',()=>{
  // The saved view saw the point at selection time. After a new pull
  // the two shapes may occlude different points, even in the same pose.
  look(...selectedView);
  const a=unit(cross(current.u0,current.v0)),b=unit(cross(current.U,current.V));
  const mean=unit(sub(a,mul(b,-1)));
  paint();
  for(const n of [mean,b,a]){
   if(reference.marked()&&picture.marked())break;
   const y=Math.atan2(-n[0],n[2]),p=Math.atan2(n[1],Math.hypot(n[0],n[2]));
   look(y,p);paint()
  }
  if(!picture.marked()||!reference.marked())look(...selectedView)
 });
 surface.addEventListener('keydown',e=>{
  const d=pi/(e.shiftKey?4:12);
  const k={ArrowLeft:[-d,0],ArrowRight:[d,0],ArrowUp:[0,-d],ArrowDown:[0,d]}[e.key];
  if(k){e.preventDefault();look(yaw+k[0],pitch+k[1])}
  if(e.key==='Home'){e.preventDefault();look(0,0)}
 });
 function hitOn(canvas,view,e){
  const box=canvas.getBoundingClientRect();
  return view.pick((e.clientX-box.left)/box.width,(e.clientY-box.top)/box.height)
 }
 // Defer the grab until the drag threshold. A tap, including one over
 // a grip, selects A without adding a constraint or moving any particle.
 board.addEventListener('pointerdown',e=>{
  if(e.button!==0||!current||e.target.closest('input,label,button:not(.gel-grip):not(#gel-probe)'))return;
  const live=hitOn(surface,picture,e),ref=live?null:hitOn(ghost,reference,e);
  const kind=live?'pull':ref?'probe':'orbit';
  if(sessions.size&&(kind!=='pull'||Array.from(sessions.values()).some(a=>a.kind!=='pull')))return;
  // Fingers need generous grip targets. A precise pointer can grab
  // immediately beside a ring. Resolve overlaps by proximity.
  let g=null,best=e.pointerType==='touch'?22:surface.clientWidth<400?10:13;
  if(live)for(const [p,b] of handles){
   if(b.hidden)continue;
   const box=b.getBoundingClientRect();
   const d=Math.hypot(e.clientX-box.left-box.width/2,e.clientY-box.top-box.height/2);
   if(d<best){best=d;g=p}
  }
  if(g&&Array.from(sessions.values()).some(a=>a.g===g))return;
  if(kind!=='probe')inspect(null);
  sessions.set(e.pointerId,{kind,q:live||ref,g,moved:false,u:e.clientX,v:e.clientY,
   yaw,pitch,s:picture.scale(),threshold:e.pointerType==='touch'?7:4});
  board.setPointerCapture(e.pointerId);e.preventDefault();
  syncHandles();message()
 });
 function drag(e){
  const a=sessions.get(e.pointerId);
  if(!a){
   if(!sessions.size&&e.pointerType!=='touch'){
    if(e.target===surface)surface.style.cursor=hitOn(surface,picture,e)?'crosshair':'grab';
    if(e.target===ghost)ghost.style.cursor=hitOn(ghost,reference,e)?'crosshair':'grab'
   }
   return
  }
  const x=e.clientX-a.u,y=e.clientY-a.v;
  if(!a.moved&&x*x+y*y<a.threshold*a.threshold)return;
  if(!a.moved){
   a.moved=true;lastTap=null;
   if(a.kind==='pull'){
    if(!a.g)a.g=grip(...point(moved,a.q),a.q);
    if(!a.g){hint.textContent='Release a nearby grip before adding another.';return}
    a.x=a.g.x;a.y=a.g.y;a.z=a.g.z;syncHandles();message()
   }
  }
  if(a.kind==='orbit'){
   const rate=2*pi/max(295,surface.clientWidth);
   look(a.yaw+x*rate,a.pitch+y*rate)
  }else if(a.kind==='probe')locate(e);
  else if(a.g)moveGrip(a.g,a.x,a.y,a.z,x/a.s,-y/a.s)
 }
 board.addEventListener('pointermove',drag);
 function up(e){
  const a=sessions.get(e.pointerId);if(!a)return;
  if(e.type==='pointerup')drag(e);
  sessions.delete(e.pointerId);
  if(a.kind==='orbit'&&a.moved){dirty=true;wake()}
  if(!a.moved&&a.q&&e.type==='pointerup'){
   if(a.g&&lastTap&&lastTap.g===a.g&&e.timeStamp-lastTap.t<390&&Math.hypot(e.clientX-lastTap.x,e.clientY-lastTap.y)<11){
    lastTap=null;release(a.g)
   }else{
    lastTap=a.g?{g:a.g,t:e.timeStamp,x:e.clientX,y:e.clientY}:null;
    selectSplat(a.q)
   }
  }
  syncHandles()
 }
 for(const kind of ['pointerup','pointercancel','lostpointercapture'])board.addEventListener(kind,up);
 if('ResizeObserver'in window)new ResizeObserver(()=>{dirty=true;wake()}).observe(scene);
 if('IntersectionObserver'in window)new IntersectionObserver(entries=>{
  visible=entries[0].isIntersecting;
  if(visible){dirty=true;wake()}
 }).observe(root);
 preset(true);
 root.dataset.ready='yes';
 return {
  project:p=>picture.project(p),
  chart:()=>current,
  redraw(){dirty=true;wake()}
 }
}
