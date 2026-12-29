// The two hypotheses use the same camera model and calibrated field of view.
// Compare their actual pixels to the observed image before reporting a match.
(() => {
  'use strict';
  // Orthographic camera model. Local z follows the optical axis. Axial
  // sections are painted back to front, including the raised lens rings.
  function drawCamera(ctx,x,y,dx,dy,depth,size) {
    const planar=Math.hypot(dx,dy), length=Math.hypot(planar,depth)||1;
    const d=depth/length, p=planar/length, tilt=Math.abs(d), tau=2*Math.PI;
    const c=Math.cos(.39), s=Math.sin(.39), back=d<0;
    ctx.save();
    ctx.translate(x,y);
    ctx.rotate(planar?Math.atan2(-dx,dy):0);
    ctx.scale(size,size);
    ctx.lineJoin='round';
    function grad(a,b,colours) {
      const g=ctx.createLinearGradient(a,0,b,0);
      colours.forEach((col,i)=>g.addColorStop(i/(colours.length-1),col));
      return g;
    }
    function finish(fill,stroke,width=.012) {
      ctx.fillStyle=fill; ctx.fill();
      if (stroke) {ctx.strokeStyle=stroke;ctx.lineWidth=width;ctx.stroke();}
    }
    function rect(u,v,w,h,r,fill,stroke) {
      ctx.beginPath();ctx.roundRect(u,v,w,h,r);finish(fill,stroke);
    }
    function disc(u,v,r,fill,stroke) {
      ctx.beginPath();ctx.arc(u,v,r,0,tau);finish(fill,stroke);
    }
    function end(z,paint) {
      if (tilt<.01) return;
      ctx.save();
      ctx.transform(c,s*tilt,-s,c*tilt,0,p*z);
      paint();
      ctx.restore();
    }
    const jet='#0e1118', rim='#c5cbd3', violet='#692ec2';
    const metal=grad(-.5,.5,['#8a93a1','#c6ccd3','#ebeff4','#b3bac2']);
    const dark=grad(-.5,.5,['#4b4f5b','#292e37','#171922']);
    function fasteners() {
      for (const u of [-.404,.404]) for(const v of [-.332,.332]) {
        disc(u,v,.043,jet,rim);
        disc(u-.005,v-.005,.022,'#8d98a5');
      }
    }
    function rearPanel() {
      rect(-.5,-.425,1,.85,.077,metal,'#444b56');
      rect(-.461,-.386,.922,.772,.055,dark,jet);
      fasteners();
      // Locking power connector, network jack, link lights.
      disc(-.234,0,.158,jet,rim);
      disc(-.234,0,.119,'#202128','#777f8b');
      for(const i of [-1,1]) for(const j of [-1,1])
        disc(-.234+i*.046,j*.046,.019,'#f2c780');
      rect(.013,-.176,.374,.352,.026,metal,jet);
      rect(.047,-.137,.306,.214,.015,jet);
      rect(.126,.048,.148,.082,.006,jet);
      for(let j=0;j<7;j++) rect(.074+.039*j,-.124,.017,.066,0,'#d8bb79');
      rect(.015,.211,.091,.038,.013,'#49ebed');
      rect(.133,.211,.06,.038,.013,'#88929c');
    }
    function housing() {
      // Project a chamfered, rectangular aluminium extrusion. Draw only
      // the facets facing the observer, from the rear rim to the mount.
      const profile=[[-.43,-.425],[.43,-.425],[.5,-.355],[.5,.355],
                     [.43,.425],[-.43,.425],[-.5,.355],[-.5,-.355]]
        .map(([u,v])=>[c*u-s*v,s*u+c*v]);
      if (!back) profile.reverse();
      const near=back?-.8:-.055, far=back?-.055:-.8;
      end(far,()=>rect(-.5,-.425,1,.85,.07,'#373c46'));
      for(let i=0;i<8;i++) {
        const [a,b]=profile[i], [e,f]=profile[(i+1)%8];
        if (e>=a || p<.001) continue;
        const w=a-e;
        ctx.save();
        ctx.transform(1,(b-f)*tilt/w,0,p,e,f*tilt-.8*p);
        const side=back?i:(i+6)%8;
        const face=side===4?['#a5aeba','#f5f7fb','#c7cdd5']:side===2?['#687481','#929ca9']:['#b6bec6','#fafafa'];
        rect(0,0,w,.745,0,grad(0,w,face),'#596371');
        rect(0,.02,w,.055,0,'#242b33');
        rect(0,.63,w,.092,0,'#434c58');
        if (w>.2) {
          for(let k=0;k<6;k++) rect(w*(.162+k*.126),.177,w*.057,.32,.012,'#303744');
          rect(0,.58,w,.032,0,violet);
        }
        ctx.restore();
      }
      end(near,back?rearPanel:()=>{
        rect(-.5,-.425,1,.85,.07,metal,'#363944');
        fasteners();
      });
    }
    function optics() {
      const shell=['#101119','#383e48','#6d747d','#2b303a','#12141b','#0b0c10','#383b46'];
      const silver=['#565e6d','#c6ced9','#fff','#999faa','#505869'];
      const ring=['#331464','#9254e7','#bf97ff','#6d30cb','#331367','#562596'];
      const stack=[[-.055,.044,.385,silver],[.044,.145,.338,shell],
        [.145,.215,.351,ring],[.215,.405,.32,shell],[.405,.465,.364,silver],
        [.465,.657,.379,shell],[.657,.727,.375,ring],[.727,.83,.367,shell]];
      if(back) stack.reverse();
      for(const [lo,hi,r,palette] of stack) {
        ctx.beginPath();
        ctx.ellipse(0,hi*p,r,r*tilt,0,0,Math.PI);
        ctx.ellipse(0,lo*p,r,r*tilt,0,Math.PI,tau);
        ctx.closePath();
        finish(grad(-r,r,palette),jet,.008);
        const z=back?lo:hi;
        end(z,()=>disc(0,0,r,'#21242d','#101218'));
      }
      if(!back) end(.83,()=>{
        disc(0,0,.31,jet,'#9ca3ad');
        disc(0,0,.27,'#252a36','#595969');
        const glass=ctx.createRadialGradient(.047,.06,.046,0,0,.245);
        ['#04080e','#081421','#146075','#553477','#161328'].forEach((v,i)=>glass.addColorStop(i/4,v));
        disc(0,0,.243,glass,jet);
        disc(-.108,-.1,.055,'#87eaf5');
        disc(-.015,-.134,.022,'#edfaff');
      });
    }
    if (back) {optics();housing();} else {housing();optics();}
    ctx.restore();
  }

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

function renderSpecimen(canvas, stretch, turn, marked, azimuth, elevation, quick=false) {
  const ctx=canvas.getContext('2d');
  const w=canvas.width, h=canvas.height;
  const scale=Math.min(w/110,h/59), cx=w/2, cy=h/2;
  const image=ctx.createImageData(w,h), data=image.data;
  data.fill(255);
  const c=Math.cos(azimuth), s=Math.sin(azimuth), ce=Math.cos(elevation), se=Math.sin(elevation);
  const k=stretch, b=Math.sqrt(k*k*c*c+s*s), ca=k*c/b, sa=s/b;
  const stripe=turn-Math.PI/4, markX=Math.sin(stripe), markY=-Math.cos(stripe);
  const clamp=x=>x<0?0:x>1?1:x;
  function gauss(x) { return Math.exp(-x*x); }
  function strip(x) { const y=x*x;return 1/(1+y*y*y*y); }

  // One quarter of the mould, unrolled. Repeat the same die on all four
  // quadrants so that a quarter-turn permutes even the small raised letters.
  if (!renderSpecimen.mould) {
    const die=document.createElement('canvas');
    die.width=320;die.height=64;
    const d=die.getContext('2d');
    d.fillStyle='white';
    d.font='italic 900 46px Arial, sans-serif';
    d.fillText('DARC',78,48,143);
    for(let j=0;j<3;j++) {
      const x=37+j*13;
      d.beginPath();d.moveTo(x,48);d.lineTo(x+7,48);d.lineTo(x+18,16);
      d.lineTo(x+11,16);d.fill();
    }
    d.fillStyle='#999';
    d.font='bold 17px Arial, sans-serif';
    d.fillText('R 48',230,33);
    for(let j=0;j<9;j++) d.fillRect(229+5*j,39,2,8);
    for(let j=0;j<7;j++) d.fillRect(287+3*j,13,1,38);
    renderSpecimen.mould=d.getImageData(0,0,320,64).data;
  }
  const ink=renderSpecimen.mould;
  // The section runs from the inner bead across the rounded sidewall to the
  // shoulder. Each sample gives the radius, height and outward normal angle.
  const profile=[
    [13.2,.87,-90],[13.2,18.95,-90],[13.31,19.23,-57],[13.53,19.42,-19],
    [13.86,19.46,14],[14.14,19.31,38],[14.38,19.16,4],[14.65,19.19,-12],
    [14.85,19.36,-53],[15.02,19.52,-18],[15.32,19.54,12],[15.46,19.51,8],
    [15.84,19.61,-15],[16.36,19.76,-12],[17.25,19.91,-7],[18.28,19.99,-2],
    [18.99,20,2],[19.63,19.97,5],[20.5,19.85,11],[20.86,19.76,17],
    [21.0,19.68,32],[21.19,19.69,-17],[21.33,19.81,-24],[21.47,19.85,16],
    [21.64,19.71,42],[21.96,19.64,14],[22.29,19.52,28],[22.68,19.31,32],
    [23.05,19.02,44],[23.38,18.66,53],[23.64,18.27,63],[23.85,17.83,74],
    [23.96,17.41,83],[24,17.05,90]
  ];
  const pxv=scale*se*k/b, pxz=scale*ce;
  const tau=2*Math.PI;
  // Each image column cuts the unstretched tyre along a chord u = constant.
  // Let v run from front to back. After stretching and projecting,
  // X = b*u, Y = ((1-k²)sc*u + k*v) sin(elevation)/b + (z-10) cos(elevation).
  for (let i=0;i<w;i++) {
    const u=(i+.5-cx)/(b*scale), au=Math.abs(u);
    if (au>35) continue;
    const centre=cy-scale*(1-k*k)*s*c*u*se/b, ground=centre+10*pxz;
    const fadeX=clamp(Math.min(i,w-i-1)/(.055*w));
    function platen(j,index) {
      const v=(ground-j-.5)/pxv, d=Math.sqrt(u*u+v*v);
      if (d>35) return;
      const a=Math.max(0,d-22.8,13.9-d), q=Math.sqrt((u-1.8)**2+(v+.9)**2);
      const fadeY=clamp(Math.min(j,h-j-1)/(.088*h));
      const dark=(gauss(a/1.9)*.57+gauss(Math.max(0,q-21,14-q)/6)*.19+.085*clamp(16-d))*fadeX*fadeY;
      data[index]=255-245*dark;data[index+1]=255-218*dark;data[index+2]=255-200*dark;
    }
    const lo=Math.max(0,Math.floor(ground-35*pxv)), hi=Math.min(h,Math.ceil(ground+35*pxv));
    for (let j=lo;j<hi;j++) platen(j,4*(j*w+i));
    if (au>=24) continue;
    let first=true,lastY=0,lastL=0,lastPaint=0,yMin=h,yMax=0;
    function sample(y,L,paint) {
      if (!first&&y>lastY) {
        yMin=Math.min(yMin,lastY);yMax=Math.max(yMax,y);
        const begin=Math.max(0,Math.floor(lastY+.5)), end=Math.min(h,Math.floor(y+.5));
        const inv=1/(y-lastY);
        for(let j=begin;j<end;j++) {
          const f=(j+.5-lastY)*inv, index=4*(j*w+i);
          const noise=((Math.imul(1588635695,Math.imul(i,3217)^Math.imul(j,12137))>>>0)/4294967296)-.5;
          const value=lastL+(L-lastL)*f;
          const l=value+noise*(2+.096*value), p=lastPaint+(paint-lastPaint)*f;
          data[index]=l*.932+p*(248-l*.932);
          data[index+1]=l*.976+p*(72+l*.57-l*.976);
          data[index+2]=l*1.04+p*(6+l*.125-l*1.04);
        }
      }
      first=false;lastY=y;lastL=L;lastPaint=paint;
    }
    function shade(nx,ny,nz) {
      nx/=k;
      const norm=1/Math.sqrt(nx*nx+ny*ny+nz*nz);
      nx*=norm;ny*=norm;nz*=norm;
      const right=c*nx+s*ny, forward=s*nx-c*ny;
      const incidence=clamp(ce*forward+se*nz);
      const key=clamp(-.65*right+.30*forward+.699*nz);
      const rx=2*incidence*right+u*b*.009, ry=2*incidence*forward-ce, rz=2*incidence*nz-se;
      const bank=strip((rx+.8)/.41)*strip((rz+.13)/1.04);
      const kick=strip((rx-.84)/.19)*strip((rz+.15)/.98);
      const overhead=strip((rx-.25)/.54)*strip((ry+.89)/.43)*clamp(2*rz);
      const rim=gauss((rz-.79)/.31)*clamp(ry+.85);
      const reflection=bank*.94+kick*.71+rim*.87+overhead*.46;
      return 16+31*key+11*clamp(.77*right+.54*nz)+reflection*(25+44*(1-incidence)**2);
    }
    function wall(index,front,bottom=false) {
      const [r,z,angle]=profile[index];
      if (r<au) return;
      const v=(front?-1:1)*Math.sqrt(r*r-u*u);
      const mx=(ca*u-sa*v)/r,my=(sa*u+ca*v)/r;
      const nr=Math.sin(angle*Math.PI/180),nz=Math.cos(angle*Math.PI/180);
      let l=shade(nr*mx,nr*my,bottom?-nz:nz);
      if(index<6) l*=.56;
      if(index===5||index===6||index===20) l*=.46;
      if(index===8||index===22) l*=1.44;
      if(index>25) {
        const tooth=Math.atan2(mx,my)*32/tau;
        const gap=Math.abs(tooth-Math.round(tooth));
        l*=1-clamp((.123-gap)*11)*clamp((index-25)/4)*.86;
      }
      sample(centre-v*pxv-((bottom?20-z:z)-10)*pxz,l,0);
    }
    // Intersect the crown with the chord. The tread has four circumferential
    // channels and 32 repeated, staggered sets of diagonal sipes.
    function tread() {
      const edge=Math.sqrt(24*24-u*u);
      const x=(ca*u+sa*edge)/24,y=(sa*u-ca*edge)/24;
      const angle=Math.atan2(x,-y);
      const tooth=angle*32/tau;
      const marker=marked&&ce>1e-8&&x*markX+y*markY>0 ?
        clamp((.232-Math.abs(x*markY-y*markX))*scale*21+.5):0;
      const steps=quick?50:92;
      const broad=shade(x,y,0);
      for(let n=0;n<=steps;n++) {
        const d=(n/steps-.5)*14.1, ad=Math.abs(d);
        const z=10-d, slot=Math.min(Math.abs(ad-1.55),Math.abs(ad-4.64));
        const phase=tooth+Math.sign(d)*(ad>4.64?(ad-7)*.082:ad>1.55?(ad-4.64)*.131+.47:ad*.20);
        const slit=phase-Math.round(phase);
        const L=Math.min(slot-.27,Math.abs(slit)*4.71-(ad>1.55?.34:.165));
        const depth=clamp(.51-L*3.15);
        const r=24-.59*depth;
        const v=Math.sqrt(Math.max(0,r*r-u*u));
        const lip=gauss((L-.21)/.11);
        const shine=slit>0?1:-.42;
        const l=(broad+lip*shine*33+2*Math.cos(ad*5))*(1-depth*.81)*(.94-.3*(d/7)**3);
        const p=marker*clamp((6.76-ad)*scale)*(1-depth*.88);
        sample(centre+v*pxv-(z-10)*pxz,l,p);
      }
    }
    // Far wall first. The exposed inner liner and both lips of the bead
    // occlude the platen except where the camera sees through the opening.
    for(let j=profile.length-1;j>0;j--) wall(j,false);
    if (au<13.2) {
      const v=Math.sqrt(13.2**2-u*u);
      for (let j=0;j<=10;j++) {
        const z=18.95-1.8*j;
        const l=(8+14*gauss((z-17)/1.75)+12*gauss((z-1)/1.6))*(1-.34*au/13.2);
        sample(centre-v*pxv-(z-10)*pxz,l,0);
      }
    }
    first=au<13.2;
    for(let j=1;j<profile.length;j++) wall(j,true);
    if (ce>1e-8) {
      tread();
      for(let j=profile.length-1;j>=24;j--) wall(j,true,true);
    }
    // Apply the one-colour die in material coordinates on the upper shoulder.
    for (const sign of [-1,1]) {
      if(au>=20.86) continue;
      const outer=Math.sqrt(20.86**2-u*u), inner=Math.sqrt(Math.max(0,15.67**2-u*u));
      const y1=centre-9.84*pxz-sign*outer*pxv, y2=centre-9.84*pxz-sign*inner*pxv;
      for(let j=Math.max(0,Math.floor(Math.min(y1,y2)));j<Math.min(h,Math.ceil(Math.max(y1,y2)));j++) {
        const v=(centre-9.84*pxz-j-.5)/pxv, r=Math.sqrt(u*u+v*v);
        const angle=Math.atan2(ca*u-sa*v,sa*u+ca*v)*4/tau+.5;
        const tx=Math.floor((angle-Math.floor(angle))*320), ty=Math.floor((20.86-r)*64/5.19);
        if(ty<0||ty>=64)continue;
        const a=ink[4*(ty*320+tx)+3]/255, target=tx>224?99:219;
        const index=4*(j*w+i);
        for(let ch=0;ch<3;ch++) data[index+ch]+=a*(target-data[index+ch]);
      }
    }
    function boundary(y,dir) {
      const j=Math.floor(y);
      if(j<0||j>=h) return;
      const f=dir>0?1-y+j:y-j;
      const index=4*(j*w+i), source=index+4*dir*w;
      if(source<0||source>=data.length) return;
      data[index]=255;data[index+1]=255;data[index+2]=255;
      platen(j,index);
      for (let q=0;q<3;q++) data[index+q]+=(data[source+q]-data[index+q])*f;
    }
    boundary(yMin,1);boundary(yMax,-1);
  }
  ctx.putImageData(image,0,0);
}

  // Original dorsal wing texture in the material frame. Positive v runs
  // towards the tail. Both halves are painted from the same vein system.
  function monarchWing() {
    const atlas=document.createElement('canvas');
    const res=14;
    atlas.width=44*res; atlas.height=54*res;
    const g=atlas.getContext('2d',{willReadFrequently:true});
    g.scale(res,res); g.translate(0,26);
    const path=d=>new Path2D(d);
    const charcoal='#221920';
    let seed=181;
    const rand=()=>((seed=(Math.imul(1664525,seed)+1013904223)>>>0)/4294967296);
    function gradient(x,y,a,b,stops) {
      const ramp=g.createLinearGradient(x,y,a,b);
      stops.forEach((s,i)=>ramp.addColorStop(i/(stops.length-1),s));
      return ramp;
    }
    function oval(x,y,w,h,r,colour) {
      g.beginPath(); g.ellipse(x,y,w,h,r,0,2*Math.PI);
      g.fillStyle=colour; g.fill();
    }
    function row(points,radius) {
      for (const [x,y] of points) {
        const r=radius*(.73+.5*rand());
        oval(x,y,r,.76*r,rand()*2,'#fff9df');
        oval(x+r*.24,y-r*.2,.53*r,.38*r,rand(),'#fff');
      }
    }
    // Slightly darker scales run down each side of the black veins.
    function cells(dyes,shapes) {
      for (const d of shapes) {
        const cell=path(d);
        g.save(); g.clip(cell);
        g.fillStyle=dyes; g.fill(cell);
        g.strokeStyle='#9c310951'; g.lineWidth=1.2; g.stroke(cell);
        g.strokeStyle='#57210790'; g.lineWidth=.42; g.stroke(cell);
        g.restore();
      }
    }
    const hind=path('M0 -1 C11 -3 26 -2 31 2 Q34 4 33.9 7 Q34.6 8 34 10 Q34.2 11.5 33 13 Q33 15 31.4 16.5 Q31.1 18.3 29.2 19.8 Q28.3 21.6 26.1 22.3 Q24.6 24 22.4 24 Q20.4 25.5 18.1 25 Q16.1 26.2 14.2 25.6 Q11.3 26.2 9.9 24.4 C6.5 22 3.3 13 0 6Z');
    g.fillStyle=gradient(3,5,22,24,['#392119','#241519','#180f14']); g.fill(hind);
    const amber=gradient(6,0,19,22,['#bd4409','#f0750a','#ffab18','#ff9410','#f5b837']);
    cells(amber,[
      'M3 1.2 Q18 -.8 25.4 2.2 Q22 3.6 16.7 5.4 Q8 4.6 3 1.2',
      'M17.6 5.9 Q26 .8 28.7 3.6 Q32.8 7.5 29.2 7.7 L17.6 5.9',
      'M19.1 7 Q28 8 30 8.8 Q32 10.3 29.6 12.4 Q24.8 11 19.1 7',
      'M2.1 2.3 Q10 6.9 16.2 6.6 Q18 7.5 19.7 9.2 Q17.9 10.6 16.5 11.1 Q9 6.6 2.1 2.3',
      'M20.7 9.8 L29.1 13.3 Q30.1 14.8 26.5 17.5 L20.7 12.4 Q19.7 11.2 20.7 9.8',
      'M19.2 11 Q21 14.8 25.3 18.5 Q23.6 21 21.2 21 Q18.5 18.7 16.9 12.3Z',
      'M4 4.8 Q13 10 15.8 12.4 Q16.6 16.5 19.9 21.6 Q18.4 23 15.6 22.9 Q11 12 4 4.8',
      'M2.5 4.5 Q10.8 13.3 14.4 23 Q12 24.8 10.5 22.5 Q5.9 11.4 2.5 4.5',
      'M1 4 Q4.5 8.8 8.6 20.7 L2 10Z'
    ]);
    row([[31.4,4.9],[32.1,7.6],[32.3,10.5],[31.3,13.6],[29.8,16.3],[27.8,18.5],[25,20.7],[21.6,22.6],[17.7,23.7],[13.2,24.5]],.53);
    row([[32.1,5.5],[33.1,8.1],[33,11.1],[31.8,14.6],[30.2,17.1],[28.2,19.2],[25.4,21.3],[22,23.3],[18.2,24.5],[14,25.1],[11.3,24.2]],.35);
    // The forewing overlaps the leading edge of the hindwing.
    const front=path('M0 -1.1 C8.9 -11 23.6 -20.6 36.5 -24 Q44 -26 42.5 -19.2 Q42.7 -18.1 41 -15.8 Q41 -14.7 39.5 -12.8 Q39.3 -11.2 38.3 -9.8 Q38.4 -8.2 37.3 -6.2 Q37.7 -4.4 36.3 -2.9 Q36.2 1.1 30.4 1.6 C21.3 2.1 9 -.1 0 .2Z');
    g.fillStyle=gradient(17,-7,39,-18,['#321915','#221519','#140e15','#201820']); g.fill(front);
    const flame=gradient(3,-3,35,-8,['#a43809','#f06807','#ff8d08','#ffae1f','#ee750c']);
    cells(flame,[
      'M2 -.6 C10 -.6 18 1 29.3 .1 L2 -.6',
      'M2 -1.1 Q12 -2.8 19.1 -5 L32.8 -5.3 Q35.3 -3.8 32.6 -1.2 C29 .7 14 -1.5 2 -1.1',
      'M2 -1.9 Q10 -9.8 19.1 -13.6 Q23.1 -14.2 21.4 -11.1 Q20 -7 16.6 -6.1 Q10 -3.5 2 -1.9',
      'M20.1 -6.4 Q23.4 -10.8 29.9 -10.4 Q36 -11.2 34 -7 C32.9 -5.6 25 -6.9 20.1 -6.4',
      'M22.1 -11.3 Q24.5 -17 29.2 -12.9 Q30.7 -11.3 27.6 -11.6Z',
      'M26.2 -15 Q28.3 -17.8 31.1 -16.2 Q34.9 -14.2 32 -13.9 Q29.9 -13.1 26.2 -15',
      'M5.9 -6 Q15 -15 26.3 -18 Q21.9 -14.8 18 -14.5Z'
    ]);
    for(const [x,y,w,h,r] of [[23,-16,1.3,.61,-.4],[26.6,-17.5,1.35,.66,-.3],[29.6,-18.9,1.13,.6,-.16],[33.1,-20.2,.96,.66,-.3],[35.9,-17.5,1.5,1,.35],[35.7,-13.9,1.1,.93,.4]]) {
      oval(x,y,w,h,r,'#ffc260');
    }
    row([[22.2,-16.9],[25.1,-18.4],[28.5,-20],[31.2,-21.2],[34.6,-22.6],[37.6,-23.1],[39.6,-22.9]],.37);
    row([[31.4,-17.8],[33.6,-18.9],[36.8,-21.2],[39.7,-20.3],[38.6,-17.4],[37.3,-14.5],[36.4,-11.3],[35.6,-8.2],[35.2,-5],[34.1,-2.1],[31.2,.3]],.69);
    row([[40.3,-22.6],[41.5,-21.7],[41.6,-19.7],[40.8,-17.4],[39.5,-15.3],[38.5,-12.8],[37.6,-10.4],[36.7,-7.4],[36.3,-4.6],[35,-1.8],[32.8,.46],[28.7,1.1]],.36);
    const pixels=g.getImageData(0,0,atlas.width,atlas.height), values=pixels.data;
    for(let i=0;i<values.length;i+=4) {
      if(!values[i+3]) continue;
      const grain=(rand()+rand()-1)*(values[i]>130?48:21);
      values[i]+=grain; values[i+1]+=grain; values[i+2]+=grain;
    }
    g.putImageData(pixels,0,0);
    return atlas;
  }

  function renderButterfly(canvas,stretch,turn,marked,azimuth,elevation,quick=false) {
    const ctx=canvas.getContext('2d');
    const ca=Math.cos(azimuth), sa=Math.sin(azimuth);
    const se=Math.sin(elevation), ce=elevation===Math.PI/2?0:Math.cos(elevation);
    const angle=(turn===0?1:-1)*(stretch-1)*44*Math.PI/180;
    const rise=Math.sin(angle), span=Math.cos(angle);
    const scale=.625*Math.min(canvas.width/110,canvas.height/59);
    ctx.save();
    ctx.resetTransform();
    ctx.fillStyle='white'; ctx.fillRect(0,0,canvas.width,canvas.height);
    ctx.translate(canvas.width/2,canvas.height/2);
    ctx.scale(scale,scale);
    ctx.imageSmoothingEnabled=true;
    ctx.imageSmoothingQuality=quick?'medium':'high';
    const atlas=renderButterfly.atlas || (renderButterfly.atlas=monarchWing());
    // Wing and hinge rotate together. Parallel projection gives the same
    // image for both stroke directions when the observer is directly above.
    function wing(side) {
      ctx.save();
      ctx.transform(side*ca*span, side*sa*se*span-ce*rise,-sa,ca*se,side*ca,side*sa*se);
      ctx.drawImage(atlas,0,-26,44,54);
      ctx.restore();
    }
    const project=(x,y,z)=>[ca*x+sa*y,sa*se*x-ca*se*y-ce*z];
    function body() {
      ctx.save();
      ctx.rotate(Math.atan2(sa,ca*se));
      const along=Math.hypot(sa,ca*se);
      const point=(x,y,z)=> {
        const [a,b]=project(x,y,z);
        return [(a*ca*se+b*sa)/along,(-a*sa+b*ca*se)/along];
      };
      function dot(u,v,a,b,col) {
        ctx.beginPath();ctx.ellipse(u,v,a,b,0,0,Math.PI*2);
        ctx.fillStyle=col; ctx.fill();
      }
      function segment(y,z,w,len) {
        const [u,v]=point(0,y,z);
        const h=Math.hypot(len*along,w*ca*ce);
        const g=ctx.createLinearGradient(u-w,v,u+w,v);
        ['#171111','#43352e','#221b1c','#0d0d14'].forEach((s,i)=>g.addColorStop(i/3,s));
        dot(u,v,w,h,g);
      }
      ctx.lineCap='round';
      for(const side of [-1,1]) {
        ctx.beginPath(); ctx.moveTo(...point(.43*side,5.3,.3));
        ctx.bezierCurveTo(...point(1.6*side,9,1.2),...point(5.2*side,15.1,3),...point(8.3*side,17.2,3.4));
        ctx.strokeStyle='#241e21'; ctx.lineWidth=.31; ctx.stroke();
        ctx.beginPath();ctx.moveTo(...point(7.8*side,16.85,3.4));ctx.lineTo(...point(8.8*side,17.7,3.5));
        ctx.lineWidth=.66;ctx.stroke();
      }
      segment(4.4,.15,1.9,2.3);
      for(const side of [-1,1]) {
        const [u,v]=point(side*1.42,4.7,.65);
        dot(u,v,.76,1.07,'#15121a');dot(u-.18,v-.28,.29,.23,'#f0ecdb');
      }
      segment(0,.16,2.14,4.3);
      for(const side of [-1,1]) {
        for(const [x,y,r] of [[1.4,2.5,.43],[.65,2,.33],[1.56,.6,.35],[1.27,-1.4,.29],[.81,-2.3,.31]]) {
          dot(...point(x*side,y,1.65),r,r*1.36,'#fff5da');
        }
      }
      for(let i=0;i<9;i++) {
        const a=1.37-.022*i-.036*Math.max(0,i-3)**2;
        segment(-3.9-i*1.58,0,a,1.62);
        for(const side of [-1,1]) dot(...point(.82*a*side,-4-i*1.58,.75*a),.21*a,.17*a,'#b4a48e');
      }
      ctx.restore();
    }
    // At grazing angles one of the wings can cross the line of sight.
    const front=rise*ce*Math.abs(sa)>span*se?Math.sign(sa):0;
    const rear=-rise*ce*Math.abs(sa)>span*se?-Math.sign(sa):0;
    if(rear) wing(rear);
    for(const side of [-1,1]) if(side!==front && side!==rear) wing(side);
    body();
    if(front) wing(front);
    ctx.restore();
  }


  const root=document.getElementById('turns');
  const get=id=>document.getElementById('rig-'+id);
  const tabs=[...root.querySelectorAll('[role=tab]')];
  const options=[...root.querySelectorAll('.rig-pair button')];
  const panel=get('panel'), scene=get('scene'), first=get('one'), second=get('two');
  const play=get('play'), time=get('time'), repeat=get('repeat');
  const reduce=matchMedia('(prefers-reduced-motion: reduce)');
  const {PI,sin,cos,tan,asin,atan,min,max,abs,round}=Math;
  const deg=PI/180, R=107, latitude=52*deg, sa=sin(latitude), ca=cos(latitude);
  const plate=document.createElement('canvas');
  const tasks=[
    'The backing starts at half width and half height. Pull it to twice its current width. How much energy is left?',
    'Only the width was halved. Did the tyre turn before the pull? Look for orange paint on the tread.',
    'The wings move through equal angles. Did they rise or fall? Compare the two motions from the side.',
    'The paint is gone. Try the same camera positions. Can you still tell whether the tyre turned?'
  ];
  const poses=[null,null,null,null], recorded=[0,1,0,1];
  let sample=0, preview=0, followMatch=true, progress=0, playing=false, clock=0, visible=false, started=false;
  let ticket=0, timer=0, pointer=null, transient=false, hover=null, lastStep=null;
  const clamp=(x,a,b)=>max(a,min(b,x));
  const describe=(el,txt)=>{if(el.textContent!==txt)el.textContent=txt;};
  function render(target,motion,az,el,quick) {
    const width=target===get('large')?(quick?540:1296):(quick?310:540);
    if(target.width!==width) {target.width=width;target.height=round(width*290/540);}
    const renderer=sample===0?renderFlower:sample===2?renderButterfly:renderSpecimen;
    renderer(target,1+(sample===1||sample===3 ? .4 : 1)*progress,motion*PI/2,sample===1,az,el,quick);
  }
  function pixels(canvas) {
    return new Uint32Array(canvas.getContext('2d').getImageData(0,0,canvas.width,canvas.height).data.buffer);
  }
  function agrees(a,b) {
    if(a.length!==b.length) return false;
    for(let i=0;i<a.length;i++)if(a[i]!==b[i])return false;
    return true;
  }
  // Ratios relative to the two different initial configurations in Part III.
  function energy(i) {
    const q=1+progress*(sample ? .4 : 1);
    if(!sample)return ((4-q*q)**2+9)/18;
    return i?1+16*(q*q-1)**2/9:(4-q*q)**2/9;
  }
  const percent=x=>Number((100*x).toFixed(1))+'%';
  const angle=x=>String(round(x/deg)).replace('-','−')+'°';
  function measurement() {
    return sample===2 ? angle(44*progress*deg)+' wing tilt' : 'Width × '+(1+(sample ? .4 : 1)*progress).toFixed(2);
  }
  function labelNames() {
    return sample===2 ? ['Wings up','Wings down']:['Straight pull','Quarter-turn'];
  }
  function update(quick=false) {
    const pose=poses[sample];
    const matched=[], truth=recorded[sample];
    const flower=sample===0, wings=sample===2;
    const az=pose?pose.az:0, el=pose?pose.el:PI/2;
    const step=[sample,progress,preview,quick].join('/');
    if(lastStep!==step) {
      render(first,truth,0,PI/2,quick);
      render(plate,preview,0,latitude,quick);
      lastStep=step;
    }
    second.parentElement.hidden=second.hidden=!pose;
    get('add').hidden=!!pose;
    get('clear').hidden=!pose;
    if(pose) render(second,truth,az,el,quick);
    describe(get('pose'),pose ? angle(az)+' az, '+angle(el)+' el' : 'Not placed');
    describe(get('model'),flower?'Camera positions':'Preview '+(preview?'B':'A'));
    drawRig();
    time.value=round(progress*100);
    const reading=measurement();
    describe(get('progress'),reading);
    time.setAttribute('aria-valuetext',reading);
    describe(play,playing?'Pause':progress>=1?'Replay':'Play');
    if(flower) {
      describe(get('label'),'Energy remaining');
      describe(get('result'),percent(energy(0)));
      describe(get('caption'),progress>.999?
        'Half the initial energy remains. Camera 1 measures the change in width. The answer holds for every possible preliminary turn.':
        'The backing was compressed equally in both directions. Its dimensions determine the energy even if the material turned before the pull.');
      return;
    }
    describe(get('comparison'),'Predictions for camera '+(pose?'2':'1'));
    // The overhead projections coincide by symmetry. Once a side camera
    // is added it supplies the discriminating image, if one exists.
    const measured=pixels(pose?second:first);
    const labels=labelNames();
    options.forEach((option,i)=>{
      const canvas=option.querySelector('canvas');
      render(canvas,i,az,el,quick);
      const match=agrees(measured,pixels(canvas));
      if(match) matched.push(i);
      describe(option.querySelector('strong'),(i?'B. ':'A. ')+labels[i]);
      describe(option.querySelector('.rig-lines > span'),wings?(i?'−':'+')+angle(44*deg*progress):percent(energy(i))+' of initial');
      const verdict=option.querySelector('em');
      describe(verdict,match?'Matches':'Ruled out');
      verdict.toggleAttribute('data-miss',!match);
      option.setAttribute('aria-pressed',String(i===preview));
    });
    const decided=matched.length===1, winner=matched[0];
    if (decided && followMatch && preview!==winner) {
      preview=winner;
      render(plate,preview,0,latitude,quick);
      lastStep=[sample,progress,preview,quick].join('/');
      describe(get('model'),'Preview '+(preview?'B':'A'));
      options.forEach((option,i)=>option.setAttribute('aria-pressed',String(i===preview)));
      drawRig();
    }
    describe(get('label'),decided?'Motion '+(winner?'B':'A')+(wings?'':' energy'):'Possible motions');
    describe(get('result'),decided?(wings?labels[winner]:percent(energy(winner))+' of initial'):'A and B');
    const caption=decided ?
      (wings?'The new view shows the wing tips '+(winner?'below':'above')+' the body. The other motion only matches the overhead image.':
        'Only '+(winner?'the quarter-turn':'the straight pull')+' puts the orange paint where camera 2 sees it. The backing now stores '+percent(energy(winner))+' of its initial energy.') :
      (!pose?'Both predictions match the overhead image. Click anywhere in the purple area to place camera 2.':
        sample===3?'Each camera sees the same image in A and B. The tread repeats every quarter-turn, so neither camera can tell the two energy histories apart.':
        wings?'The wings are still close to level. Advance the motion until their heights separate in the camera image.':
        'Both candidates match at this resolution. Move camera 2 to compare another angle.');
    describe(get('caption'),caption);
  }

  // A cylindrical camera rail. Invert its orthographic projection analytically
  // at the pointer, so placements are continuous, including on the curved edges.
  const ox=440, oy=342, mag=4.12;
  function project(az,el) {
    return [ox+R*mag*sin(az),oy+R*mag*(sa*cos(az)-ca*tan(el))];
  }
  function hit(e,stay) {
    const rect=scene.getBoundingClientRect();
    const x=((e.clientX-rect.left)*scene.width/rect.width-ox)/(mag*R);
    const y=((e.clientY-rect.top)*scene.height/rect.height-oy)/(mag*R);
    const az=asin(clamp(x,-.5,.5));
    const el=atan((sa*cos(az)-y)/ca);
    if(!stay && (abs(x)>.502 || el<9.7*deg || el>30.3*deg)) return null;
    return {az,el:clamp(el,10*deg,30*deg)};
  }
  function drawRig() {
    const ctx=scene.getContext('2d');
    ctx.fillStyle='white';ctx.fillRect(0,0,scene.width,scene.height);
    ctx.save();
    const draw=(pts,colour,width=1,dashes=[])=>{
      ctx.beginPath();for(const [i,[x,y]] of pts.entries()) if(i)ctx.lineTo(x,y);else ctx.moveTo(x,y);
      ctx.strokeStyle=colour;ctx.lineWidth=width;ctx.setLineDash(dashes);ctx.stroke();ctx.setLineDash([]);
    };
    const text=(x,y,value,colour='#55505e',font=24)=>{
      ctx.textAlign='center';ctx.textBaseline='middle';ctx.fillStyle=colour;
      ctx.font='500 '+font+'px Geist, sans-serif';ctx.fillText(value,x,y);
    };
    // Lightly engraved working plane and two alignment axes.
    const base=oy+ca*10*mag;
    const plane=(x,y)=>[ox+mag*x,base-y*mag*sa];
    const wash=ctx.createRadialGradient(ox,base,12,ox,base,430);
    wash.addColorStop(0,'#cfcdd4');wash.addColorStop(.75,'#e1e0e7');wash.addColorStop(1,'#ffffff');
    for(let k=-9;k<=9;k++) {
      draw([plane(k*10,-55),plane(k*10,55)],wash,1);
      if(abs(k)<=5)draw([plane(-96,k*10),plane(96,k*10)],wash,1);
    }
    draw([plane(-94,0),plane(94,0)],'#d5d2de',1.7);
    draw([[ox,89],plane(0,-57)],'#8f869d',2,[7,7]);
    const arc=(degree)=>Array.from({length:61},(_,k)=>project((k-30)*deg,degree*deg));
    const area=[...arc(10),...arc(30).reverse()];
    ctx.beginPath();
    area.forEach(([x,y])=>ctx.lineTo(x,y));ctx.closePath();
    ctx.fillStyle=hover?'#e9ddff':'#f1ebff';ctx.fill();
    ctx.strokeStyle='#8860c7';ctx.lineWidth=2;ctx.stroke();
    ctx.save();ctx.clip();
    for(let k=-30;k<=30;k+=5) draw([project(k*deg,10*deg),project(k*deg,30*deg)],'#d9cbf1');
    for(const k of [15,20,25])draw(arc(k),'#d9cbf1');
    ctx.restore();
    drawCamera(ctx,ox,78,0,ca,-sa,79);
    text(ox+95,70,'1','#18161b',28);
    const imageW=110*mag,imageH=imageW*plate.height/plate.width;
    ctx.save();ctx.globalCompositeOperation='multiply';
    ctx.drawImage(plate,ox-imageW/2,oy-imageH/2,imageW,imageH);
    ctx.restore();
    const pose=poses[sample];
    if(pose) {
      const {az,el}=pose, [x,y]=project(az,el);
      const dx=-sin(az)*cos(el), dy=-sa*cos(az)*cos(el)+ca*sin(el), dz=-ca*cos(az)*cos(el)-sa*sin(el);
      draw([[x,y],[ox+(x-ox)*.28,oy+(y-oy)*.28]],'#6930bb',2,[9,6]);
      drawCamera(ctx,x,y,dx,dy,dz,72);
      text(x+72,y,'2','#5f1ebe',28);
    } else {
      text(ox,project(0,20.5*deg)[1],'Place camera 2','#5f1ebe',28);
    }
    if(hover&&!pointer) {
      const [x,y]=project(hover.az,hover.el);
      ctx.strokeStyle='#5f1ebe';ctx.lineWidth=3;
      ctx.beginPath();ctx.arc(x,y,12,0,2*PI);ctx.stroke();
      draw([[x-18,y],[x+18,y]],'#5f1ebe',2);
      draw([[x,y-18],[x,y+18]],'#5f1ebe',2);
    }
    ctx.restore();
  }

  function queue(moving=false) {
    transient=moving;
    clearTimeout(timer);
    if(!ticket && !document.hidden && visible) ticket=requestAnimationFrame(frame);
  }
  function frame(now) {
    ticket=0;
    if(!visible) return;
    if(playing) {
      if(clock) progress=min(1,progress+min(125,now-clock)/4800);
      clock=now;
      if(progress>=1) playing=false;
    }
    update(playing||transient);
    if(playing)queue();
    else if(transient)timer=setTimeout(()=>queue(),115);
  }
  function setPose(pose,moving=false) {
    if(!poses[sample]) followMatch=true;
    poses[sample]=pose;
    queue(moving);
  }
  scene.addEventListener('pointerdown',e=>{
    const pose=hit(e,false);
    if(!pose || e.button!==0)return;
    pointer=e.pointerId;scene.setPointerCapture(e.pointerId);
    setPose(pose);
  });
  scene.addEventListener('pointermove',e=>{
    if(pointer!==null && pointer===e.pointerId) setPose(hit(e,true),true);
    else if(e.pointerType!=='touch'){
      hover=hit(e,false);scene.style.cursor=hover?'crosshair':'default';
      if(plate.width && !playing && lastStep)drawRig();
    }
  });
  scene.addEventListener('lostpointercapture',()=>{pointer=null;hover=null;queue();});
  scene.addEventListener('pointerleave',()=>{hover=null;if(lastStep)drawRig();});
  scene.addEventListener('keydown',e=>{
    const pose=poses[sample]||{az:0,el:20*deg};
    let {az,el}=pose;
    if(e.key==='ArrowLeft')az-=deg;
    else if(e.key==='ArrowRight')az+=deg;
    else if(e.key==='ArrowDown')el-=deg;
    else if(e.key==='ArrowUp')el+=deg;
    else if(e.key==='Delete'||e.key==='Backspace') {e.preventDefault();setPose(null);return;}
    else if(e.key==='Home'||e.key==='Enter'||e.key===' ') {az=0;el=20*deg;}
    else return;
    e.preventDefault();
    setPose({az:clamp(az,-30*deg,30*deg),el:clamp(el,10*deg,30*deg)},e.repeat);
  });
  get('add').onclick=()=>setPose({az:0,el:20*deg});
  get('clear').onclick=()=>setPose(null);
  repeat.onclick=()=>{followMatch=true;recorded[sample]=1-recorded[sample];queue();};
  play.onclick=()=>{
    if(progress>=1)progress=0;
    playing=!playing;clock=0;queue();
  };
  time.oninput=()=>{progress=time.valueAsNumber/100;playing=false;clock=0;queue(true);};
  for(const [i,option] of options.entries())option.onclick=()=>{followMatch=false;preview=i;queue();};
  // Render again at inspection resolution from the selected camera pose.
  const dialog=get('detail'), seek=get('seek'), swap=get('swap');
  let sideView=false, fullSize=0;
  function enlarge(quick=false) {
    const position=poses[sample];
    const pose=sideView?position:{az:0,el:PI/2};
    render(get('large'),recorded[sample],pose.az,pose.el,quick);
    describe(get('detail-title'),sideView?'Camera 2 — '+get('pose').textContent:'Camera 1 — Overhead');
    swap.hidden=!position;
    describe(swap,sideView?'Camera 1':'Camera 2');
    describe(get('value'),measurement());
    seek.value=round(progress*100);
    clearTimeout(fullSize);
    if(quick) fullSize=setTimeout(()=>enlarge(),125);
  }
  for (const image of [first,second]) image.parentElement.onclick=()=>{
    playing=false;
    sideView=image===second;
    enlarge();
    dialog.showModal();
  };
  seek.oninput=()=>{progress=seek.valueAsNumber/100;enlarge(true);};
  swap.onclick=()=>{sideView=!sideView;enlarge();};
  dialog.onclose=()=>{clearTimeout(fullSize);queue();};

  function select(i) {
    sample=i;preview=0;followMatch=true;clock=0;playing=false;
    progress=1;lastStep=null;hover=null;
    panel.setAttribute('aria-labelledby',tabs[i].id);
    tabs.forEach((tab,k)=>{tab.tabIndex=i===k?0:-1;tab.setAttribute('aria-selected',String(i===k));});
    repeat.hidden=!i;
    root.querySelector('.rig-candidates').hidden=!i;
    describe(get('task'),tasks[i]);queue();
  }
  tabs.forEach((tab,i)=>{
    tab.onclick=()=>select(i);
    tab.onkeydown=e=>{
      if(!['Home','End','ArrowLeft','ArrowRight','ArrowUp','ArrowDown'].includes(e.key))return;
      const next=e.key==='Home'?0:e.key==='End'?3:(i+(['ArrowUp','ArrowLeft'].includes(e.key)?3:1))%4;
      e.preventDefault();tabs[next].focus();select(next);
    };
  });
  select(0);
  new IntersectionObserver(([entry])=>{
    visible=entry.isIntersecting;clock=0;
    if(visible && !started) {
      started=true;
      if(!reduce.matches && sample===0) {progress=0;playing=true;}
    }
    if(visible)queue();
  },{threshold:0}).observe(root);
  reduce.addEventListener('change',()=>{if(reduce.matches){playing=false;queue();}});
  document.addEventListener('visibilitychange',()=>{clock=0;queue();});
})();
