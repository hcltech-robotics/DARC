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
