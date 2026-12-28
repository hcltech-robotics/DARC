// Circular bending in a two-arm feed fixture. Coordinates are millimetres.
// x spans the sheet, y points towards the die, z points upwards.
(() => {
  'use strict';
  const root = document.querySelector('#press');
  const get = s => root.querySelector(s);
  const canvas = get('canvas'), context = canvas.getContext('2d', {alpha:false});
  const pin = get('.press-pin'), note = get('#press-note');
  const view = get('.press-view'), reading = get('.press-reading');
  const marker = get('.press-print');
  const play = get('.press-play'), scrollButton = get('.press-scroll');
  const slider = get('input'), media = matchMedia('(prefers-reduced-motion: reduce)');
  const {PI, cos, sin, sqrt, min, max, abs, hypot, exp} = Math;
  const clamp = (x, a=0, b=1) => min(b,max(a,x));
  const mix = (a,b,t) => a + (b-a)*t;
  function ease(x,a,b) {
    const u = clamp((x-a)/(b-a));
    return u*u*(3-2*u);
  }
  const L = 120, bend = .85, D = 300, b = 50;
  const sinc = x => x ? sin(x)/x : 1;
  const span = L*sinc(bend);
  const opening = x => L/bend*(sqrt(1-(x*bend/L)**2)-cos(bend));
  const bow = (angle,s) => angle ? L*(cos(s*angle/L)-cos(angle))/angle : 0;
  const widthRatio = (angle,sign) => sinc(b*angle/L)*D/(D-sign*bow(angle,b));

  // At the final curvature the signed departure from the centre of the
  // slot is (sign - 1) times its arch height. The maximum is at the crown.
  const halfGap=5, sheetGauge=1.4, entry=94, dieDepth=16, leadingY=38;
  const clear = direction => abs(direction-1)*opening(0)+sheetGauge/2 < halfGap;
  const firstContact = entry-leadingY;
  const wristDistance = direction => 2*(span+23*cos(bend)+direction*29*sin(bend));

  // The wordmark is attached to the material coordinates of the sheet.
  const ink = document.createElement('canvas');
  ink.width=1530; ink.height=280;
  const brush=ink.getContext('2d');
  brush.scale(10,10);
  brush.fillStyle='#0f5fdc';
  brush.fill(new Path2D('@@WORDMARK@@'));

  // A small depth-buffer renderer keeps the scene available without WebGL.
  // All three views (overhead, end elevation, insertion) use the same meshes.
  const surface = document.createElement('canvas');
  const screen = surface.getContext('2d');
  let W,H,pixels,depth,bytes,unit,cy,scale,S,C,clip;
  function size(quick) {
    const w=canvas.clientWidth, h=canvas.clientHeight;
    const ratio=quick ? min(1.35,900/w) : min(3.25, max(1.75,devicePixelRatio), 1940/w);
    if (W===Math.round(w*ratio) && H===Math.round(h*ratio)) return;
    W=canvas.width=surface.width=Math.round(w*ratio);
    H=canvas.height=surface.height=Math.round(h*ratio);
    unit=W/1120;
    pixels=screen.createImageData(W,H);
    bytes=pixels.data;
    depth=new Float32Array(W*H);
  }
  function camera(pitch,zoom,centre) {
    S=sin(pitch); C=cos(pitch);
    cy=H/2+(centre-270)*unit;
    scale=zoom*unit;
  }
  const vertex = (x,y,z,r,g,blue) => [W/2+scale*x,cy-scale*(S*y+C*z),C*(-y)+S*z,r,g,blue];
  function triangle(a,p,q) {
    if (a[1]>p[1]) { const t=a; a=p; p=t; }
    if (p[1]>q[1]) { const t=q; q=p; p=t; }
    if (a[1]>p[1]) { const t=a; a=p; p=t; }
    const end = min(H,Math.ceil(q[1])), first=max(0,Math.ceil(a[1]));
    if (first>=end) return;
    const ax=a[0], ay=a[1], ux=p[0]-ax, uy=p[1]-ay, vx=q[0]-ax, vy=q[1]-ay;
    const area=ux*vy-uy*vx;
    if (abs(area)<1e-6) return;
    const dx=i=>((p[i]-a[i])*vy-(q[i]-a[i])*uy)/area;
    const dz=dx(2), dr=dx(3), dg=dx(4), db=dx(5);
    for (let y=first;y<end;y++) {
      const t=(y-ay)/vy;
      const left=ax+vx*t, right=y<p[1]?ax+ux*(y-ay)/uy:p[0]+(y-p[1])*(q[0]-p[0])/(q[1]-p[1]);
      const start=max(clip, Math.ceil(min(left,right))), stop=min(W-clip,Math.ceil(max(left,right)));
      const off=start-left;
      let z=a[2]+(q[2]-a[2])*t+dz*off;
      let r=a[3]+(q[3]-a[3])*t+dr*off, g=a[4]+(q[4]-a[4])*t+dg*off, blue=a[5]+(q[5]-a[5])*t+db*off;
      for (let i=y*W+start,last=y*W+stop;i<last;i++,z+=dz,r+=dr,g+=dg,blue+=db) {
        if (z<=depth[i]) continue;
        depth[i]=z;
        const k=i*4;
        bytes[k]=r; bytes[k+1]=g; bytes[k+2]=blue; bytes[k+3]=255;
      }
    }
  }
  function quad(a,p,q,d) {triangle(a,p,q);triangle(a,q,d);}
  const porcelain=[224,228,233,38], snow=[239,240,241,27], alloy=[141,153,167,96];
  const rubber=[19,20,25,9], carbon=[43,47,55,26], graphite=[75,82,91,35];
  const accent=[91,38,180,50], steel=[182,189,201,106], black=[7,9,12,6];
  const indicator=[59,216,213,70];
  const add=(a,p)=>[a[0]+p[0],a[1]+p[1],a[2]+p[2]];
  const mul=(a,k)=>[a[0]*k,a[1]*k,a[2]*k];
  const sub=(a,p)=>[a[0]-p[0],a[1]-p[1],a[2]-p[2]];
  const norm=a=>mul(a,1/hypot(...a));
  const cross=(a,p)=>[a[1]*p[2]-a[2]*p[1],a[2]*p[0]-a[0]*p[2],a[0]*p[1]-a[1]*p[0]];
  const X=[1,0,0],Y=[0,1,0],Z=[0,0,1];
  function lit(point,n,m,occlusion=1) {
    const [x,y,z]=n, ndv=abs(z*S-y*C);
    const key=max(0,-.46*x-.44*y+.77*z), rim=max(0,.86*x+.17*y+.48*z);
    const l=(.45+.15*z+.42*key+.18*rim)*occlusion;
    const ry=2*ndv*y+C, rz=2*ndv*z-S, rx=2*ndv*x;
    const shine=m[3]*(.67*exp(-((rx+.45)**2)*26)+.55*exp(-((ry+.29)**2)*65)
      +.36*exp(-((rx-.8)**2)*230)+.61*(1-ndv)**4)*(.62+.38*rz);
    return vertex(...point,m[0]*l+shine,m[1]*l+shine,m[2]*l+shine+(1-l)*5);
  }

  // A profile of revolution. A straight section between two half circles
  // produces the rounded castings of the articulated links.
  function drum(origin,axis,profile,m,steps=32,link=0,dir=X) {
    const u=axis===Z ? dir : norm(cross(abs(axis[1])>.9?X:Y,axis));
    const v=cross(axis,u);
    const ring=[];
    for (let i=0;i<steps;i++) {
      const a=2*PI*(i+.5)/steps;
      const n=add(mul(u,cos(a)),mul(v,sin(a)));
      ring.push([n,add(origin,mul(u,cos(a)<0?-link:link))]);
    }
    for(let j=1;j<profile.length;j++) {
      const [z0,r0]=profile[j-1], [z1,r1,shade=1]=profile[j];
      const dz=z1-z0, dr=r0-r1, h=hypot(dz,dr);
      if (!h) continue;
      let first, last;
      for (let i=0;i<=steps;i++) {
        let pair;
        if (i===steps) pair=first;
        else {
          const [n,base]=ring[i], normal=add(mul(n,dz/h),mul(axis,dr/h));
          pair=[lit(add(base,add(mul(axis,z0),mul(n,r0))),normal,m,shade),
                lit(add(base,add(mul(axis,z1),mul(n,r1))),normal,m,shade)];
          if (!i) first=pair;
        }
        if (last) quad(last[0],pair[0],pair[1],last[1]);
        last=pair;
      }
    }
  }
  function cap(pt,axis,r,h,m,steps=28,bevel=min(r*.09,h*.23)) {
    drum(pt,axis,[[0,0],[0,r-bevel],[bevel,r,.85],[h-bevel,r],[h,r-bevel],[h,0]],m,steps);
  }
  function box(o,u,v,w,a,d,c,m) {
    function face(l,x,y,sign) {
      const n=mul(l,sign), centre=add(o,n), normal=norm(n);
      const mark=(i,j)=>lit(add(centre,add(mul(x,i),mul(y,j))),normal,m);
      quad(mark(-1,-1),mark(1,-1),mark(1,1),mark(-1,1));
    }
    const p=mul(u,a),q=mul(v,d),r=mul(w,c);
    for (const side of [-1,1]) {
      face(p,q,r,side);face(q,r,p,side);face(r,p,q,side);
    }
  }
  function screw(o,axis,r) {
    cap(o,axis,r,.52,alloy,12);
    cap(add(o,mul(axis,.52)),axis,.55*r,.14,black,6);
  }
  function screws(pt,r,n,count=6,size=1.4) {
    const v=n===Z ? Y : Z;
    for(let j=0;j<count;j++) {
      const a=(j+.5)*2*PI/count;
      screw(add(pt,add(mul(X,r*cos(a)),mul(v,r*sin(a)))),n,size);
    }
  }
  function cable(a,p,q,d,r,m) {
    let last;
    for (let i=0;i<=18;i++) {
      const t=i/18,k=1-t;
      const centre=add(add(mul(a,k**3),mul(p,3*k*k*t)),add(mul(q,3*k*t*t),mul(d,t**3)));
      const dir=norm(add(add(mul(sub(p,a),k*k),mul(sub(q,p),2*t*k)),mul(sub(d,q),t*t)));
      const u=norm(cross(Y,dir)), v=cross(u,dir), ring=[];
      for (let j=0;j<=10;j++) {
        const n=add(mul(u,cos(j*PI/5)),mul(v,sin(j*PI/5)));
        ring.push(lit(add(centre,mul(n,r)),n,m));
        if (last && j) quad(last[j-1],last[j],ring[j],ring[j-1]);
      }
      last=ring;
    }
  }
  function link(a,p,z,r) {
    const centre=add(mul(add(a,p),.5),[0,0,z]), dir=norm(sub(p,a)), len=hypot(...sub(p,a))/2;
    const cast=(profile,m)=>drum(centre,Z,profile,m,32,len,dir);
    cast([[0,0],[0,r-2],[2,r],[5,r],[5,0]],carbon);
    cast([[5,0],[5,r-1],[6,r],[20,r],[23,r-1],[25,r-4],[25,0]],porcelain);
    cast([[8,r+.07],[9.1,r+.07]],graphite);
    // Recess and cable duct along the upper surface.
    drum(add(centre,[0,0,24.9]),Z,[[0,4],[.5,3],[.5,0]],alloy,12,len*.49,dir);
    drum(add(centre,[0,0,25.45]),Z,[[0,2.6],[.12,2.6],[.12,0]],carbon,12,len*.49,dir);
    const normal=cross(Z,dir);
    for(const side of [-1,1]) for(const k of [-1,1]) {
      screw(add(add(centre,mul(dir,k*len*.6)),add(mul(normal,side*r*.56),[0,0,25])),Z,1.22);
    }
  }
  function robot(side,angle,sign,feed) {
    const cs=cos(angle), sn=sign*sin(angle);
    const tangent=[side*cs,0,-sn], normal=[side*sn,0,cs];
    const jaw=[side*L*sinc(angle),-56+feed,0];
    const at=(x,z,y=0)=>add(jaw,add(mul(tangent,x),add(mul(normal,z),[0,y,0])));
    const stock=(x,z,a,d,c,m)=>box(at(x,z),tangent,Y,normal,a,d,c,m);
    const pivot=at(23,29);
    const base=[side*256,-84,0], wrist=[pivot[0],pivot[1],0];
    const r=sub(wrist,base), distance=hypot(...r);
    const reach=(106**2-113**2+distance**2)/(2*distance);
    const perp=mul(cross(Z,norm(r)),-side);
    const elbow=add(add(base,mul(norm(r),reach)),mul(perp,sqrt(max(0,106**2-reach**2))));
    const pos=(p,z)=>add(p,[0,0,z]);
    const cylinder=(p,z,r,h,m)=>cap(pos(p,z),Z,r,h,m);
    cylinder(base,-70,35,7,carbon);
    cylinder(base,-63,33,6,alloy);
    screws(pos(base,-57),29,Z,8,2);
    cylinder(base,-57,25,16,rubber);
    drum(base,Z,[[-42,26],[-37,27],[7,23],[15,22],[18,19]],snow);
    cylinder(base,-31,26.65,3,accent);
    cylinder(base,14,21,8,carbon);
    cylinder(base,21,20,4,steel);
    link(base,elbow,25,22);
    cylinder(base,50,17,3,graphite);
    cylinder(base,53,14.8,2,steel);
    cylinder(base,55,9,1,carbon);
    screws(pos(base,55),12,Z,6,1.15);
    cylinder(elbow,50,20,11,rubber);
    cylinder(elbow,52,20.4,3,accent);
    cylinder(elbow,59,19,4,steel);
    link(elbow,wrist,63,18);
    cylinder(elbow,88,15.7,4,graphite);
    cylinder(elbow,92,13,3,porcelain);
    screws(pos(elbow,95),10,Z,6,1);
    cylinder(wrist,88,15,4,rubber);
    cylinder(wrist,92,11,6,alloy);
    cylinder(wrist,98,8,1,carbon);
    cylinder(wrist,99,6,1,accent);
    screws(pos(wrist,92),13,Z,6,1);
    cylinder(wrist,53,15,10,carbon);
    cylinder(wrist,55,15.4,2,indicator);
    cylinder(wrist,pivot[2],8.5,54-pivot[2],steel);
    cylinder(wrist,pivot[2]+6,11,4,graphite);
    const front=[0,-1,0];
    cap(add(pivot,[0,11,0]),front,11,22,carbon);
    cap(add(pivot,[0,-11,0]),front,8.7,1.6,alloy);
    cap(add(pivot,[0,-12.6,0]),front,5,1,accent);
    cable(pos(elbow,92),pos(elbow,133),pos(wrist,135),pos(wrist,98),2.4,rubber);
    const half=mul(add(elbow,wrist),.5);
    cable(pos(elbow,93),pos(elbow,119),pos(half,141),pos(wrist,97),1.5,graphite);
    stock(23,15,6,9,14,graphite);
    stock(20,0,9,13,14,steel);
    stock(24,0,3.1,13.25,14.05,carbon);
    for (let i of [-1,1]) {
      stock(5,6*i,14,12,3.8,graphite);
      stock(-4,2.1*i,6,11,1.4,rubber);
      stock(6,10*i,10,10,.75,steel);
      for (let j of [-1,1]) screw(at(5,10.8*i,j*6.5),mul(normal,i),1.35);
    }
  }
  const front=[0,-1,0];
  // Machined through-slot, offset vertically from the specified arch.
  function die() {
    const gap=halfGap, width=span+3, lo=-64, hi=74, y0=entry, y1=entry+dieDepth;
    function panel(x0,z0,x1,z1,n,m,offset=0) {
      const a=lit([x0,y0+offset,z0],n,m), p=lit([x1,y0+offset,z1],n,m);
      quad(a,p,lit([x1,y1,z1],n,m),lit([x0,y1,z0],n,m));
    }
    function band(l,r,z0,z1,w0,w1,m,offset=0) {
      const p=(x,z)=>lit([x,y0-offset,z],front,m,
        1+.37*z/74+.14*sin(.024*x-1)+.07*sin(.03*x));
      quad(p(l,z0),p(l,z1),p(r,w1),p(r,w0));
    }
    const n=104;
    for(let j=0;j<n;j++) {
      const x=width*(2*j/n-1), u=width*(2*(j+1)/n-1);
      const z=opening(x), w=opening(u), normal=norm([z-w,0,u-x]);
      band(x,u,lo,z-gap,lo,w-gap,graphite);
      band(x,u,z+gap,hi,w+gap,hi,graphite);
      panel(x,z-gap,u,w-gap,normal,black);
      panel(x,z+gap,u,w+gap,mul(normal,-1),rubber);
      band(x,u,z-gap-1.2,z-gap,w-gap-1.2,w-gap,steel,.14);
      band(x,u,z+gap,z+gap+1.2,w+gap,w+gap+1.2,steel,.14);
    }
    for (const side of [-1,1]) {
      band(width*side,136*side,lo,hi,lo,hi,graphite);
      panel(width*side,opening(width)-gap,width*side,opening(width)+gap,[-side,0,0],black);
      for (const z of [-50,60]) {
        cap([side*123,y0,z],front,5.2,1,rubber);
        screw([side*123,y0-1,z],front,3.85);
      }
    }
    band(-136,136,hi-1.6,hi,hi-1.6,hi,steel,.1);
    band(-136,136,lo,lo+3,lo,lo+3,carbon,.1);
    panel(-136,hi,136,hi,Z,alloy);
  }

  // Paired studio strips have a reflection profile even in lateral slope.
  // The satin finish has fine brushing across the width of the strip.
  function copper(x,y,z,normalX,normalZ,t,amount) {
    const side=abs(2*normalX*normalZ*S), rise=normalZ*normalZ*2*S-S;
    const a=abs(Math.atan2(side,rise)), v=t-.5;
    const light=(x,h)=>exp(-((x/h)**2));
    const d=a*(1+.16*v);
    const spec=.67*light(d-.63,.12)+.93*light(d-1.27,.21)
      +.3*light(d,.18)+.27*light(d-.34,.032)+.33*light(d-1.62,.045);
    const broad=.46 + .22*cos(5.6*d+.7)+.1*cos(10*v+.4)
      +.2*light(v-.21,.11) + .43*light(v+.39,.1)+.1*cos(12*d)
      +light(d,.35)*(.38*light(v-.21,.05)-.45*light(v+.06,.19)-.26*light(v+.46,.12));
    const e=max(.05,broad+spec), rim=amount*(1-S)*.18;
    return vertex(x,y,z,77+201*e+38*spec,27+130*e+42*spec+100*rim,13+86*e+63*spec+80*rim);
  }
  function sheet(angle,sign,feed,tilt) {
    const cols=168, rows=34;
    let prev;
    const near=leadingY-114+feed;
    for(let j=0;j<=cols;j++) {
      const f=(2*j/cols-1)*angle;
      const x=L*(2*j/cols-1)*sinc(f);
      const z=sign*bow(angle,L*(2*j/cols-1));
      const nx=sign*sin(f), nz=cos(f);
      const line=[];
      for (let k=0;k<=rows;k++) {
        const t=k/rows;
        const point=copper(x,near+114*t,z,nx,nz,t,tilt);
        line.push(point);
        if(j && k) quad(prev[k-1],prev[k],point,line[k-1]);
      }
      if (tilt) {
        line.push(vertex(x,near,z-.42,255,212,161),vertex(x,near,z-sheetGauge,100,42,21));
        if (j) {
          quad(prev[0],line[0],line[rows+1],prev[rows+1]);
          quad(prev[rows+1],line[rows+1],line[rows+2],prev[rows+2]);
        }
      }
      prev=line;
    }
    // Apply a deterministic brushed finish only on visible copper.
    const left=max(clip,Math.floor(W/2-L*scale)), right=W-left;
    for(let row=0;row<H;row++) {
      const stroke=2.25*sin(7.33*row)+1.6*cos(row*2.314)+2*sin(37.3*row);
      let seed=(row+1)*839;
      for(let i=W*row+left,end=W*row+right;i<end;i++) {
        const k=i*4;
        if(bytes[k]-bytes[k+1]<20) continue;
        seed=Math.imul(seed,1664525)+1013904223|0;
        const grain=stroke+seed*3.4e-9;
        bytes[k]+=grain; bytes[k+1]+=grain; bytes[k+2]+=grain;
      }
    }
  }
  // Project the ink and the copper under the same pinhole camera. Each strip
  // has constant elevation along y so the perspective mapping there is linear.
  function marked(angle,sign) {
    const margin=clip, cx=W/2;
    const centre=H/2+75*unit;
    const left=cx-scale*b*widthRatio(angle,sign), right=W-left;
    finish(false);
    // Only an interior window is imaged. With a constant background return,
    // the same calibrated lens falloff applies to either side of the bend.
    const halfHeight=133*unit;
    const wash=context.createRadialGradient(cx,centre,0,cx,centre,W*.5);
    wash.addColorStop(0, '#ffcca3');
    wash.addColorStop(.46,'#efaa79');
    wash.addColorStop(1,'#b56746');
    context.fillStyle=wash;
    context.fillRect(margin,centre-halfHeight,W-2*margin,2*halfHeight);
    if(marker.getAttribute('aria-pressed')==='false') return;
    // Resample at subpixel material intervals, preserving the actual logo
    // outlines and the perspective variation through the cylinder.
    context.save();
    context.beginPath();
    context.rect(margin,centre-halfHeight,W-2*margin,2*halfHeight);
    context.clip();
    context.imageSmoothingEnabled=true;
    let x0=left;
    for(let j=1;j<=306;j++) {
      const s=b*(2*j/306-1), z=sign*bow(angle,s);
      const v=scale*D/(D-z), x1=cx+v*s*sinc(s*angle/L), height=2*b*28/153*v;
      const l=Math.round(x0),r=Math.round(x1);
      if (r>l) context.drawImage(ink,(j-1)*5,0,5,280,l,centre-height/2,r-l,height);
      x0=x1;
    }
    // The flat mark is the reference for both trials.
    context.lineWidth=max(1,1.45*unit);
    for(const m of [-1,1]) {
      const x=cx+m*scale*b, u=m===1?right:left;
      context.strokeStyle='#493225';
      context.setLineDash([5*unit,5*unit]);
      for (const j of [-1,1]) {
        context.beginPath();context.moveTo(x,centre+116*j*unit);
        context.lineTo(x,centre+unit*j*(scale/unit>5.4?74:56));context.stroke();
      }
      context.setLineDash([]);context.strokeStyle='#241817';
      context.beginPath();context.moveTo(u,centre+77*unit);context.lineTo(u,centre+97*unit);
      context.lineTo(W-u,centre+97*unit);context.stroke();
    }
    context.restore();
  }

  function shadow(x,y,z,rx,ry,shade) {
    const [u,v]=vertex(x,y,z);
    context.save();context.translate(u,v);context.scale(scale*rx,scale*ry);
    const wash=context.createRadialGradient(0,0,0,0,0,1);
    wash.addColorStop(0,'rgba(35,31,45,'+shade+')');
    wash.addColorStop(1,'rgba(35,31,45,0)');
    context.fillStyle=wash;context.fillRect(-1,-1,2,2);context.restore();
  }
  function finish(occlude) {
    if(occlude) {
      // Short-range contact shading, independent of the copper reflection.
      const r=max(2,Math.round(scale*2)), offsets=[r,-r,r*W,-r*W,2*r*(W+1),-2*r*(W+1),2*r*(W-1),-2*r*(W-1)];
      for(let i=2*r*(W+1),n=W*H-i;i<n;i++) {
        const z=depth[i];
        if(z===-Infinity)continue;
        let count=0;
        for(let j=0;j<8;j++) {
          const dz=depth[i+offsets[j]]-z;
          if(dz>2.8 && dz<21) count+=1-dz/24;
        }
        if(count) {
          const shade=1-.066*count;
          bytes[i*4]*=shade;bytes[i*4+1]*=shade;bytes[i*4+2]*=shade;
        }
      }
    }
    screen.putImageData(pixels,0,0);
    context.drawImage(surface,0,0);
  }
  function dimension() {
    const d=wristDistance(sign), tick=scale*d/2, y=H/2+224*unit;
    context.lineWidth=max(1,1.4*unit);context.strokeStyle='#37343c';
    context.fillStyle='#17151c';context.textAlign='center';context.textBaseline='middle';
    const fs=unit*clamp(14*1120/canvas.clientWidth,15,33);
    context.font='500 '+fs+'px Geist, sans-serif';
    const message=d.toFixed(1)+' mm';
    context.fillText(message,W/2,y);
    const space=context.measureText(message).width/2+10*unit;
    for(const m of [-1,1]) {
      const x=W/2+m*tick;
      context.beginPath();context.moveTo(x,y-56*unit);context.lineTo(x,y+7*unit);
      context.moveTo(x,y);context.lineTo(W/2+m*space,y);context.stroke();
    }
  }
  function masks(print) {
    if(clip<1) return;
    const mobile=canvas.clientWidth<640;
    const top=H/2-(print?58:mobile?100:94)*unit, bottom=H/2+(print?208:mobile?310:253)*unit;
    const width=min(clip,124*unit);
    for (const m of [-1,1]) {
      const x=m<0?clip:W-clip;
      const wash=context.createLinearGradient(x,0,x+m*width,0);
      wash.addColorStop(0,'#e6e5ed');wash.addColorStop(1,'#f7f7fa00');
      context.fillStyle=wash;context.fillRect(x,top,m*width,bottom-top);
      context.lineWidth=1.25*unit;context.strokeStyle='#a7a4b0';
      context.beginPath();context.moveTo(x,top);context.lineTo(x,bottom);context.stroke();
      context.strokeStyle='#393741';context.lineWidth=2.4*unit;
      for(const [y,dy] of [[top,1],[bottom,-1]]) {
        context.beginPath();context.moveTo(x-13*m*unit,y);context.lineTo(x,y);context.lineTo(x,y+15*dy*unit);context.stroke();
      }
    }
  }
  let sign=1, progress=0;
  function paint(quick) {
    size(quick);
    const t=progress, print=t>=.71;
    const sweep=print?ease(t,.75,.98):ease(t,0,.19);
    const angle=bend*sweep, reveal=print?0:ease(t,.215,.38), tilt=print?0:ease(t,.405,.52);
    const travel=print?0:ease(t,.53,.655), distance=106*travel;
    const feed=clear(sign)?distance:min(firstContact,distance);
    const small=canvas.clientWidth<640;
    const zoom=print?(small?6.6:4.85):mix(small?3.45:2.67,1.77,reveal);
    const pitch=mix(PI/2,.34,tilt);
    const centre=mix(small?310:296,307,tilt);
    context.fillStyle='white';context.fillRect(0,0,W,H);
    bytes.fill(0);depth.fill(-Infinity);
    clip=0;
    if(tilt===0) {
      // Separate end view of the die, registered to the sheet centreline.
      camera(0,small?1.19:.955,small?56:84);
      die();
    }
    camera(pitch,zoom,centre);
    if(tilt>0) {
      shadow(0,103,-70,197,39,.24*tilt);
      die();
    }
    clip=Math.round((1-reveal)*(W/2-(print?71:76)*zoom*unit));
    if(print) {
      marked(angle,sign);
    } else {
      if(reveal>0) {
        for (const side of [-1,1]) {
          shadow(256*side,-84,-70,57,39,.48*reveal);
          shadow(203*side,-11,-70,108,70,.21*reveal);
          robot(side,angle,sign,feed);
        }
        shadow(0,-18+feed,-70,170,51,.17*reveal);
      }
      sheet(angle,sign,feed,tilt);
      finish(reveal>0 && !quick);
    }
    if(reveal>.985 && tilt===0) dimension();
    masks(print);
    // Separate the end elevation from the tilt into the full 3D view.
    if(abs(t-.405)<.012) {
      context.fillStyle='rgba(255,255,255,'+(1-ease(abs(t-.405),0,.012))+')';
      context.fillRect(0,0,W,163*unit+H/2-270*unit);
    }
    if(abs(t-.71)<.025) {
      context.fillStyle='rgba(255,255,255,'+(.82*(1-ease(abs(t-.71),0,.025)))+')';
      context.fillRect(0,0,W,H);
    }
    const up=sign===1;
    const section=print?3:t<.215?0:t<.405?1:2;
    const hasInk=marker.getAttribute('aria-pressed')==='true';
    marker.hidden=!print;
    const status = print && !hasInk ? [
      'Perspective view','Unmarked copper',
      'The crop excludes all four edges. Without the print, the two uniform returns coincide. Switch trials, then show the logo.'
    ] : print ? [
      'Perspective view', (100*widthRatio(angle,sign)).toFixed(1)+'% of flat width',
      sweep<.01 ? 'This time the arms stay hidden. The dashed lines mark the logo’s width on the flat sheet.' :
      (up?'The logo broadens as the middle comes towards the camera.':'The logo narrows as the middle moves away from the camera.')+' Switch trials to compare the same printed mark.'
    ] : section===0 ? [
      'Slit, end view', sweep<.001 ? 'Flat sheet' : 'Either bend fits the image',
      sweep<.05 ? (following?'Scroll to bend the sheet, or press Play.':'Press Play or drag the slider to bend the sheet.')+' Switch trials at any point.' :
      'The overhead reflection is identical in A and B. The bright bands tell you how far the surface tilted, but leave the sign open.'
    ] : section===1 ? [
      'Slit, end view', reveal<.84?'Opening the view':up?'Upward arch':'Downward bow',
      reveal<.84?'Watch the two wrists as the side masks withdraw.':
      up?'The wrists lean outwards. The grippers follow the tangent, so the centre must be higher than the edges.':'The wrists lean inwards. The grippers follow the tangent, so the centre must be lower than the edges.'
    ] : [
      'Feed test',distance<firstContact?'Approaching slit':clear(sign)?distance<firstContact+dieDepth?'Entering':'Passes':'Blocked',
      distance<firstContact?'The camera drops to show the leading edge. Both arms feed the sheet straight towards the slit.':
      clear(sign)?'The arch follows the slit. The leading edge clears both lips of the opening.':'The centre meets the metal below the slit. The arms stop at first contact.'
    ];
    for (const [i,el] of [view,reading,note].entries()) if (el.textContent!==status[i]) el.textContent=status[i];
    for(const [i,el] of [...root.querySelectorAll('[data-position]')].entries()) {
      if (i===section) el.setAttribute('aria-current','step');
      else el.removeAttribute('aria-current');
    }
    slider.value=Math.round(t*1000);
    slider.setAttribute('aria-valuetext',Math.round(100*t)+'%, '+status[1]);
    canvas.setAttribute('aria-label',status[2]);
  }
  let following=false, visible=false, playing=false, ticket=0, clock=0, timer=0;
  let offset=0,run=0;
  function measure() {
    offset=max(4,(innerHeight-pin.offsetHeight)/2);
    pin.style.setProperty('--offset',offset+'px');
    run=root.offsetHeight-pin.offsetHeight;
  }
  function mode(follow,align=true) {
    if(following===follow) return;
    const top=root.getBoundingClientRect().top+scrollY;
    const pos=pin.getBoundingClientRect().top;
    following=follow;
    root.toggleAttribute('data-follow',follow);
    scrollButton.setAttribute('aria-pressed',String(follow));
    measure();
    if(align) window.scrollTo({top:top-(follow?offset:pos)+(follow?run*progress:0),behavior:'instant'});
  }
  function stop() {
    playing=false;
    clock=0;
    play.textContent=progress>=1?'Replay':'Play';
  }
  function request() {
    if(visible && !ticket && !document.hidden) ticket=requestAnimationFrame(tick);
  }
  function tick(now) {
    ticket=0;
    if (!visible) return;
    if(following && run) progress=clamp((offset-root.getBoundingClientRect().top)/run);
    if(playing) {
      if(clock) progress=clamp(progress+min(75,now-clock)/17000);
      clock=now;
      if(progress===1) stop();
    }
    paint(true);
    clearTimeout(timer);
    if(playing) request();
    else {
      stop();
      timer=setTimeout(()=>{if(visible && !playing) paint(false);},135);
    }
  }
  for(const btn of root.querySelectorAll('[data-trial]')) btn.addEventListener('click',()=>{
    sign=Number(btn.dataset.trial);
    for(const other of root.querySelectorAll('[data-trial]')) other.setAttribute('aria-pressed',String(other===btn));
    request();
  });
  function jump(p) {
    mode(false);
    progress=p;stop();request();
  }
  for(const btn of root.querySelectorAll('[data-position]')) btn.addEventListener('click',()=>jump(Number(btn.dataset.position)));
  marker.addEventListener('click',()=>{
    const active=marker.getAttribute('aria-pressed')==='true';
    marker.setAttribute('aria-pressed',String(!active));
    marker.textContent=active?'Show logo':'Hide logo';
    request();
  });
  slider.addEventListener('input',()=>jump(slider.valueAsNumber/1000));
  play.addEventListener('click',()=>{
    mode(false);
    if(playing) stop();
    else {
      if(progress>=1)progress=0;
      clock=0;playing=true;play.textContent='Pause';
    }
    request();
  });
  scrollButton.addEventListener('click',()=>{stop();mode(!following);request();});
  addEventListener('scroll',()=>{if(following)request();},{passive:true});
  function init() {
    stop();mode(!media.matches && innerHeight>pin.offsetHeight+16,false);
    measure();request();
  }
  media.addEventListener('change',init);
  document.addEventListener('visibilitychange',()=>{clock=0;request();});
  new ResizeObserver(()=>{
    measure();
    if(following && innerHeight<=pin.offsetHeight) mode(false,false);
    request();
  }).observe(pin);
  addEventListener('resize',()=>{measure();request();});
  new IntersectionObserver(([e])=>{
    visible=e.isIntersecting;clock=0;request();
  },{rootMargin:'320px 0px'}).observe(pin);
  init();
})();
