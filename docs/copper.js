// Circular bending in a two-arm feed fixture. One display unit spans 3.5 mm.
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
  // Start and finish the arms and camera at rest, with zero acceleration.
  function move(x,a,b) {
    const u=clamp((x-a)/(b-a));
    return u*u*u*(10+u*(-15+6*u));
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
  const firstContact = entry-leadingY, fullFeed = 106;
  let flangeX;

  // Print two registration targets at s = ±b. The small maker's mark
  // between them shares the same material coordinates and projection.
  const ink = document.createElement('canvas');
  const printWidth=128, printHeight=20;
  ink.width=10*printWidth; ink.height=10*printHeight;
  const brush=ink.getContext('2d');
  brush.setTransform(10,0,0,10,ink.width/2,ink.height/2);
  brush.strokeStyle='#713c29';
  brush.lineWidth=.76;
  for(const x of [-b,b]) {
    brush.beginPath();
    brush.arc(x,0,4.2,0,2*PI);
    brush.moveTo(x-7,0);brush.lineTo(x+7,0);
    brush.moveTo(x,-7);brush.lineTo(x,7);
    brush.stroke();
  }
  brush.scale(32/153,32/153);
  brush.translate(-153/2,-14);
  brush.fillStyle='rgba(108,49,24,.39)';
  brush.fill(new Path2D('@@WORDMARK@@'));

  // A small depth-buffer renderer keeps the scene available without WebGL.
  // All three views (overhead, end elevation, insertion) use the same meshes.
  const surface = document.createElement('canvas');
  const screen = surface.getContext('2d');
  let W,H,pixels,depth,bytes,unit,cy,scale,S,C,clip;
  function size(quick) {
    const w=canvas.clientWidth, h=canvas.clientHeight;
    const ratio=quick ? min(2,1280/w) : min(3.25, max(2,devicePixelRatio), 2280/w);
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
  const alloy=[141,153,167,96];
  const rubber=[19,20,25,9], carbon=[43,47,55,26], graphite=[75,82,91,35];
  const steel=[182,189,201,106], black=[7,9,12,6];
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

  // Turned profiles for fasteners.
  function drum(origin,axis,profile,m,steps=32) {
    const u=axis===Z ? X : norm(cross(abs(axis[1])>.9?X:Y,axis));
    const v=cross(axis,u);
    const ring=[];
    for (let i=0;i<steps;i++) {
      const a=2*PI*(i+.5)/steps;
      const n=add(mul(u,cos(a)),mul(v,sin(a)));
      ring.push(n);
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
          const n=ring[i], normal=add(mul(n,dz/h),mul(axis,dr/h));
          pair=[lit(add(origin,add(mul(axis,z0),mul(n,r0))),normal,m,shade),
                lit(add(origin,add(mul(axis,z1),mul(n,r1))),normal,m,shade)];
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
@@PANDA-MODEL@@
  const front=[0,-1,0], floor=motion.base[2]/mm-5.5;
  // Machined through-slot, offset vertically from the specified arch.
  function supports(amount) {
    shadow(0,103,floor,208,68,.12*amount);
    for (const side of [-1,1]) {
      const x=side*123;
      footing(x,102,20,21,amount);
      box([x,102,floor+2.5],X,Y,Z,20,21,2.5,carbon);
      box([x,102,floor+5.5],X,Y,Z,20,21,.5,alloy);
      box([x,102,(floor+6-64)/2],X,Y,Z,11,7,(-64-floor-6)/2,graphite);
      for(const dx of [-15,15]) screw([x+dx,87,floor+6],Z,2.3);
    }
  }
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
    const d=a*(1+.16*v)+C*(.18+.11*v);
    const spec=.67*light(d-.63,.12)+.93*light(d-1.27,.21)
      +.3*light(d,.18)+.44*light(d-.2,.046)+.58*light(d-.382,.035)+.33*light(d-1.62,.045);
    const broad=.46 + .22*cos(5.6*d+.7)+.1*cos(10*v+.4)
      +.2*light(v-.21,.11) + .43*light(v+.39,.1)+.1*cos(12*d)
      +light(d,.35)*(.38*light(v-.21,.05)-.45*light(v+.06,.19)-.26*light(v+.46,.12));
    const e=max(.05,broad+spec), rim=amount*(1-S)*.18;
    return vertex(x,y,z,74+188*e+38*spec,26+122*e+42*spec+100*rim,13+79*e+63*spec+80*rim);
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
  function marked(angle,sign,centre,halfHeight) {
    const margin=clip, cx=W/2;
    const left=cx-scale*b*widthRatio(angle,sign), right=W-left;
    // Only an interior window is imaged. With a constant background return,
    // the same calibrated lens falloff applies to either side of the bend.
    const wash=context.createRadialGradient(cx,centre,0,cx,centre,W*.5);
    wash.addColorStop(0, '#f7d1b2');
    wash.addColorStop(.46,'#e7af86');
    wash.addColorStop(1,'#b56c49');
    context.fillStyle=wash;
    context.fillRect(margin,centre-halfHeight,W-2*margin,2*halfHeight);
    if(marker.getAttribute('aria-pressed')==='false') return;
    // Each slice of the print has its own depth on the curved sheet.
    context.save();
    context.beginPath();
    context.rect(margin,centre-halfHeight,W-2*margin,2*halfHeight);
    context.clip();
    context.imageSmoothingEnabled=true;
    let l;
    for(let j=0;j<=2*printWidth;j++) {
      const s=(j-printWidth)/2, z=sign*bow(angle,s);
      const v=scale*D/(D-z), r=Math.round(cx+v*s*sinc(s*angle/L)), height=printHeight*v;
      if (j && r>l) context.drawImage(ink,(j-1)*5,0,5,ink.height,l,centre-height/2,r-l,height);
      l=r;
    }
    // The flat mark is the reference for both trials.
    const pixel=W/canvas.clientWidth, dash=max(3*pixel,5*unit);
    context.lineWidth=max(pixel,1.35*unit);
    for(const m of [-1,1]) {
      const x=cx+m*scale*b, u=m===1?right:left;
      context.strokeStyle='#86573e';
      context.setLineDash([dash,dash]);
      context.beginPath();context.moveTo(x,centre-10*scale);
      context.lineTo(x,centre-22*scale);context.lineTo(cx,centre-22*scale);context.stroke();
      context.setLineDash([]);context.strokeStyle='#56311f';
      context.beginPath();context.moveTo(u,centre+10*scale);context.lineTo(u,centre+22*scale);
      context.lineTo(cx,centre+22*scale);context.stroke();
    }
    context.restore();
  }

  function shadow(x,y,z,rx,ry,shade) {
    const [u,v]=vertex(x,y,z);
    context.save();context.translate(u,v);context.scale(scale*rx,scale*ry*S);
    const wash=context.createRadialGradient(0,0,0,0,0,1);
    wash.addColorStop(0,'rgba(35,31,45,'+shade+')');
    wash.addColorStop(1,'rgba(35,31,45,0)');
    context.fillStyle=wash;context.fillRect(-1,-1,2,2);context.restore();
  }
  function footing(x,y,a,b,amount) {
    shadow(x+5,y+4,floor,a+50,b+47,.18*amount);
    const [u,v]=vertex(x,y,floor);
    context.save();
    context.globalAlpha=amount;
    context.fillStyle='#302e39';
    context.shadowColor='#201e2cad';
    context.shadowBlur=6*scale;
    context.fillRect(u-a*scale,v-b*scale*S,2*a*scale,2*b*scale*S);
    context.restore();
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
  function dimension(opacity) {
    const d=2*flangeX, tick=scale*flangeX/mm, y=H/2+224*unit;
    context.save();
    context.globalAlpha=opacity;
    context.lineWidth=max(W/canvas.clientWidth,1.3*unit);context.strokeStyle='#524d60';
    context.fillStyle='#17151c';context.textAlign='center';context.textBaseline='middle';
    const fs=unit*clamp(14*1120/canvas.clientWidth,15,33);
    context.font='500 '+fs+'px Geist, sans-serif';
    const message=d.toFixed(1)+' mm';
    context.fillText(message,W/2,y);
    const space=context.measureText(message).width/2+10*unit;
    for(const m of [-1,1]) {
      const x=W/2+m*tick;
      context.beginPath();context.moveTo(x,cy+60*scale);context.lineTo(x,y+7*unit);
      context.moveTo(x,y);context.lineTo(W/2+m*space,y);context.stroke();
      context.beginPath();context.moveTo(x,y);
      context.lineTo(x-m*8*unit,y-3*unit);context.lineTo(x-m*8*unit,y+3*unit);context.fill();
    }
    context.restore();
  }
  function masks(top,bottom) {
    if(clip<1) return;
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
  function fixture(t,quick,tall,angle,feed) {
    const reveal=move(t,.215,.292), tilt=move(t,.405,.534);
    const approach=move(t,.495,.65);
    const zoom=mix(tall?3.45:2.84,1.73,reveal)+.08*approach;
    const pitch=mix(PI/2,.46,tilt)-.14*approach;
    const centre=mix(tall?310:296,307,tilt);
    bytes.fill(0);depth.fill(-Infinity);
    clip=0;

    // Dissolve just the end elevation into the die at its true position.
    // The arms and the sheet stay in one continuous camera move.
    const opacity=t<.405?1-ease(t,.39,.405):ease(t,.405,.432);
    if(t<.405) {
      camera(0,tall?1.19:.955,tall?56:84);
      die();
    }
    camera(pitch,zoom,centre);
    if(t>=.405) {
      supports(opacity);
      die();
    }
    if(opacity<1) {
      context.globalAlpha=opacity;
      finish(false);
      context.globalAlpha=1;
      bytes.fill(0);depth.fill(-Infinity);
    }

    clip=Math.round((1-reveal)*(W/2-34*scale));
    if(reveal>0) {
      context.save();
      context.beginPath();context.rect(clip,0,W-2*clip,H);context.clip();
      for (const side of [-1,1]) flangeX=abs(robot(side,angle,sign,feed,reveal));
      shadow(0,-18+feed,floor,172,93,.12*reveal);
      context.restore();
    }
    sheet(angle,sign,feed,tilt);
    finish(reveal>0 && !quick);
    if(t>.273 && t<.405) dimension(ease(t,.273,.292)*opacity);
    masks(H/2-(tall?100:94)*unit,H/2+(tall?310:253)*unit);
  }
  function paint(quick) {
    size(quick);
    // Use the canvas aspect ratio. A phone in landscape has a wide frame.
    const t=progress, tall=H/W>.6;
    // Repeat the same bend from flat, this time with the wrists in view.
    const sweep=ease(t,0,.19)-move(t,.215,.286)+move(t,.296,.386);
    // Both trials come to rest at the entrance. Only the arch continues.
    const feed=firstContact*move(t,.506,.58)+(clear(sign)?(fullFeed-firstContact)*move(t,.58,.65):0);
    const print=t>=.71, blend=ease(t,.688,.732), markAngle=bend*ease(t,.75,.98);
    context.fillStyle='white';context.fillRect(0,0,W,H);
    if(blend<1) fixture(t,quick,tall,bend*sweep,feed);
    if(blend>0) {
      // Reuse the raster buffer to cross-fade the two experiments on scrub.
      if(blend<1) screen.drawImage(canvas,0,0);
      context.fillStyle='white';context.fillRect(0,0,W,H);
      camera(PI/2,tall?4.6:3.15,270);
      clip=Math.round(W/2-94*scale);
      const centre=H/2-8*unit, halfHeight=32*scale;
      marked(markAngle,sign,centre,halfHeight);
      masks(centre-halfHeight,centre+halfHeight);
      if(blend<1) {
        context.globalAlpha=1-blend;
        context.drawImage(surface,0,0);
        context.globalAlpha=1;
      }
    }
    const up=sign===1;
    const section=print?3:t<.215?0:t<.405?1:2;
    const hasInk=marker.getAttribute('aria-pressed')==='true';
    marker.hidden=!print;
    const status = print && !hasInk ? [
      'Perspective view','Unmarked copper',
      'Switch trials. With the edges hidden, the bare copper looks the same both ways. Show the marks to see the difference.'
    ] : print ? [
      'Perspective view', (100*widthRatio(markAngle,sign)).toFixed(1)+'% of flat width',
      markAngle<.01 ? 'The two marks are 350 mm apart on the sheet. The dashed line shows their spacing in the flat image.' :
      (up?'The marks look further apart as the middle rises towards the camera.':'The marks look closer together as the middle moves away from the camera.')+' The dashed line shows the flat reference.'
    ] : section===0 ? [
      'Slit, end view', sweep<.001 ? 'Flat sheet' : 'Either bend fits the image',
      sweep<.05 ? (following?'Scroll to bend the sheet, or press Play.':'Press Play or drag the slider to bend the sheet.')+' Switch trials at any point.' :
      'The overhead reflection is identical in A and B. The bright bands tell you how far the surface tilted, but leave the sign open.'
    ] : section===1 ? [
      'Slit, end view', t<.286?'Opening the view':sweep<.001?'Flat sheet':up?'Upward arch':'Downward bow',
      t<.296?'The arms flatten the sheet. Watch the distance between the wrists as they repeat the bend.':
      up?'The wrists lean outwards as the middle rises. Compare their spacing with the flat sheet at 860 mm.':'The wrists lean inwards as the middle drops. Compare their spacing with the flat sheet at 860 mm.'
    ] : [
      'Feed test',feed<firstContact?'Approaching slit':clear(sign)?feed<firstContact+dieDepth?'Entering':'Passes':'Blocked',
      feed<firstContact?'The camera drops to show the leading edge. Both arms feed the sheet straight towards the slit.':
      clear(sign)?'The arch follows the slit. The leading edge clears both lips of the opening.':'The centre meets the metal below the slit. The arms stop at first contact.'
    ];
    for (const [i,el] of [view,reading,note].entries()) if (el.textContent!==status[i]) el.textContent=status[i];
    for(const [i,el] of [...root.querySelectorAll('[data-position]')].entries()) {
      if (i===section) el.setAttribute('aria-current','step');
      else el.removeAttribute('aria-current');
    }
    const spacing=section===1 && t>=.29?', wrists '+(2*flangeX).toFixed(1)+' mm apart':'';
    slider.value=Math.round(t*1000);
    slider.setAttribute('aria-valuetext',Math.round(100*t)+'%, '+status[1]+spacing);
    canvas.setAttribute('aria-label',status[0]+'. '+status[1]+spacing+'.');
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
    if(visible && meshes && !ticket && !document.hidden) ticket=requestAnimationFrame(tick);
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
    marker.textContent=active?'Show marks':'Hide marks';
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
    const landscape=matchMedia('(orientation: landscape) and (max-height: 32rem)').matches;
    stop();mode(!media.matches && !landscape && innerHeight>pin.offsetHeight+16,false);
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
  let loading=false;
  new IntersectionObserver(([e])=>{
    visible=e.isIntersecting;clock=0;
    if (visible && !loading) {
      loading=true;
      figureBytes('panda-data').then(bytes=>{
        meshes=unpackPanda(bytes);
        request();
      }).catch(error=>{
        note.textContent='The robot model could not load. Reopen the page to try again.';
        console.warn('Copper figure unavailable',error);
      });
    }
    request();
  },{rootMargin:'320px 0px'}).observe(pin);
  init();
})();
