// Orthographic view of a 24-carrier braid on a fixed overhand knot.
(() => {
  'use strict';
  const figure = document.getElementById('rope');
  const scene = figure.querySelector('.rope-scene canvas');
  const lens = figure.querySelector('.rope-detail');
  const ring = figure.querySelector('.rope-reticle');
  const trace = figure.querySelector('input');
  const poses = [...figure.querySelectorAll('button[aria-pressed]')];

  // Keep the one-time geometry and rasterisation work off the scroll thread.
  function braid(resolution) {
    // Piecewise cubic Béziers. Lengths are in units of the centreline model.
    const controls = [
      [9.0061,-0.2006,-0.0016], [7.6229,-0.7985,0.1531], [6.2396,-1.3964,0.3079],
      [4.7841,-1.3945,0.6374], [4.0346,-1.3935,0.8071], [3.2659,-1.2334,1.0232],
      [2.6290,-0.8317,0.9933], [2.3144,-0.6333,0.9785], [2.0320,-0.3759,0.9037],
      [1.8062,-0.1165,0.7582], [1.5713,0.1533,0.6068], [1.3978,0.4252,0.3789],
      [1.2234,0.6907,0.1345], [0.9891,1.0473,-0.1938], [0.7533,1.3925,-0.5519],
      [0.3707,1.6698,-0.7739], [0.0316,1.9156,-0.9707], [-0.4227,2.1081,-1.0606],
      [-0.8818,2.1640,-1.0226], [-1.2422,2.2078,-0.9928], [-1.6054,2.1675,-0.8842],
      [-1.9091,2.0479,-0.7219], [-2.2109,1.9291,-0.5607], [-2.4538,1.7319,-0.3464],
      [-2.5978,1.4805,-0.1282], [-2.7475,1.2190,0.0988], [-2.7903,0.8987,0.3301],
      [-2.7222,0.5698,0.5013], [-2.6587,0.2634,0.6608], [-2.4989,-0.0506,0.7682],
      [-2.2779,-0.3218,0.7980], [-2.0222,-0.6356,0.8326], [-1.6847,-0.8920,0.7631],
      [-1.3323,-1.0718,0.6380], [-0.8922,-1.2963,0.4818], [-0.4289,-1.4013,0.2387],
      [0.0344,-1.4019,-0.0047], [0.4977,-1.4025,-0.2481], [0.9611,-1.2988,-0.4918],
      [1.4019,-1.0757,-0.6482], [1.7549,-0.8971,-0.7735], [2.0935,-0.6418,-0.8429],
      [2.3511,-0.3294,-0.8077], [2.5738,-0.0595,-0.7773], [2.7360,0.2532,-0.6689],
      [2.8032,0.5590,-0.5087], [2.8752,0.8873,-0.3368], [2.8377,1.2078,-0.1053],
      [2.6924,1.4706,0.1230], [2.5527,1.7233,0.3426], [2.3134,1.9227,0.5591],
      [2.0141,2.0439,0.7231], [1.7129,2.1658,0.8881], [1.3509,2.2085,0.9999],
      [0.9909,2.1665,1.0327], [0.5322,2.1129,1.0745], [0.0766,1.9216,0.9879],
      [-0.2638,1.6767,0.7935], [-0.6480,1.4002,0.5741], [-0.8856,1.0554,0.2174],
      [-1.1227,0.7051,-0.1151], [-1.2993,0.4443,-0.3626], [-1.4756,0.1805,-0.5967],
      [-1.7195,-0.0749,-0.7574], [-1.9541,-0.3204,-0.9119], [-2.2512,-0.5582,-0.9986],
      [-2.5777,-0.7318,-1.0258], [-3.2559,-1.0924,-1.0823], [-4.0613,-1.1767,-0.8823],
      [-4.8293,-1.1035,-0.7156], [-6.3148,-0.9618,-0.3934], [-7.6606,-0.2307,-0.1959],
      [-9.0063,0.5004,0.0015]
    ];
    const sub = (a,b) => [a[0]-b[0],a[1]-b[1],a[2]-b[2]];
    const unit = a => {
      const l = Math.sqrt(a[0]*a[0]+a[1]*a[1]+a[2]*a[2]);
      return [a[0]/l,a[1]/l,a[2]/l];
    };
    const cross = (a,b) => [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];

    // Parallel transport keeps the angular coordinate continuous through inflections.
    function path() {
      const frames = [];
      let n = [0,1,0], s = 0, last;
      for (let k=0;k<controls.length-1;k+=3) {
        const [a,b,c,d] = controls.slice(k,k+4);
        const steps = Math.ceil(Math.hypot(...sub(a,d))*42);
        for (let i=0;i<steps;i++) {
          const t=i/steps, u=1-t;
          const p=a.map((v,j) => u*u*u*v+3*u*t*(u*b[j]+t*c[j])+t*t*t*d[j]);
          const v=unit(a.map((x,j) => u*u*(b[j]-x)+2*u*t*(c[j]-b[j])+t*t*(d[j]-c[j])));
          const bin=unit(cross(v,n));
          n=cross(bin,v);
          if (last) s+=Math.hypot(...sub(p,last));
          frames.push({p,n,bin,s});
          last=p;
        }
      }
      return frames;
    }

    // Diffuse occlusion from the rest of the rope, and visibility of an area light.
    function light(frames,f,m) {
      const {p,s} = f;
      let cover=0, shadow=0;
      for (let j=0;j<frames.length;j+=16) {
        const g=frames[j];
        if (Math.abs(g.s-s)<1.65) continue;
        const x=g.p[0]-p[0]-.79*m[0], y=g.p[1]-p[1]-.79*m[1], z=g.p[2]-p[2]-.79*m[2];
        const dd=x*x+y*y+z*z;
        if (dd>30) continue;
        const dot=x*m[0]+y*m[1]+z*m[2];
        if (dot>0) cover+=dot/(dd*dd);
        const h=-.53*x+.63*y+.568*z;
        if (h>0) shadow=Math.max(shadow,1-(dd-h*h-.38)/(.6+.18*dd));
      }
      return [1/(1+.48*cover),1-.87*Math.min(1,shadow)];
    }
    function render(w) {
      const frames=path(), h=w/1.88, scale=w/12.2;
      const X=x=>w*.5+scale*x, Y=y=>h*.5+scale*(.35-y);
      const depth=new Float32Array(w*h).fill(-5);
      const mask=new Uint8Array(w*h);
      function context(width,height) {
        const surface=typeof OffscreenCanvas==='function' ?
          new OffscreenCanvas(width,height) : document.createElement('canvas');
        surface.width=width; surface.height=height;
        return surface.getContext('2d',{willReadFrequently:true});
      }
      // Accumulate a soft contact shadow at a lower sampling rate than
      // the weave. Floating-point accumulation avoids colour banding.
      const low=context(470,250), fog=low.createImageData(470,250);
      const opacity=new Float32Array(470*250);
      for (let i=0;i<frames.length;i+=12) {
        const {p}=frames[i];
        const x=X(p[0]+.06*(p[2]+1.9))*470/w, y=Y(p[1]-.10*(p[2]+1.9))*470/w;
        const r=(1.43+.31*(p[2]+1.13))*470/12.2;
        for (let row=Math.max(0,Math.ceil(y-r));row<Math.min(y+r,250);row++) {
          for (let col=Math.max(0,Math.ceil(x-r));col<Math.min(x+r,470);col++) {
            const amount=1-((col-x)**2+(row-y)**2)/(r*r);
            if (amount>0) opacity[row*470+col]+=amount**3*.074/(p[2]+2.15);
          }
        }
      }
      for (let i=0;i<opacity.length;i++) {
        const shade=Math.min(.33,opacity[i]);
        fog.data[i*4]=255-shade*220; fog.data[i*4+1]=255-shade*206;
        fog.data[i*4+2]=255-shade*190; fog.data[i*4+3]=255;
      }
      low.putImageData(fog,0,0);
      const ctx=context(w,h);
      ctx.drawImage(low.canvas,0,0,w,h);
      // The core is visible only in tiny gaps at the edges of the braid.
      ctx.lineWidth=scale*1.452;
      ctx.strokeStyle='#091d3f'; ctx.lineJoin='round'; ctx.beginPath();
      for (const {p} of frames) ctx.lineTo(X(p[0]),Y(p[1]));
      ctx.stroke();
      const pixels=ctx.getImageData(0,0,w,h), rgb=pixels.data;
      const orange=new Uint8ClampedArray(w*h*3);

      // Rasterise the top of each ribbon and its six parallel bundles. Keep the
      // same depth test and light paths for both assignments of the marker.
      function triangle(a,b,c,carrier,shade) {
        const dx=b.x-a.x, dy=b.y-a.y, ex=c.x-a.x, ey=c.y-a.y;
        const area=dx*ey-dy*ex;
        if (area>=0) return;
        const left=Math.max(0,Math.ceil(Math.min(a.x,b.x,c.x))), right=Math.min(w-1,Math.floor(Math.max(a.x,b.x,c.x)));
        const top=Math.max(0,Math.ceil(Math.min(a.y,b.y,c.y))), bottom=Math.min(h-1,Math.floor(Math.max(a.y,b.y,c.y)));
        for (let y=top;y<=bottom;y++) for (let x=left;x<=right;x++) {
          const r=((x-a.x)*ey-(y-a.y)*ex)/area, t=((y-a.y)*dx-(x-a.x)*dy)/area, q=1-r-t;
          if (r<0||t<0||q<0) continue;
          const z=a.z*q+b.z*r+c.z*t, idx=y*w+x;
          if (depth[idx]>z) continue;
          depth[idx]=z;
          const u=a.u*q+b.u*r+c.u*t, s=a.s*q+b.s*r+c.s*t;
          const l=q*a.l+r*b.l+t*c.l, shine=q*a.shine+r*b.shine+t*c.shine;
          const fibre=(u*6+.026*Math.sin(17*s+u*16))*2*Math.PI;
          const twist=fibre*5+s*33;
          const strand=.89+.16*Math.cos(fibre)+.113*Math.sin(twist);
          const noise=(Math.imul(1588635695,Math.imul(x,3217)^Math.imul(y,12137))>>>0)/4294967296;
          const v=shade*l*strand*(.88+noise*.24);
          const fuzz=v*(noise>.945?(noise-.945)*850:0);
          rgb[idx*4]=v*22+shine*29+fuzz;
          rgb[idx*4+1]=v*92+shine*36+fuzz;
          rgb[idx*4+2]=v*218+shine*32+fuzz;
          mask[idx]=carrier;
          if (carrier) {
            const spec=shine*(24+132*Math.pow(Math.cos(2*fibre-.08*s),6))+fuzz;
            orange[idx*3]=v*335+spec*.5;
            orange[idx*3+1]=v*104+spec*1.25;
            orange[idx*3+2]=v*9+spec;
          }
        }
      }
      const tau=2*Math.PI, width=8;
      for (const sign of [1,-1]) for (let j=0;j<12;j++) {
        const grid=[];
        const carrier=sign===1&&j%6===0 ? 1+j/6 : 0;
        const shade=1-.09*(j%2)-.045*(sign===1);
        for (const f of frames) {
          const phase=f.s*1.82*sign;
          const row=[];
          const angle=(phase+j)*tau/12, co=Math.cos(angle), si=Math.sin(angle);
          const m=f.n.map((x,k)=>x*co+f.bin[k]*si);
          if (m[2]<-.49 || Math.abs(f.p[0])>7) {grid.push(null);continue;}
          const [ao,visibility]=light(frames,f,m);
          for (let k=0;k<=width;k++) {
            const u=k/width, offset=u-.5;
            const a=(phase+j+offset)*tau/12;
            // Two over, two under. Opposite carriers have the same radial profile.
            const seam=offset*(1+(2*offset)**8);
            const wave=sign*Math.sin((2*phase+2*j+seam+.5)*Math.PI/2);
            const crown=1-(2*u-1)**2;
            const radius=.756+.035*wave+.032*crown;
            const ca=radius*Math.cos(a), sa=radius*Math.sin(a);
            const p=[f.p[0]+f.n[0]*ca+f.bin[0]*sa,
                     f.p[1]+f.n[1]*ca+f.bin[1]*sa,
                     f.p[2]+f.n[2]*ca+f.bin[2]*sa];
            row.push({p,x:X(p[0]),y:Y(p[1]),z:p[2],u,s:f.s,ao,visibility,crown,wave});
          }
          grid.push(row);
        }
        for (let i=0;i<grid.length;i++) for (let k=0;k<=width;k++) {
          if (!grid[i]) continue;
          const point=grid[i][k];
          const along=sub((grid[i+1]||grid[i])[k].p,(grid[i-1]||grid[i])[k].p);
          const across=sub(grid[i][Math.min(width,k+1)].p,grid[i][Math.max(0,k-1)].p);
          const [x,y,z]=unit(cross(across,along));
          const key=Math.max(0,-.53*x+.63*y+.568*z);
          const soft=Math.max(0,.7*x+.5*y+.5*z);
          const h=Math.max(0,-.299*x+.356*y+.885*z);
          const occlusion=point.ao*(.76+.24*point.crown)*(.88+.12*point.wave);
          point.l=occlusion*(.45+.86*key*point.visibility+.29*soft+.095*Math.max(0,z));
          point.shine=occlusion*(Math.pow(h,9)*point.visibility+.4*Math.pow(soft,9));
          if (grid[i-1]&&k) {
            const a=grid[i-1][k-1], b=grid[i-1][k], c=grid[i][k-1];
            triangle(a,b,c,carrier,shade);
            triangle(c,b,point,carrier,shade);
          }
        }
      }
      // When the marked yarn is hidden, swapping a pair of identical carriers
      // gives exactly the same image. Save only the two visible marker footprints.
      const swaps=[[],[]];
      for (let i=0;i<mask.length;i++) if (mask[i]) {
        swaps[mask[i]-1].push(i,orange[3*i]|orange[3*i+1]<<8|orange[3*i+2]<<16);
      }
      return [rgb,...swaps.map(values=>new Uint32Array(values))];
    }

    const output=render(resolution);
    if (typeof document==='undefined') postMessage(output,output.map(view=>view.buffer));
    else return output;
  }

  const resolution=window.innerWidth<620 ? 1692 : 2444;
  let blue, overlays, bitmap, selected=0;
  function receive([pixels,...patches]) {
    scene.width=resolution; scene.height=resolution/1.88;
    lens.width=lens.height=680;
    blue=pixels;
    overlays=patches;
    bitmap=new ImageData(pixels.slice(),scene.width,scene.height);
    draw();
    figure.querySelector('.rope-controls').inert=false;
    scene.tabIndex=0;
    figure.querySelector('#rope-help').textContent='Drag the ring, tap the rope or use the arrow keys to inspect the braid.';
    figure.setAttribute('aria-busy','false');
  }
  function begin() {
    const fallback=()=>receive(braid(resolution));
    if (typeof Worker!=='function' || typeof OffscreenCanvas!=='function') {fallback(); return;}
    const source=new Blob(['(',braid.toString(),')(',String(resolution),');'],{type:'application/javascript'});
    const url=URL.createObjectURL(source);
    try {
      const worker=new Worker(url);
      worker.onmessage=e=>{worker.terminate();receive(e.data);};
      worker.onerror=()=>{worker.terminate();fallback();};
    } catch { fallback(); }
    finally { URL.revokeObjectURL(url); }
  }

  const home=[.57,.186];
  let [x,y]=home;
  function inspect(u,v) {
    x=Math.min(.94,Math.max(.06,u)); y=Math.min(.887,Math.max(.113,v));
    ring.style.left=100*x+'%'; ring.style.top=100*y+'%';
    const d=.12*scene.width;
    lens.getContext('2d').drawImage(scene,x*scene.width-d/2,y*scene.height-d/2,d,d,0,0,lens.width,lens.height);
  }
  function draw() {
    poses.forEach((p,i)=>p.setAttribute('aria-pressed',String(i===selected)));
    if (!bitmap) return;
    const rgb=bitmap.data;
    rgb.set(blue);
    if (trace.checked) {
      const patch=overlays[selected];
      for (let j=0;j<patch.length;j+=2) {
        const i=patch[j]*4, colour=patch[j+1];
        rgb[i]=colour&255; rgb[i+1]=(colour>>8)&255; rgb[i+2]=colour>>16;
      }
    }
    scene.getContext('2d').putImageData(bitmap,0,0);
    inspect(x,y);
  }
  function pointer(e) {
    const b=scene.getBoundingClientRect();
    inspect((e.clientX-b.left)/b.width,(e.clientY-b.top)/b.height);
  }
  // A vertical swipe over the rope scrolls the article. Only the small ring
  // itself captures a two-dimensional touch drag. Tap elsewhere to move it.
  const area=scene.parentElement;
  area.addEventListener('pointerdown',e=>{
    if (e.pointerType==='touch' && e.target!==ring) return;
    area.setPointerCapture(e.pointerId); pointer(e);
  });
  area.addEventListener('pointermove',e=>{if (area.hasPointerCapture(e.pointerId)) pointer(e);});
  area.addEventListener('click',e=>{if (e.detail && e.pointerType==='touch') pointer(e);});
  scene.addEventListener('keydown',e=>{
    const step=.012*(e.shiftKey ? 4 : 1);
    if (e.key==='Home') inspect(...home);
    else if (e.key==='ArrowLeft') inspect(x-step,y);
    else if (e.key==='ArrowRight') inspect(x+step,y);
    else if (e.key==='ArrowDown') inspect(x,y+step*1.88);
    else if (e.key==='ArrowUp') inspect(x,y-step*1.88);
    else return;
    e.preventDefault();
  });
  poses.forEach((button,i)=>button.addEventListener('click',()=>{selected=i; draw();}));
  trace.addEventListener('change',draw);
  figure.querySelector('.rope-reset').addEventListener('click',()=>{
    [x,y]=home; selected=0; trace.checked=true; draw();
  });
  const observer=new IntersectionObserver(([entry])=>{
    if (entry.isIntersecting) {observer.disconnect(); begin();}
  },{rootMargin:'1800px'});
  observer.observe(figure);
})();
