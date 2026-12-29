// Orthographic view of a 24-carrier braid on a fixed overhand knot.
(() => {
  'use strict';
  const figure = document.getElementById('rope');
  const scene = figure.querySelector('.rope-scene canvas');
  const lens = figure.querySelector('.rope-detail');
  const ring = figure.querySelector('.rope-reticle');
  const trace = figure.querySelector('input');
  const poses = [...figure.querySelectorAll('button[aria-pressed]')];

  // The three Cycles renders share a camera, lights and the same fibre geometry.
  const frames = [...figure.querySelectorAll('.rope-frames img')];
  const help = figure.querySelector('#rope-help');
  let selected=0, frame;
  async function begin() {
    try {
      await Promise.all(frames.map(img=>{
        img.src=img.dataset.src;
        img.removeAttribute('data-src');
        return img.decode();
      }));
    } catch {
      help.textContent='The browser could not decode the rope images.';
      return;
    }
    lens.width=lens.height=680;
    draw();
    new ResizeObserver(draw).observe(scene.parentElement);
    figure.querySelector('.rope-controls').inert=false;
    scene.tabIndex=0;
    help.textContent='Drag the ring, tap the rope or use the arrow keys to inspect the braid.';
    figure.setAttribute('aria-busy','false');
  }

  const home=[.57,.186];
  let [x,y]=home;
  function inspect(u,v) {
    x=Math.min(.94,Math.max(.06,u)); y=Math.min(.887,Math.max(.113,v));
    ring.style.left=100*x+'%'; ring.style.top=100*y+'%';
    // The lens always samples the original filaments, even on a small screen.
    const w=frame.naturalWidth, h=frame.naturalHeight, d=.12*w;
    lens.getContext('2d').drawImage(frame,x*w-d/2,y*h-d/2,d,d,0,0,lens.width,lens.height);
  }
  function draw() {
    poses.forEach((p,i)=>p.setAttribute('aria-pressed',String(i===selected)));
    // Both unmarked rotations have exactly the same image.
    frame=frames[trace.checked ? selected : 2];
    // Filter the weave before display to keep fine yarns from aliasing.
    const width=Math.min(frame.naturalWidth,Math.round(scene.clientWidth*Math.max(2,devicePixelRatio)));
    if (!width) return;
    if (scene.width!==width) {
      scene.width=width;
      scene.height=Math.round(width*frame.naturalHeight/frame.naturalWidth);
    }
    const view=scene.getContext('2d');
    view.imageSmoothingQuality='high';
    view.drawImage(frame,0,0,scene.width,scene.height);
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
