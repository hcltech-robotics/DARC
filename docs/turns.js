/* DARC II. A comparison of measurements on a fixed, oriented tangent plane.
   The visible grid and ink dots are explanatory marks, never inputs to the test. */
(() => {
  'use strict';
  const root = document.getElementById('turns');
  if (!root) return;
  const get = id => document.getElementById('turn-' + id);

  // Row-major matrices. All computations use a right-handed frame; y is inverted
  // only when sending a point or a basis to the SVG.
  const radians = Math.PI / 180;
  const wrap = t => ((t % 360) + 360) % 360;
  const rotation = t => {
    const x = Math.cos(t * radians), y = Math.sin(t * radians);
    return [x,-y,y,x];
  };
  const diagonal = (a,b) => [a,0,0,b];
  const product = ([a,b,c,d],[p,q,r,s]) => [a*p+b*r,a*q+b*s,c*p+d*r,c*q+d*s];
  const act = ([a,b,c,d],[x,y]) => [a*x+b*y,c*x+d*y];
  const transpose = ([a,b,c,d]) => [a,c,b,d];
  const congruence = (M,C) => product(product(M,C),transpose(M));
  const equal = (u,v) => u.every((x,i) => Math.abs(x-v[i]) < 1e-10);
  const I = diagonal(1,1);
  const H = diagonal(2,1);
  const motion = angle => product(H, rotation(angle));
  const u = [0,7/8];
  const referenceAngle = 36;
  // The columns of A map the unit circle to the probe. Its form is A A^T.
  // A round probe is invariant under rotation, so it needs no orientation.
  const shapeBasis = (shape,phi) => shape === 'oval'
    ? product(rotation(phi),diagonal(3/4,1/4))
    : (shape === 'round' ? diagonal(1/2,1/2) : I);
  function reading(M,A,signed) {
    return {
      outline: congruence(M,I),
      probe: congruence(M,product(A,transpose(A))),
      vector: signed ? act(M,u) : null
    };
  }
  // Canonical factor of the *reading* B, independent of its generating angle.
  // Even the origin of the SVG dash pattern must not disclose a hidden turn.
  function contourBasis([a,b,,d]) {
    const x=Math.sqrt(a), y=b/x;
    return [x,0,y,Math.sqrt(d-y*y)];
  }

  // Invert only the supplied readings. We generated compatible data, and H is
  // the known positive square root of the observed footprint diag(4,1).
  // A null result means every turn fits. Neither this classifier nor the initial
  // model specifies how a physical instrument could acquire an extra probe.
  const undo=diagonal(1/2,1);
  const principal=([a,b,,d]) => Math.atan2(2*b,a-d)/2;
  const direction=([x,y]) => Math.atan2(y,x);
  const degrees = a => wrap(Math.round(a/radians*1e10)/1e10);
  function recover(source,observed) {
    if (source.vector) {
      const image=act(undo,observed.vector);
      return [degrees(direction(image)-direction(source.vector))];
    }
    const Q=source.probe;
    if (Q[0]===Q[3] && Q[1]===0) return null;
    const B=congruence(undo,observed.probe);
    const difference=principal(B)-principal(Q);
    return [degrees(difference),degrees(difference+Math.PI)].sort((a,b)=>a-b);
  }
  function compare(theta,phi,shape,signed,star=referenceAngle) {
    const M=motion(theta), A=shapeBasis(shape,phi);
    const source=reading(I,A,signed);
    const observed=reading(motion(star),A,signed), tested=reading(M,A,signed);
    const outlineFits=equal(observed.outline,tested.outline);
    const shapeFits=equal(observed.probe,tested.probe);
    const arrowFits=!signed || equal(observed.vector,tested.vector);
    const angles=recover(source,observed);
    const fits=outlineFits && shapeFits && arrowFits;
    return {M,source,tested,observed,angles,shapeFits,arrowFits,fits};
  }

  const state = {theta:0,phi:30,shape:'none',signed:false};
  const shapes = [...root.querySelectorAll('button[data-shape]')];
  const theta=get('theta'), phi=get('phi'), signed=get('arrow'), play=get('play');
  const ring=get('ring'), snap=[get('first'),get('second')];
  const label = t => Number(t.toFixed(1)) + '°';
  const show = (el,yes) => el.setAttribute('visibility',yes?'visible':'hidden');
  const set = (el,t) => { if (el.textContent!==t) el.textContent=t; };
  const xy = ([x,y]) => x + ' ' + y;
  const place = (el,[x,y]) => {
    el.setAttribute('cx',x);
    el.setAttribute('cy',y);
  };
  const point = (angle,r) => [r*Math.cos(angle*radians),-r*Math.sin(angle*radians)];
  get('ticks').setAttribute('d',Array.from({length:36},(_,i)=>
    'M'+xy(point(10*i,86))+'L'+xy(point(10*i,i%9===0?93:89))).join(''));

  // Chords are clipped to the reference unit disc before applying the linear
  // map. Tracking the two distinct dots makes the half-turn visible to the eye.
  function chords(n,main) {
    let d='';
    for (let i=1-n;i<n;++i) {
      if ((i%4===0)!==main) continue;
      const t=i/n, s=Math.sqrt(1-t*t);
      d+='M'+t+' '+(-s)+'V'+s+'M'+(-s)+' '+t+'H'+s;
    }
    return d;
  }
  function patch(id,ox,target) {
    const group=get(id), r=87, oy=105;
    function element(tag,css,attrs={}) {
      const el=document.createElementNS('http://www.w3.org/2000/svg',tag);
      el.setAttribute('class','turn-'+css);
      for (const [key,v] of Object.entries(attrs)) el.setAttribute(key,v);
      group.appendChild(el);
      return el;
    }
    const transform = (el,[a,b,c,d]) =>
      el.setAttribute('transform','matrix('+[a*r,-c*r,b*r,-d*r,ox,oy].join(' ')+')');
    const pointOnSheet = ([x,y]) => [ox+x*r,oy-y*r];
    const contour = css => element('circle',css,{r:1});
    const fixed=target?H:I;
    transform(contour('sheet'),fixed);
    const minor=element('path','fibre',{d:chords(12,false)});
    const major=element('path','thread',{d:chords(12,true)});
    transform(contour('stroke'),fixed);
    const probe=contour('shape'), recorded=contour('given');
    const dots=element('g','dots');
    const inks=[1,-1].map(() => {
      const dot=element('circle','ink',{r:5.2});
      dots.appendChild(dot);
      return dot;
    });
    const arrow=element('path','vector'), tip=element('path','tick');
    const under=element('path','halo'), given=element('path','vector turn-given');
    const end=element('path','tick turn-given');
    function vector(line,head,v,background) {
      const [x,y]=pointOnSheet(v), dx=x-ox, dy=y-oy, h=Math.hypot(dx,dy);
      const a=dx/h,b=dy/h;
      const path='M'+ox+' '+oy+'L'+(x-9*a)+' '+(y-9*b);
      line.setAttribute('d',path);
      head.setAttribute('d','M'+x+' '+y+'l'+(-13*a-6*b)+' '+(-13*b+6*a)+'l'+(12*b)+' '+(-12*a)+'Z');
      if (background) background.setAttribute('d',path);
    }
    return (M,trial,actual,hasArrow) => {
      transform(minor,M);
      transform(major,M);
      inks.forEach((dot,i) => place(dot,pointOnSheet(act(M,[i?-.62:.62,0]))));
      // With no extra probe, the only measured contour is the patch boundary.
      transform(probe,contourBasis(trial.probe));
      transform(recorded,contourBasis(actual.probe));
      show(recorded,target);
      for (const el of [arrow,tip]) show(el,hasArrow);
      for (const el of [under,given,end]) show(el,target && hasArrow);
      if (hasArrow) {
        vector(arrow,tip,trial.vector);
        if (target) vector(given,end,actual.vector,under);
      }
    };
  }
  const before=patch('material',99,false), after=patch('trial',425,true);
  function message({angles,shapeFits,arrowFits},s) {
    if (s.signed) {
      const answer=label(angles[0]), other=label(wrap(angles[0]+180));
      if (s.shape==='oval' && shapeFits && !arrowFits)
        return 'The ovals agree, but the trial arrow points backwards. The signed reading rules out this half-turn.';
      if (s.shape==='oval' && arrowFits)
        return 'The arrow picks out '+answer+'. The other turn, '+other+', gives the same oval with the arrow reversed.';
      if (s.shape==='oval')
        return 'Of the two turns that fit the oval, only '+answer+' also puts the tip of the arrow in the measured position.';
      return 'A signed arrow takes us straight from the circle to '+answer+'. We can identify the turn without measuring the oval.';
    }
    if (s.shape==='round')
      return 'The extra circle stretches into the same oval at every turn. This measurement rules out nothing.';
    if (s.shape==='oval') {
      const [a,b]=angles.map(label);
      if (shapeFits && Math.abs(s.theta-angles[1])<1e-8)
        return 'At '+b+' the ink dots have swapped ends compared with '+a+'. The oval still fits exactly.';
      if (shapeFits) return 'Turn the probe on the patch. The measured oval changes, but the same two turns fit at every probe angle.';
      return 'Only two turns fit the measured oval. Try '+a+' and '+b+' on the dial. Watch the ink dots change places.';
    }
    return 'Every point on the purple circle is a possible turn. Choose a probe to measure an extra shape on the patch.';
  }
  let candidates=null;
  function draw(announce=false) {
    const s=state, test=compare(s.theta,s.phi,s.shape,s.signed);
    const oval=s.shape==='oval';
    const raw=test.source;
    before(I,raw,raw,s.signed);
    after(test.M,test.tested,test.observed,s.signed);
    for (const el of shapes) el.setAttribute('aria-pressed',String(s.shape===el.dataset.shape));
    signed.checked=s.signed;
    theta.value=String(s.theta);
    theta.setAttribute('aria-valuetext',label(s.theta));
    phi.value=String(s.phi);
    phi.disabled=!oval;
    phi.setAttribute('aria-valuetext',oval ? label(s.phi) : 'Choose an oval to set its angle');
    set(get('theta-value'),label(s.theta));
    set(get('phi-value'),oval ? label(s.phi) : '—');
    const verdict=get('verdict');
    verdict.dataset.match=String(test.fits);
    set(verdict,test.fits ? 'Match' : 'Mismatch');
    candidates=test.angles;
    const all=!candidates, pair=candidates?.length===2;
    show(get('all'),all);
    show(get('two'),pair);
    show(get('single'),!all);
    get('and').hidden=!pair;
    get('infinity').hidden=!all;
    snap.forEach((elm,i)=>{
      elm.hidden=candidates?.[i]===undefined;
      if (!elm.hidden) {
        const t=label(candidates[i]);
        set(elm,t);
        elm.setAttribute('aria-label','Try the compatible turn of '+t);
      }
    });
    if (candidates) {
      const a=point(candidates[0],81);
      place(get('single'),a);
      if (pair) {
        const b=point(candidates[1],81);
        place(get('opposite'),b);
        get('diameter').setAttribute('d','M'+xy(a)+'L'+xy(b));
      }
    }
    get('needle').setAttribute('transform','rotate('+(-s.theta)+')');
    set(get('note'),message(test,s));
    if (announce) {
      const result=all ? 'Every turn fits.' : (pair ? 'Two turns fit, '+candidates.join(' and ')+' degrees.' : 'Only '+candidates[0]+' degrees fits.');
      set(get('alert'),'Trial '+label(s.theta)+'. '+verdict.textContent+'. '+result);
    }
  }

  // Angles shown in the controls and used for that frame agree to one tenth
  // of a degree. The solution set above is analytic, not a sample of these frames.
  const length=30;
  const smooth = x => (x<=0?0:x>=1?1:x*x*(3-2*x));
  function sequence(t) {
    const move=(start,finish,a,b)=>Math.round(10*(a+(b-a)*smooth((t-start)/(finish-start))))/10;
    if (t<6.3)
      return {shape:'none',signed:false,theta:move(.7,6,0,360),phi:30};
    if (t<10.4)
      return {shape:'round',signed:false,theta:move(6.6,10.1,0,125),phi:30};
    if (t<18)
      return {shape:'oval',signed:false,theta:move(11.4,13.4,125,36),phi:move(14.1,17.7,30,123)};
    if (t<23.5)
      return {shape:'oval',signed:false,theta:move(18.1,21,36,216),phi:123};
    return {shape:'oval',signed:true,theta:move(26.2,29.1,216,36),phi:123};
  }
  const reduced=matchMedia('(prefers-reduced-motion: reduce)');
  let seconds=0, playing=!reduced.matches, custom=false, visible=false, frame=0, last=null;
  function paintPlay() {
    set(play,playing?'Pause':(custom||seconds>=length)?'Replay':seconds>0?'Resume':'Play sequence');
  }
  function animate(now) {
    frame=0;
    if (!visible||!playing||document.hidden) { last=null; return; }
    if (last!=null) seconds=Math.min(length,seconds+Math.min(100,now-last)/1000);
    last=now;
    Object.assign(state,sequence(seconds));
    if (seconds>=length) {
      playing=false;
      last=null;
      paintPlay();
    }
    draw();
    if (playing) frame=requestAnimationFrame(animate);
  }
  function schedule() {
    if (frame) cancelAnimationFrame(frame);
    frame=0;
    last=null;
    paintPlay();
    if (playing && visible && !document.hidden) frame=requestAnimationFrame(animate);
  }
  const observer=new IntersectionObserver(entries=>{
    const {isIntersecting,intersectionRect,rootBounds,boundingClientRect}=entries[entries.length-1];
    const minHeight=Math.min(rootBounds?.height||innerHeight,boundingClientRect.height);
    const inView=isIntersecting && intersectionRect.height>=.63*minHeight;
    if (inView!==visible) { visible=inView; schedule(); }
  },{threshold:Array.from({length:21},(_,i)=>i/20)});
  observer.observe(root);
  document.addEventListener('visibilitychange',schedule);
  reduced.addEventListener('change',()=>{ if (reduced.matches) { playing=false; schedule(); } });
  play.addEventListener('click',()=>{
    if (custom||seconds>=length) {
      seconds=0;
      custom=false;
      Object.assign(state,sequence(0));
      draw(true);
    }
    playing=!playing;
    schedule();
  });
  function manual(patch,announce=true) {
    playing=false;
    custom=true;
    schedule();
    Object.assign(state,patch);
    draw(announce);
  }
  shapes.forEach(el=>el.addEventListener('click',()=>manual({shape:el.dataset.shape})));
  signed.addEventListener('change',()=>manual({signed:signed.checked}));
  snap.forEach((el,i)=>el.addEventListener('click',()=>{ if (candidates?.[i]!=null) manual({theta:candidates[i]}); }));
  for (const [control,key] of [[theta,'theta'],[phi,'phi']]) {
    control.addEventListener('pointerdown',()=>manual({[key]:Number(control.value)},false));
    control.addEventListener('keydown',e=>{
      const sign={ArrowRight:1,ArrowUp:1,ArrowLeft:-1,ArrowDown:-1}[e.key];
      if (!sign||e.altKey||e.ctrlKey||e.metaKey) return;
      e.preventDefault();
      const next=Number(control.value)+sign*(e.shiftKey?10:1);
      manual({[key]:Number(Math.max(0,Math.min(Number(control.max),next)).toFixed(1))});
    });
    control.addEventListener('input',()=>manual({[key]:Number(control.value)},false));
    control.addEventListener('change',()=>draw(true));
  }
  // The visible dial mirrors the native slider. Both are usable on touch;
  // keyboard users have the slider and exact shortcuts for the isolated angles.
  let pointer=null;
  function turn(e,release=false) {
    const m=ring.getScreenCTM();
    if (!m) return;
    const {x,y}=new DOMPoint(e.clientX,e.clientY).matrixTransform(m.inverse());
    if (Math.hypot(x,y)<13) return;
    let angle=wrap(Math.round(Math.atan2(-y,x)/radians));
    if (release && candidates) {
      const target=candidates.find(t=>Math.abs(wrap(angle-t+180)-180)<7);
      if (target!=null) angle=target;
    }
    manual({theta:angle},release);
  }
  // Pointer events own this dial. Suppress the browser's follow-on gesture,
  // which can otherwise consume the next tap on a neighbouring control.
  ring.addEventListener('touchstart',e=>{ if (e.cancelable) e.preventDefault(); },{passive:false});
  ring.addEventListener('pointerdown',e=>{
    if (!e.isPrimary||e.button!==0||pointer!==null) return;
    pointer=e.pointerId;
    ring.setPointerCapture(pointer);
    turn(e);
  });
  ring.addEventListener('pointermove',e=>{ if (e.pointerId===pointer) turn(e); });
  ring.addEventListener('pointerup',e=>{
    if (e.pointerId!==pointer) return;
    turn(e,true);
    pointer=null;
  });
  for (const ev of ['pointercancel','lostpointercapture']) ring.addEventListener(ev,e=>{if (e.pointerId===pointer) pointer=null;});
  draw();
  schedule();
})();
