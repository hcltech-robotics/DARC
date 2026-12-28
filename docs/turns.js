// The two hypotheses use the same camera model and calibrated field of view.
// Compare their actual pixels to the observed image before reporting a match.
(() => {
  'use strict';
@@OBJECTS@@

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
