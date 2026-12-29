const angle = document.querySelector('#angle');
const contour = document.querySelector('#contour');
const precision = document.querySelector('#precision');
const degrees = document.querySelector('#degrees');
const joint = document.querySelector('#joint-value');
const result = document.querySelector('#result');
const experiment = document.querySelector('.experiment');
const number = new Intl.NumberFormat('en-GB', { maximumFractionDigits: 4 });

function rotateContour() {
  const theta = angle.valueAsNumber;
  const aligned = theta === 0;
  // D = diag(4, 1), L = R diag(4, 1) Rᵀ. Only det(D + L) changes.
  const determinant = 16 + 9 * Math.sin(theta * Math.PI / 180) ** 2;
  contour.setAttribute('transform', `rotate(${-theta} 132 72)`);
  precision.setAttribute('transform', contour.getAttribute('transform'));
  degrees.value = `${theta}°`;
  angle.setAttribute('aria-valuetext', `${theta} degrees`);
  joint.textContent = number.format(determinant);
  experiment.classList.toggle('mismatch', !aligned);
  result.textContent = aligned
    ? 'One horizontal stretch accounts for both measurements.'
    : `No common deformation. The determinant of the sum is ${joint.textContent}, whereas it must be 16.`;
}

angle.closest('.controls').hidden = false;
angle.addEventListener('input', rotateContour);
rotateContour();

const copy = document.querySelector('#copy');
const bibtex = document.querySelector('#bibtex');
if (navigator.clipboard) {
  copy.hidden = false;
  copy.addEventListener('click', async () => {
    try {
      await navigator.clipboard.writeText(bibtex.textContent);
      copy.textContent = 'Copied';
    } catch {
      window.getSelection().selectAllChildren(bibtex);
      copy.textContent = 'Select and copy the citation';
    }
    setTimeout(() => { copy.textContent = 'Copy BibTeX'; }, 2500);
  });
}

// The standalone file embeds each compressed model. On Pages the same
// bytes are fetched when the corresponding figure first needs them.
async function figureBytes(id) {
  const element = document.getElementById(id);
  if (!element.dataset.src) {
    return Uint8Array.from(atob(element.textContent), c => c.charCodeAt(0));
  }
  const response = await fetch(element.dataset.src);
  if (!response.ok) throw new Error(id + ' returned HTTP ' + response.status);
  return new Uint8Array(await response.arrayBuffer());
}

const $=id=>document.getElementById(id);
const romans=['','I','II','III','IV'];
const registry=new Map(), users=new Map();
let theorems, reading, requestNumber=0;

async function readIndex(){
  const source=$('index');
  let rows;
  if(source.dataset.src){
    const response=await fetch(source.dataset.src);
    if(!response.ok) throw new Error('Proof index returned HTTP '+response.status);
    rows=await response.json();
  } else {
    rows=JSON.parse(source.textContent);
  }
  for(const t of rows){
    registry.set(t.n,t);
    users.set(t.n,[]);
    t.search=[t.n,t.m,t.s,t.f].join(' ').toLowerCase();
  }
  for(const t of rows) for(const u of t.u) users.get(u).push(t.n);
  theorems=rows;
  index();
}
const escapeText=s=>String(s).replace(/[&<>"']/g,m=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[m]));
const nameWithBreaks=n=>escapeText(n).replaceAll('.', '.<wbr>').replaceAll('_','_<wbr>');
const link=n=>'<a href="#proof/'+encodeURIComponent(n)+'" data-proof="'+escapeText(n)+'">'+nameWithBreaks(n)+'</a>';
const chooser=$('finder'), detail=$('declaration'), proofs=$('proofs'), query=$('search'), part=$('part');
const listSize=12;let start=0;
function index(){
 const words=query.value.toLowerCase().trim().split(/\s+/).filter(Boolean);
 const r=theorems.filter(t=>(!Number(part.value)||t.p===Number(part.value))&&words.every(v=>t.search.includes(v)));
 start=Math.max(0,Math.min(start,Math.floor(Math.max(0,r.length-1)/listSize)*listSize));
 $('matches').textContent=r.length?'Showing '+(start+1)+'–'+Math.min(start+listSize,r.length)+' of '+r.length+(r.length===1?' theorem':' theorems'):'No matches. Try another name or part.';
 $('statement-list').innerHTML=r.slice(start,start+listSize).map(t=>link(t.n).replace('</a>','<small>Part '+romans[t.p]+' · '+escapeText(t.m)+'</small></a>')).join('');
 $('next').disabled=start+listSize>=r.length;
 $('prev').disabled=start===0;
}
function reset(){start=0;index()}
query.oninput=part.onchange=reset;
$('prev').onclick=()=>{start-=listSize;index();proofs.scrollTop=0};
$('next').onclick=()=>{start+=listSize;index();proofs.scrollTop=0};
$('clear').onclick=()=>{query.value='';part.value='0';reset();query.focus()};
function present(id){const d=$(id);if(!d.open)d.showModal();d.scrollTop=0;}
function catalogue(){chooser.hidden=false;detail.hidden=true;present('proofs');query.focus({preventScroll:true});}
function showProof(n){
 const t=registry.get(n); if(!t)return;
 chooser.hidden=true;detail.hidden=false;
 let related=ns=>ns.length?'<ul>'+ns.map(k=>'<li>'+link(k)+'</li>').join('')+'</ul>':'<p>None in the public index.</p>';
 detail.innerHTML='<div class="proof-actions"><button id="back">← Theorem index</button><button id="copy-decl">Copy declaration</button></div>'+
 '<h2>'+nameWithBreaks(t.n)+'</h2><p class="reader-meta">Part '+romans[t.p]+' · formal/'+escapeText(t.f)+' · lines '+t.a+'–'+t.b+'</p>'+
 '<h3>Statement</h3><pre>'+escapeText(t.s)+'</pre><h3>Declaration and proof</h3><pre id="source">'+escapeText(t.d)+'</pre>'+
 '<h3>Indexed dependencies</h3>'+related(t.u)+'<h3>Used by</h3>'+related(users.get(n))+
 '<p class="reader-meta">Links follow references through definitions and private helpers as far as the next indexed theorem.</p>';
 $('back').onclick=catalogue;
 $('copy-decl').onclick=async()=>{try{await navigator.clipboard.writeText(t.d);$('copy-decl').textContent='Copied'}catch{window.getSelection().selectAllChildren($('source'));$('copy-decl').textContent='Selected for copying'}};
 present('proofs');$('back').focus({preventScroll:true});
}
async function openProof(name){
  const request=++requestNumber;
  if(!theorems){
    chooser.hidden=true;
    detail.hidden=false;
    detail.textContent='Loading the Lean proofs…';
    present('proofs');
    try{
      reading ??= readIndex();
      await reading;
    } catch(error){
      reading=null;
      detail.innerHTML='The index could not load. <a href="https://github.com/hcltech-robotics/DARC/tree/main/formal">Read the Lean files on GitHub</a> or reopen the index to try again.';
      return;
    }
    if(request!==requestNumber || !proofs.open)return;
  }
  if(name && registry.has(name))showProof(name);
  else catalogue();
}
document.addEventListener('click',evt=>{
 let a=evt.target.closest('a,button'); if(!a)return;
 if(a.hasAttribute('data-dismiss')){a.closest('dialog').close();return}
 if(a.hasAttribute('data-show')||a.hasAttribute('data-proof')){
 if(evt.ctrlKey||evt.metaKey||evt.shiftKey||evt.altKey)return;
 evt.preventDefault();
 if(a.dataset.proof||a.dataset.show==='proofs')openProof(a.dataset.proof);
 else present(a.dataset.show);
 }
});
for(const d of document.querySelectorAll('dialog')){
 d.addEventListener('click',e=>{if(e.target===d){const b=d.getBoundingClientRect(); if(e.clientY<b.top||e.clientY>b.bottom||e.clientX<b.left||e.clientX>b.right)d.close()}});
}
function deepLink(){
 const s=location.hash.slice(1);if(s==='proofs')openProof();
 if(s==='readme')present('readme');
 if(s.startsWith('proof/')){try{openProof(decodeURIComponent(s.slice(6)))}catch{}}
}
deepLink();window.addEventListener('hashchange',deepLink);

/* Orthographic surface, with actual positions (w u, v, f(u,v)).
   Tangents (w,0,f_u), (0,1,f_v); the unit normal follows their cross product.
   Both the camera and the studio reflectors stay fixed throughout. */
function foilPainter(canvas){
 const ctx=canvas.getContext('2d',{alpha:true});
 if(!ctx)return ()=>{};
 const N=485,M=158,extent=.82,cs=Math.cos(.171),sn=Math.sin(.171),ct=.642,st=Math.sqrt(1-ct*ct);
 const z=new Float32Array(N*M),p=new Float32Array(z.length),q=new Float32Array(z.length);
 const {sin,cos,sqrt,max,min,abs,round,floor}=Math;
 function height(u,v){
  const w=u+.135*sin(v*2.63+u*1.3)+.048*cos(5.1*v+2.8*u);
  return .114*sin(w*8.5+v*1.3-.25)+.056*sin(u*4.9-v*4.35+.8)
    +.048*cos(u*14.35+v*3.32+.82*sin(v*4-u))
    +.018*cos(20*w-v*3+1.1)+.014*cos(11*v+u*5.9)+.057*u*v;
 }
 for (let j=0;j<M;j++){
  const v=extent*(1-2*j/(M-1));
  for(let i=0;i<N;i++){
   const u=i*2/(N-1)-1,t=j*N+i;
   z[t]=height(u,v);
   p[t]=(height(u+.0001,v)-height(u-.0001,v))*5e3;
   q[t]=(height(u,v+.0001)-height(u,v-.0001))*5e3;
  }
 }
 function sq(a){return a*a}
 function bell(t){let k=1+t*t;return 1/(k*k)}
 const W=canvas.width,H=canvas.height,S=W/4.46;
 const im=ctx.createImageData(W,H),b=im.data;
 return function render(w){
  b.fill(0);
  const mul=(N-1)*.5,inv=1/(cs*w),half=W/2,top=H*.48;
  for (let x=Math.max(0,floor(half-S*(cs*w+extent*sn))-1);x<min(W,half+S*(cs*w+extent*sn)+1);x++){
   const sx=(x+.5-half)/S;
   let y0=-1,r0=0,g0=0,b0=0;
   for(let j=0;j<M;j++){
    const v=extent*(1-2*j/(M-1)),u=(sx-sn*v)*inv;
    if (u<-1||u>=1) continue;
    const a=(u+1)*mul,i=floor(a),k=j*N+i,f=a-i;
    const h=z[k]+f*(z[k+1]-z[k]);
    const y1=round(top+S*(ct*(sn*w*u-cs*v)-st*h));
    const dx=-(p[k]+f*(p[k+1]-p[k]))/w,dy=-(q[k]+f*(q[k+1]-q[k]));
    const invN=1/sqrt(1+sq(dx)+sq(dy)),nx=dx*invN,ny=dy*invN,nz=invN;
    const nv=max(0,(sn*nx-cs*ny)*st+ct*nz);
    const rx=2*nv*nx-sn*st,ry=2*nv*ny+cs*st,rz=2*nv*nz-ct;
    const key=bell((rx+.38*ry+.22)/.29)*(.23+.77*max(0,rz+.3));
    const stripe=bell((rz+.4*rx-.55*ry+.17)/.092)*max(0,ry+.2);
    const broad=bell((rx+.5*rz-.34)/.54)*max(0,.7+.36*ry);
    const edge=bell((rx+.36*rz+.68)/.092)*max(0,ry+.25);
    const haze=.55+.35*ry+.12*rz;
    const fres=sq(1-nv),lam=max(0,-.37*nx-.43*ny+.8*nz);
    const light=38*lam+172*key+93*broad+136*stripe+132*edge+55*fres;
    const frame=(Math.abs(u)>.995||j<1||j>M-2)?1:0;
    const r=min(254,14+light*.97+32*haze+frame*28);
    const g=min(253,5+light*.95+7*haze+frame*20);
    const blue=min(255,35+light*.89+91*haze+frame*24);
    if (y0>=0 && y1>=y0){
     const end=min(H-1,y1),dt=1/max(y1-y0,1);
     for(let y=y0,offset=4*(y0*W+x);y<=end;y++,offset+=4*W){
      const t=dt*(y-y0);
      b[offset]=r0+(r-r0)*t;b[offset+1]=g0+(g-g0)*t;b[offset+2]=b0+(blue-b0)*t;b[offset+3]=255;
     }
    }
    y0=y1;r0=r;g0=g;b0=blue;
   }
  }
  ctx.putImageData(im,0,0);
 };
}
(()=>{
const scene=document.querySelector('.spectral'),surface=$('foil'),draw=foilPainter(surface);
const m=matchMedia('(prefers-reduced-motion: reduce)'),play=$('motion'),slide=$('width-ratio');
const graph=w=>{const pts=[];for(let i=0;i<=160;i++){const x=6*i/160-3;pts.push((i?'L':'M')+(32+308*i/160).toFixed(2)+' '+(175-72*w*Math.exp(-.5*(x*w)**2)).toFixed(3))}return pts.join('')};
$('lobe-original').setAttribute('d',graph(1));
let value=-1;
function paint(w){
 w=Math.round(w*100)/100;
 if(w===value)return;
 value=w;draw(w);
 const path=graph(w);
 $('lobe-now').setAttribute('d',path);$('lobe-fill').setAttribute('d',path+' L340 175 H32 Z');
 $('summit').setAttribute('cy',String(175-72*w));
 slide.value=String(Math.round(w*100));$('stretch-value').value=w.toFixed(2)+'×';
 slide.setAttribute('aria-valuetext',w.toFixed(2)+' times the initial width');
}
let enabled=!m.matches,visible=true,frame=0,last=0,phase=.213;
const cycle=11300;
function tick(now){
 frame=0;
 if(!enabled||document.hidden||!visible)return;
 const delta=last?Math.min(80,now-last):0;
 if(!last||delta>=31){
  phase=(phase+delta/cycle)%1;last=now;
  const a=Math.min(1,Math.max(0,(.5-Math.abs(.5-phase)-.054)/.392));
  paint(1.5-.5*Math.cos(Math.PI*a));
 }
 frame=requestAnimationFrame(tick)
}
function apply(){
 if(frame)cancelAnimationFrame(frame);frame=0;last=0;
 play.textContent=enabled?'Pause':'Play';
 play.toggleAttribute('data-hold',!enabled);
 play.setAttribute('aria-label',enabled?'Pause the stretch':'Play the stretch');
 if(enabled&&visible&&!document.hidden)frame=requestAnimationFrame(tick);
}
function choose(){enabled=false;paint(slide.valueAsNumber/100);phase=.054+Math.acos(Math.max(-1,Math.min(1,3-2*value)))/Math.PI*.392;apply()}
play.onclick=()=>{enabled=!enabled;apply()};
slide.addEventListener('input',choose);
slide.addEventListener('pointerdown',()=>{if(enabled)choose()});
slide.addEventListener('keydown',e=>{if(['ArrowUp','ArrowDown','ArrowRight','ArrowLeft','Home','End','PageUp','PageDown'].includes(e.key)&&enabled)choose()});
document.addEventListener('visibilitychange',apply);
if('IntersectionObserver' in window)new IntersectionObserver(entries=>{visible=entries[0].isIntersecting;apply()},{threshold:0}).observe(scene);
m.addEventListener('change',()=>{if(m.matches){enabled=false;paint(2);phase=.5;apply()}});
play.parentElement.hidden=false;
if(m.matches){phase=.5;paint(2)}else paint(1.36);
apply();
})();

(()=>{
const tabs=[...document.querySelectorAll('#overview [role=tab]')];
function select(t,focus){
 for (const b of tabs){
  const on=b===t;
  b.setAttribute('aria-selected',String(on));b.tabIndex=on?0:-1;
  $(b.getAttribute('aria-controls')).hidden=!on;
 }
 if(focus)t.focus({preventScroll:true});
}
tabs.forEach((t,i)=>{
 t.addEventListener('click',()=>select(t,true));
 t.addEventListener('keydown',e=>{
  if(e.ctrlKey||e.altKey||e.metaKey)return;
  const k={ArrowLeft:(i+tabs.length-1)%tabs.length,ArrowRight:(i+1)%tabs.length,Home:0,End:tabs.length-1}[e.key];
  if(typeof k==='number'){e.preventDefault();select(tabs[k],true)}
 })
});
function direct(){
 const id=location.hash.slice(1);
 const t=tabs.find(k=>k.id===id||k.getAttribute('aria-controls')===id);
 if(t){select(t,false);requestAnimationFrame(()=>$('reading-heading').scrollIntoView())}
}
direct();addEventListener('hashchange',direct);
})();

// For the sheet initially compressed in both directions, the scale cancels.
// The axes span −3/4 ≤ ν ≤ 1/2 and 0–200%. The right endpoint is excluded.
(() => {
  const slider = $('poisson-input');
  const point = $('poisson-point');
  const fraction = nu => 1 / (2 * (1 + nu));
  const x = nu => 400 * (nu + 0.75);
  const y = nu => 200 - 100 * fraction(nu);
  const path = [];
  for (let i = 0; i < 500; i++) {
    path.push((i ? 'L' : 'M') + i + ' ' + y(i / 400 - 0.75).toFixed(3));
  }
  $('poisson-trace').setAttribute('d', path.join(' '));

  const percent = new Intl.NumberFormat('en-GB', {style: 'percent', maximumFractionDigits: 1});
  function update() {
    const nu = slider.valueAsNumber;
    const value = nu.toFixed(2).replace('-', '−');
    const energy = percent.format(fraction(nu));
    $('poisson-value').value = value;
    $('poisson-energy').value = energy;
    slider.setAttribute('aria-valuetext', value + ', ' + energy + ' of the starting energy remains');
    point.style.left = x(nu) / 5 + '%';
    point.style.top = y(nu) / 2 + '%';
  }
  slider.addEventListener('input', update);
  update();
  slider.closest('figure').hidden = false;
})();
