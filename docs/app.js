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

const $=id=>document.getElementById(id);
const check=$('show-point');
check.closest('label').hidden=false;
function mark(){ $('patch').classList.toggle('plain',!check.checked); }
check.onchange=mark; mark();
const theorems=JSON.parse($('index').textContent);
const registry=new Map(theorems.map(z=>[z.n,z]));
const users=new Map(theorems.map(z=>[z.n,[]]));
const romans=['','I','II','III'];
theorems.forEach(t=>{ t.u.forEach(u=>users.get(u).push(t.n)); t.search=[t.n,t.m,t.s,t.f].join(' ').toLowerCase(); });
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
document.addEventListener('click',evt=>{
 let a=evt.target.closest('a,button'); if(!a)return;
 if(a.hasAttribute('data-dismiss')){a.closest('dialog').close();return}
 if(a.hasAttribute('data-show')||a.hasAttribute('data-proof')){
 evt.preventDefault();
 if(a.dataset.proof)showProof(a.dataset.proof);
 else if(a.dataset.show==='proofs')catalogue();
 else present(a.dataset.show);
 }
});
for(const d of document.querySelectorAll('dialog')){
 d.addEventListener('click',e=>{if(e.target===d){const b=d.getBoundingClientRect(); if(e.clientY<b.top||e.clientY>b.bottom||e.clientX<b.left||e.clientX>b.right)d.close()}});
}
function deepLink(){
 const s=location.hash.slice(1);if(s==='proofs')catalogue();
 if(s==='readme')present('readme');
 if(s.startsWith('proof/')){try{showProof(decodeURIComponent(s.slice(6)))}catch{}}
}
index();deepLink();window.addEventListener('hashchange',deepLink);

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

(()=>{
'use strict';
const root=document.getElementById('turn-lab');
const byId=id=>root.querySelector('#fc-'+id);
const cloth=byId('cloth'),lobe=byId('lobe'),angles=byId('angles'),turn=byId('turn'),run=byId('run');
const {sin,cos,PI,exp,sqrt,abs,max,min,round}=Math;
const radians=a=>a*PI/180, ink='#191620',purple='#5f1ebe',mute='#595464',grid='#cfccd7';
const tabs=[...root.querySelectorAll('[data-case]')];
const cases={
 zero:{k:1,sx:1,sy:.5,angles:[],label:'No angle',
   title:'No turn fits.',why:'The patch widens horizontally. Starting from a circular spread of reflecting slopes, the model predicts a narrower spread in the same direction. The measured spread narrows vertically.',
   limit:'Each reading alone agrees with a doubling of area. Together they rule out a common deformation under this model. The discrepancy alone cannot tell us why.'},
 two:{k:4,sx:.25,sy:1,angles:[0,180],label:'0° and 180°',
   title:'Two turns fit.',why:'The initial reflection is narrower horizontally than vertically. It picks out an axis. A half-turn exchanges the ends of that axis and leaves both readings unchanged.',
   limit:'Suppose the patch started compressed to half its relaxed width. Either motion undoes the compression, releasing all the stored membrane energy.'},
 many:{k:1,sx:.5,sy:1,angles:null,label:'Every angle',
   title:'Every turn fits.',why:'The initial footprint and the spread of reflecting slopes are both circular. Their calibrated forms are proportional. One is a scaled copy of the other, so neither supplies a preferred direction here.',
   limit:'Try 0° and 90°. If only the width was halved to begin with, the energy can fall or rise. If both dimensions were halved, every turn releases half the energy.'},
 one:{k:4,sx:.25,sy:1,angles:[0],label:'0° only',
   title:'One turn fits.',why:'The two shapes still allow a half-turn. Correctly labelled tilted views supply an independent direction by revealing which end lies deeper.',
   limit:'A half-turn puts the deeper end on the left. The scans place it on the right. A consistent, nonzero depth direction also resolves the ambiguity when every angle fits the two shapes.'}
};
let mode='two',value=0;
const ctx=(el,w)=>{const p=el.getContext('2d');p.setTransform(el.width/w,0,0,el.width/w,0,0);return p};
function path(c,x,y,u,v,stroke=ink,lw=1){
 c.beginPath();c.moveTo(x,y);c.lineTo(u,v);c.strokeStyle=stroke;c.lineWidth=lw;c.stroke()
}
function circ(c,x,y,r,fill,line,lw=1){
 c.beginPath();c.arc(x,y,r,0,2*PI);if(fill){c.fillStyle=fill;c.fill()}
 if(line){c.strokeStyle=line;c.lineWidth=lw;c.stroke()}
}
function arrow(c,x,y,u,v,color,lw=1.7,h=7){
 let a=Math.atan2(v-y,u-x);
 path(c,x,y,u,v,color,lw);
 for(const t of [-.55,.55])path(c,u,v,u-h*cos(a+t),v-h*sin(a+t),color,lw)
}
// A schematic convex swatch with a circular material chart. The chart is
// pushed forward by H R. Its grid and tracking mark are never observations.
function swatch(w){
 const a=document.createElement('canvas'),r=158;
 a.width=2*r*w;a.height=2*r;
 const g=a.getContext('2d'),frame=g.createImageData(a.width,a.height),p=frame.data;
 const bell=z=>exp(-z*z);
 for(let j=0,h=0;j<a.height;j++)for(let i=0;i<a.width;i++,h+=4){
  const u=(i+.5)/(r*w)-1,v=1-(j+.5)/r,t=u*u+v*v;
  if(t>1)continue;
  const edge=sqrt(t),a0=(1+.28*t+.36*t*t+.64*t**5),x=u*a0/w,y=v*a0;
  const inv=1/(1+x*x+y*y),rx=2*x*inv,ry=2*y*inv,rz=2*inv-1;
  const a1=rx+.3*ry-.22*rz;
  const strip=bell((a1+.49)/.13)*(.36+.64*max(0,ry+.4));
  const room=.5+.5*ry-.16*rx;
  const soft=bell((rx+.5*ry-.57)/.29)*(.82-.33*ry);
  const rim=bell((edge-.973)/.014)*(.73+.23*rx);
  const side=bell((ry+.12*rx-.83)/.048)*.32;
  const bottom=bell((ry-.24*rx+.82)/.056)*.44;
  const light=min(.98,.07+.73*strip+.37*soft+rim+side+bottom+.12*rz);
  const col=[24+76*room,12+42*room,55+119*room+28*rz];
  for(let k=0;k<3;k++)p[h+k]=max(0,min(255,col[k]*(1-light)+255*light));
  p[h+3]=255*min(1,(1-edge)*r)
 }
 g.putImageData(frame,0,0);
 return a
}
const films=[swatch(1),swatch(2)];
function material(c,cx,w,t,sign){
 const cy=88,r=70,rx=w*r;
 c.save();c.shadowColor='rgba(37,18,62,.13)';c.shadowOffsetY=6;c.shadowBlur=12;c.drawImage(films[w-1],cx-rx,cy-r,2*rx,2*r);c.restore();
 c.beginPath();c.ellipse(cx,cy,rx,r,0,0,2*PI);c.lineWidth=.9;c.strokeStyle='#442b6d';c.stroke();c.clip();
 const xy=(u,v)=>[cx+rx*(u*cos(t)-v*sin(t)),cy-r*(u*sin(t)+v*cos(t))];
 for(let k=-4;k<=4;k++){
  let q=k*.2,l=sqrt(1-q*q),colour=k===0?'rgba(255,255,255,.61)':'rgba(255,255,255,.28)';
  path(c,...xy(q,-l),...xy(q,l),colour,k? .86:1.24);path(c,...xy(-l,q),...xy(l,q),colour,k?.86:1.24)
 }
 let [x,y]=xy(.6,.2);
 circ(c,x,y,7.2,'white','#25143e',1.2);circ(c,x,y,4.2,ink);
 if(sign){
  if(w===2 && abs(t)>1e-7){
   const [tx,ty]=xy(.69,0);
   c.lineCap='round';arrow(c,cx,cy,tx,ty,'#29193c',6.9,10);
   arrow(c,cx,cy,tx,ty,'white',3.5,10)
  }
  const xx=cx+.69*rx;
  c.lineCap='round';arrow(c,cx,cy,xx,cy,'white',6.8,10);arrow(c,cx,cy,xx,cy,ink,3.1,10)
 }
}
function drawMaterial(t){
 let c=ctx(cloth,488);c.clearRect(0,0,488,176);
 c.save();material(c,78,1,0,mode==='one');c.restore();
 c.save();material(c,340,2,t,mode==='one');c.restore();
 arrow(c,159,88,188,88,mute,1.6,7)
}
// Equal-response contours of the corrected slope term. A Cartesian point
// in this panel is a pair of slopes, never a position on the patch.
const beam=document.createElement('canvas');beam.width=256;beam.height=212;
const bg=beam.getContext('2d'),image=bg.createImageData(256,212);
function response(t,z){
 const c=ctx(lobe,213.333333333),C=cos(t),S=sin(t),x0=320/3,y0=88,r=66;
 c.clearRect(0,0,214,176);
 const q0=4*(z.k*C*C+S*S),q1=2*(z.k-1)*C*S,q2=z.k*S*S+C*C;
 const arr=image.data;
 for(let y=0,off=0;y<212;y++)for(let x=0;x<256;x++,off+=4){
  const u=((x+.5)/256*640/3-x0)/r,v=(y0-(y+.5)/212*176)/r;
  const li=exp(-2*(q0*u*u+2*q1*u*v+q2*v*v));
  arr[off]=94;arr[off+1]=29;arr[off+2]=189;arr[off+3]=round(230*li)
 }
 bg.putImageData(image,0,0);c.drawImage(beam,0,0,640/3,176);
 path(c,x0-r-20,y0,x0+r+20,y0,'rgba(105,93,122,.35)',1);
 path(c,x0,y0-r-14,x0,y0+r+14,'rgba(105,93,122,.35)',1);
 for(let q of [-1,-.5,.5,1]){
  path(c,x0+r*q,y0-3,x0+r*q,y0+3,grid,1);
  path(c,x0-3,y0+r*q,x0+3,y0+r*q,grid,1)
 }
 // Q = H^(-1) R diag(1/k,1) R^T H^(-1), H = diag(2,1).
 const inv=1/sqrt(z.k);
 c.beginPath();
 for(let j=0;j<=160;j++){
   const a=j*PI/80,u=cos(a)*inv,v=sin(a),x=x0+.5*r*(C*u-S*v),y=y0-r*(S*u+C*v);
   if(j)c.lineTo(x,y);else c.moveTo(x,y)
 }
 c.strokeStyle=purple;c.lineWidth=3.5;c.stroke();
 c.save();c.beginPath();c.ellipse(x0,y0,z.sx*r,z.sy*r,0,0,PI*2);
 c.setLineDash([5,4]);c.strokeStyle='white';c.lineWidth=3.5;c.stroke();
 c.strokeStyle=ink;c.lineWidth=2.15;c.stroke();c.restore()
}
function dial(t,z){
 const c=ctx(angles,640/3),x=320/3,y=88,r=59,a=v=>[x+cos(v)*r,y-sin(v)*r];
 c.clearRect(0,0,214,176);
 for(let i=0;i<48;i++){const j=PI*i/24,rr=r-(i%12?4:9);path(c,x+rr*cos(j),y-rr*sin(j),...a(j),i%12?grid:mute,i%12?.75:1.1)}
 circ(c,x,y,r,null,grid,1.2);
 if(!z.angles) circ(c,x,y,r,null,purple,5.6);
 else for(const u of z.angles)circ(c,...a(radians(u)),6.3,purple,'white',1.3);
 c.textAlign='center';c.textBaseline='middle';c.fillStyle=mute;
 c.font='500 '+min(17.3,max(13.5,12*213.33/max(1,angles.clientWidth)))+'px Geist, Arial, sans-serif';
 for(const [s,dx,dy] of [['0°',78,0],['90°',0,-77],['180°',-83,0],['270°',0,77]])c.fillText(s,x+dx,y+dy);
 const u=x+cos(t)*(r-10),v=y-sin(t)*(r-10);
 c.lineCap='round';arrow(c,x,y,u,v,ink,2.2,7.4);circ(c,x,y,3.7,ink);
}
function render(a){
 value=a;const t=radians(a%360),z=cases[mode];
 drawMaterial(t);response(t,z);dial(t,z);
 const fits=!z.angles||z.angles.includes(a%360);
 turn.value=String(a);
 byId('readout').textContent=a+'°';
 const res=byId('result');
 res.dataset.fit=String(fits);
 res.textContent=fits?(mode==='one'?'Fits all readings':'Fits both readings'):(mode==='one'&&a===180?'Depth is reversed':'Reflection differs');
 if(mode==='one')byId('tag').textContent=a%360===0?'The two depth arrows coincide.':'Deeper side · black measured, white trial.';
 turn.setAttribute('aria-valuetext',a+' degrees. '+res.textContent);
 if(mode==='many'){
  // W(H R A) / W(A) with A = diag(1/2,1). Factoring avoids cancellation.
  const u=2.25*sin(t)**2;
  const ratio=a%180===0?0:u*(u+2)*16/9;
  byId('cost').textContent=Number(ratio.toPrecision(3))+'×'
 }
 root.dataset.case=mode;
}
function select(which,reset=true){
 stop();
 mode=which;const z=cases[mode];
 tabs.forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.case===mode)));
 const title=document.createElement('strong');title.textContent=z.title;
 byId('why').replaceChildren(title,document.createTextNode(' '+z.why));
 byId('conclusion').textContent=z.limit;
 byId('solutions').textContent=z.label;
 byId('energies').hidden=mode!=='many';
 byId('tag').textContent=mode==='one'?'Deeper side · black measured, white trial.':'The dot and grid are hidden from the instrument.';
 angles.setAttribute('aria-label',z.label+'. The pointer shows the trial turn. Purple marks all the angles that fit.');
 cloth.setAttribute('aria-label','A circle and its stretched image. The grid and dot track the material but are hidden from the instrument.'+(mode==='one'?' Both measured depth arrows point to the right.':''));
 if(reset)render(0);else render(value)
}
const media=matchMedia('(prefers-reduced-motion: reduce)');
let id=0,running=false,last=0,elapsed=0,visible=true;
const duration=2160,dwell=880,quarter=duration+dwell;
function position(){
 if(value===360)return 0;
 return (Math.floor(value/90)+Math.acos(1-2*((value%90)/90))*duration/(PI*quarter))*quarter
}
function tick(time){
 id=0;if(!running||document.hidden||!visible)return;
 const dt=last?Math.min(80,time-last):0;
 if(!last||dt>=25){
   last=time;elapsed+=dt;if(elapsed<0){id=requestAnimationFrame(tick);return;}
   if(elapsed>=4*quarter){render(360);stop();return}
   const i=Math.floor(elapsed/quarter),s=min(1,(elapsed%quarter)/duration);
   const next=90*i+round(45*(1-cos(PI*s)));
   if(value!==next)render(next)
 }
 id=requestAnimationFrame(tick)
}
function sync(){
 cancelAnimationFrame(id);last=0;id=0;
 run.textContent=running?'Pause':'Play';
 run.toggleAttribute('data-playing',running);
 run.setAttribute('aria-label',running?'Pause trial turn':'Play the trial turn');
 if(running&&!document.hidden&&visible)id=requestAnimationFrame(tick);
}
function stop(){running=false;sync()}
function play(){elapsed=position();running=true;sync()}
run.addEventListener('click',()=>running?stop():play());
for(const b of tabs){
 b.addEventListener('click',()=>select(b.dataset.case,false));
 b.addEventListener('keydown',e=>{
  const i=tabs.indexOf(b),to={Home:0,End:3,ArrowLeft:(i+3)%4,ArrowRight:(i+1)%4}[e.key];
  if(typeof to==='number'){e.preventDefault();tabs[to].focus({preventScroll:true});select(tabs[to].dataset.case,false)}
 })
}
for(const b of root.querySelectorAll('[data-angle]'))b.addEventListener('click',()=>{stop();render(+b.dataset.angle)});
turn.addEventListener('pointerdown',stop);
turn.addEventListener('input',()=>{stop();render(turn.valueAsNumber)});
turn.addEventListener('change',()=>turn.setAttribute('aria-valuetext',value+' degrees. '+byId('result').textContent));
media.addEventListener('change',e=>{if(e.matches){stop();render(0)}});
document.addEventListener('visibilitychange',sync);
if('IntersectionObserver' in window)new IntersectionObserver(x=>{visible=x[0].isIntersecting;sync()},{threshold:0}).observe(root);
if('ResizeObserver' in window)new ResizeObserver(()=>dial(radians(value%360),cases[mode])).observe(angles);
if(document.fonts)document.fonts.ready.then(()=>dial(radians(value%360),cases[mode]));
select('two');
if(root.hasAttribute('data-intro')&&!media.matches){
 elapsed=-1650;running=true;
 // Start on an exact solution and turn once. An explicit trial stops playback.
 sync()
}
})();
