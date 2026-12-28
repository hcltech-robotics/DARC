(()=>{
'use strict';
const root=document.getElementById('turn-lab');
const byId=id=>root.querySelector('#fc-'+id);
const lobe=byId('lobe'),angles=byId('angles'),turn=byId('turn'),run=byId('run');
const {sin,cos,PI,exp,sqrt,abs,max,min,round}=Math;
const radians=a=>a*PI/180, ink='#191620',purple='#5f1ebe',mute='#595464',grid='#cfccd7';
const tabs=[...root.querySelectorAll('[data-case]')];
// In a frame with initial footprint I the family of trial maps is F R(t).
// sx,sy are the measured slope radii BEFORE applying the inverse transpose
// of F, to make it easy to specify either compatible or incompatible records.
const cases={
 zero:{k:1,sx:2,sy:.5,angles:[],label:'No angle',
   title:'No turn fits.',why:'The measured reflection is too wide in one direction and too narrow in the other. Each reading could arise from a deformation with the right change in area. No single deformation explains both.',
   limit:'The two readings rule out a common explanation under this model. The test cannot tell us which assumption or measurement went wrong.'},
 two:{k:4,sx:.5,sy:1,angles:[0,180],label:'0° and 180°',
   title:'Two turns fit.',why:'The reflection distinguishes an axis, but it cannot tell its two ends apart. Turning the material halfway round exchanges the ends and preserves both readings.',
   limit:'Compare 0° with 180°. Both motions stretch each material line by the same amount, even though its ends point in opposite directions.'},
 many:{k:1,sx:1,sy:1,angles:null,label:'Every angle',
   title:'Every turn fits.',why:'Initially the footprint and the spread of slopes look the same in every direction. Their two forms are proportional. One is a scaled copy of the other, so neither can reveal a turn.',
   limit:'Compare the two starting states below. If the material was compressed equally in both directions, every turn gives the same final energy. An unequal compression can leave a range of possible energies.'},
 one:{k:4,sx:.5,sy:1,angles:[0],label:'0° only',
   title:'One turn fits.',why:'The shapes still allow a half-turn. Correctly labelled tilted views also tell us which end of the material lies deeper. Only one of the two motions puts that end on the measured side.',
   limit:'Try 180°. The two reflection contours agree, but the measured and predicted depth directions are opposite. A consistent nonzero direction also resolves the continuous ambiguity.'}
};
let mode='two',value=0,F=[1,0,0,1],safe=true;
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
// The local measurement is a model, independent of the rendering lights.
const beam=document.createElement('canvas');beam.width=256;beam.height=212;
const bg=beam.getContext('2d'),image=bg.createImageData(256,212);
// Magnify splat A in co-moving coordinates. Both contours are at one
// standard deviation. D = sigma² F Fᵀ. Every trial F R has that same D.
// The angular panel below lives in slope coordinates, not millimetres.
function footprint(sigma){
 const [a,b,d,e]=F;
 const canvas=byId('footprint'),c=ctx(canvas,640/3),x=320/3,y=88;
 c.clearRect(0,0,214,176);
 if(!safe)return;
 const u=Math.hypot(a+e,b-d),v=Math.hypot(a-e,b+d);
 const major=(u+v)/2,minor=abs(u-v)/2,r=min(44,61/major);
 const diameter=20*sigma;
 const dims=(major*diameter).toFixed(2)+' × '+(minor*diameter).toFixed(2)+' mm';
 byId('size').textContent=dims;
 canvas.setAttribute('aria-label','Selected splat A in its local tangent plane. The dashed reference circle is '+diameter.toFixed(2)+' mm across. The solid one-standard-deviation ellipse measures '+dims+'.');
 c.save();c.translate(x,y);
 c.transform(r*a,-r*d,r*b,-r*e,0,0);
 const density=c.createRadialGradient(0,0,0,0,0,3.5);
 for(let k=0;k<=28;k++)density.addColorStop(k/28,'rgba(90,33,184,'+(.64*exp(-.5*(k/8)**2))+')');
 c.fillStyle=density;c.fillRect(-3.5,-3.5,7,7);c.restore();
 path(c,x-85,y,x+85,y,'rgba(105,93,122,.38)');
 path(c,x,y-80,x,y+80,'rgba(105,93,122,.38)');
 c.beginPath();
 for(let k=0;k<=160;k++){
  const t=k*PI/80,m=r*cos(t),n=r*sin(t);
  c.lineTo(x+a*m+b*n,y-d*m-e*n)
 }
 c.strokeStyle=purple;c.lineWidth=3.6;c.stroke();
 c.save();c.setLineDash([5,4]);
 circ(c,x,y,r,null,'white',3.5);circ(c,x,y,r,null,ink,2.1);c.restore();
 circ(c,x,y,2.2,purple,'white',1)
}
function response(t,z){
 const c=ctx(lobe,640/3),C=cos(t),S=sin(t),x0=320/3,y0=88;
 c.clearRect(0,0,214,176);
 if(!safe)return;
 const [a,b,d,e]=F,J=a*e-b*d;
 const norm2=(p,q,r,s)=>{
  const T=p*p+q*q+r*r+s*s;
  return sqrt(.5*(T+sqrt(max(0,T*T-4*(p*s-q*r)**2))))
 };
 // Keep the scale fixed over the trial turn. Both traces have the same units.
 const size=max(norm2(e,-d,-b,a),norm2(e*z.sx,-d*z.sy,-b*z.sx,a*z.sy))/J;
 const r=66/size,arr=image.data;
 // Predicted inverse slope covariance F R diag(k,1) R^T F^T.
 const A=a*C+b*S,B=d*C+e*S,U=b*C-a*S,V=e*C-d*S;
 const q0=z.k*A*A+U*U,q1=z.k*A*B+U*V,q2=z.k*B*B+V*V;
 for(let y=0,off=0;y<212;y++)for(let x=0;x<256;x++,off+=4){
  const u=((x+.5)/256*640/3-x0)/r,v=(y0-(y+.5)/212*176)/r;
  const li=exp(-2*(q0*u*u+2*q1*u*v+q2*v*v));
  arr[off]=94;arr[off+1]=29;arr[off+2]=189;arr[off+3]=round(230*li)
 }
 bg.putImageData(image,0,0);c.drawImage(beam,0,0,640/3,176);
 path(c,x0-85,y0,x0+85,y0,'rgba(105,93,122,.38)');
 path(c,x0,y0-80,x0,y0+80,'rgba(105,93,122,.38)');
 // Transform a unit circle by F^(-T) R(t) diag(1/sqrt(k),1).
 function contour(cosine,sine,sx,sy){
  c.beginPath();
  for(let j=0;j<=160;j++){
   const angle=j*PI/80,p=cos(angle)*sx,q=sin(angle)*sy;
   const u=cosine*p-sine*q,v=sine*p+cosine*q;
   const x=x0+r*(e*u-d*v)/J,y=y0-r*(a*v-b*u)/J;
   if(j)c.lineTo(x,y);else c.moveTo(x,y)
  }
 }
 contour(C,S,1/sqrt(z.k),1);
 c.strokeStyle=purple;c.lineWidth=3.6;c.stroke();
 c.save();contour(1,0,z.sx,z.sy);
 c.setLineDash([5,4]);c.strokeStyle='white';c.lineWidth=3.5;c.stroke();
 c.strokeStyle=ink;c.lineWidth=2.15;c.stroke();c.restore()
}
function dial(t,z){
 const c=ctx(angles,640/3),x=320/3,y=88,r=59,a=v=>[x+cos(v)*r,y-sin(v)*r];
 c.clearRect(0,0,214,176);
 if(!safe)return;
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
// For G=F R(t) diag(x,y), W(G)=||G^T G-I||^2=(tr(G^T G)-1)^2+1-2 det(G)^2.
// The Rayleigh quotient along the turned first axis spans the interval
// between the two eigenvalues of F^T F. These are analytic extrema.
function energy(F,t,x,y){
 const [a,b,c,d]=F,T=a*a+b*b+c*c+d*d,D=(a*d-b*c)**2;
 const gap=sqrt(max(0,T*T-4*D)),scale=(1-x*x)**2+(1-y*y)**2;
 const trace=u=>y*y*T+(x*x-y*y)*u;
 const ratio=r=>max(0,((r-1)**2+1-2*D*x*x*y*y)/scale);
 const p=trace((T-gap)/2),q=trace((T+gap)/2),low=min(p,q),high=max(p,q);
 const live=trace((a*cos(t)+b*sin(t))**2+(c*cos(t)+d*sin(t))**2);
 return [ratio(live),ratio(min(high,max(low,1))),max(ratio(low),ratio(high))]
}
function energies(t){
 const [live,low,high]=energy(F,t,.5,1),[both]=energy(F,t,.5,.5);
 const fmt=x=>(x<1e-12?'0':Number(x.toPrecision(3)))+'×';
 byId('cost').textContent=fmt(live);
 byId('bounds').textContent=fmt(low)===fmt(high)?fmt(low):fmt(low)+' to '+fmt(high);
 byId('both').textContent=byId('every').textContent=fmt(both)
}
function render(a){
 value=a;const t=radians(a%360),z=cases[mode];
 response(t,z);dial(t,z);
 const fits=!z.angles||z.angles.includes(a%360);
 turn.value=String(a);
 byId('readout').textContent=a+'°';
 const res=byId('result');
 res.dataset.fit=safe?String(fits):'invalid';
 res.textContent=!safe?'Local test paused':fits?(mode==='one'?'Fits all readings':'Fits both readings'):(mode==='one'&&a===180?'Depth is reversed':'Reflection differs');
 turn.setAttribute('aria-valuetext',a+' degrees. '+res.textContent);
 if(mode==='many'&&safe)energies(t);
 root.dataset.case=mode
}
function visibleTests(){
 byId('warning').hidden=safe;
 byId('tests').hidden=!safe;
 byId('energies').hidden=!safe||mode!=='many'
}
function update(patch){
 F=patch.F;
 const [a,b,c,d]=F,T=a*a+b*b+c*c+d*d,J=a*d-b*c;
 // This cut-off protects the display at a nearly collapsed patch. It is
 // not a physical failure criterion or a tolerance in the exact theorems.
 safe=J>0&&(T-sqrt(max(0,T*T-4*J*J)))/2>.12**2;
 visibleTests();footprint(patch.sigma??.12);render(value)
}
function select(which){
 stop();mode=which;const z=cases[mode];
 tabs.forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.case===mode)));
 const title=document.createElement('strong');title.textContent=z.title;
 byId('why').replaceChildren(title,document.createTextNode(' '+z.why));
 byId('conclusion').textContent=z.limit;
 byId('solutions').textContent=z.label;
 angles.setAttribute('aria-label',z.label+'. The pointer shows the trial turn. Purple marks all the angles that fit.');
 visibleTests();render(value)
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
 b.addEventListener('click',()=>select(b.dataset.case));
 b.addEventListener('keydown',e=>{
  const i=tabs.indexOf(b),to={Home:0,End:3,ArrowLeft:(i+3)%4,ArrowRight:(i+1)%4}[e.key];
  if(typeof to==='number'){e.preventDefault();tabs[to].focus({preventScroll:true});select(tabs[to].dataset.case)}
 })
}
for(const b of root.querySelectorAll('[data-angle]'))b.addEventListener('click',()=>{stop();render(+b.dataset.angle)});
turn.addEventListener('pointerdown',stop);
turn.addEventListener('input',()=>{const a=turn.valueAsNumber;stop();render(a)});
turn.addEventListener('change',()=>turn.setAttribute('aria-valuetext',value+' degrees. '+byId('result').textContent));
media.addEventListener('change',e=>{if(e.matches){stop();render(0)}});
document.addEventListener('visibilitychange',()=>{sync()});
if('IntersectionObserver' in window)new IntersectionObserver(x=>{visible=x[0].isIntersecting;sync()},{threshold:0}).observe(root);
if('ResizeObserver' in window)new ResizeObserver(()=>dial(radians(value%360),cases[mode])).observe(angles);
if(document.fonts)document.fonts.ready.then(()=>dial(radians(value%360),cases[mode]));
select('two');
mountGel(root,update).catch(error=>{
 root.querySelector('.gel-scene').hidden=true;
 root.querySelector('.gel-legend').hidden=true;
 root.querySelector('#gel-hint').textContent='This browser could not load the 3D model. The local example below uses a fixed twofold horizontal stretch.';
 update({F:[2,0,0,1]});
 console.error(error)
});
})();
