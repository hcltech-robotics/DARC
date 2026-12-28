// Calibrated side-plane records for DARCIV.Continuum.Optima.costs.
// Only record() receives the generating angle. solve() uses the observations.
(() => {
'use strict';
const root=document.getElementById('iv-camera');
const $=id=>document.getElementById('iv-'+id), pi=Math.PI, rad=pi/180, C=Math.cos, S=Math.sin;
const ink='#1c1b23',muted='#686575',rule='#d7d5df',p='#5f1ebe',faint='#efe9fa';
const wrap=x=>{const a=((x%(2*pi))+2*pi)%(2*pi);return 2*pi-a<1e-12?0:a;};
const cost=x=>(1+2.25*S(x)**2)**2-1;
const planeCoefficients=a=>[.30*(C(a)+S(a)),-.60*C(a)+.15*S(a)];
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1];
function record(theta,phi,s,n){
  return Array.from({length:n},(_,i)=>{
    const angle=phi+i*pi/2,ab=planeCoefficients(angle);
    const t=s*s,z=s*dot(ab,[C(theta),S(theta)]);
    return {angle,ab,z,t};
  });
}
function solve(rows){
  if(!rows.length) return null;
  const [a,b]=rows[0].ab,u=rows[0].z/Math.sqrt(rows[0].t);
  if(rows.length===1){
    const phase=Math.atan2(b,a), ratio=u/Math.hypot(a,b);
    if(Math.abs(ratio)>1+1e-11) return [];
    if(Math.abs(1-Math.abs(ratio))<1e-12) return [wrap(phase+(ratio<0?pi:0))];
    const d=Math.acos(Math.max(-1,Math.min(1,ratio)));
    return [wrap(phase-d),wrap(phase+d)].sort((x,y)=>x-y);
  }
  const [h,k]=rows[1].ab,v=rows[1].z/Math.sqrt(rows[1].t),det=a*k-h*b;
  if(Math.abs(det)<1e-12) throw Error('Directions must be independent');
  return [wrap(Math.atan2((a*v-h*u)/det,(k*u-b*v)/det))];
}
const w=(x,n=2)=>(Math.abs(x)<.5*10**(-n)?0:x).toFixed(n);
const deg=x=>(+(w(wrap(x)/rad,1))%360)+'°';
const line=(x,y,x2,y2,colour,width=1,dash='')=>'<line x1="'+x+'" y1="'+y+'" x2="'+x2+'" y2="'+y2+'" stroke="'+colour+'" stroke-width="'+width+'" '+(dash?'stroke-dasharray="'+dash+'"':'')+'/>';
const txt=(x,y,s,align='middle',colour=muted,size=13)=>'<text x="'+x+'" y="'+y+'" text-anchor="'+align+'" style="fill:'+colour+';font-size:'+size+'px">'+s+'</text>';
const point=(x,y,c,r=5)=>'<circle cx="'+x+'" cy="'+y+'" r="'+r+'" fill="'+c+'" stroke="#fff" stroke-width="1.7"/>';
function frame(rows){
  const x=133,y=105;
  let h='<ellipse cx="133" cy="105" rx="102" ry="51" fill="#f5f5f9" stroke="'+ink+'" stroke-width="1.6"/>';
  h+=line(12,y,252,y,rule)+line(x,17,x,192,rule)+txt(255,110,'x','start')+txt(139,17,'y','start');
  rows.forEach(({angle},i)=>{
    const vx=C(angle),vy=-S(angle),L=83+26*vx*vx;
    h+=line(x-L*vx,y-L*vy,x+L*vx,y+L*vy,i?ink:p,2.4,i?'5 3':'');
    const radius=102/Math.sqrt(vx*vx+4*vy*vy);
    for(let sign of [-1,1]) h+=point(x+sign*radius*vx,y+sign*radius*vy,i?ink:p,3.6);
  });
  h+=point(x,y,ink,3.5);
  return h;
}
function ring(rows,sol){
  const x=133,y=105,R=79;
  let h=line(49,y,217,y,rule)+line(x,20,x,190,rule);
  h+='<circle cx="133" cy="105" r="79" stroke="'+(sol?muted:p)+'" fill="none" stroke-width="'+(sol?1.4:3)+'"/>';
  h+=txt(231,y+4,'0°')+txt(133,15,'90°')+txt(31,y+4,'180°')+txt(133,204,'270°');
  rows.forEach(({ab,z,t},i)=>{
    const m=Math.hypot(...ab),k=z/Math.sqrt(t)/m,nx=ab[0]/m,ny=-ab[1]/m;
    const offset=Math.sqrt(Math.max(0,1-k*k))+.08;
    h+=line(x+R*(k*nx+offset*ny),y+R*(k*ny-offset*nx),
            x+R*(k*nx-offset*ny),y+R*(k*ny+offset*nx),i?ink:p,1.9,i?'5 3':'');
  });
  if(sol) sol.forEach(t=>{h+=point(x+R*C(t),y-R*S(t),p,5.7);});
  return h;
}
function graph(sol){
  const X=t=>43+t/(2*pi)*312,Y=v=>174-v/10*149;
  let h='<rect x="43" y="'+Y(4)+'" width="312" height="'+(Y(0)-Y(4))+'" fill="'+faint+'"/>';
  for(const y of [0,4,153/16]){
    h+=line(43,Y(y),355,Y(y),y===4?muted:rule,1,y===4?'4 4':'');
    h+=txt(36,Y(y)+4,y===153/16?'9.56':y,'end',muted,12);
  }
  for(let i=0;i<=4;i++){
    const x=X(i*pi/2);
    h+=line(x,25,x,174,rule,.9)+txt(x,195,i*90+'°','middle',muted,12);
  }
  let path='';
  for(let i=0;i<=480;i++){
    const a=2*pi*i/480;
    path+=(i?'L':'M')+X(a)+' '+Y(cost(a))+' ';
  }
  h+='<path d="'+path+'" fill="none" stroke="'+(sol?ink:p)+'" stroke-width="2.1"/>';
  if(sol) for(const theta of sol){
    const x=X(theta),y=Y(cost(theta));
    h+=line(x,174,x,y,p,1.3,'3 3')+point(x,y,p,5.8);
  }
  return h;
}
let stage=1;
function redraw(){
  const theta=+$('turn').value*rad,f=+$('side').value*rad,s=+$('normal').value;
  const rows=record(theta,f,s,stage),sol=solve(rows),values=sol?sol.map(cost):[];
  const count=values.length,low=Math.min(...values),high=Math.max(...values);
  const unique=count===1, equal=count===2 && high-low<1e-9;
  root.querySelectorAll('[data-iv-stage]').forEach(b=>b.setAttribute('aria-pressed',String(+b.dataset.ivStage===stage)));
  $('turnOut').textContent=$('turn').value+'°';
  $('sideOut').textContent=$('side').value+'°';
  $('normalOut').textContent=w(s);
  $('plane').innerHTML=frame(rows);
  $('angles').innerHTML=ring(rows,sol);
  $('energy').innerHTML=graph(sol);
  $('planeNote').textContent=stage===0?'The front ellipse is identical at every angle.':stage===1?
    'Cross term z = '+w(rows[0].z,3)+'. Normal variance t = '+w(rows[0].t,3)+'.':
    'Cross terms '+w(rows[0].z,3)+' and '+w(rows[1].z,3)+'. Normal variance '+w(rows[0].t,3)+'.';
  $('angleNote').textContent=stage===0?'Every point on the circle is compatible.':stage===1?
    (unique?'The measured line touches the circle once.':'The measured line meets the circle twice.'):'The two measured lines meet at a single angle.';
  $('energyNote').textContent='The shaded band marks W ≤ 4. '+(stage===0?'The entire curve is possible.':unique?'One point remains.':equal?'Both points lie at the same height.':'The two heights represent possible energies.');
  $('possible').textContent=sol?sol.map(deg).join(' and '):'A full circle';
  $('amount').textContent=stage===0?'0 to 9.5625':equal?'Both '+w(low,3):values.map(v=>w(v,3)).join(' and ');
  $('verdict').textContent=stage===0?'Undetermined':high<=4?'Yes':low>4?'No':'Undetermined';
  $('explain').textContent=stage===0?'The front fixes the shape of the footprint. It leaves the rotation and normal stretch free, and allows energies on both sides of the limit.':
    stage===2?'Two independent side measurements fix the sine and cosine of the rotation. They determine the motion and the energy.':
    unique?'At this orientation the measurement is an extreme value. The line touches the circle at just one point. A single detector achieves this only for particular motions.':
    equal?'Both rotations give the same energy. The mechanical question is settled, although the signed motion is still ambiguous.':
    low<=4&&high>4?'These rotations agree with every reading so far. Only one passes the energy test. Turn the side plane to 135° or add the perpendicular side view.':
    'The possible energies differ, but both give the same answer at the limit of four. A more precise question could still require another view.';
}
function setScene(n,a,b){
 stage=n;$('turn').value=a;$('side').value=b;$('normal').value=1.25;redraw();
}
root.querySelectorAll('[data-iv-stage]').forEach(b=>b.addEventListener('click',()=>{stage=+b.dataset.ivStage;redraw()}));
for(const id of ['turn','side','normal']) $(id).addEventListener('input',redraw);
$('cheap').onclick=()=>setScene(1,20,135);
$('split').onclick=()=>setScene(1,20,60);
$('full').onclick=()=>setScene(2,20,60);
$('tangent').onclick=()=>setScene(1,90,135);
redraw();
})();
