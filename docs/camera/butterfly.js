  // Original dorsal wing texture in the material frame. Positive v runs
  // towards the tail. Both halves are painted from the same vein system.
  function monarchWing() {
    const atlas=document.createElement('canvas');
    const res=14;
    atlas.width=44*res; atlas.height=54*res;
    const g=atlas.getContext('2d',{willReadFrequently:true});
    g.scale(res,res); g.translate(0,26);
    const path=d=>new Path2D(d);
    const charcoal='#221920';
    let seed=181;
    const rand=()=>((seed=(Math.imul(1664525,seed)+1013904223)>>>0)/4294967296);
    function gradient(x,y,a,b,stops) {
      const ramp=g.createLinearGradient(x,y,a,b);
      stops.forEach((s,i)=>ramp.addColorStop(i/(stops.length-1),s));
      return ramp;
    }
    function oval(x,y,w,h,r,colour) {
      g.beginPath(); g.ellipse(x,y,w,h,r,0,2*Math.PI);
      g.fillStyle=colour; g.fill();
    }
    function row(points,radius) {
      for (const [x,y] of points) {
        const r=radius*(.73+.5*rand());
        oval(x,y,r,.76*r,rand()*2,'#fff9df');
        oval(x+r*.24,y-r*.2,.53*r,.38*r,rand(),'#fff');
      }
    }
    // Slightly darker scales run down each side of the black veins.
    function cells(dyes,shapes) {
      for (const d of shapes) {
        const cell=path(d);
        g.save(); g.clip(cell);
        g.fillStyle=dyes; g.fill(cell);
        g.strokeStyle='#9c310951'; g.lineWidth=1.2; g.stroke(cell);
        g.strokeStyle='#57210790'; g.lineWidth=.42; g.stroke(cell);
        g.restore();
      }
    }
    const hind=path('M0 -1 C11 -3 26 -2 31 2 Q34 4 33.9 7 Q34.6 8 34 10 Q34.2 11.5 33 13 Q33 15 31.4 16.5 Q31.1 18.3 29.2 19.8 Q28.3 21.6 26.1 22.3 Q24.6 24 22.4 24 Q20.4 25.5 18.1 25 Q16.1 26.2 14.2 25.6 Q11.3 26.2 9.9 24.4 C6.5 22 3.3 13 0 6Z');
    g.fillStyle=gradient(3,5,22,24,['#392119','#241519','#180f14']); g.fill(hind);
    const amber=gradient(6,0,19,22,['#bd4409','#f0750a','#ffab18','#ff9410','#f5b837']);
    cells(amber,[
      'M3 1.2 Q18 -.8 25.4 2.2 Q22 3.6 16.7 5.4 Q8 4.6 3 1.2',
      'M17.6 5.9 Q26 .8 28.7 3.6 Q32.8 7.5 29.2 7.7 L17.6 5.9',
      'M19.1 7 Q28 8 30 8.8 Q32 10.3 29.6 12.4 Q24.8 11 19.1 7',
      'M2.1 2.3 Q10 6.9 16.2 6.6 Q18 7.5 19.7 9.2 Q17.9 10.6 16.5 11.1 Q9 6.6 2.1 2.3',
      'M20.7 9.8 L29.1 13.3 Q30.1 14.8 26.5 17.5 L20.7 12.4 Q19.7 11.2 20.7 9.8',
      'M19.2 11 Q21 14.8 25.3 18.5 Q23.6 21 21.2 21 Q18.5 18.7 16.9 12.3Z',
      'M4 4.8 Q13 10 15.8 12.4 Q16.6 16.5 19.9 21.6 Q18.4 23 15.6 22.9 Q11 12 4 4.8',
      'M2.5 4.5 Q10.8 13.3 14.4 23 Q12 24.8 10.5 22.5 Q5.9 11.4 2.5 4.5',
      'M1 4 Q4.5 8.8 8.6 20.7 L2 10Z'
    ]);
    row([[31.4,4.9],[32.1,7.6],[32.3,10.5],[31.3,13.6],[29.8,16.3],[27.8,18.5],[25,20.7],[21.6,22.6],[17.7,23.7],[13.2,24.5]],.53);
    row([[32.1,5.5],[33.1,8.1],[33,11.1],[31.8,14.6],[30.2,17.1],[28.2,19.2],[25.4,21.3],[22,23.3],[18.2,24.5],[14,25.1],[11.3,24.2]],.35);
    // The forewing overlaps the leading edge of the hindwing.
    const front=path('M0 -1.1 C8.9 -11 23.6 -20.6 36.5 -24 Q44 -26 42.5 -19.2 Q42.7 -18.1 41 -15.8 Q41 -14.7 39.5 -12.8 Q39.3 -11.2 38.3 -9.8 Q38.4 -8.2 37.3 -6.2 Q37.7 -4.4 36.3 -2.9 Q36.2 1.1 30.4 1.6 C21.3 2.1 9 -.1 0 .2Z');
    g.fillStyle=gradient(17,-7,39,-18,['#321915','#221519','#140e15','#201820']); g.fill(front);
    const flame=gradient(3,-3,35,-8,['#a43809','#f06807','#ff8d08','#ffae1f','#ee750c']);
    cells(flame,[
      'M2 -.6 C10 -.6 18 1 29.3 .1 L2 -.6',
      'M2 -1.1 Q12 -2.8 19.1 -5 L32.8 -5.3 Q35.3 -3.8 32.6 -1.2 C29 .7 14 -1.5 2 -1.1',
      'M2 -1.9 Q10 -9.8 19.1 -13.6 Q23.1 -14.2 21.4 -11.1 Q20 -7 16.6 -6.1 Q10 -3.5 2 -1.9',
      'M20.1 -6.4 Q23.4 -10.8 29.9 -10.4 Q36 -11.2 34 -7 C32.9 -5.6 25 -6.9 20.1 -6.4',
      'M22.1 -11.3 Q24.5 -17 29.2 -12.9 Q30.7 -11.3 27.6 -11.6Z',
      'M26.2 -15 Q28.3 -17.8 31.1 -16.2 Q34.9 -14.2 32 -13.9 Q29.9 -13.1 26.2 -15',
      'M5.9 -6 Q15 -15 26.3 -18 Q21.9 -14.8 18 -14.5Z'
    ]);
    for(const [x,y,w,h,r] of [[23,-16,1.3,.61,-.4],[26.6,-17.5,1.35,.66,-.3],[29.6,-18.9,1.13,.6,-.16],[33.1,-20.2,.96,.66,-.3],[35.9,-17.5,1.5,1,.35],[35.7,-13.9,1.1,.93,.4]]) {
      oval(x,y,w,h,r,'#ffc260');
    }
    row([[22.2,-16.9],[25.1,-18.4],[28.5,-20],[31.2,-21.2],[34.6,-22.6],[37.6,-23.1],[39.6,-22.9]],.37);
    row([[31.4,-17.8],[33.6,-18.9],[36.8,-21.2],[39.7,-20.3],[38.6,-17.4],[37.3,-14.5],[36.4,-11.3],[35.6,-8.2],[35.2,-5],[34.1,-2.1],[31.2,.3]],.69);
    row([[40.3,-22.6],[41.5,-21.7],[41.6,-19.7],[40.8,-17.4],[39.5,-15.3],[38.5,-12.8],[37.6,-10.4],[36.7,-7.4],[36.3,-4.6],[35,-1.8],[32.8,.46],[28.7,1.1]],.36);
    const pixels=g.getImageData(0,0,atlas.width,atlas.height), values=pixels.data;
    for(let i=0;i<values.length;i+=4) {
      if(!values[i+3]) continue;
      const grain=(rand()+rand()-1)*(values[i]>130?48:21);
      values[i]+=grain; values[i+1]+=grain; values[i+2]+=grain;
    }
    g.putImageData(pixels,0,0);
    return atlas;
  }

  function renderButterfly(canvas,stretch,turn,marked,azimuth,elevation,quick=false) {
    const ctx=canvas.getContext('2d');
    const ca=Math.cos(azimuth), sa=Math.sin(azimuth);
    const se=Math.sin(elevation), ce=elevation===Math.PI/2?0:Math.cos(elevation);
    const angle=(turn===0?1:-1)*(stretch-1)*44*Math.PI/180;
    const rise=Math.sin(angle), span=Math.cos(angle);
    const scale=.625*Math.min(canvas.width/110,canvas.height/59);
    ctx.save();
    ctx.resetTransform();
    ctx.fillStyle='white'; ctx.fillRect(0,0,canvas.width,canvas.height);
    ctx.translate(canvas.width/2,canvas.height/2);
    ctx.scale(scale,scale);
    ctx.imageSmoothingEnabled=true;
    ctx.imageSmoothingQuality=quick?'medium':'high';
    const atlas=renderButterfly.atlas || (renderButterfly.atlas=monarchWing());
    // Wing and hinge rotate together. Parallel projection gives the same
    // image for both stroke directions when the observer is directly above.
    function wing(side) {
      ctx.save();
      ctx.transform(side*ca*span, side*sa*se*span-ce*rise,-sa,ca*se,side*ca,side*sa*se);
      ctx.drawImage(atlas,0,-26,44,54);
      ctx.restore();
    }
    const project=(x,y,z)=>[ca*x+sa*y,sa*se*x-ca*se*y-ce*z];
    function body() {
      ctx.save();
      ctx.rotate(Math.atan2(sa,ca*se));
      const along=Math.hypot(sa,ca*se);
      const point=(x,y,z)=> {
        const [a,b]=project(x,y,z);
        return [(a*ca*se+b*sa)/along,(-a*sa+b*ca*se)/along];
      };
      function dot(u,v,a,b,col) {
        ctx.beginPath();ctx.ellipse(u,v,a,b,0,0,Math.PI*2);
        ctx.fillStyle=col; ctx.fill();
      }
      function segment(y,z,w,len) {
        const [u,v]=point(0,y,z);
        const h=Math.hypot(len*along,w*ca*ce);
        const g=ctx.createLinearGradient(u-w,v,u+w,v);
        ['#171111','#43352e','#221b1c','#0d0d14'].forEach((s,i)=>g.addColorStop(i/3,s));
        dot(u,v,w,h,g);
      }
      ctx.lineCap='round';
      for(const side of [-1,1]) {
        ctx.beginPath(); ctx.moveTo(...point(.43*side,5.3,.3));
        ctx.bezierCurveTo(...point(1.6*side,9,1.2),...point(5.2*side,15.1,3),...point(8.3*side,17.2,3.4));
        ctx.strokeStyle='#241e21'; ctx.lineWidth=.31; ctx.stroke();
        ctx.beginPath();ctx.moveTo(...point(7.8*side,16.85,3.4));ctx.lineTo(...point(8.8*side,17.7,3.5));
        ctx.lineWidth=.66;ctx.stroke();
      }
      segment(4.4,.15,1.9,2.3);
      for(const side of [-1,1]) {
        const [u,v]=point(side*1.42,4.7,.65);
        dot(u,v,.76,1.07,'#15121a');dot(u-.18,v-.28,.29,.23,'#f0ecdb');
      }
      segment(0,.16,2.14,4.3);
      for(const side of [-1,1]) {
        for(const [x,y,r] of [[1.4,2.5,.43],[.65,2,.33],[1.56,.6,.35],[1.27,-1.4,.29],[.81,-2.3,.31]]) {
          dot(...point(x*side,y,1.65),r,r*1.36,'#fff5da');
        }
      }
      for(let i=0;i<9;i++) {
        const a=1.37-.022*i-.036*Math.max(0,i-3)**2;
        segment(-3.9-i*1.58,0,a,1.62);
        for(const side of [-1,1]) dot(...point(.82*a*side,-4-i*1.58,.75*a),.21*a,.17*a,'#b4a48e');
      }
      ctx.restore();
    }
    // At grazing angles one of the wings can cross the line of sight.
    const front=rise*ce*Math.abs(sa)>span*se?Math.sign(sa):0;
    const rear=-rise*ce*Math.abs(sa)>span*se?-Math.sign(sa):0;
    if(rear) wing(rear);
    for(const side of [-1,1]) if(side!==front && side!==rear) wing(side);
    body();
    if(front) wing(front);
    ctx.restore();
  }
