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
  brush.fill(new Path2D('M21.291 0.312622V27.6153H15.3983V16.1875H5.85539V27.6153H0V0.312622H5.85539V11.1548H15.3983V0.312622H21.291Z M24.4744 13.964C24.4744 4.75973 30.4266 0 37.2132 0C43.6025 0 48.2833 3.90109 48.9736 9.78995H43.2747C42.9121 6.94354 40.4066 5.03022 37.2132 5.03022C33.1109 5.03022 29.9523 8.11238 29.9523 13.9615C29.9523 19.8107 33.1109 22.8556 37.2132 22.8556C40.4811 22.8556 42.9842 20.9448 43.4212 18.1356H48.8669C48.395 23.9872 43.7117 27.9256 37.2157 27.9256C30.3198 27.9256 24.4744 23.1658 24.4744 13.9615V13.964Z M78.2705 5.41487H70.1902V0.384644H92.2038V5.41487H84.1234V27.6873H78.268V5.41487H78.2705Z M108.931 21.0193C108.151 25.2703 104.404 28.0025 99.564 28.0025C92.8891 28.0025 89.4548 22.7763 89.4548 17.823C89.4548 12.8697 92.4992 7.72034 99.1741 7.72034C105.849 7.72034 108.893 12.83 108.893 17.3167C108.893 18.0587 108.854 18.6419 108.816 19.0712H94.6869C95.0768 21.8407 96.8324 23.558 99.5664 23.558C101.752 23.558 103.197 22.6993 103.626 21.0218H108.936L108.931 21.0193ZM94.7614 15.6367H103.465C103.309 13.4529 101.786 11.6959 99.1716 11.6959C96.7132 11.6959 95.2283 12.9044 94.7614 15.6367Z M111.458 17.8577C111.458 12.1252 115.519 7.71533 121.607 7.71533C126.76 7.71533 130.857 10.8347 131.21 15.3984H125.744C125.431 13.6439 123.753 12.3559 121.764 12.3559C118.836 12.3559 117.12 14.6564 117.12 17.8552C117.12 21.054 118.876 23.3172 121.843 23.3172C123.835 23.3172 125.434 22.1087 125.824 20.3517H131.366C130.78 24.7193 126.723 27.9975 121.61 27.9975C115.521 27.9975 111.461 23.5902 111.461 17.8552L111.458 17.8577Z M134.267 0.352417H139.692V10.7603C140.825 8.84945 142.97 7.71783 145.704 7.71783C150.114 7.71783 153.002 10.9166 153.002 15.4406V27.6873H147.577V16.6491C147.577 14.2693 146.015 12.5545 143.752 12.5545C141.371 12.5545 139.692 14.3884 139.692 16.9221V27.6873H134.267V0.352417Z M58.2734 22.5454V0.312622H52.418V22.389C52.418 25.7814 54.2531 27.6153 57.6476 27.6153H70.158V22.5454H58.2734Z'));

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
  // Franka Emika Panda from MuJoCo Menagerie (franka_ros, Apache 2.0).
  // The packed meshes retain each link's local frame and material groups.
  const motion={"base":[775,215,-360],"links":[[0,0,333,0],[0,0,0,-1],[0,-316,0,1],[82.5,0,0,1],[-82.5,384,0,-1],[0,0,0,1],[88,0,0,1],[0,0,107,0]],"arch":[[1.200568894,-0.138414356,-0.209643932,-2.275065423,-1.112667713,2.334236687,2.508075489,-0.009310277,-0.039118992,-0.008296543,-0.042136732,-0.015921725,0.009569685,-0.000965539],[1.190948552,-0.17757319,-0.218145606,-2.316633964,-1.128552063,2.34358378,2.506395544,-0.009934873,-0.039206858,-0.008715429,-0.041006425,-0.015842646,0.009129739,-0.002408097],[1.180690213,-0.216844435,-0.227092039,-2.357090422,-1.144344342,2.352506639,2.503231804,-0.010586273,-0.039343814,-0.00918606,-0.039912565,-0.015737581,0.008721216,-0.003933128],[1.169766617,-0.256276022,-0.236535728,-2.396469322,-1.160018408,2.361036155,2.498500515,-0.011265842,-0.039526384,-0.009710696,-0.038849389,-0.015606062,0.008342521,-0.005544479],[1.158148235,-0.295910323,-0.246532687,-2.434796204,-1.175547304,2.369200768,2.49211192,-0.011976293,-0.039748315,-0.0102931,-0.037807228,-0.015447056,0.007991087,-0.007248609],[1.145802758,-0.335783718,-0.257142216,-2.472088084,-1.190902901,2.377026781,2.483970606,-0.012720562,-0.040003445,-0.010936368,-0.036777986,-0.015259192,0.007665011,-0.009050812],[1.132694747,-0.375925872,-0.268426721,-2.508353751,-1.206055446,2.384538699,2.473975948,-0.013501922,-0.040284553,-0.011643531,-0.035753469,-0.015040603,0.00736266,-0.010956061],[1.118785437,-0.416358687,-0.280451509,-2.543593924,-1.220973072,2.3917596,2.462022745,-0.014323712,-0.04058325,-0.012417387,-0.034725658,-0.014788912,0.007082805,-0.012968527],[1.104032812,-0.457094919,-0.2932846,-2.57780128,-1.235621276,2.398711515,2.448002116,-0.015189033,-0.040889589,-0.013260559,-0.033686483,-0.014501239,0.006824567,-0.015091327],[1.088392005,-0.498136461,-0.306996503,-2.610960373,-1.249962433,2.40541576,2.431802766,-0.016100449,-0.041191718,-0.014175361,-0.032627754,-0.014174216,0.006587404,-0.017326101],[1.071816034,-0.539472255,-0.321659845,-2.643047469,-1.263955333,2.411893245,2.413312703,-0.017059504,-0.041475548,-0.01516373,-0.031541067,-0.013804069,0.006371008,-0.019672507],[1.054257146,-0.581075918,-0.337348958,-2.674030295,-1.27755485,2.418164613,2.392421525,-0.018066114,-0.041724463,-0.016227084,-0.030417744,-0.01338676,0.006175124,-0.022127595],[1.035668724,-0.62290309,-0.354139204,-2.703867751,-1.290711744,2.424250199,2.369023368,-0.019117971,-0.041919103,-0.01736601,-0.029248805,-0.012918124,0.005999358,-0.024685117],[1.016007899,-0.664888645,-0.372105971,-2.732509608,-1.303372632,2.430169753,2.343020585,-0.020209742,-0.042037306,-0.018579913,-0.028024973,-0.01239409,0.005842867,-0.027334758],[0.995239,-0.706943954,-0.39132326,-2.759896229,-1.315480214,2.435941813,2.314328204,-0.021332232,-0.042054266,-0.019866503,-0.026736735,-0.011810928,0.005704014,-0.030061346],[0.973337833,-0.748954438,-0.411861658,-2.785958404,-1.326973745,2.441582721,2.282879167,-0.022471525,-0.041943009,-0.021221137,-0.025374476,-0.011165538,0.005579976,-0.032844112],[0.950296835,-0.790777809,-0.433785623,-2.810617342,-1.337789827,2.447105239,2.248630245,-0.023608161,-0.041675264,-0.022636041,-0.023928698,-0.01045576,0.005466359,-0.035656083],[0.926130937,-0.832243402,-0.457149892,-2.83378494,-1.347863502,2.452516823,2.211568439,-0.02471652,-0.041222828,-0.024099404,-0.02239034,-0.009680692,0.005356893,-0.038463739],[0.900883905,-0.873153146,-0.481995006,-2.855364434,-1.357129667,2.45781764,2.171717537,-0.025764551,-0.040559436,-0.025594492,-0.020751219,-0.008840989,0.005243269,-0.041227082],[0.874634687,-0.913284641,-0.508341958,-2.875251543,-1.365524754,2.462998552,2.12914434,-0.026714028,-0.039663145,-0.027098824,-0.019004591,-0.007939107,0.005115218,-0.043900229],[0.847503136,-0.952396791,-0.536186226,-2.893336219,-1.372988615,2.468039323,2.083963925,-0.027521644,-0.038518919,-0.028583873,-0.017145769,-0.00697943,0.004960909,-0.046432839],[0.819654295,-0.990238203,-0.565491635,-2.909505095,-1.379466507,2.472907366,2.036343214,-0.02814057,-0.037121865,-0.030014713,-0.015172986,-0.005968434,0.004767585,-0.048771793],[0.791300277,-1.026558214,-0.596184715,-2.923644648,-1.384911027,2.477557373,1.986502061,-0.028524652,-0.035477891,-0.031352741,-0.013087573,-0.004914068,0.004522899,-0.05086558],[0.76269885,-1.061119989,-0.628150475,-2.935645047,-1.389283842,2.481932102,1.93471117,-0.028627156,-0.033611932,-0.032550845,-0.010896576,-0.003827298,0.004215029,-0.052662019],[0.734148058,-1.093714624,-0.661230537,-2.945404506,-1.392557093,2.48596437,1.88128639,-0.028423382,-0.031543609,-0.033581346,-0.008605696,-0.002714939,0.003837975,-0.054133356]],"trough":[[0.397089416,0.661972524,0.338898154,-1.056095561,0.378831795,1.050163613,1.605456043,-0.022768703,-0.04302099,-0.005692455,-0.066278564,-0.002541337,0.012141666,-0.030458498],[0.375028231,0.621034191,0.333146634,-1.11847497,0.375925727,1.060711284,1.575605251,-0.021398212,-0.038990361,-0.005820554,-0.058738417,-0.003270996,0.009066064,-0.02929728],[0.354203903,0.58372243,0.327237106,-1.174088718,0.372289404,1.068520518,1.546753094,-0.020294987,-0.035767847,-0.006008471,-0.05274724,-0.004001848,0.006664793,-0.02846123],[0.334367765,0.549289308,0.321115387,-1.22437399,0.367920677,1.074219954,1.518598881,-0.019403239,-0.033172902,-0.006239301,-0.04796968,-0.004736762,0.004800775,-0.027876912],[0.315351264,0.517246387,0.314751532,-1.270285822,0.362813634,1.078241133,1.49094739,-0.018649975,-0.030968676,-0.006491046,-0.04396535,-0.005478413,0.003293951,-0.027448232],[0.297032491,0.487257232,0.30812956,-1.312496112,0.35696185,1.080899753,1.463664831,-0.018002682,-0.02904862,-0.006753995,-0.040535285,-0.006226066,0.002062817,-0.027132312],[0.279318663,0.459081043,0.301242248,-1.351497926,0.35036005,1.082438157,1.436655858,-0.017437101,-0.027332877,-0.007020826,-0.037529821,-0.006978077,0.001045854,-0.026897116],[0.262136219,0.43254047,0.294088186,-1.387665005,0.343005053,1.083049479,1.409850511,-0.016937732,-0.02577016,-0.007286825,-0.03485211,-0.007732016,0.000202946,-0.026722183],[0.245424853,0.407502016,0.286670017,-1.421287957,0.334896317,1.082892246,1.383196302,-0.016493402,-0.024323562,-0.007548569,-0.032431832,-0.008485058,-0.000495371,-0.026592822],[0.229133773,0.383863471,0.278993282,-1.452597437,0.326036263,1.082099667,1.356653189,-0.016096,-0.022966586,-0.007803609,-0.03021786,-0.009234124,-0.001070897,-0.026498494],[0.213219263,0.361545524,0.271065634,-1.481779602,0.316430457,1.080785773,1.330190252,-0.015739367,-0.02167957,-0.008050143,-0.028171664,-0.009976023,-0.001540457,-0.02643135],[0.197643066,0.340485964,0.262896269,-1.508986789,0.306087693,1.079049615,1.303783423,-0.01541865,-0.020447655,-0.008286856,-0.026263541,-0.010707492,-0.001917432,-0.026385401],[0.182371272,0.320635573,0.254495515,-1.534345094,0.295019999,1.076978214,1.277413912,-0.015130005,-0.01925966,-0.00851279,-0.024470647,-0.011425386,-0.002212491,-0.026356064],[0.167373537,0.30195513,0.245874524,-1.557959899,0.283242598,1.074648693,1.251067082,-0.014869916,-0.018106207,-0.008727217,-0.022773202,-0.012126251,-0.00243537,-0.026339366],[0.152622537,0.284413197,0.237045028,-1.579919975,0.270773829,1.072129836,1.224731639,-0.014636535,-0.01698264,-0.008929801,-0.02116119,-0.012808122,-0.002591162,-0.026333289]],"bend":[[0.397089416,0.661972524,0.338898154,-1.056095561,0.378831795,1.050163613,1.605456043,0.002210279,-0.074414602,-0.004943299,-0.100705961,-0.021700104,0.068732494,-0.024696944],[0.401426023,0.591252797,0.333055774,-1.150156758,0.358646429,1.116507098,1.583639104,0.006436253,-0.067312228,-0.006791548,-0.087976388,-0.018823723,0.064165832,-0.019135624],[0.409908559,0.526773312,0.325214885,-1.233168248,0.340878159,1.178917991,1.566787412,0.010502139,-0.06193412,-0.008940315,-0.078606548,-0.016865911,0.06086731,-0.014766452],[0.422385359,0.46698075,0.315129879,-1.308199083,0.324638633,1.238564015,1.553835144,0.014433203,-0.057767434,-0.011224875,-0.071724396,-0.015736021,0.058535678,-0.011210448],[0.438726101,0.411045187,0.302795261,-1.377086663,0.309171064,1.296186535,1.544254314,0.018217675,-0.054180519,-0.013419057,-0.066251113,-0.015311291,0.05679561,-0.007991049],[0.458748025,0.358500787,0.288358547,-1.441036867,0.293804217,1.352302418,1.53780083,0.021784095,-0.050950382,-0.015412891,-0.061784505,-0.015522064,0.055497094,-0.0049283],[0.482197729,0.309075087,0.2720614,-1.500891608,0.27793836,1.407286383,1.534384988,0.02506083,-0.047928256,-0.017130963,-0.058025703,-0.016298566,0.054515561,-0.001903733],[0.508752791,0.262597967,0.254199228,-1.557264396,0.261040517,1.4614086,1.533998433,0.027986885,-0.045045051,-0.018541214,-0.05479527,-0.017574773,0.05375921,0.001136042],[0.538042206,0.218950275,0.235080491,-1.610615433,0.242643987,1.514853152,1.536669504,0.030525059,-0.042265973,-0.01964691,-0.051964694,-0.019285462,0.053147903,0.004213115],[0.569668927,0.178036168,0.214997245,-1.661296376,0.222344715,1.567729419,1.542438358,0.032661284,-0.039576458,-0.020477099,-0.049441895,-0.021370784,0.052611632,0.007331274],[0.603232589,0.139769599,0.194203188,-1.709578485,0.199794806,1.620080758,1.551344561,0.034400955,-0.036970225,-0.021076602,-0.047156882,-0.023778946,0.052088387,0.010486961],[0.638343395,0.104069207,0.172905318,-1.75567111,0.174693127,1.671892432,1.56342321,0.0357583,-0.034443525,-0.021492274,-0.045054778,-0.026468197,0.051523859,0.013675439],[0.674628236,0.070857337,0.151264988,-1.799734082,0.146775648,1.723098945,1.578705169,0.036752784,-0.031992462,-0.021768903,-0.043090797,-0.02940574,0.050870736,0.016893106],[0.711733011,0.040060715,0.129402798,-1.841886118,0.115807443,1.773590749,1.597218489,0.03739941,-0.029612102,-0.021939673,-0.041227058,-0.032565894,0.050088149,0.020137975],[0.749313604,0.011611549,0.107414514,-1.882210555,0.081576946,1.823220429,1.618989639,0.037705677,-0.027296493,-0.022023825,-0.039430389,-0.03592679,0.049141122,0.023408403],[0.787031342,-0.014551623,0.085381635,-1.920759307,0.043894262,1.871808403,1.644042679,0.037672874,-0.025038941,-0.022028515,-0.037670954,-0.039466492,0.048000324,0.026700983],[0.824543771,-0.038483263,0.063386566,-1.957555812,0.002592824,1.919148679,1.672396633,0.037293327,-0.022832178,-0.021945959,-0.035921568,-0.043159611,0.046642333,0.030008648],[0.861498411,-0.060230327,0.041524946,-1.992597574,-0.042465373,1.965015057,1.704060783,0.036555024,-0.020668459,-0.021757718,-0.034157577,-0.046973968,0.045050305,0.033318737],[0.897530155,-0.079831801,0.019914935,-2.025858864,-0.091381813,2.009168186,1.739028478,0.03544573,-0.0185396,-0.021438062,-0.032357278,-0.050868426,0.043214967,0.036611939],[0.932264534,-0.097318318,-0.001298574,-2.057294042,-0.144212038,2.051363631,1.777270418,0.033960424,-0.016437114,-0.020960595,-0.030502712,-0.054792322,0.041135548,0.039862412],[0.965328703,-0.112712017,-0.021946768,-2.086841793,-0.200956639,2.091360628,1.818728744,0.032108217,-0.01435259,-0.020304669,-0.02858066,-0.058686768,0.038820165,0.043039209],[0.996370276,-0.126026951,-0.041847302,-2.114430332,-0.261554763,2.128930667,1.863313352,0.029923935,-0.012278424,-0.019466913,-0.02658352,-0.062488785,0.036284897,0.046109556],[1.025087382,-0.137270387,-0.060826284,-2.139983319,-0.325882673,2.163864344,1.910902001,0.02747208,-0.010208828,-0.018466228,-0.02450984,-0.066136193,0.033551395,0.04904234],[1.051257582,-0.146445174,-0.078740749,-2.163426065,-0.393756919,2.195975141,1.961343449,0.024849664,-0.008140932,-0.017348518,-0.02236432,-0.069572908,0.030642947,0.051811373],[1.074773428,-0.153553122,-0.095509859,-2.184691481,-0.464942895,2.225098653,2.014463639,0.022187404,-0.006075647,-0.016190427,-0.020157364,-0.072752841,0.027579743,0.05439708],[1.095669593,-0.15859899,-0.111140748,-2.203725532,-0.539164642,2.251087544,2.070071423,0.019636755,-0.004017928,-0.015089769,-0.017904622,-0.075638899,0.024375291,0.056784229],[1.114137801,-0.16159435,-0.125745585,-2.220492364,-0.616112043,2.273803972,2.127960761,0.017358695,-0.001976323,-0.014157674,-0.015626795,-0.07819901,0.02103505,0.05895737],[1.130528301,-0.162560644,-0.13954864,-2.234979456,-0.695442587,2.293112371,2.187907413,0.015504587,3.8259e-05,-0.013503214,-0.01334997,-0.080398898,0.017558989,0.060894262],[1.145328599,-0.161530676,-0.152874562,-2.247203238,-0.77677538,2.308876838,2.249659091,0.014195352,0.00201431,-0.013216401,-0.011105949,-0.082195406,0.013947591,0.062560571],[1.159124429,-0.158548154,-0.166122755,-2.257214711,-0.859680827,2.320965768,2.312922573,0.013502387,0.003941972,-0.013353528,-0.008931999,-0.083534197,0.010210837,0.063908934],[1.172543087,-0.153665004,-0.179727867,-2.265103705,-0.943671141,2.329264767,2.377352907,0.013438561,0.00581482,-0.013929402,-0.006867457,-0.084355091,0.006372848,0.064885141],[1.186187001,-0.146936477,-0.194112924,-2.270999478,-1.02819875,2.333695661,2.442551193,0.013931085,0.007633779,-0.014899373,-0.004952473,-0.084599206,0.00248745,0.06543636],[1.200568894,-0.138414356,-0.209643932,-2.275065423,-1.112667713,2.334236687,2.508075489,0.014914519,0.009402009,-0.016221302,-0.003207803,-0.084237801,-0.001406888,0.065537163]]};
  const mm=3.5; // millimetres per display unit
  const jaw=6;  // each finger opens 6 mm around a 12 mm lug
  const finishPanda=[[233,236,241,35],[198,205,214,41],[21,25,33,31],
                     [84,215,159,48],[76,186,225,46]];
  let meshes;
  function unpackPanda(bytes) {
    const data=new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength);
    let offset=0;
    return Array.from({length:11},()=>{
      const count=data.getUint32(offset,true), faces=data.getUint32(offset+4,true);
      offset+=8;
      const points=new Float32Array(7*count);
      for(let i=0;i<points.length;i+=7,offset+=10) {
        for(let j=0;j<3;j++) {
          points[i+j]=data.getInt16(offset+2*j,true)*.02;
          points[i+3+j]=data.getInt8(offset+6+j)/127;
        }
        points[i+6]=data.getUint8(offset+9);
      }
      const index=new Uint16Array(faces*3);
      for(let i=0;i<index.length;i++,offset+=2) index[i]=data.getUint16(offset,true);
      return {points,index,projected:Array.from({length:count},()=>[0,0,0,0,0,0])};
    });
  }

  // Interpolate joint angles, then compose the actual rigid link transforms.
  // Every keyframe stores seven angles followed by their interval tangents.
  function pandaPose(side,angle,direction,feed) {
    // The bend runs from trough through flat to arch. Its endpoints
    // are the first poses of the two straight feed paths.
    const bending=angle<bend;
    const path=bending?motion.bend:direction>0?motion.arch:motion.trough;
    const fraction=bending?(1+direction*angle/bend)/2:feed/(direction>0?fullFeed:firstContact);
    const step=fraction*(path.length-1);
    const i=min(path.length-2,Math.floor(step)), t=step-i, u=1-t;
    const a=path[i], b=path[i+1];
    const q=a.slice(0,7).map((v,j)=>u*u*((1+2*t)*v+t*a[j+7])+t*t*((1+2*u)*b[j]-u*b[j+7]));
    if(side<0) {
      for(let j=0;j<7;j+=2) q[j]=-q[j];
      q[6]+=PI/2; // flange-to-hand rotation is -pi/4 on both arms
    }
    q.push(-PI/4);
    const [bx,by,bz]=motion.base;
    let frame=[mul(X,-side),mul(Y,-side),Z,[side*bx,by,bz]];
    const frames=[frame];
    function local(x,y,z) {
      return add(frame[3],add(mul(frame[0],x),add(mul(frame[1],y),mul(frame[2],z))));
    }
    for(const [j,[x,y,z,turn]] of motion.links.entries()) {
      const [ex,ey,ez]=frame, c=cos(q[j]), s=sin(q[j]);
      const v=turn?mul(ez,turn):ey, w=turn?mul(ey,-turn):ez;
      frame=[add(mul(ex,c),mul(v,s)),sub(mul(v,c),mul(ex,s)),w,local(x,y,z)];
      frames.push(frame);
    }
    for(const f of [1,-1]) frames.push([mul(frame[0],f),mul(frame[1],f),frame[2],local(0,f*jaw,58.4)]);
    return frames;
  }

  function drawLink({points,index,projected},[u,v,w,o]) {
    for(let j=0,i=0;j<points.length;j+=7,i++) {
      const a=points[j],b=points[j+1],d=points[j+2];
      const x=(o[0]+a*u[0]+b*v[0]+d*w[0])/mm;
      const y=(o[1]+a*u[1]+b*v[1]+d*w[1])/mm;
      const z=(o[2]+a*u[2]+b*v[2]+d*w[2])/mm;
      const p=points[j+3],r=points[j+4],s=points[j+5];
      const nx=p*u[0]+r*v[0]+s*w[0], ny=p*u[1]+r*v[1]+s*w[1], nz=p*u[2]+r*v[2]+s*w[2];
      const m=finishPanda[points[j+6]], eye=max(0,nz*S-ny*C);
      const rim=max(0,.8*nx+.32*ny+.5*nz), key=max(0,-.47*nx-.48*ny+.74*nz);
      const light=(.46+.10*nz+.43*key+.19*rim)*min(1,.70+.012*(z-motion.base[2]/mm));
      const rx=2*eye*nx, ry=2*eye*ny+C, rz=2*eye*nz-S;
      const shine=m[3]*(.76*exp(-((rx+.5)**2)*13)+.63*exp(-((ry+.21)**2)*24)
                        +.77*exp(-((rx-.76)**2)*34)+.69*(1-eye)**4)*(.75+.25*rz);
      // A warm fill on the inward faces of the grippers, cool skylight in shadow.
      const warm=max(0,1-abs(abs(x)-span)/65-abs(z)/88)*max(0,-nx*Math.sign(x)-.6*nz);
      const cool=1-light;
      const pt=projected[i];
      pt[0]=W/2+scale*x; pt[1]=cy-scale*(S*y+C*z); pt[2]=-C*y+S*z;
      pt[3]=m[0]*light+shine+34*warm;
      pt[4]=m[1]*light+shine+12*warm+6*cool;
      pt[5]=m[2]*light+shine+18*cool;
    }
    for(let i=0;i<index.length;i+=3) {
      const a=projected[index[i]], p=projected[index[i+1]], q=projected[index[i+2]];
      if ((p[0]-a[0])*(q[1]-a[1])<(p[1]-a[1])*(q[0]-a[0])) triangle(a,p,q);
    }
  }

  // The hands pinch small tabs fixed to the trailing edge clamps. Each tab's
  // long axis follows the surface normal, so the flange offset changes sign in x.
  function robot(side,angle,direction,feed,reveal) {
    const frames=pandaPose(side,angle,direction,feed);
    const [x,y,z]=mul(frames[0][3],1/mm);
    const plate=x+12*side;
    footing(plate,y,39,33,reveal);
    // Project the moving elbow and wrist onto the bench. Higher links
    // cast softer shadows further from the key light.
    for(const i of [4,6,8]) {
      const [px,py,pz]=mul(frames[i][3],1/mm), h=pz-floor;
      const radius=42+.36*h;
      shadow(px+.16*h,py+.12*h,floor,radius,radius,.07*reveal);
    }
    box([plate,y,z-3.5],X,Y,Z,39,33,2,carbon);
    box([plate,y,z-.75],X,Y,Z,39,33,.75,alloy);
    for(const dx of [-34,34]) for (const dy of [-28,28]) screw([plate+dx,y+dy,z],Z,1.8);
    const tangent=[side*cos(angle),0,-direction*sin(angle)];
    const normal=[side*direction*sin(angle),0,cos(angle)];
    const edge=[side*L*sinc(angle),feed-60,0];
    const pt=(a,h)=>add(edge,add(mul(tangent,a/mm),mul(normal,h/mm)));
    const clamp=(a,h,l,r,t,m)=>box(pt(a,h),tangent,Y,normal,l/mm,r/mm,t/mm,m);
    clamp(1,5,23,39,5,graphite);
    clamp(1,-9,23,39,5,carbon);
    clamp(12,-2,12,39,4,steel);
    clamp(10,26,12,jaw,16,alloy);
    for(const sign of [-1,1]) screw(add(pt(-10,10),mul(Y,sign*8)),normal,1.25);
    for(let j=0;j<frames.length;j++) drawLink(meshes[j],frames[j]);
    return frames[8][3][0];
  }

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
