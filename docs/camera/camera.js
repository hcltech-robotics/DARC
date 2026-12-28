  // Orthographic camera model. Local z follows the optical axis. Axial
  // sections are painted back to front, including the raised lens rings.
  function drawCamera(ctx,x,y,dx,dy,depth,size) {
    const planar=Math.hypot(dx,dy), length=Math.hypot(planar,depth)||1;
    const d=depth/length, p=planar/length, tilt=Math.abs(d), tau=2*Math.PI;
    const c=Math.cos(.39), s=Math.sin(.39), back=d<0;
    ctx.save();
    ctx.translate(x,y);
    ctx.rotate(planar?Math.atan2(-dx,dy):0);
    ctx.scale(size,size);
    ctx.lineJoin='round';
    function grad(a,b,colours) {
      const g=ctx.createLinearGradient(a,0,b,0);
      colours.forEach((col,i)=>g.addColorStop(i/(colours.length-1),col));
      return g;
    }
    function finish(fill,stroke,width=.012) {
      ctx.fillStyle=fill; ctx.fill();
      if (stroke) {ctx.strokeStyle=stroke;ctx.lineWidth=width;ctx.stroke();}
    }
    function rect(u,v,w,h,r,fill,stroke) {
      ctx.beginPath();ctx.roundRect(u,v,w,h,r);finish(fill,stroke);
    }
    function disc(u,v,r,fill,stroke) {
      ctx.beginPath();ctx.arc(u,v,r,0,tau);finish(fill,stroke);
    }
    function end(z,paint) {
      if (tilt<.01) return;
      ctx.save();
      ctx.transform(c,s*tilt,-s,c*tilt,0,p*z);
      paint();
      ctx.restore();
    }
    const jet='#0e1118', rim='#c5cbd3', violet='#692ec2';
    const metal=grad(-.5,.5,['#8a93a1','#c6ccd3','#ebeff4','#b3bac2']);
    const dark=grad(-.5,.5,['#4b4f5b','#292e37','#171922']);
    function fasteners() {
      for (const u of [-.404,.404]) for(const v of [-.332,.332]) {
        disc(u,v,.043,jet,rim);
        disc(u-.005,v-.005,.022,'#8d98a5');
      }
    }
    function rearPanel() {
      rect(-.5,-.425,1,.85,.077,metal,'#444b56');
      rect(-.461,-.386,.922,.772,.055,dark,jet);
      fasteners();
      // Locking power connector, network jack, link lights.
      disc(-.234,0,.158,jet,rim);
      disc(-.234,0,.119,'#202128','#777f8b');
      for(const i of [-1,1]) for(const j of [-1,1])
        disc(-.234+i*.046,j*.046,.019,'#f2c780');
      rect(.013,-.176,.374,.352,.026,metal,jet);
      rect(.047,-.137,.306,.214,.015,jet);
      rect(.126,.048,.148,.082,.006,jet);
      for(let j=0;j<7;j++) rect(.074+.039*j,-.124,.017,.066,0,'#d8bb79');
      rect(.015,.211,.091,.038,.013,'#49ebed');
      rect(.133,.211,.06,.038,.013,'#88929c');
    }
    function housing() {
      // Project a chamfered, rectangular aluminium extrusion. Draw only
      // the facets facing the observer, from the rear rim to the mount.
      const profile=[[-.43,-.425],[.43,-.425],[.5,-.355],[.5,.355],
                     [.43,.425],[-.43,.425],[-.5,.355],[-.5,-.355]]
        .map(([u,v])=>[c*u-s*v,s*u+c*v]);
      if (!back) profile.reverse();
      const near=back?-.8:-.055, far=back?-.055:-.8;
      end(far,()=>rect(-.5,-.425,1,.85,.07,'#373c46'));
      for(let i=0;i<8;i++) {
        const [a,b]=profile[i], [e,f]=profile[(i+1)%8];
        if (e>=a || p<.001) continue;
        const w=a-e;
        ctx.save();
        ctx.transform(1,(b-f)*tilt/w,0,p,e,f*tilt-.8*p);
        const side=back?i:(i+6)%8;
        const face=side===4?['#a5aeba','#f5f7fb','#c7cdd5']:side===2?['#687481','#929ca9']:['#b6bec6','#fafafa'];
        rect(0,0,w,.745,0,grad(0,w,face),'#596371');
        rect(0,.02,w,.055,0,'#242b33');
        rect(0,.63,w,.092,0,'#434c58');
        if (w>.2) {
          for(let k=0;k<6;k++) rect(w*(.162+k*.126),.177,w*.057,.32,.012,'#303744');
          rect(0,.58,w,.032,0,violet);
        }
        ctx.restore();
      }
      end(near,back?rearPanel:()=>{
        rect(-.5,-.425,1,.85,.07,metal,'#363944');
        fasteners();
      });
    }
    function optics() {
      const shell=['#101119','#383e48','#6d747d','#2b303a','#12141b','#0b0c10','#383b46'];
      const silver=['#565e6d','#c6ced9','#fff','#999faa','#505869'];
      const ring=['#331464','#9254e7','#bf97ff','#6d30cb','#331367','#562596'];
      const stack=[[-.055,.044,.385,silver],[.044,.145,.338,shell],
        [.145,.215,.351,ring],[.215,.405,.32,shell],[.405,.465,.364,silver],
        [.465,.657,.379,shell],[.657,.727,.375,ring],[.727,.83,.367,shell]];
      if(back) stack.reverse();
      for(const [lo,hi,r,palette] of stack) {
        ctx.beginPath();
        ctx.ellipse(0,hi*p,r,r*tilt,0,0,Math.PI);
        ctx.ellipse(0,lo*p,r,r*tilt,0,Math.PI,tau);
        ctx.closePath();
        finish(grad(-r,r,palette),jet,.008);
        const z=back?lo:hi;
        end(z,()=>disc(0,0,r,'#21242d','#101218'));
      }
      if(!back) end(.83,()=>{
        disc(0,0,.31,jet,'#9ca3ad');
        disc(0,0,.27,'#252a36','#595969');
        const glass=ctx.createRadialGradient(.047,.06,.046,0,0,.245);
        ['#04080e','#081421','#146075','#553477','#161328'].forEach((v,i)=>glass.addColorStop(i/4,v));
        disc(0,0,.243,glass,jet);
        disc(-.108,-.1,.055,'#87eaf5');
        disc(-.015,-.134,.022,'#edfaff');
      });
    }
    if (back) {optics();housing();} else {housing();optics();}
    ctx.restore();
  }
