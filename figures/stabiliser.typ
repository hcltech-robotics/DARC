#import "style.typ": *
#set document(author: "Chris von Csefalvay", title: "DARC I · Strain on a family of compatible maps", description: "A proportional reference pair and two target footprints of equal area")
#show: body => frame(181,body)

// C = diag(1, 1/4), K = 16 C. Both targets have area ratio 2.
// The arrows show M(phi)e_1 = (u cos(phi), v sin(phi)) at three angles.
// On the right we plot its squared norm, using the same u,v.
#let model(u,v,theta) = (u * calc.cos(theta),v * calc.sin(theta))
#let norm2(u,v,theta) = {
  let (x,y) = model(u,v,theta)
  x*x + y*y
}
#let units = 30
#let cy = 74
#let family(cx,u,v,paint,wash) = {
  assert(u*v == 1)
  oval(cx,cy,u*units,v*units,fill:wash,colour:paint,thick:1.15)
  seg(cx - 65,cy,cx + 65,cy,colour:rule,thick:hair)
  seg(cx,cy - 39,cx,cy + 39,colour:rule,thick:hair)
  for j in (-1,1) {
    seg(cx + j * units,cy - 1.8,cx + j * units,cy + 1.8,colour:muted,thick:0.65)
    seg(cx - 1.8,cy + j * units,cx + 1.8,cy + j * units,colour:muted,thick:0.65)
  }
  for phi in (0deg,45deg,90deg) {
    let (x,y) = model(u,v,phi)
    arrow(cx,cy,cx + units*x,cy - units*y,head:4.4,thick:1.1,colour:ink)
  }
  dot(cx,cy,r:1.65)
}
#panel(5,5,[A],[Elongated target],width:141)
#panel(154,5,[B],[Circular target],width:140)
#panel(303,5,[C],[Squared stretch along $e_1$],width:212)
#seg(4,22,516,22,colour:rule,thick:hair)
#family(74,2,0.5,accent,accent-light)
#family(217,1,1,reference,reference-light)
#label(1,120,146,[$D="diag"(4,1\/4)$],colour:accent,size:11)
#label(148,120,138,[$D=I$],colour:reference,size:11)
#label(0,143,294,[$M_phi e_1$ at $phi=0 degree$, $45 degree$ and $90 degree$],colour:muted,size:9.7)
#label(0,160,294,[Each tick marks one unit from the centre.],colour:muted,size:9.1)
#let lx = 332
#let rx = 504
#let base = 125
#let xx(i) = lx + (rx - lx)*i/90
#let yy(x) = base - 21.2*x
#for j in (0,1,2,3,4) {
  let z = yy(j)
  if j > 0 {seg(lx,z,rx,z,colour:grid,thick:0.56)}
  seg(lx - 3,z,lx,z,colour:muted,thick:0.67)
  ticknum(lx - 22,z - 3.7,15,str(j),anchor:right)
}
#axis(lx,34,lx,base)
#axis(lx,base,rx,base)
#for theta in (0,30,60,90) {
  let x = xx(theta)
  seg(x,base,x,base + 3,colour:muted,thick:0.67)
  ticknum(x - 13,base+7,26,str(theta)+"°")
}
#for (u,v,col,pattern) in ((2,0.5,accent,none),(1,1,reference,dash-ref)) {
  let f(t) = yy(norm2(u,v,t * 1deg))
  poly(range(91).map(t => (xx(t), f(t))),colour:col,thick:1.55,dash:pattern)
  for t in (0,45,90) {
    if u == 1 {symbol(xx(t),f(t),true)} else {symbol(xx(t),f(t),false)}
  }
}
#label(366,32,17,[A],weight:"medium",colour:accent,size:9.4)
#label(347,88,17,[B],weight:"medium",colour:reference,size:9.4)
#label(310,154,207,[Rotation angle $phi$ after whitening],size:9.3,colour:muted)
#assert(norm2(2,0.5,0deg) == 4 and norm2(1,1,0deg) == 1)
#assert(calc.abs(norm2(2,0.5,90deg) - 0.25) < 1e-10)
