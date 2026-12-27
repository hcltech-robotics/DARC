#import "style.typ": *
#set document(author: "Chris von Csefalvay", title: "DARC I · Projected extinction and specular response", description: "Deformation–Appearance Reciprocity and Consistency")
#show: body => frame(232,body)
#let data = json("response.json")
#let ob = data.oblique
#let normal = data.normal
#assert(calc.abs(normal.at(2) / normal.at(1) - 8) < 1e-12)
#assert(calc.abs(ob.at(2) / ob.at(1) * 100 - 0.44246749611826686) < 1e-10)
#let bottom = 139
#let topy = 25
#let mid = (bottom + topy)/2
#panel(3,4,[A],[Projected extinction],width:198)
#panel(232,4,[B],[Specular response],width:223)

// A. One unit is exactly 40 pt on both local axes. Contours are xᵀΣ⁻¹x = 1.
// The two states are registered at their own centres. No area normalisation.
#let unit = 40
#let leftx = 31
#let rightx = 211
#let cx = (leftx + rightx)/2
#let sx(x) = cx + unit*x
#let sy(y) = mid - unit*y
#for y in (-1,-0.5,0,0.5,1) {
  axis(leftx - 3,sy(y),leftx,sy(y))
  if y in (-1,0,1) {
    ticknum(9,sy(y) - 3.45,15,[#y],anchor:right)
  }
}
#for x in (-2,-1,0,1,2) {
  axis(sx(x),bottom,sx(x),bottom+3)
  ticknum(sx(x) - 12,bottom+7,24,[#x])
}
#axis(leftx,topy,leftx,bottom)
#axis(leftx,bottom,rightx,bottom)
#seg(sx(0),topy,sx(0),bottom,colour:rule,thick:hair,dash:(1pt,2pt))
#seg(leftx,mid,rightx,mid,colour:rule,thick:hair,dash:(1pt,2pt))
#oval(cx,mid,unit*2,unit/2,colour:accent,thick:1.55)
#oval(cx,mid,unit,unit/2,colour:reference,thick:1.45,dash:dash-ref)
#dot(cx,mid,r:1.45,colour:ink)
#ordinate(5.8,mid,[$y$ (local units)])
#label(leftx,158,rightx - leftx,[$x$ (local units)],size:9.7,colour:muted)

// B. Signed angle in the stretch plane. The separate markers are exact
// evaluations at 0 and arctan(1/4), independent of the 1/8° plotting mesh.
#let x0 = 273
#let x1 = 512
#let px(a) = (x0 + x1)/2 + (x1 - x0)*a/50
#let py(f) = bottom - (bottom - topy)*f/0.218
#for (v,txt) in ((0,"0"),(0.05,"0.05"),(0.1,"0.10"),(0.15,"0.15"),(0.20,"0.20")) {
  if v > 0 {seg(x0,py(v),x1,py(v),colour:grid,thick:0.44)}
  axis(x0 - 3,py(v),x0,py(v))
  ticknum(240,py(v) - 3.45,26,txt,anchor:right)
}
#axis(x0,topy,x0,bottom)
#axis(x0,bottom,x1,bottom)
#for a in range(-25,26,step:5) {
  axis(px(a),bottom,px(a),bottom+if calc.rem(a,10)==0 {3.2}else{1.8})
  if calc.rem(a,10)==0 {ticknum(px(a) - 15,bottom+7,30,[#a°])}
}
#ordinate(235,mid,[BRDF (sr#super[−1])])
#label(x0,158,x1 - x0,[Angle from the normal, $theta$],size:9.7,colour:muted)
#let samplex = px(ob.first())
#seg(samplex,86,samplex,bottom,colour:muted,thick:0.65,dash:(1.1pt,1.9pt))
#for i in (2,1) {
  poly(data.curve.map(r => (px(r.first()),py(r.at(i)))),colour:if i==1 {reference}else{accent},
    thick:if i==1 {1.45}else{1.55},dash:if i==1 {dash-ref}else{none})
}
#for r in (normal,ob) {
  for i in (1,2) {symbol(px(r.first()),py(r.at(i)),i==1)}
}
// Direct annotations keep the comparison on a linear vertical scale.
#poly(((351,52),(359,52),(px(0) - 5,py(normal.at(2)) + 0.4)),thick:0.64,colour:muted)
#label(282,37.5,63,[$theta=0 degree$],size:10.2,anchor:left)
#label(282,49,69,[8× reference],size:9.5,colour:accent,weight:"medium",anchor:left)
#label(415,64,97,[$theta=14.04 degree$],size:10.2)
#label(413,75.5,104,[0.4425% of reference],size:9.0,weight:"medium",colour:accent)

// Numerical values use the exact example, rounded only for display.
#seg(3,176,516,176,colour:rule,thick:hair)
#for (x,txt) in ((104,[Centre opacity]),(237,[BRDF at 0°]),(374,[BRDF at 14.04°])) {
  label(x,183,139,txt,size:9.25,weight:"medium")
}
#for (y,txt,a,b,c,init) in (
  (200,[Reference],[0.75],[0.025465],[0.018526],true),
  (216,[Stretched],[0.50],[0.203718],[0.000081971],false)) {
  let col = if init {reference}else{accent}
  seg(4,y+3.65,27,y+3.65,colour:col,thick:1.45,dash:if init {dash-ref}else{none})
  symbol(15.5,y+3.65,init)
  label(34,y,73,txt,anchor:left,colour:ink,size:9.5)
  for (x,val) in ((104,a),(237,b),(374,c)) {label(x,y,139,val,size:9.6)}
}
