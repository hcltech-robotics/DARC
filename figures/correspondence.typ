#import "style.typ": *
#set document(author: "Chris von Csefalvay", title: "DARC I · Mechanical deformation and optical evidence", description: "Deformation–Appearance Reciprocity and Consistency")
#show: body => frame(224, body)

// A. Orthographic projection, camera azimuth 30° and elevation 30°.
// Three-dimensional surface coordinates are (X,Y,Z). u,v parameterise a
// material neighbourhood. Its central tangent plane is horizontal in both states.
#let co = calc.cos(30deg)
#let si = calc.sin(30deg)
#let elev = 30deg
#let proj(x,y,z) = (124 + co*x + si*y, 105 + calc.sin(elev)*(si*x - co*y) - calc.cos(elev)*z)
#let rest(u,v) = proj(63*u - 9, 51*v, -66)
#let patch(u,v) = proj(96*u + 9*v, 55*v, 12*u*u - 12*v*v + 10*u*v)
#let origin = proj(0,0,0)
#let radius = 43
#let height = 81
#let norm = calc.sqrt(radius*radius + height*height)
#let stroke3(p, q, colour: rule, thick: 0.6, dash: none) = seg(..p,..q,colour: colour, thick: thick,dash: dash)
#let ray(p, q, colour: ink, thick: 1.05, head: 4.5) = arrow(..p,..q,colour: colour,thick: thick,head: head)
#let samples = range(65).map(i => i/32 - 1)
#let um = 10
#let vm = 8
#let outline(f) = samples.map(t=>f(t,-1)) + samples.map(t=>f(1,t)) + samples.map(t=>f(-t,1)) + samples.map(t=>f(-1,-t))
#panel(3, 4, [A], [Material neighbourhood], width: 220)
#face(outline(rest),rgb("#F9F9F9"))
#for i in range(um+1) {
  let u = 2*i/um - 1
  stroke3(rest(u,-1),rest(u,1),colour: rule,thick: hair)
}
#for i in range(vm+1) {
  let v = 2*i/vm - 1
  stroke3(rest(-1,v),rest(1,v),colour: rule,thick: hair)
}
#poly(outline(rest),colour: muted,thick: 0.72)
#for u in (1,) {
  for v in (-1,1) {
    stroke3(rest(u,v),patch(u,v),colour: muted,thick: 0.55,dash: (2pt,2.4pt))
  }
}
// Direct illumination of the curved surface. Shade is computed from each cell's normal.
// Drawing a continuous base prevents seams between adjacent vector faces.
#face(outline(patch),reference-light)
#for i in range(um) {
  for j in range(vm) {
    let u0 = 2*i/um - 1
    let u1 = u0 + 2/um
    let v0 = 2*j/vm - 1
    let v1 = v0 + 2/vm
    let u = (u0 + u1)/2
    let v = (v0 + v1)/2
    let nx = -(24*u + 10*v)/96
    let ny = -(-24*v + 10*u + 9*nx)/55
    let d = (height - radius*(co*nx + si*ny))/(norm * calc.sqrt(1 + nx*nx + ny*ny))
    let k = calc.clamp(0.28 + 1.74*(height/norm - d),0.02,0.95)
    // Explicit sRGB keeps PDF and embedded SVG colours identical.
    let value = int(calc.round(251 - 74*k))
    let colour = rgb(value,value,value)
    let seq = range(5).map(g=>g/4)
    let cell = seq.map(s=>patch(u0 + s*(u1 - u0),v0)) + seq.map(s=>patch(u1,v0 + s*(v1 - v0))) + seq.map(s=>patch(u1 - s*(u1 - u0),v1)) + seq.map(s=>patch(u0,v1 - s*(v1 - v0)))
    face(cell,colour)
  }
}
#for i in range(um+1) {
  poly(samples.map(v => patch(2*i/um - 1,v)),colour: rgb("#6F6F6F"),thick: 0.48)
}
#for j in range(vm+1) {
  poly(samples.map(u => patch(u,2*j/vm - 1)),colour: rgb("#6F6F6F"),thick: 0.48)
}
#poly(outline(patch),colour: reference,thick: 1.02)

// Incident and outgoing directions lie in one vertical section. The arrows
// follow the light. The normal bisects the directions to source and sensor.
#let source = proj(-radius*co, -radius*si, height)
#let view = proj(radius*co, radius*si, height)
#let normal = proj(0,0,91)
#for (p,q) in ((source,origin),(origin,view),(origin,normal),(origin,proj(43,0,0)),(origin,proj(0,45,0))) {
  ray(p,q,colour: white,thick: 2.45,head: 5.5)
}
#ray(source,origin,colour: accent,thick: 1.28)
#ray(origin,view,colour: accent,thick: 1.28)
#ray(origin,normal,colour: ink,thick: 1.16)
#ray(origin,proj(43,0,0),thick: 1.35)
#ray(origin,proj(0,45,0),thick: 1.35)
#dot(..origin, r: 2.1, colour: ink, outline: 0.5pt + white)
#let tag(x,y,txt) = at(x,y,box(fill:rgb("#ffffffe0"),inset:(x:1.4pt,y:0.7pt),text(size:10.5pt,txt)))
#tag(163,114,[$t_1$])
#tag(150,80,[$t_2$])
#tag(128,24,[$n$])
#anchor-label(30,24,[Incident ray],colour:accent)
#anchor-label(168,24,[View ray],colour:accent,width:55)
#stroke3((39,147),patch(-0.34,-1),colour:reference,thick:0.7)
#dot(..patch(-0.34,-1),r:1.35,colour:reference)
#anchor-label(3,149,[Deformed],colour:reference)
#stroke3((48,198),rest(-0.42,-1),colour:muted,thick:0.7)
#dot(..rest(-0.42,-1),r:1.35,colour:muted)
#anchor-label(3,199,[Reference],colour:muted)

// B. Projected extinction, contours of equal optical depth for the example D.
// C. Coaxial BRDF section from the same optical law, normalised at the peak.
#panel(260,4,[B],[Footprint],width:115)
#panel(395,4,[C],[Specular lobe],width:120)
#for (r,c) in ((53,rgb("#F7F7F7")),(36,rgb("#DADADA")),(17,rgb("#BCBCBC"))) {
  oval(319,60,r,r/4,colour:reference,thick:0.7,fill:c)
}
#seg(261,60,377,60,colour: muted,thick: 0.45)
#seg(319,31,319,89,colour: muted,thick: 0.45)
#dot(319,60,r:1.5,colour: ink)
#anchor-label(370,65,[$x$],width:14,size:10)
#anchor-label(325,26,[$y$],width:14,size:10)
#let data = json("response.json")
#let pts = data.curve.map(r => (454 + r.at(0)*2.25,83 - 51*r.at(2)/data.normal.at(2)))
#face(pts+((510.25,83),(397.75,83)),accent-light)
#seg(454,27,454,87,colour:rule,thick:hair,dash:"dotted")
#seg(396,83,512,83,colour: muted,thick:hair)
#poly(pts,colour:accent,thick:1.38)
#anchor-label(463,28,[$f_r (0)$],size:10.1,width:44,colour:accent)
#anchor-label(508,87,[$theta$],width:12,size:10)
#label(259,98,120,[Optical depth $tau(x,y)$],size:9.2,colour:muted)
#label(393,98,123,[Coaxial BRDF $f_r (theta)$],size:9.2,colour:muted)
#seg(260,118,516,118,colour:rule,thick:hair)
#label(261,132,101,[$M,C,K,h$],size:11.4,anchor:left)
#arrow(350,137,426,137,colour:accent,thick:1.02,head:4.5)
#label(350,124,76,[Predict],size:9.0,colour:accent)
#label(433,132,82,[$D, K'$],size:11.4,anchor:right)
#label(261,162,95,[$G=M^top M$],size:11.4,anchor:left)
#arrow(426,167,350,167,colour:ink,thick:1.02,head:4.5)
#label(350,154,76,[Recover],size:9.0,colour:ink)
#label(423,162,92,[$C,K,D,L,a$],size:11.4,anchor:right)
#seg(260,181,516,181,colour:rule,thick:hair)
#label(260,190,255,[For compatible data, $G$ is unique if $C,K$ are independent or the current footprint is circular.],size:9.5,anchor:left,colour:muted)
