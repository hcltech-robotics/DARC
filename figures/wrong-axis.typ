#import "style.typ": *
#set document(author: "Chris von Csefalvay", title: "DARC I · Joint consistency and the quarter-turn", description: "Deformation–Appearance Reciprocity and Consistency")
#show: body => frame(251,body)

// The entries below are the diagonal elements in Joint.wrong_axis and
// tools/test_joint.py. Column B applies M = diag(2,1) to BOTH reference forms.
#let c = (1,1/4)
#let k = (16,16)
#let d = (4,1/4)
#let l-good = (64,16)
#let l-bad = (16,64)
#let a = 2
#let det2(b) = b.first()*b.last()
#let joint(b,p) = (b.first()+p.first())*(b.last()+p.last())
#assert(det2(d) == a*a*det2(c))
#assert(det2(l-good) == det2(l-bad) and det2(l-bad) == a*a*det2(k))
#assert(joint(d,l-good) == a*a*joint(c,k) and joint(d,l-good) == 1105)
#assert(joint(d,l-bad) == 1285)
#let midx = (166,305,447)
#let x-unit = 23
#let p-unit = 88

// The spatial row uses radius sqrt(variance). The corrected slope row
// uses 1/sqrt(precision). Within each row both axes use the same unit.
#let plot(x,y,b,unit,colour,precision:false) = {
  let radius(v) = if precision {unit/calc.sqrt(v)} else {unit*calc.sqrt(v)}
  let rx = radius(b.first())
  let ry = radius(b.last())
  let tick = if precision {unit/4} else {unit}
  let h = if precision {28} else {20}
  let w = if precision {34} else {55}
  let fill = if colour == accent {accent-light} else {reference-light}
  oval(x,y,rx,ry,colour:fill,thick:0,fill:fill)
  seg(x - w,y,x + w,y,colour:rule,thick:0.54)
  seg(x,y - h,x,y + h,colour:rule,thick:0.54)
  for s in (-1,1) {
    for j in (0.5,1) {
      let dx = if precision {tick*s*j} else {2*tick*s*j}
      seg(x + dx,y - 1.65,x + dx,y + 1.65,colour:muted,thick:0.5)
    }
    let dy = tick*s/2
    seg(x - 1.65,y + dy,x + 1.65,y + dy,colour:muted,thick:0.5)
    if precision {seg(x - 1.65,y + 2*dy,x + 1.65,y + 2*dy,colour:muted,thick:0.5)}
  }
  oval(x,y,rx,ry,colour:colour,thick:1.38)
  dot(x,y,r:1.1,colour:colour)
}
#let scale-bar(y,len,txt) = {
  seg(5,y,5+len,y,colour:muted,thick:0.9)
  for x in (5,5+len) {seg(x,y - 2,x,y+2,colour:muted,thick:0.8)}
  anchor-label(12+len,y - 3.6,txt,size:9,width:65)
}
#let head(x,letter,body) = label(x - 65,4,130,[#text(weight:"bold",fill:accent,letter) #h(3pt) #body],size:10.4,weight:"medium")
#head(166,[A],[Reference])
#head(305,[B],[Common stretch])
#head(447,[C],[Lobe turned 90°])
#seg(4,20,516,20,colour:rule,thick:0.52)
#anchor-label(4,27,[Spatial covariance],colour:ink,width:97,size:9.9)
#anchor-label(4,41,[$x^top S^(-1) x = 1$],colour:ink,width:92,size:11.2)
#anchor-label(4,55,[$S in \{C,D\}$],width:92,size:10.2)
#scale-bar(74,x-unit,[1 unit])
#anchor-label(4,88,[Corrected slope\ precision],colour:ink,width:97,size:9.9)
#anchor-label(4,115,[$p^top Q p = 1$],colour:ink,width:92,size:11.2)
#anchor-label(4,129,[$Q in \{K,L\}$],width:92,size:10.2)
#scale-bar(148,p-unit/4,[0.25])
#for (i,b,p,st,ang,bc,pc) in (
 (0,c,k,[$C="diag"(1,1\/4)$],[$K="diag"(16,16)$],ink,ink),
 (1,d,l-good,[$D="diag"(4,1\/4)$],[$L="diag"(64,16)$],reference,reference),
 (2,d,l-bad,[$D="diag"(4,1\/4)$],[$L="diag"(16,64)$],reference,accent)) {
  let x = midx.at(i)
  plot(x,45,b,x-unit,bc)
  plot(x,113,p,p-unit,pc,precision:true)
  label(x - 65,69,130,st,size:11.2)
  label(x - 65,145,130,ang,size:11.2,colour:if i==2 {accent}else{ink})
}
#seg(4,162,516,162,colour:muted,thick:0.65)
#label(4,170,95,[Determinant],size:9.4,anchor:left,weight:"medium")
#for (x,name) in ((166,[Required for $a=2$]),(305,[Observed in B]),(447,[Observed in C])) {
  label(x - 70,170,140,name,size:9.4,weight:"medium")
}
#seg(4,184,516,184,colour:rule,thick:0.48)
#for (y,test,expected,both,observed) in (
  (191,[$det D$],[$4 det C = 1$],[$1$],[$1$]),
  (210,[$det L$],[$4 det K = 1024$],[$1024$],[$1024$]),
  (229,[$det(D + L)$],[$4 det(C + K) = 1105$],[$1105$],[$1285 != 1105$])) {
  label(4,y,95,test,size:11,anchor:left)
  label(93,y,146,expected,size:11)
  label(240,y,130,both,size:11)
  label(382,y,130,observed,size:11,colour:if y==229 {accent}else{ink})
}
#seg(4,246,516,246,colour:muted,thick:0.65)
