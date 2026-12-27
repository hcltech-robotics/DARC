#import "style.typ": *
#set document(author: "Chris von Csefalvay", title: "DARC I · Footprint, opacity and specular response", description: "The constant-volume stretch in the synthetic transport example.")
#show: body => frame(194,body)
#let rows = json("profiles.json")
#assert(rows.at(200).first() == 0 and rows.at(300).at(3) == 0.25)
#let top-y = 48
#let bottom = 155
#let mid = (top-y + bottom)/2
#let x0 = 25
#let x1 = 161
#let unit = 29
#let cx = (x0+x1)/2
#let sx(v) = cx + unit*v
#let sy(v) = mid - unit*v
#let ox(d) = 267 + d*13.6
#let oy(a) = bottom - a*128
#let ax(d) = 445 + d*136
#let ay(f) = bottom - f*490
#let small(v,x,y) = ticknum(x - 13,y+7,26,v)
#let guide(x,u,y,name) = {
  seg(x,y,u,y,colour:grid,thick:0.5)
  axis(x - 3,y,x,y)
  ticknum(x - 29,y - 3.6,23,name,anchor:right)
}
#for (x,title,col,pattern) in ((7,[Reference],reference,dash-ref),(133,[Twice the area, half the relief height],accent,none)) {
  seg(x,9,x+26,9,colour:col,thick:1.5,dash:pattern)
  label(x+33,5,230,title,anchor:left,colour:col,size:9.6,weight:"medium")
}
#panel(4,27,[A],[Footprint],width:145)
#panel(180,27,[B],[Opacity],width:134)
#panel(355,27,[C],[Specular BRDF (sr#super[−1])],width:160)
#for y in (-1,0,1) {guide(x0,x1,sy(y),[#y])}
#for x in (-2,-1,0,1,2) {
  axis(sx(x),bottom,sx(x),bottom+3)
  small([#x],sx(x),bottom)
}
#for a in (0,25,50,75) {guide(ox(-5),ox(5),oy(a/100),[#a%])}
#for d in (-4,-2,0,2,4) {
  axis(ox(d),bottom,ox(d),bottom+3)
  small([#d],ox(d),bottom)
}
#for (f,name) in ((0,[0]),(0.05,[0.05]),(0.10,[0.10]),(0.15,[0.15]),(0.20,[0.20])) {
  guide(ax(-0.5),ax(0.5),ay(f),name)
}
#for v in (-0.5,-0.25,0,0.25,0.5) {
  axis(ax(v),bottom,ax(v),bottom+3)
  small([#v],ax(v),bottom)
}
#for (x,u,txt) in ((x0,x1,[Detector coordinates]),(ox(-5),ox(5),[Detector offset]),(ax(-0.5),ax(0.5),[Coaxial tilt $tan theta$])) {
  axis(x,top-y,x,bottom)
  axis(x,bottom,u,bottom)
  label(x,177,u - x,txt,colour:muted,size:9.6)
}
#seg(ax(0.25),top-y,ax(0.25),bottom,colour:muted,thick:0.7,dash:(1.3pt,1.6pt))
#label(ax(0.25)+4,60,32,[Fixed\ angle],size:8.5,anchor:left)
#for (i,col,pattern) in ((2,accent,none),(1,reference,dash-ref)) {
  oval(cx,mid,i*unit,unit/2,colour:col,thick:1.45,dash:pattern)
  poly(rows.map(r => (ox(r.first()),oy(r.at(i)))),colour:col,thick:1.45,dash:pattern)
  poly(rows.map(r => (ax(r.at(3)),ay(r.at(3+i)))),colour:col,thick:1.45,dash:pattern)
}
#dot(cx,mid,r:1.55)
