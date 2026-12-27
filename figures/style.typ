// Components shared by the figures. Coordinates in points, origin at top left.
#let ink = rgb("#000000")
#let muted = rgb("#363636")
#let rule = rgb("#A9A9A9")
#let grid = rgb("#DEDEDE")
#let reference = ink
#let accent = rgb("#5F1EBE")
#let frame(height, body) = {
  set page(width: 520pt, height: height * 1pt, margin: 0pt, fill: white)
  set text(font: "Geist", size: 10pt, fill: ink, lang: "en", region: "GB")
  set par(leading: 0.45em)
  show math.equation: it => math.sans(it)
  body
}
#let at(x, y, body) = place(top + left, dx: x * 1pt, dy: y * 1pt, body)
#let label(x, y, width, body, size: 10, colour: ink, weight: "regular", anchor: center) = at(x, y,
  block(width: width * 1pt, align(anchor, text(size: size * 1pt, fill: colour, weight: weight, body))))
#let seg(x, y, u, v, colour: rule, thick: 0.8, dash: none) = at(x, y,
  line(end: ((u - x)*1pt, (v - y)*1pt), stroke: (paint: colour, thickness: thick*1pt, dash: dash)))
#let poly(points, colour: reference, thick: 1.4, dash: none) = at(0, 0, curve(
  stroke: (paint: colour, thickness: thick*1pt, join: "round", dash: dash),
  curve.move((points.first().at(0)*1pt, points.first().at(1)*1pt)),
  ..points.slice(1).map(p => curve.line((p.at(0)*1pt, p.at(1)*1pt))),
))
#let dot(x, y, r: 2.5, colour: ink, outline: none) = at(x - r, y - r,
  circle(radius: r * 1pt, fill: colour, stroke: outline))
#let oval(x, y, rx, ry, colour: reference, thick: 1.4, dash: none, fill: none) = at(x - rx, y - ry,
  ellipse(width: 2*rx*1pt, height: 2*ry*1pt, fill: fill, stroke: (thickness: thick*1pt, paint: colour, dash: dash)))
#let arrow(x, y, u, v, colour: ink, thick: 1.4, head: 5) = {
  let dx = u - x
  let dy = v - y
  let len = calc.sqrt(dx*dx + dy*dy)
  let c = head * dx / len
  let s = head * dy / len
  seg(x, y, u - c/2, v - s/2, colour: colour, thick: thick)
  at(0, 0, polygon(fill: colour, (u*1pt,v*1pt), ((u - c+s*0.55)*1pt,(v - s - c*0.55)*1pt),
    ((u - c - s*0.55)*1pt,(v - s+c*0.55)*1pt)))
}

// Geist Sans labels, with the sans-serif mathematical alphabet for symbols.
#let panel(x,y,letter,caption,width: 140) = {
  label(x,y,15,letter,colour: accent,weight: "bold",size: 10.8,anchor: left)
  label(x + 16,y + 0.15,width - 16,caption,weight: "medium",size: 10.5,anchor: left)
}
#let face(points, paint) = at(0,0,polygon(fill: paint, ..points.map(p => (p.at(0)*1pt, p.at(1)*1pt))))
#let dash-ref = (4.1pt, 2.35pt)
#let hair = 0.55
#let text-small = 9.1
#let reference-light = rgb("#EEEEEE")
#let accent-light = rgb("#F2ECFA")
#let anchor-label(x, y, body, width: 82, size: 9.4, colour: muted) = label(x, y, width, body, size: size, colour: colour, anchor: left)

// Vertical axes are centred at (x,y), with data axes independently positioned.
#let ordinate(x,y,body,size:9.7,length:110) = at(x - 4, y + length/2,
  rotate(-90deg,origin:top+left,block(width:length*1pt,align(center,text(size:size*1pt,fill:muted,body)))))
#let ticknum(x,y,width,value,anchor:center) = label(x,y,width,value,size:8.95,colour:muted,anchor:anchor)
#let axis(x,y,u,v) = seg(x,y,u,v,colour:muted,thick:0.62)
#let symbol(x,y,initial) = {
  if initial {
    at(x - 2.1, y - 2.1,rect(width:4.2pt,height:4.2pt,fill:white,stroke:1.05pt+reference))
  } else {
    dot(x,y,r:2.65,colour:accent,outline:0.65pt + white)
  }
}

// Accessible figure descriptions for the reading copy and the plate.
#let descriptions = (
  correspondence: "A deformed patch with its tangent frame and light path. The same local map predicts a footprint and a specular response. Compatible forms determine relative strain for independent reference forms or a circular target.",
  stretch: "Width doubles. Centre opacity falls from 0.75 to 0.50. The normal specular response grows eightfold, while the response near 14 degrees falls to about 0.44 percent of its initial value.",
  wrong-axis: "Rotating only the angular form preserves the separate determinants 1 and 1024. The determinant of the sum becomes 1285 instead of the required 1105.",
  stabiliser: "Keeping the proportional observations fixed, vary the compatible map through a quarter-turn in normalised coordinates. Squared stretch along the first reference axis falls from 4 to 0.25 for the elongated target. For the circular target it stays at 1.",
)
