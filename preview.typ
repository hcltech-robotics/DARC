#import "figures/style.typ": descriptions, ink, teal, rule, muted
#set document(title: "DARC I · Equivariance and strain", description: "Deformation–Appearance Reciprocity and Consistency")
#set page(paper: "a3", flipped: true, margin: (x: 55pt, y: 44pt), fill: white)
#set text(font: "Geist", size: 11.5pt, fill: ink, lang: "en", region: "GB")
#set par(leading: .5em, spacing: .5em)
#text(weight: "bold", fill: teal)[DARC I] #h(10pt) #text(fill: muted)[Deformation–Appearance Reciprocity and Consistency] #h(1fr) #text(fill: muted)[Review copy]
#v(5pt)
#text(font: "Libertinus Serif", weight: "bold", size: 22.5pt)[On the correspondence between mechanical deformation and specular light transport]
#v(12pt)
#let panel(n, name, caption, h) = block(width: 100%, [
  #line(length: 100%, stroke: 0.6pt + rule)
  #v(5pt)
  #block(height: h, width: 100%, align(center + horizon, image("figures/" + name + ".svg", width: 100%, alt: descriptions.at(name))))
  #v(4pt)
  #text(weight: "semibold")[Figure #n.] #text(fill: muted, caption)
])
#grid(columns: (1fr, 1fr), column-gutter: 38pt, row-gutter: 20pt,
  panel(1, "correspondence", [One local tangent map acts on two calibrated forms. The footprint and the angular response are measured in different spaces.], 237pt),
  panel(2, "stretch", [At constant volume the footprint doubles in width and the peak BRDF grows eightfold. At 14.04° only 0.44% of the oblique response remains.], 237pt),
  panel(3, "wrong-axis", [The quarter-turn of the corrected slope contour preserves the individual determinants. The joint determinant changes from 1105 to 1285.], 255pt),
  panel(4, "stabiliser", [Both proportional pairs admit a continuum of maps. For the circular target, all maps give the same relative strain. The elongated target admits distinct strains.], 255pt),
)
