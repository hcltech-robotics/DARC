#import "figures/style.typ": descriptions, ink, accent, rule, muted
#set document(title: "DARC I · On the correspondence between mechanical deformation and specular light transport", author: ("Chris von Csefalvay", "Pranav Doma", "Achyuthan Unni Krishnan", "Tamás Földi"), description: "Deformation–Appearance Reciprocity and Consistency. Equivariance, consistency and relative strain.")
#set page(paper: "a3", flipped: true, margin: (x: 51pt, y: 35pt), fill: white)
#set text(font: "Geist", size: 11.3pt, fill: ink, lang: "en", region: "GB")
#set par(leading: .48em, spacing: .45em)
#show math.equation: it => math.sans(it)
#place(top + right, dx: 10pt, dy: 20pt, image("film/source/assets/HCLTech.svg", width: 250pt, alt: "HCLTech. Supercharging Progress."))
#text(weight: "bold", fill: accent, size: 12.7pt)[DARC I] #h(10pt) #text(weight: "medium", size: 11.8pt)[Deformation–Appearance Reciprocity and Consistency]
#v(8pt)
#text(weight: "semibold", size: 26.5pt)[On the correspondence between mechanical \ deformation and specular light transport]
#v(7pt)
#text(weight: "medium", size: 12.4pt, fill: accent)[Chris von Csefalvay, Pranav Doma, Achyuthan Unni Krishnan, Tamás Földi] #h(1fr) #text(fill: muted, size: 10.2pt)[Lean 4.24.0 #h(6pt) · #h(6pt) Synthetic observations #h(6pt) · #h(6pt) MIT licence]
#v(10pt)
#let panel(n, name, caption, h, extra: none) = block(width: 100%, [
  #line(length: 100%, stroke: 0.65pt + rule)
  #v(6pt)
  #block(height: h, width: 100%, [
    #image("figures/" + name + ".svg", width: 100%, alt: descriptions.at(name))
    #if extra != none { extra }
  ])
  #v(3.5pt)
  #text(weight: "semibold")[Figure #n.] #text(fill: muted, caption)
])
#grid(columns: (1fr, 1fr), column-gutter: 38pt, row-gutter: 17pt,
  panel(1, "correspondence", [For relief height ratio $h$, calibration gives $L=h^2 K'$. The same tangent map acts on the two forms by congruence, $M dot (C,K)=(M C M^top,M K M^top)=(D,L)$.], 235pt),
  panel(2, "stretch", [At constant volume, the footprint doubles in width and the normal response grows eightfold. At 14.04° only 0.44% of the initial response remains.], 235pt),
  panel(3, "wrong-axis", [A quarter-turn of the corrected slope contour preserves the individual determinants. The determinant of the sum changes from 1105 to 1285.], 254pt),
  panel(4, "stabiliser", [Both proportional pairs admit a continuum of maps. All give the same relative strain for the circular target. The elongated target admits distinct strains.], 254pt, extra: [
    #v(7pt)
    #line(length: 100%, stroke: 0.5pt + rule)
    #v(5pt)
    #text(size: 11.3pt, weight: "semibold")[Compatible maps] #h(10pt) #text(size: 12.6pt)[$X=(C,K), quad Y=(D,L), quad Y=M_0 dot X$]
    #v(3pt)
    #text(size: 11pt)[Every solution lies in $M_0 H_X$, where $H_X$ is the stabiliser of $X$. If $K$ and $C$ are independent, the two solutions $plus.minus M_0$ give the same metric $G=M_0^top M_0$.]
  ]),
)
#v(14pt)
#line(length: 100%, stroke: 0.7pt + ink)
#v(6pt)
#text(weight: "semibold", size: 12pt, fill: accent)[Joint consistency] #h(10pt)
#text(size: 11.6pt)[For symmetric positive definite $2 times 2$ forms and area ratio $a > 0$, an orientation-preserving map of determinant $a$ fits both measurements exactly when]
#v(5pt)
#align(center, text(size: 15pt)[$det D = a^2 det C$ #h(65pt) $det L = a^2 det K$ #h(65pt) $det(D+L) = a^2 det(C+K).$])
