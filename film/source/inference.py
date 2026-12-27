"""From the two scans to the DARC I compatibility criterion and the quarter-turn."""
from darc import (np, ma, C, K, D, L, stretch, turned, PI, step, window, mix, ellipse, cross,
                  PAPER, INK, MUTED, FAINT, RULE, REFERENCE, ACCENT, SEMIBOLD, MEDIUM, BOLD, G)

def forms(b,t):
    base=b.opacity
    if t<20.:
        b.opacity=base*step(t,20.,19.45)
        measurements(b,t)
    if t>20.:
        b.opacity=base*step(t,20.,20.49)
        diagram(b,t-20.)
    b.opacity=base

def diagram(b,t):
    """Two paths from the physical reference to the calibrated current pair.
    z=1 at the reference. Arrows carry the two actions and the calibration.
    """
    b.title('Equivariance of calibration',maxw=1010,sz=48)
    b.math(r'\Phi(C,P,z)=(C,z^2P^{-1})',1821,198,33,INK,align='r',maxw=654)
    b.label('Physical state',96,387,27,MUTED,align='l',weight=MEDIUM)
    b.label('Calibrated forms',96,685,27,MUTED,align='l',weight=MEDIUM)
    b.math(r's=(C,P,1)',648,386,41,INK)
    b.math(r"s'=(D,P',h)",1470,386,41,INK,op=step(t,.50,1.20))
    b.math(r'X=(C,K)',648,684,41,INK,op=step(t,2.05,2.78))
    b.math(r'Y=(D,L)',1470,684,41,INK,op=step(t,1.48,2.14))
    for start,end,x,y,txt,col,k in (
        ((870,386),(1214,386),1042,326,r'(M,h)',ACCENT,.09),
        ((1470,459),(1470,610),1542,532,r'\Phi',ACCENT,.97),
        ((648,459),(648,610),720,532,r'\Phi',REFERENCE,1.83),
        ((870,685),(1258,685),1064,625,r'M',REFERENCE,2.70)):
        f=step(t,k,k+.92)
        b.arrow(start,end,col,4.6,portion=f,head=22)
        b.math(txt,x,y,33,col,op=step(t,k,k+.4))
    b.math(r'\Phi\big((M,h)\cdot s\big)=M\cdot\Phi(s)',960,823,41,INK,op=step(t,3.16,3.94))
    b.caption('P is the slope covariance. Calibrate before or after deforming the patch.',window(t,0,3.49,.34),sz=29)
    b.math(r'M\cdot(C,K)=(MCM^{\top},\,MKM^{\top}),\qquad M\in\mathrm{GL}^{+}(2)',
           960,953,37,REFERENCE,op=step(t,3.49,4.05))

def measurements(b,t):
    # Constant volume with attached relief here, exactly as in the preceding shot.
    # The criterion itself only requires calibrated positive a and h.
    s=1.+step(t,2.85,7.85)
    m,a,h,d,k1,l=stretch(s)
    correct=step(t,15.6,17.85)
    # Turn a raw precision contour into its height-corrected contour by rescaling
    # the plot in slope space. Neither endpoint changes physical state here.
    intermediate=k1*mix(1.,h*h,correct)
    first=step(t,8.65,7.85)
    second=window(t,8.6,15.65,.6)
    last=step(t,15.65,16.4)
    b.title('Two measurements of one patch',op=step(t,15.58,14.95))
    b.title('Correcting for relief height',op=last)
    b.label('Reference',341,294,26,REFERENCE,weight=SEMIBOLD)
    b.label('Current',1579,294,26,ACCENT,weight=SEMIBOLD)
    b.line([(94,568),(1826,568)],RULE,1.8)
    b.label('Footprint covariance',960,314,30,INK,weight=SEMIBOLD)
    b.label('Slope precision (inverse covariance)',960,628,28,INK,weight=SEMIBOLD,maxw=820)
    for x,y,k,matrix,prec,col in (
            (341,425,116,C,False,REFERENCE),(1579,425,116,d,False,ACCENT),
            (341,730,382,K,True,REFERENCE),(1579,730,382,intermediate,True,ACCENT)):
        cross(b,x,y,256 if not prec else 146,80 if not prec else 113)
        ellipse(b,x,y,matrix,k,prec,col)
        b.dot(x,y,4.4,col)
    b.math(r'C',341,527,34,REFERENCE)
    b.math(r'D',1579,527,34,ACCENT)
    b.math(r'K',341,871,34,REFERENCE)
    b.math(r"K'",1579,871,34,ACCENT,op=step(t,15.75,15.20))
    b.math(r'L',1579,871,34,ACCENT,op=step(t,17.5,18.1))
    b.math(r'D=MCM^{\top}',960,408,45,INK)
    b.math(r'a=\det M>0',960,503,30,REFERENCE,op=first)
    b.math(r'\displaystyle a=\frac{\tau_0}{\tau_1},\qquad\tau_i=-\log(1-\alpha_i)',960,502,27,REFERENCE,op=second)
    b.math(r'a=\det M>0',960,503,30,REFERENCE,op=last)
    b.math(r"p'=hM^{-\top}p",960,724,40,INK,op=first)
    b.label('The slope p is the gradient of relief height.',960,824,25,MUTED,op=first,maxw=720)
    b.math(r"K'=h^{-2}MKM^{\top}",960,720,40,INK,op=second)
    b.math(r"\displaystyle h^2=a\,\frac{R_0}{R_1}",960,827,31,ACCENT,op=second)
    b.math(r"L=h^2K'",960,824,33,ACCENT,op=last)
    b.math(r'L=MKM^{\top}',960,724,45,INK,op=step(t,17.1,17.96))
    b.caption('The local map M scales area by a and the relief height scales by h.',window(t,0,7.8,.55))
    b.caption('Centre opacity α gives optical depth τ and hence the area ratio.',window(t,7.8,11.85,.44))
    b.caption('The BRDF at the normal, R, fixes h if normal Fresnel reflectance is constant.',window(t,11.85,16.25,.47))
    b.caption('Both calibrated forms now follow the same rule.',step(t,16.38,17.21))

def criterion(b,t):
    b.title('One orbit, three determinant tests',sz=49)
    b.label('Calibrated, symmetric positive definite forms in two dimensions',95,290,28,MUTED,align='l',maxw=1470)
    b.math(r'a>0',1822,288,33,REFERENCE,align='r')
    # Follow one congruence as the determinant is taken. Its coefficients are
    # exhaustively checked using the two endpoints and the sum at t = 1.
    blend=step(t,3.78,4.32)
    b.math(r'D+tL=M(C+tK)M^{\top}',960,460,49,INK,op=step(t,3.78,3.28))
    b.math(r'\det(D+tL)=a^2\det(C+tK)',960,460-59*step(t,5.6,6.9),47,INK,
           op=blend,moving=True)
    p=window(t,.25,5.63,.6)
    b.math(r'D=MCM^{\top}',595,687,40,REFERENCE,op=p)
    b.math(r'L=MKM^{\top}',1325,687,40,ACCENT,op=p)
    b.arrow((665,621),(761,533),REFERENCE,3.3,p,head=18,portion=step(t,.78,2.))
    b.arrow((1255,621),(1159,533),ACCENT,3.3,p,head=18,portion=step(t,.78,2.))
    rows=[
        (6.05,550,r't=0',r'\det D=a^2\det C','Footprint',REFERENCE),
        (8.2,690,r't^2',r'\det L=a^2\det K','Slope precision',INK),
        (10.65,830,r't=1',r'\det(D+L)=a^2\det(C+K)','Joint condition',ACCENT)]
    for i,(start,y,tag,eq,word,col) in enumerate(rows):
        reveal=step(t,start,start+.66)
        b.line([(168,y-70),(168+1584*reveal,y-70)],RULE,1.7,reveal)
        b.math(tag,275,y,34,col,op=reveal)
        if i==1:b.label('term',330,y,24,col,align='l',op=reveal)
        b.math(eq,906,y+13*(1-reveal),37,col,op=reveal,moving=reveal<1.)
        b.label(word,1440,y,26,col,align='l',weight=SEMIBOLD,op=reveal)
    b.caption('The orbit consists of all pairs that one common map can produce.',window(t,.15,3.63,.4))
    b.caption('Taking determinants gives a quadratic identity with a common scale factor.',window(t,3.63,7.42,.4))
    b.caption('The separate tests fix the constant and quadratic coefficients.',window(t,7.42,10.72,.45))
    b.caption('At t = 1 the sum checks the remaining, mixed coefficient.',window(t,10.72,15.28,.5))
    b.caption('All three tests pass exactly when a common map exists with det M = a.',step(t,15.31,15.95),weight=MEDIUM)

def quarter_turn(b,t):
    """The only change is a rotation of L. Keep D and both determinants fixed."""
    q=.5*PI*step(t,6.5,13.45)
    angle=ma.degrees(q)
    lk=turned(q)
    value=np.linalg.det(D+lk)
    b.title('A quarter-turn of the slope contour',sz=49,maxw=1450)
    b.math(r'\theta=',1620,197,35,MUTED)
    b.number(f'{angle:4.1f}',1750,197,30,ACCENT)
    b.math(r'{}^\circ',1814,179,24,ACCENT)
    b.math(r'C=\diag(1,\tfrac14)',442,304,33,REFERENCE)
    b.math(r'a=2',960,304,33,INK)
    b.math(r'K=16I',1448,304,33,REFERENCE)
    b.line([(960,363),(960,728)],RULE,1.8)
    # The position and slope diagrams are different coordinate spaces.
    b.label('Footprint covariance',442,381,26,MUTED,weight=SEMIBOLD)
    b.label('Corrected slope precision',1448,381,26,MUTED,weight=SEMIBOLD)
    x,y=442,533
    cross(b,x,y,302,111)
    ellipse(b,x,y,D,130,False,ACCENT)
    b.dot(x,y,4.5,INK)
    x=1448
    cross(b,x,y,222,124)
    # The dashed contour preserves the original orientation during the turn.
    ghost=step(t,6.45,7.91)
    ellipse(b,x,y,L,438,True,MUTED,ghost,ref=True)
    ellipse(b,x,y,lk,438,True,ACCENT)
    long=np.array([-ma.sin(q),-ma.cos(q)])*109.5
    b.line([np.array([x,y])-long,np.array([x,y])+long],ACCENT,2.8)
    b.dot(x,y,5.5,INK,outline=PAPER)
    b.math(r'D=\diag(4,\tfrac14)',442,683,34,INK)
    b.math(r'L=\diag(64,16)',1448,683,34,INK,op=step(t,6.5,5.85))
    b.math(r'L_{\theta}=R_{\theta}L_0R_{\theta}^{\top}',1448,683,32,INK,op=window(t,6.5,13.42,.46))
    b.math(r'L=\diag(16,64)',1448,683,34,INK,op=step(t,13.37,14.05))
    tests=step(t,1.3,2.46)
    b.math(r'\det D=1=a^2\det C',442,761,32,REFERENCE,op=tests)
    b.math(r'\det L=1024=a^2\det K',1448,761,32,REFERENCE,op=tests)
    b.line([(118,810),(1802,810)],RULE,1.8,tests)
    initial=step(t,3.2,4.25)
    b.math(r'\det(D+L)',566,874,36,INK,align='r',op=initial)
    b.math(r'=',619,874,36,INK,op=initial*(step(t,6.05,5.8)+step(t,14.,14.25)))
    b.math(r'\approx',619,874,36,INK,op=initial*window(t,6.05,14.,.24))
    b.math(r'1105',780,874,40,REFERENCE,op=initial*step(t,6.24,5.93))
    b.number(f'{value:6.1f}',780,874,34,INK,op=initial*window(t,6.24,13.82,.29))
    b.math(r'1285',780,874,40,ACCENT,op=step(t,13.82,14.14))
    b.math(r'=',956,874,38,REFERENCE,op=initial*step(t,8.02,7.77))
    b.math(r'?',956,838,23,MUTED,op=window(t,5.92,8.08,.27))
    b.math(r'\ne',956,874,38,ACCENT,op=step(t,8.02,8.23))
    b.math(r'1105=a^2\det(C+K)',1068,874,36,INK,align='l',op=initial)
    b.caption('Begin with the stretch. Both separate tests pass, as does the joint test.',window(t,.12,6.54,.55),y=987,sz=30)
    b.caption('Rotate the slope contour alone. Its determinant stays fixed.',window(t,6.54,13.67,.59),y=987,sz=30)
    b.caption('Both separate tests pass. The joint test fails.',window(t,13.67,16.68,.40),y=987,sz=30)
    b.caption('No common map fits. The test cannot diagnose the cause.',step(t,16.71,17.08),y=987,sz=30)
