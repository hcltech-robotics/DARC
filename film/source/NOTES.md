# DARC I · Viewing notes

**Chris von Csefalvay** · DARC I · MIT licence

## 00:00 · Physical inference

The forward problem starts with a change in physical state and predicts optical consequences. The inverse problem starts with optical evidence and asks which changes are possible. We track one material neighbourhood in two states. Its projected footprint describes where light is attenuated. Its specular lobe describes how reflection changes with angle.

In the mechanical model, weighted fits use the same material coordinates in both states. The reference second moment is invertible and the fits have rank two. In known, oriented tangent frames the relative map is a real two-by-two matrix $M$ with $a=\det M>0$. Material sampling weights are independent of optical opacity.

## 00:22 · The forward model

In a synthetic example the patch stretches by $M=\operatorname{diag}(s,1)$, with $s$ increasing from 1 to 2. Its normal stays fixed. The volume is constant and microscopic relief is assumed to follow thickness, so the relief height ratio is $h=1/s$. The dashed contour is the reference. The solid contour is the current state.

The footprint covariance is $\operatorname{diag}(s^2,1/4)$. Its one-standard-deviation contour doubles in width and retains its height. Centre opacity falls from 75% to 50%. The two microscopic slope standard deviations become $1/(4s^2)$ and $1/(4s)$.

The angular graph gives the single-scattering bidirectional reflectance distribution function (BRDF) in inverse steradians. The light and view directions coincide in the plane of stretch. The calculation uses Gaussian slopes, a normal Fresnel reflectance of 0.04 and separable Smith masking. At the normal the response increases from 0.02546479 to 0.20371833, a factor of eight. At $\arctan(1/4)\approx14.04^\circ$ it falls from 0.01852592 to 0.0000819712. About 0.4425% of that oblique response remains.

## 00:42 · Equivariance

A Gaussian extinction field has projected reference and current covariances $C,D$. We assume complete orthographic rays along the normal, no transverse shear and conserved integrated extinction. From centre opacities in $(0,1)$ obtain $\tau_i=-\log(1-\alpha_i)$ and $a=\tau_0/\tau_1$.

The microscopic slope $p$ transforms as $p'=hM^{-\top}p$. The centred Gaussian slope distributions have precisions $K,K'$, the inverses of their covariances. With fixed positive normal Fresnel reflectance, the normal BRDF values give $h^2=aR_0/R_1$. Set $L=h^2K'$. The two laws in normalised coordinates are

$$D=MCM^\top,\qquad L=MKM^\top.$$

A covariance contour satisfies $x^\top D^{-1}x=1$. A precision contour satisfies $p^\top Lp=1$. Their axes are in different spaces. The film keeps each scale fixed within its own space. The rescaling from $K'$ to $L$ is a change of representation at a fixed physical state.

A calibrated scan can recover the forms under additional assumptions including equal positive masking within each oblique pair and stable Fresnel ratios. The scan requires the initial precision or the corresponding Fresnel ratios as calibration. An ordinary photograph need not supply these inputs.

Let $P=K^{-1}$ be the slope covariance and $z$ the height relative to the reference. On the physical state $s=(C,P,z)$ a step $(M,h)$ acts as

$$
(M,h)\cdot s=(MCM^\top,h^2M^{-\top}PM^{-1},hz).
$$

The diagram starts at $z=1$. Follow the top and right arrows to deform first, then calibrate. Follow the left and bottom arrows to calibrate first, then act on the pair $X=(C,K)$. Both paths end at $Y=(D,L)$ because

$$
\Phi(C,P,z)=(C,z^2P^{-1}),\qquad \Phi((M,h)\cdot s)=M\cdot\Phi(s),
\qquad M\cdot(C,K)=(MCM^\top,MKM^\top).
$$

The group $\mathrm{GL}^+(2)$ consists of invertible real two-by-two matrices with positive determinant. Its identity fixes every pair. Applying $M$ and then $N$ has the same effect as applying $NM$ once.

## 01:09 · Orbit membership

The orbit of $X$ is the set of pairs $M\cdot X$ reachable from $X$. To include the measured area, start at $(X,1)$ and act by $M\cdot(X,1)=(M\cdot X,\det M)$. This keeps the group unchanged.

Assume $C,K,D,L$ are real, symmetric, positive definite two-by-two forms and $a>0$. A common map with determinant $a$ exists if and only if

$$
\det D=a^2\det C,\qquad
\det L=a^2\det K,\qquad
\det(D+L)=a^2\det(C+K).
$$

A common map gives $\det(D+tL)=a^2\det(C+tK)$. In two dimensions both sides are quadratic in $t$. The individual tests compare the constant and quadratic coefficients. The sum at $t=1$ checks the remaining linear coefficient. The converse, that the three tests suffice for a common map under these hypotheses, is established in the accompanying Lean development.

## 01:29 · An incompatible observation

Take $C=\operatorname{diag}(1,1/4)$, $K=16I$ and $a=2$. The stretch gives $D=\operatorname{diag}(4,1/4)$ and $L_0=\operatorname{diag}(64,16)$. Keep $D$ fixed and turn only the angular form, $L_\theta=R_\theta L_0R_\theta^\top$. Its determinant remains 1024 and $\det D=1$. The joint determinant follows $1105+180\sin^2\theta$.

At a quarter-turn $L=\operatorname{diag}(16,64)$. The observed determinant is $20\times64.25=1285$. The common-map requirement is $4\times17\times16.25=1105$. This excludes a common deformation in the model. The discrepancy cannot identify the failed assumption or measurement.

## 01:49 · The stabiliser

Return to the compatible stretch. The stabiliser $H_X$ contains exactly the maps $Q$ with $Q\cdot X=X$. If $M$ fits and $N$ is any other solution, $M^{-1}N\in H_X$. Conversely, $MQ$ fits for every $Q\in H_X$. The full solution set is the left coset $MH_X$. Each member of the stabiliser has determinant one, so a consistent area reading leaves this ambiguity unchanged.

When $K$ is not proportional to $C$, the stabiliser is $\{I,-I\}$. Exactly two compatible maps remain, $M$ and $-M$. Both preserve orientation in two dimensions. The square marks a hypothetical reference point. The arrows predict opposite directions for that point. It is not an extra measurement.

Both maps give $G=M^\top M=\operatorname{diag}(4,1)$ and relative strain $E=(G-I)/2=\operatorname{diag}(3/2,0)$. Calling this strain from rest requires a known rest state.

## 02:07 · Strain and symmetry

Keep $C=\operatorname{diag}(1,1/4)$ and now take $K=16C$, $L=16D$. Write $C=AA^\top$ with $\det A>0$. In coordinates where the reference footprint is circular, all rotations preserve both forms. In the original coordinates the stabiliser is $A\,\mathrm{SO}(2)A^{-1}$.

The film compares two targets with $a=2$. In each panel every $M_\varphi=D^{1/2}R_\varphi C^{-1/2}$ fits both observations. The moving arrow shows $M_\varphi e_1$ for the same unit reference vector. Each tick is one unit from the centre.

- **Elongated footprint.** With $D=\operatorname{diag}(4,1/4)$, the squared stretch along the first axis is $4\cos^2\varphi+\tfrac14\sin^2\varphi$. It falls from 4 to 1/4 while the measured forms stay fixed.
- **Circular footprint.** With $D=I$, the arrow turns without changing length. The entire metric is fixed because $MCM^\top=I$ forces $M^\top M=C^{-1}=\operatorname{diag}(1,4)$.

The Lean result covers every compatible pair in this model. Relative strain is determined if and only if the reference forms are non-proportional or the current footprint is circular. Only a non-proportional reference guarantees recovery for every target in its orbit.

Passing the test establishes consistency with the model. It leaves open which motion occurred and whether any physical sample follows these laws.
