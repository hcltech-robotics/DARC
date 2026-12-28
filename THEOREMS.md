# DARC II · Theorem guide

All names below are in `DARC.Optics.Signed` unless qualified otherwise. The [source index](formal/data/signed-theorems.jsonl) gives the precise types, line ranges and proof text. The results concern exact observations of one local material neighbourhood at two states.

## Stabiliser intersection

Let $G$ act on $X$ and $Z$. Write $G_x$ and $G_z$ for the reference stabilisers. The diagonal action has

$$
G_{(x,z)}=G_x\cap G_z.
$$

If $g$ takes $(x,z)$ to the observed pair $(y,w)$, all solutions are exactly $g(G_x\cap G_z)$. Indeed, $n$ gives the same observations if and only if $g^{-1}n$ fixes both references. A trivial intersection gives uniqueness **provided the observations are jointly attainable**. The identity subgroup alone cannot establish existence.

[Intersection.lean](formal/DARCII/Intersection.lean) proves `stabiliser_intersection`, `joint_fibre`, `joint_injective_iff` and `joint_unique_iff` for general group actions. `augmented_unique_iff` retains Part I’s independent area coordinate. `half_turn_obstruction` rules out any extra channel that remains invariant under the half-turn.

## Physical model and directed measurement

Use oriented orthonormal frames $B_0,B_1$ whose third columns track the respective physical normals. Their in-plane axes need not track a material direction. The world linear map is

$$
A=B_1 \begin{pmatrix} M&0\\0&s\end{pmatrix} B_0^\top,
\qquad \det M>0,\quad s>0.
$$

The reference three-dimensional extinction covariance is positive definite. In the initial frame it has tangent block $C$, mixed column $b$ and normal variance $v$. Transport by $A$ gives, in the final frame,

$$
D=MCM^\top,\qquad b'=sMb,\qquad v'=s^2v.
$$

It follows that $u=b/\sqrt v$ and $w=b'/\sqrt{v'}$ satisfy $w=Mu$. The evidence for a direction is the correlation of a tangent displacement with signed depth. Reversing the tangent map preserves $D$ and reverses $b'$. The orientation of the normal and the labels of the tilted views are essential calibration data.

[Correlation.lean](formal/DARCII/Correlation.lean) proves these identities and `reversal_iff`. [Augmented.lean](formal/DARCII/Augmented.lean) constructs an action on the full material state. Its observation intertwines that action with the action on the calibrated forms and the directed vector, in `augmented_equivariance` and `observationHom`.

## Reconstruction from opacity

A detector observes the integral of a centred Gaussian extinction density along a full parallel ray, converted to opacity. At the registered centre and three offsets $(d,0),(0,d),(d,d)$ with $d>0$, let $\tau=-\log(1-\alpha)$. For its two-dimensional covariance $F$,

$$
-2\log\frac{\tau(p)}{\tau(0)}=p^\top F^{-1}p.
$$

The first two offsets give the diagonal entries of $F^{-1}$ after division by $d^2$. The diagonal offset determines the off-diagonal entry by subtraction. The centre amplitude cancels. After recovering $F$, the extinction weight is $2\pi\sqrt{\det F}\,\tau(0)$.

Use a front detector with axes $(e_1,e_2)$ and two detectors with axes $(c e_1\pm t n,e_2)$, where $c^2+t^2=1$ and $ct\ne0$. Let $F_+,F_-$ be the two oblique footprints. With one-based subscripts,

$$
b_1=\frac{(F_+)_{11}-(F_-)_{11}}{4ct},\qquad
b_2=\frac{(F_+)_{12}-(F_-)_{12}}{2t},\qquad
v=\frac{(F_+)_{11}+(F_-)_{11}-2c^2 C_{11}}{2t^2}.
$$

The proof starts at the ray integral. [Views.lean](formal/DARCII/Views.lean) and [Rays.lean](formal/DARCII/Rays.lean) give `recover_cov`, `from_rays` and `world_from_rays`. [Instrument.lean](formal/DARCII/Instrument.lean) proves `Rig.valid_iff` by testing positivity and reproducing all twelve readings. This prevents spurious solutions from total division and logarithms on invalid inputs.

## Reduced acquisition and calibration

[Eight fixed spatial readings](formal/IItools/Sampling.lean) suffice to reconstruct the weight and covariance on valid scans. The data type is `Fin 8 → ℝ`. The full solution set for the joint problem is preserved if both spatial scans are individually valid. The first six observations consisting of the front and the two tilted peaks cannot always be completed with one further ray in either tilted detector, even if the detector and the offset depend on those six values. [Derivation and exact scope](ACQUISITION.md).

[Calibration checks](formal/IItools/Calibration.lean) prove that doubling either the two returns of the first angular pair or all four plus-detector optical depths cannot give a coupled explanation under unchanged calibration. Swapping the complete tilted scans only at the target preserves the full forward law for the opposite map. With $b\ne0$, the altered record has the unique signed solution $-M$. Reprojection therefore cannot validate the tilt convention itself.

## Signed inverse

Write $J=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$ for a positive quarter-turn. The implementation uses `quarter` with the opposite sign and negates it. Complete $u$ using the spatial form,

$$
V(C,u)=\left[u,\;\frac{CJu}{\sqrt{\det C}}\right].
$$

This frame is invertible when $u\ne0$ and satisfies $V(MCM^\top,Mu)=M V(C,u)$. Hence

$$
M=V(D,w)V(C,u)^{-1}, \qquad s=\sqrt{v'}/\sqrt v .
$$

For positive definite $C,D$ and $u\ne0$, existence and uniqueness for the directed spatial problem are equivalent to $w^\top D^{-1}w=u^\top C^{-1}u$. For the full pair of forms the decoded map must also have the measured determinant and carry the angular form. See [Decoder.lean](formal/DARCII/Decoder.lean), especially `spatial_unique_iff`, `directed_stabiliser_iff` and `signed_correspondence`.

[Reconstruction.lean](formal/DARCII/Reconstruction.lean) proves `optical_reconstruction` for independently calibrated rigs. The spatial inverse on generated observations permits the two unknown positive extinction weights to differ. The joint consistency test, which uses peak attenuation to determine area, imposes one conserved weight. [Shell.lean](formal/DARCII/Shell.lean) proves `shell_reconstruction` for regular shell frames, including recovery of the Part I world map and its action on both tangent columns.

## Joint optical evidence

Let $P$ be the positive definite covariance of microscopic slopes and $h>0$ the relief scale. Part I’s angular law is

$$
Q=h^2 M^{-\top} P M^{-1},\qquad
K=P^{-1},\qquad L=h^2 Q^{-1}=M K M^\top.
$$

The seven angular readings consist of a normal-incidence response and coaxial and mirror responses at three slope offsets. The model supplies positive calibrated Fresnel and masking factors and preserves the stipulated Fresnel ratios. The ratio of the front peak attenuations gives $a=\det M$. With normal BRDF readings $R_0,R_1$, the relief is $h=\sqrt{aR_0/R_1}$. No equality between $h$ and $s$ is required.

| Question | Checked result |
|---|---|
| Can any motion explain the raw readings? | [`optical_existence_iff`](formal/DARCII/Fibre.lean) first validates the sensor readings, then tests the measured forms and directions. No solution is assumed. |
| Which motions explain them? | [`Validated.optical_fibre`](formal/DARCII/Fibre.lean) identifies the full set of physical explanations with the stabiliser coset. `two_maps` and `rotation_family` classify the zero-direction branch. |
| Is the motion unique? | [`coupled_unique_iff`](formal/DARCII/Specular.lean) is equivalent to a test using only the readings and calibration. `coupled_parameters_iff` also fixes $s,h,P$. |
| When do generated observations determine the signed motion? | [`signed_observability`](formal/DARCII/Correspondence.lean) proves the exact condition $b\ne0$ and returns the original map and parameters. |

When $u=0$, the target vector must vanish too. The remaining test is exactly Part I’s positivity and determinant criterion,

$$
a>0,\quad \det D=a^2\det C,\quad \det L=a^2\det K,\quad
\det(D+L)=a^2\det(C+K).
$$

For arbitrary data a failed uniqueness test alone conflates incompatible and ambiguous readings. Run the existence test first. The [specular test](formal/DARCII/Specular.lean) checks the absolute BRDF readings in addition to using their ratios.

## Worked examples

### A proportional pair

The [external Lean example](formal/IItools/Consumer.lean) sets $C=\operatorname{diag}(1,1/4)$, $P=C^{-1}$, $b=(5/16,0)^\top$ and $v=1$. Thus $K=C$. The true parameters are $M=-\operatorname{diag}(2,1)$, $s=1/2$ and $h=3/4$. Part I alone admits a rotation family.

The recovered direction changes from $(5/16,0)^\top$ to $(-5/8,0)^\top$. Completing the frames yields precisely the negative representative. The example checks uniqueness, the recovered sign and both different scales.

### One repeated tilt

Suppose the reference covariance is unknown. With only the front and a fixed $+45^\circ$ oblique view, consider two starts with the same $C$ as above, the same extinction weight and the same angular law.

| Start | $b_1$ | $b_2$ | $v$ | $M$ | $s$ |
|---|---:|---:|---:|---|---:|
| A | $5/16$ | $0$ | $1$ | $\operatorname{diag}(2,1)$ | $1/2$ |
| B | $-3/16$ | $0$ | $2$ | $-\operatorname{diag}(2,1)$ | $1/2$ |

Both observed oblique variances along the tilted axis change from $21/16$ to $39/16$. The other entries and all front-view data coincide too. The missing opposite view has distinct initial variances $11/16$ and $27/16$.

[`OneTilt.one_tilt_insufficient`](formal/DARCII/OneTilt.lean) proves the obstruction for every fixed nondegenerate tilt repeated in the same local coordinates. The two candidates agree on every opacity ray in the retained detectors and on the final slope covariance. This example leaves adaptive designs and a previously known initial covariance open.

## Model boundaries

- **Aligned reference.** [`aligned_splat_zero`](formal/DARCII/Shell.lean) proves $b=0$ for Part I’s aligned construction. [`indistinguishable`](formal/DARCII/Correspondence.lean) proves that $M$ and $-M$ then give identical full spatial covariances, arbitrary spatial rays and angular slope covariances.
- **Unknown shear.** Keep the same tangential slope law but allow a tangential component in the image of the normal. [`free_shear_obstruction`](formal/DARCII/Shear.lean) constructs the alternative block map $\left(\begin{smallmatrix}-M&2Mb/v\\0&s\end{smallmatrix}\right)$. It preserves the entire predicted output, even for fixed $S$ and $b\ne0$. Physical laws coupling shear to appearance would require a separate analysis.
- **Conditioning.** The inverse divides by $ct$, $t^2$ and the determinant of the completed frame. Exact identifiability gives no error bound for small tilts, weak mixed covariance, saturation or calibration error.
- **Interpretation.** These are two-state results about a registered patch in a specified forward model. No new claim is made about unknown sensor calibration, inverse rendering of composite pixels, actual material behaviour, causal history or optimisation.
