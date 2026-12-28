# DARC II · Acquisition and calibration

**Check the signed tilt convention independently at each state.** With a nonzero reference mixed column, interchanging the two oblique scans at the target alone gives a unique, fully consistent answer with the opposite sign. Even a zero residual on every ray and angular reading cannot detect that error.

## Calibration

1. Register the same patch and its centre in all views. Record the oriented normal, tangent axes, detector handedness, signed tilt, pixel scale and sampling offsets for each rig.
2. Before relying on signed motion, use a reference with an independently known nonzero mixed column in the rig frame. Check the recovered direction and the detector labels for both states. An aligned reference with zero mixed column cannot test the sign. An incorrect or unresolved convention makes the signed result unreliable.
3. For the joint experiment, supply the shared normal-incidence Fresnel factor and the absolute normal, oblique and masking factors for every angular pair at both states. Measure or calibrate these factors independently of the returns being tested. The stipulated stable Fresnel ratios support the ratio calculation. Predicting the seven absolute returns needs the individual factors.
4. Fit one positive extinction weight per state from the front peak and recovered footprint. The weight must explain every detector in that state. Check weight conservation across states for the joint model. The spatial inverse alone permits different positive weights.

A calibration procedure for a real sensor is outside the proof. These steps identify information that the mathematical experiment takes as given.

## Absolute checks

The default experiment records 12 opacities and seven BRDF values per state. Reconstruct each covariance and reproject every sample. A failed comparison excludes that explanation under the calibration used. It does not identify the cause.

| Target alteration | Information preserved | Consequence under fixed calibration |
|---|---|---|
| Double both returns in the first angular pair | All pair ratios and recovered slope precision | Absolute angular reprojection fails |
| Double the optical depth of all four plus rays | Within-detector ratios and reconstructed spatial covariance | The plus detector disagrees with the common weight |
| Exchange the complete plus and minus scans | Front detector, angular law and consistency of all raw readings | The decoded map changes from $M$ to $-M$ for a nonzero reference column |

[Calibration.lean](formal/IItools/Calibration.lean) checks the first two exclusions in `reject_both` and the third case in `swap_target` and `swap_unique`. These are different outcomes. Rejecting a swap solely on the model residual would reject a valid explanation.

## Eight fixed spatial readings

[Sampling.lean](formal/IItools/Sampling.lean) defines the input as `Fin 8 → ℝ`. In each state retain the following samples. Here $d>0$ is the calibrated offset for that state.

| Detector | Offsets | Count |
|---|---|---:|
| Front | $(0,0),(d,0),(0,d),(d,d)$ | 4 |
| Plus | $(0,0),(0,d),(d,d)$ | 3 |
| Minus | $(0,0)$ | 1 |

Use the four front values to recover $C$ and the extinction weight $w$. Put $e=C_{22}>0$ with one-based indices and $\tau=-\log(1-\alpha)$. Let $D_\pm$ be the determinants of the two tilted footprints. Their centre readings give

$$
D_\pm=\left(\frac{w}{2\pi\tau_\pm(0)}\right)^2.
$$

The tilted footprints have the same second diagonal entry $e$. Write $x_\pm$ for their off-diagonal entries and $A_\pm$ for their first diagonal entries. Set $q(p)=-2\log(\tau_+(p)/\tau_+(0))$. The two offsets in the **same plus detector** give

$$
q(d,d)-q(0,d)=\frac{d^2}{D_+}(e-2x_+).
$$

Hence

$$
x_+=\frac12\left(e-\frac{D_+}{d^2}\,[q(d,d)-q(0,d)]\right),
\qquad x_-=2cC_{12}-x_+,\qquad
A_\pm=\frac{D_\pm+x_\pm^2}{e},
$$

where $c$ is the tilt cosine. The original three-view inverse now applies to the reconstructed footprints. Neither the true covariance nor the extinction weight is supplied to the inverse.

- `from_eight` recovers the local covariance and weight from registered rays.
- `same_fibre` preserves the full set of compatible joint motions for individually valid spatial scans, including inconsistent angular data and ambiguous motions. The missing spatial samples are existentially quantified.
- `signed_eight` carries the nonzero-column criterion and signed decoder through to generated pairs. The joint experiment still uses the seven angular readings.

A discarded measurement cannot be checked for corruption. Keep the full 12 spatial readings when redundant checks matter.

### Limits of a seventh ray

Taking the four front readings, the two tilted centres and one offset in **each** tilted detector costs eight readings. Taking both alternatives for the last offset costs nine. The fixed eight-reading design above instead uses both offsets in a single detector.

The first six readings alone can be identical across a whole family of distinct covariances. In local coordinates take

$$
S(b)=\begin{pmatrix}1&0&0\\0&1&b\\0&b&1+b^2\end{pmatrix}.
$$

Each is positive definite. The front footprint is the identity and the two tilted determinants are one. For fixed positive weight, a rule using only those six values chooses the same detector and offset $u$ throughout this family. With $t$ the signed sine of the chosen tilt and $r=tb$, the exponent depends on

$$
(u_1-r u_2)^2 + u_2^2 .
$$

If $u_2=0$ this is constant. Otherwise the choices $r=u_1/u_2\pm1$ give identical readings. The Lean theorem `seventh_alias` constructs different valid scans with identical retained values for any such policy. This obstruction concerns the specified first six readings and one further ray in either tilted detector. It leaves other layouts and global minimality open.

## Finite precision

With $C=I$, $v=s=h=d=w=1$, tilts of $\pm45^\circ$ and $b=(0.001,0)^\top$, the maps $I$ and $-I$ exchange tilted variances $1.001$ and $0.999$. Their largest opacity difference is about $0.00013574$. Rounding each opacity to the nearest multiple of $1/255$ gives identical codes on all 12 rays. The angular returns agree exactly.

The [numerical test](formal/IItools/test_reconstruction.py) reproduces this example. The $10^{-9}$ tolerance is specific to the synthetic floating-point checks. It gives neither a sensor threshold nor a guarantee of stable sign recovery.
