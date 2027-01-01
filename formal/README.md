---
pretty_name: DARC I · On the correspondence between mechanical deformation and specular light transport
license: mit
language:
- en
tags:
- lean4
- formal-verification
- computer-graphics
- inverse-problems
- mechanics
size_categories:
- n<1K
configs:
- config_name: default
  data_files:
  - split: theorems
    path: data/theorems.jsonl
---

# DARC I · Formal development

**On the correspondence between mechanical deformation and specular light transport**

**Chris von Csefalvay, Pranav Doma, Achyuthan Unni Krishnan, Tamás Földi** · [MIT licence](../LICENSE)

The first part of **Deformation–Appearance Reciprocity and Consistency** studies what a local deformation and two optical measurements can tell us about one another. Calibration is equivariant under a change of tangent coordinates induced by the deformation. The resulting action has two uses. Orbit membership tests consistency, and the stabiliser describes the remaining ambiguity.

[DARC](../README.md) · [Lean entry point](DARCOptics.lean) · [Correspondence theorem](DARCOptics/Correspondence.lean) · [Verification](../VERIFICATION.md)

## Main result

Work with real symmetric positive definite $2\times2$ forms $X=(C,K)$ and $Y=(D,L)$ in oriented orthonormal frames, and a real area reading $a$. The spatial channel uses covariance. The angular channel uses height-corrected slope precision. The action is

$$
M\cdot(C,K)=(MCM^\top,MKM^\top),\qquad M\in\mathrm{GL}^+(2).
$$

[`correspondence`](DARCOptics/Correspondence.lean) takes $X,Y,a$ as inputs. It does not assume a solution. Positive $a$ and the three determinant equalities below are necessary and sufficient for a solution $M_0$. All solutions form $M_0H_X$, where $H_X$ is the reference stabiliser. For this observation, all solutions have the same relative strain if and only if $K$ is non-proportional to $C$ or $D$ is circular.

| Reference | Compatible current footprint | Stabiliser $H_X$ | Relative metric $G=M^\top M$ |
|---|---|---|---|
| $K$ non-proportional to $C$ | Any | $\{I,-I\}$ | Unique |
| $K=bC$, $b>0$ | $D=cI$ | $A\,\mathrm{SO}(2)A^{-1}$ | Always $cC^{-1}$ |
| $K=bC$, $b>0$ | $D$ non-circular | $A\,\mathrm{SO}(2)A^{-1}$ | At least two distinct metrics |

Here $C=AA^\top$ with $\det A>0$. Both proportional cases admit a continuum of maps. The kernel of the action on all form pairs is exactly $\{I,-I\}$. A non-proportional reference is necessary and sufficient for recovery of strain **for every possible target** in the orbit. This uniform statement and the result for one observation have different quantifiers.

## Lean guide

The following declarations are in `DARC.Optics.Symmetry`. The [standalone audit](AuditSymmetry.lean) prints the key definitions, checks the three action instances and inspects the assumptions of the main results.

| Source | Declarations and interpretation |
|---|---|
| [Equivariance](DARCOptics/Equivariance.lean) | `formsAction` and `surfaceAction` check identity and composition. `calibration` is a `MulActionHom` over projection onto the tangent map. `calibration_equivariant` proves the commutation law, and `scan_action` connects it to the calibrated scans. |
| [Orbit](DARCOptics/Orbit.lean) | `readingAction` carries area as a coordinate. `orbit_iff_checks` includes the sign of $a$. `pencil_relative` proves the common determinant factor for every real $t$. `orbit_iff_signature` classifies pairs without a separate area reading. `measured_fibre` gives the exact coset, including the measured area. |
| [Stabiliser](DARCOptics/Stabiliser.lean) | `independent_stabiliser` gives the two signs. `proportional_stabiliser` proves conjugacy by a Cholesky frame. `stabiliserEquivSO2` is a group isomorphism to mathlib’s special orthogonal group. |
| [Identifiability](DARCOptics/Identifiability.lean) | `determined_iff` tests an arbitrary function on a non-empty fibre. `metric_stabiliser_iff` asks whether the target stabiliser consists of rotations. `metric_iff`, `strain_iff` and `circular_metric` give the pointwise result and the circular formula. |
| [Correspondence](DARCOptics/Correspondence.lean) | `fixes_all_iff` identifies the kernel. `uniform_strain_iff` handles all targets. `correspondence` combines existence, the fibre, the two stabilisers and pointwise strain. `observed_orbit` and `shell_action` link the scan and shell models to this action. |

The surface state $s=(C,P,z)$ contains raw slope covariance $P$ and positive relative relief height $z$. A step $(M,h)$ sends it to $(MCM^\top,h^2M^{-\top}PM^{-1},hz)$ with $h>0$. The calibration $\Phi(C,P,z)=(C,z^2P^{-1})$ satisfies $\Phi((M,h)\cdot s)=M\cdot\Phi(s)$. This formulation allows repeated height changes. The reference scan starts with $z=1$.

## Numerical example

With Python 3.10 or later and the standard library, run these commands from this directory.

```bash
python3 -B tools/test_joint.py
python3 -B tools/transport.py examples/transport.json
python3 -B tools/test_symmetry.py
```

The first program tests three cases. The second starts with weighted neighbour offsets and increments, produces the two scans and recovers the relative metric from their optical readings. The example gives squared stretches 4 and 1 and a unit membrane cost of 9 from rest. The third tests the action and the distinction between circular and elongated targets with exact rational arithmetic.

The floating-point estimator in `transport.py` remains conservative near proportionality. It can decline to return a metric even in the exact circular case. Its numerical threshold is separate from the proof over real numbers.

| Observations | Consequence in exact arithmetic |
|---|---|
| A sharper highlight in the wrong direction | Both individual determinants agree with area doubling. The mixed test gives 1,285 instead of 1,105. No common map exists. |
| Consistent measurements with independent shapes | Exactly two positive-determinant tangent maps, $M$ and $-M$. They have the same metric $M^\top M$. |
| Consistent measurements with proportional shapes | A continuum of tangent maps. A circular target still determines the metric. |

## Connection to physical observations

The [forward law](DARCOptics/Forward.lean) acts on an existing 3D extinction covariance and a separate microscopic slope covariance. The [material comparison](DARCOptics/Material.lean) explains why fixing a local reflection function gives a different prediction from deforming a fixed microscopic surface. For the latter, when relief follows bulk thickness, normal specular response $R$, centre optical depth $\tau=-\log(1-\alpha)$ and volume ratio $\nu$ satisfy

$$
R_1\tau_1^3\nu^2 = R_0\tau_0^3.
$$

The [inverse](DARCOptics/Joint.lean) uses calibrated opacity and directional specular measurements in an oriented frame tracking the normal. Let $C,D$ be the two footprint covariances, $K,K'$ the two microscopic slope precisions, $a=\tau_0/\tau_1$ the area ratio and $L=(a R_0/R_1)K'$. Use consistent normalised units. A common motion must satisfy $D=MCM^\top$, $L=MKM^\top$ and $\det M=a$.

For positive definite forms and positive $a$, [`Joint.compatible_iff`](DARCOptics/Compatibility.lean) proves that a solution exists exactly when

$$
\det D=a^2\det C,\qquad
\det L=a^2\det K,\qquad
\det(D+L)=a^2\det(C+K).
$$

[`Joint.two_maps` and `Joint.continuum`](DARCOptics/Compatibility.lean) classify the solutions. [`identifies_iff`](DARCOptics/Orientation.lean) gives the exact criterion for uniform metric recovery. The third determinant tests the combination of the two forms. It does not require another camera.

## Assumptions

- Track one isolated material patch before and after deformation. Use an invertible material moment, regular tangent fits, an unsheared normal direction, conserved extinction and full orthographic rays.
- Measure four opacities, one normal specular value and three pairs of oblique specular values per state. Supply calibrated reference slope precision or the required Fresnel ratios. The angular model assumes Gaussian slopes, single scattering, equal positive masking inside each pair and stable Fresnel ratios.
- The compatibility test starts with calibrated **forms**. Passing it does not validate the sensor, visibility, Fresnel calibration or the material law. Composite RGB values alone do not supply these observations. The inverse can be ill-conditioned near proportionality.
- The metric is relative to the starting state. To interpret it as strain from rest, retain the rest calibration. The proofs do not certify a numerical optimiser, a learned update or the behaviour of real materials.

## Verification

Use Lean 4.24.0, Lake, Bash, Git and Python 3.10 or later. The initial fetch requires network access. The compiler and mathlib cache are excluded from the package. The [manifest](lake-manifest.json) pins mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.

```bash
sha256sum --check --quiet SHA256SUMS
bash verify.sh --fetch
```

On a prepared checkout use `bash verify.sh`. Run `lake env lean -DwarningAsError=true AuditSymmetry.lean` to inspect the public interface separately. The audit matches **74 mechanics and 278 optics theorems**. The axiom union over 1,273 local library declarations, including generated dependencies, is `propext`, `Classical.choice` and `Quot.sound`. The [regression suite](tools/test_transport.py) checks 256 synthetic three-state examples. The [symmetry tests](tools/test_symmetry.py) use exact fractions. These tests do not establish accuracy on real materials.

## Dataset contents

The `theorems` split has one row for each of the 352 named public source theorems. The principal results appear first. [Index.lean](Index.lean) reads types and source ranges from the compiled environment. [The verifier](tools/verify_index.py) checks each row against its source, the original theorem reports and the compiled declaration inventory.

| Field | Meaning |
|---|---|
| `theorem`, `statement` | Fully qualified name and Lean’s printed type, including implicit arguments |
| `library`, `module` | Owning local library and import path |
| `source_file`, `start_line`, `end_line` | Relative source path and one-based inclusive lines |
| `declaration`, `file_sha256` | Source declaration with proof and SHA-256 of the complete source file |

Proof excerpts use their module’s imports, namespaces and section variables. Use the whole project for checking. The data are a source index. The rows share definitions and lemmas and do not constitute independent train and test sets.

## Context

[Xie et al.](https://arxiv.org/abs/2311.12198) and [Xu, Atashi and Xue](https://arxiv.org/abs/2610.04336) connect deformation to Gaussian rendering. [Atanasov et al.](https://cgg.mff.cuni.cz/wp-content/uploads/2022/07/Atanasov2022_Microsurface_Transformations.pdf) derive affine microsurface transformations. [Simultaneous diagonalisation](https://www.math.purdue.edu/~eremenko/dvi/511/lect4.14.pdf) explains the classical linear algebra behind the compatibility test. This release contributes a checked derivation for the specified coupled observations, their consistency test and the exact ambiguity. No claim of priority or experimental validation is made.

## Source checks

Each indexed theorem includes its module, source location and source file digest. The verifier compares the index with the compiled declarations and checks the axioms they depend on. The [figure generator](../figures/sample.py) uses the same input and physical model as the numerical example.
