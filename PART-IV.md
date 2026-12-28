# DARC IV · Choosing the next view

A calibrated front observation may leave an entire circle of possible in-plane deformations. How many more views must a camera system take? In the exact local model, **at most two** whenever its available views can settle the question at all. Both the permitted views and the surviving deformations may form infinite sets.

On the same family of deformations, the minimum fixed list over all exact detectors has length two for the signed tangent map and one for a particular membrane-energy decision. With bounded error, even infinitely many available settings need not give a rule that always stops. The results below distinguish those cases.

[Try the camera positions](https://hcltech-robotics.github.io/DARC/#next-view) · [Lean entry point](formal/DARCIV.lean) · [Theorem index](formal/data/view-theorems.jsonl) · [Executable example](formal/IVtools/select_views.py)

Set the generating angle to 20°. At a side orientation of 60°, the two admissible motions give different answers to the energy question. At 135° they agree. A second independent side observation resolves the motion.

## The experiment

The system observes one registered material neighbourhood in a fixed state. It knows a positive-definite reference covariance `S = [[C,b],[bᵀ,v]]` with a **non-zero** mixed column `b`. A candidate is a pair `(M,s)`, with `det M > 0` and positive normal stretch `s`. The new covariance is

```text
T = diag(M,s) S diag(M,s)ᵀ .
```

There is no free transverse shear. The front covariance `D = M C Mᵀ` is common to the candidates. Calibrated angular evidence may reduce that set further via the height-adjusted precision form `L = M K Mᵀ`. A mechanical task requires any relevant reference and constitutive law as supplied inputs. The camera code does not infer them.

A permitted detector is an orthographic plane with calibrated axes, origin and positive pitch. Its footprint `F_d` is the restriction of the world covariance to that plane. One exact additional record consists of four registered full-line opacity samples from a single Gaussian with positive extinction weight, at the projected centre and three calibrated offsets. These recover the footprint. The view count excludes the supplied reference and the initial data. It counts additional records, irrespective of how many cameras take them. The state is unchanged between queries. An empty set of compatible trials indicates inconsistent data. The logical coverage tests are vacuous on the empty set and the reporting rule abstains.

## Where an extra camera can help

[Part II](THEOREMS.md) asks which motions agree with a given set of records. [Part III](PART-III.md) checks what follows for their energy or for a proposed update. Start with the same question here. If every compatible motion gives the same answer, stop. Otherwise choose a permitted detector that distinguishes motions with opposing answers.

There is a prior obstruction. A [symmetry of the entire optical state](formal/DARCIV/Intrinsic.lean) survives every view of that state. A task has a unique answer on a compatible orbit precisely when it is constant across the orbit. An asymmetric mechanical reference can make the energy vary even when the optical state is unchanged. This distinction is why the positive selection result uses a known reference with a nonzero mixed column. [Changing the reference between explanations](formal/DARCIV/Unknown.lean) and [changing the state between observations](formal/DARCIV/Limits.lean) lead to different obstructions.

With a known reference the [tilted-view rule](formal/DARCIV/Policy.lean) checks the remaining candidates after an oblique record. When their task values disagree, the opposite calibrated tilt separates them under the stated tilt conditions. The general selection rule below allows any available set of calibrated orthographic detectors.

## Exact selection

For a finite inventory, order the available cameras by practical preference. Read off the first viewing line different from the front. Then take the first line different from both. Antipodal rays represent the same line. Stop after zero, one or two selections as the available directions allow. Use the selected records to filter the compatible family. Answer only on agreement.

* `scan_spec` proves that this two-pass list algorithm retains every task the complete inventory could settle. Its inputs are exact tests of line equality. It never inspects a trial, samples an angle or evaluates a material law. Its purpose is to preserve information. A particular task may permit an earlier stop.
* `Geometry.three_views` and `Geometry.three_scans` prove the underlying projection fact. If two symmetric positive-definite covariances agree at the front with unit normal n, their difference is `n zᵀ + z nᵀ`. On a second non-frontal plane, equality forces z onto its viewing line. A third distinct line forces z to vanish. These projection statements do not require b ≠ 0. The step from a covariance to a signed trial uses the known live reference and the block transport.
* `two_iff` and `Protocol.exact_strategy_iff` extend the bound to any permitted set of exact detectors. A fixed list of length at most two exists precisely when the complete table, or equivalently some always-terminating adaptive strategy, determines the task. `design_minimal` minimises fixed-list length. `Sensor.from_snapshots` connects the result to the calibrated initial and follow-up records produced by the model.
* `Optima.costs` proves the two-versus-one comparison. Take C = K = I, b = (3/20,3/10), v = 1, D = L = diag(4,1), det M = 2. The compatible M are diag(2,1) times a rotation and every s > 0 is allowed. Each single detector misses some pair M and −M, possibly with different values of s. For A = diag(1/2,1), write W = ‖(MA)ᵀ MA − I‖²_F. A side plane spanned by (−1,1,0)/√2 and the normal measures a cross term z and normal variance t. Then W = (1+8z²/t)²−1. One record decides W ≤ 4, while the initial data alone permit both answers.

The general set-valued filter, score, minimisation and consensus tests are mathematical specifications. Arbitrary real predicates need not be computable. The geometry-only scan is executable given Boolean direction tests. It does not guarantee good conditioning for nearly parallel lines.

## A heuristic for the next view

For a [finite list of trials](formal/DARCIV/Design.lean), score a detector by how many pairs with opposing answers it separates. Among detectors tied on that count, maximise the smallest separation margin over all opposing pairs. Read the footprint and discard only trials inconsistent with that measurement. For a [continuum of trials](formal/DARCIVContinuum/Adaptive.lean), replace the count by three priorities. Prefer a detector separating every opposing pair, then one separating at least one such pair, then the remaining settings. If some opposing pair has overlapping error boxes at every setting, the whole menu cannot guarantee success. These rules concern correctness and stopping. They make no claim to minimise expected cost.

## Bounded error and stopping

Fix a set X of trials, a permitted set V and a label Q. For each detector d, every entry of its decoded footprint is known within an absolute bound ε(d) ≥ 0. The product model permits every combination of entrywise errors and detector errors, including zero realised error. The response table is fixed for a run. Querying a detector again returns the same value. No stochastic averaging is used. The bounds do not follow from raw pixel or intensity tolerances.

A pair v,w with Q(v) ≠ Q(w) requires some permitted d with

```text
max_ij |F_d(v)_ij − F_d(w)_ij| > 2 ε(d).
```

Equality leaves a shared midpoint reading. Call the property above, for every such pair, *separation*.

| Information or acquisition regime | Necessary and sufficient condition | Principal Lean result |
| --- | --- | --- |
| Complete table, any X and V | Separation | `policy_iff` |
| Finite menu, arbitrary X, adaptive finite stopping | Separation | `Protocol.finite_strategy_iff`, `finite_menu_iff` |
| Enumerable menu indexed by the natural numbers | For each trial and every table fitting that trial, some finite part of that table rules out all opposing labels | `Protocol.enumerate_iff` |
| Compact parameter space, continuous covariance, strictly positive allowances at each detector | Separation and a locally constant label on the parameter space | `compact_noisy_iff`, `compact_finite_iff` |
| Same predicted footprint, settings with arbitrarily small positive allowances in a sequence | Each trial has a positive neighbourhood in footprint space on which the answer agrees | `Refinement.refine_iff` |

A successful strategy is a single deterministic rule which returns a correct label in finitely many queries for every admissible trial and every fitting table. The number of queries may depend on the table. The continuum rule drops used views and filters the set with the actual measurement. It needs no counting measure or probability distribution on the candidate family.

**Why compactness matters.** Every successful finite run at the nominal readings is also compatible with nearby continuous states when all queried allowances are positive. Its answer therefore holds locally. If the parameter space is compact and the label locally constant, pairs with different labels form a compact set. Strict separation gives an open cover, hence a finite sufficient subcollection. The proof does not need a uniform lower bound on the errors. On a connected parameter family with continuous transported covariance, any always-correct, finitely terminating strategy must give a constant answer under those positive allowances.

**Sharp examples.** In the DARC family above, fixing s = 1 gives W(θ) = (1 + 9 sin²θ / 4)² − 1. For any 0 ≤ τ < 153/16, W ≤ τ changes truth value. `Boundary.cannot_stop` precludes guaranteed finite classification under strictly positive allowances even on this fixed-stretch curve. `Boundary.table_only` exhibits a separated family using arbitrarily precise settings for the same side plane. Distinct detector pitches index these ideal settings. No physical relationship between pitch and accuracy is asserted.

With s = 1, error in z at most 0.03 and a prior guarantee W ≤ 3 or W ≥ 5, `Guard.promised` proves that |measured z| ≤ 0.39 decides W ≤ 4. Without that promise, `Guard.safe` uses a conservative interval and may abstain. The cutoff by itself has no such universal guarantee.

If all positive stretches down to zero are allowed, any two front-compatible covariances approach the same limit as s tends to zero. For a finite menu of strictly positive allowances, `collapse_iff` then permits guaranteed classification only on prior agreement. Zero stretch is never an admissible state. For 0 < τ < 153/16 exclude only W = τ, keeping every positive s. `Precision.pointwise_only` gives a policy with pointwise finite stopping but no sufficient fixed finite list, using ideal side settings with errors 1/(n+1). This is a limit on fixed menus, not a lower bound on the depth of every adaptive tree.

## Reading the proofs

| Result | Lean source |
| --- | --- |
| Distinct projections and the two-pass rule | [Projection](formal/DARCIVContinuum/Projection.lean), [Scan](formal/DARCIVContinuum/Scan.lean) |
| Finite and infinite detector sets | [Exact](formal/DARCIVContinuum/Exact.lean), [Protocol](formal/DARCIVContinuum/Protocol.lean), [Instrument](formal/DARCIVContinuum/Instrument.lean) |
| One record for the threshold, two for the motion | [Optima](formal/DARCIVContinuum/Optima.lean) |
| Separation, stopping and the compact case | [Separation](formal/DARCIVContinuum/Separation.lean), [Enumeration](formal/DARCIVContinuum/Enumeration.lean), [Noise](formal/DARCIVContinuum/Noise.lean) |
| Error near a boundary, prior margins and refinement | [Boundary](formal/DARCIVContinuum/Boundary.lean), [Guard](formal/DARCIVContinuum/Guard.lean), [Precision](formal/DARCIVContinuum/Precision.lean) |

The projection argument, separation of error boxes and finite covers of compact sets are standard mathematics. The scope here is their application to a specific calibrated measurement and decision model. It does not cover arbitrary radiance fields or supply a missing material law.

## Reproduction

Use the [common verifier](VERIFICATION.md) from the repository root. With dependencies prepared, run `bash verify.sh`. For the Part IV entry point and numerical examples alone, run

```bash
cd formal
lake build DARCIV
lake env lean -DwarningAsError=true DARCIV.lean
python3 -B IVtools/select_views.py
python3 -B IVtools/test_views.py
```

The interactive figure uses floating-point arithmetic. The Python examples use exact rational arithmetic. The rank checks and energy interval tests are separate from Lean. The interval for *unknown* normal variance in the Python example follows the monotonicity of the rational expression in |z| and t > 0. The explicit Lean interval test in `Guard` fixes s = 1. The formal variable-stretch refinement theorem uses continuity of the exact formula.
