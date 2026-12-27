# DARC I · Verification of the equivariance results

The DARC and DARCOptics libraries passed a clean project build on Spark, Linux ARM64, with Lean 4.24.0 and the [pinned mathlib revision](formal/lake-manifest.json). The project had no previous local build products. The compiler and compiled external dependencies were already available. Two CPU threads were used. The [build log](verification/verify.txt) and [public interface audit](verification/symmetry.txt) record the results.

## Reproduction

From the repository root, with the [toolchain](formal/lean-toolchain), Lake, Git, Bash and Python 3.10 or later available, run

```sh
sha256sum --quiet --check SHA256SUMS
cd formal
sha256sum --quiet --check SHA256SUMS
export LEAN_NUM_THREADS=2
bash verify.sh --fetch
lake env lean -DwarningAsError=true AuditSymmetry.lean
```

The first invocation with `--fetch` needs access to the upstream dependencies. On a prepared checkout, use `bash verify.sh`. The last command repeats the interface check with its output visible. The repository contains the proof sources and index. It excludes the toolchain, dependency cache and compiled modules.

The [additional import check](verification/Consumer.lean) instantiates mathlib’s orbit–stabiliser equivalence and checks the exported criterion against explicit real matrix equations. Run it from the same `formal/` directory. If the quotient module is already cached, omit the first command.

```sh
lake exe cache get Mathlib.GroupTheory.GroupAction.Quotient
lake env lean -DwarningAsError=true ../verification/Consumer.lean
```

## Results

| Check | Result |
|---|---|
| Lean source index | 74 mechanics and 278 optics theorems, 352 in total |
| Additions | 55 public theorems in five modules and a separate importing audit |
| Existing statements | All 297 previous index entries matched field for field, including declarations and file digests. Only the aggregate import file changed among the original 37 Lean files. |
| Declaration audit | 1,273 local library declarations, including private and generated auxiliaries |
| Axiom union | `propext`, `Classical.choice` and `Quot.sound` |
| Interface checks | Three group actions, an equivariant calibration map, a group isomorphism to the special orthogonal group and 20 exported definitions or theorems inspected for axioms |
| Lean examples | Negative area excluded. A proportional circular target determines strain. A proportional elongated target does not. |
| Exact arithmetic | 248 positive-determinant integer maps, five evaluations of each determinant polynomial, 33 conjugated rotations giving one metric for a circular target and 32 distinct metrics for an elongated target |
| Numerical regression | Three joint cases and 256 synthetic three-state trials with seed 1717 passed. Maximum absolute errors for composition, metric and reciprocity were $2.44\times10^{-15}$, $1.09\times10^{-13}$ and $2.78\times10^{-16}$. |

[`AuditOptics.lean`](formal/AuditOptics.lean) traverses the transitive axiom dependencies of the two libraries. [`Index.lean`](formal/Index.lean) reads theorem types and source ranges from the compiled environment. The [verifier](formal/tools/verify_index.py) compares these with the source, including proof text and file hashes, and checks the [theorem index](formal/data/theorems.jsonl) byte for byte.

## Scope

The [theorem guide](formal/README.md) lists the assumptions. The [correspondence theorem](formal/DARCOptics/Correspondence.lean) concerns exact calibrated, positive definite real forms in dimension two, with positive orientation. Theorems about the optical scan additionally require the specified material and measurement model. Equivariance here concerns calibration and tangent deformation. It makes no claim about raw image intensities.

The rational tests illustrate the mathematics. The floating-point estimator can report an inconclusive result near proportionality, including at an exactly circular target. There is no certified noise threshold, real-material validation, proof of an optimiser or independent external review in this package.
