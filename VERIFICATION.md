# Verification of the unified development

Use the [root verifier](verify.sh) from a clean checkout or an intact extraction. The script in [formal/](formal/verify.sh) is the preserved Part I check only.

## Environment

- Lean 4.24.0 and Lake, pinned by [lean-toolchain](formal/lean-toolchain). The Poisson extension uses the x86-64 Linux release at `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`.
- mathlib v4.24.0 at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. One [Lake configuration](formal/lakefile.toml) and [manifest](formal/lake-manifest.json) cover all four library targets and nine pinned external packages.
- Bash, GNU Coreutils, Git, Python 3.10 or later with the standard library. The current verification also runs on x86-64 Linux. The optional drawings do not enter the proof build.
- The archive contains no compiler, package checkout or build products. Set `LEAN_NUM_THREADS=2` to use the reference thread limit.

## Commands

Put the pinned toolchain on `PATH`. From the extracted `DARC/` directory use one of the following routes. The first permits dependency and cache retrieval. The second assumes the pinned dependencies and their compiled imports are already available.

```bash
export LEAN_NUM_THREADS=2
bash verify.sh --fetch
# or, with prepared external packages
bash verify.sh
```

For a clean local build with prepared packages, start from a fresh extraction and link only `formal/.lake/packages` to the existing pinned Lake package directory. Leave `formal/.lake/build` absent. Record the log outside the extracted tree, which is checked for complete manifest coverage. A successful run ends with `DARC I–III verification passed.`

For an individual mathematical check, run the following in `formal/` after preparing the dependencies.

```bash
lake build DARCIII
lake env lean -DwarningAsError=true IIItools/Consumer.lean
lake env lean -DwarningAsError=true IIItools/Audit.lean
lake env lean -DwarningAsError=true --run IIItools/Replay.lean
```

## Scope

Both [release](SHA256SUMS) and [formal](formal/SHA256SUMS) manifests must exist, be nonempty and validate before the toolchain starts. The verifier checks coverage, the import graph, inherited source digests, dependency HEAD revisions, source inventories and the compiler’s theorem types and locations. It tests an intact package control and six incomplete or inconsistent layouts. Checksums detect change relative to the supplied manifests. They are not a signature or independent evidence of origin.

| Library | Public source theorems | Local declarations |
|---|---:|---:|
| I · DARC and DARCOptics | 352 | 1,273 |
| II · DARCII | 139 | 530 |
| III · DARCIII | 104 | 496 |
| Total | 595 | 2,299 |

Part III adds the [plate law](formal/DARCIII/Poisson.lean), the [calibrated energy interval](formal/DARCIII/PoissonEvidence.lean) and the [sheet example](formal/DARCIII/PoissonExamples.lean). The public counts include named source theorems. The larger counts include definitions, private proofs and generated declarations. [The unified audit](formal/IIItools/Audit.lean) checks every local declaration transitively and rejects local axioms and unsafe or partial declarations. The allowed union is `propext`, `Classical.choice` and `Quot.sound`. The [recorded audit](verification/axioms-III.txt) includes named checks.

[Kernel replay](formal/IIItools/Replay.lean) starts from an environment containing only the external imports. It rejects local collisions and declarations the replay utility would skip, replays all local declarations and compares their types. The trust boundary includes Lean’s kernel and the pinned external libraries. This is a second check using the same kernel. A Git revision check alone does not authenticate installed binaries or local dependency build products.

[The dependency extractor](formal/IIItools/Dependencies.lean) reads local constants in the elaborated types and bodies. [The projection](formal/IIItools/graph.py) follows definitions and private helpers until it reaches another public theorem. The [result](formal/data/theorem-dependencies.jsonl) records 1,840 directed edges for 595 public theorems. A row lists the theorems its subject uses. Ten checks guard specific connections described in the [proof strategy](STRATEGY.md). This graph reports formal dependence, not the historical origin of an idea.

## Regression and external clients

The command reruns the Part I numerical and algebraic tests and the Part II absolute-sample, sign, sampling and finite-precision checks. It compiles the Part II [calibration](formal/IItools/Calibration.lean) and [sampling](formal/IItools/Sampling.lean) clients with warnings as errors and separately replays their 82 declarations against DARCII. These sit outside the 595 public theorems. The [Part III client](formal/IIItools/Consumer.lean) checks the two exact costs, a tampered optical weight, invalid evidence, grazing contact and inward motion. It also checks the same pull at Poisson ratios 1/4, −1/2 and −3/4 and the inclusion of two optically identical paths in the plate energy interval. None of these tests uses a trained model or validates a real sensor.

## Repository layout

The root manifest covers the tracked files, including the site, the figures and the retained Part I material. The formal manifest covers the single Lean project. The [site build](docs/README.md) is independent of the Lean toolchain. Its public output contains the three-part page and the citation. The original films remain in the repository for reference.

## Preserved sources

The input was the DARC II revision 2 package with SHA-256 `de5b4eea4e506f52412867804cd4903cc8df435d09d8f75288e9b5f0a0842d55`. It already contains Part I. [The Part I baseline](verification/part-I.sha256) covers 58 inputs, including the [original Lake configuration](verification/lakefile.part-I.toml). [The Part II baseline](verification/part-II.sha256) covers 99 inputs, of which 93 are identical in this tree. These include all inherited Lean files, both earlier theorem indexes and the original numerical tests.

The six revised entries are the root README, this guide, the root verifier, the formal checksum list, the active Lake configuration and the [Part II inventory checker](formal/IItools/check.py). Its Lake comparison now verifies the preserved [Part II configuration](verification/lakefile.part-II.toml) before allowing exactly the additional DARCIII target. The root checksum list is regenerated separately. The two configuration snapshots are provenance files outside the active Lake project.

[build.txt](verification/build.txt) and [part-II.txt](verification/part-II.txt) are historical Part II logs. The current verifier recomputes its own results. The earlier standalone archives are unchanged and are not bundled here.
