# DARC

**Deformation–Appearance Reciprocity and Consistency**

**Chris von Csefalvay** · [MIT licence](LICENSE)

DARC studies how deformation changes appearance and what optical evidence can tell us about deformation. Part I concerns a local material patch observed before and after a change of shape.

[A gummy bear under tension](film/DARC-I-introduction.mp4) is a silent, 78-second introduction. Follow a reflection on a stretching gummy bear, then see how a single black dot reveals a half-turn. [Visual transcript](film/introduction/TRANSCRIPT.md) · [Blender and Manim sources](film/introduction/)

A stretch can widen a footprint and narrow a specular lobe. After calibration, the footprint covariance and the corrected slope precision transform by the same rule. An orientation-preserving tangent map acts on the pair by simultaneous congruence.

$$
M\cdot(C,K)=(MCM^\top,MKM^\top), \qquad M\in\mathrm{GL}^+(2).
$$

The [correspondence theorem](formal/DARCOptics/Correspondence.lean) gives three determinant tests for whether one map can explain both measurements. The stabiliser describes all remaining solutions. For compatible observations, relative strain is unique exactly when the reference forms are non-proportional or the current footprint is circular. The sign of the tangent map remains ambiguous.

[Lean guide](formal/README.md) · [Verification](VERIFICATION.md) · [A3 poster](DARC-I-figures.pdf) · [Film, 2 min 28 s](film/DARC-I-film.mp4) · [Short version, 2 min 18 s](film/DARC-I-film-short.mp4)

![A stretch, the joint consistency test and two cases for recovering strain](DARC-I-figures.png)

## Reproduction

Run the numerical examples with Python 3.10 or later. These tests use only the standard library.

```sh
python3 -B formal/tools/test_joint.py
python3 -B formal/tools/test_symmetry.py
python3 -B formal/tools/test_transport.py
```

To check both Lean libraries and the [352 indexed theorems](formal/data/theorems.jsonl), use Lean 4.24.0, Lake, Bash, Git and Python. The [manifest](formal/lake-manifest.json) pins mathlib.

```sh
cd formal
sha256sum --quiet --check SHA256SUMS
bash verify.sh --fetch
```

Omit `--fetch` with prepared dependencies. The [verification report](VERIFICATION.md) also describes the separate check of the exported statements.

## Figures and animation

Run `python3 -B build_figures.py` from the repository root with Typst 0.14.2 and Geist Sans installed. The four figures, the poster and the [transport plots](formal/docs/transport.pdf) use Geist Sans, black, white and purple (`#5F1EBE`). The [Typst sources](figures/) use the same [synthetic example](formal/examples/transport.json) as the numerical tests. The [Manim sources](film/source/) include [rendering instructions](film/source/README.md) and [viewing notes](film/source/NOTES.md).

The proofs concern exact, calibrated measurements under the stated physical model. A successful test establishes consistency. It cannot establish which motion occurred or whether a real material follows the model.

## Attribution and licence

© 2026 Chris von Csefalvay. DARC is available under the [MIT licence](LICENSE). [Citation metadata](CITATION.cff) is included.

The HCLTech name, logo and “Supercharging Progress” tagline are marks of HCL Technologies Limited. The MIT licence grants no rights to these marks.
