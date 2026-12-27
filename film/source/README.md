# DARC I · Manim film

**On the correspondence between mechanical deformation and specular light transport**

DARC stands for Deformation–Appearance Reciprocity and Consistency. A simulator predicts changes in appearance from motion and a material law. A robot may need to infer motion from optical observations. The film follows two ways to reach the same calibrated observations. This equivariance makes it possible to test whether one deformation accounts for both measurements and to determine which physical quantities all solutions share.

The silent film runs for **2 min 28 s** at **1920 × 1080, 30 frames/s**. It contains seven seekable chapters. [Viewing notes](NOTES.md) give the equations, assumptions and numerical values in text. The source package is self-contained apart from software and fonts. It uses no downloaded imagery, recordings, network services, GPU or external datasets at render time.

## Reproduction

The tested platform was Linux ARM64 with Python 3.12.3, Manim Community 0.19.0 using Cairo, FFmpeg 6.1.1 with FFprobe, PyAV 13.1.0 and TeX Live 2023. Supply Pango, Cairo, a working LaTeX installation including `standalone`, `amsmath`, `amssymb` and `bm`, and `dvisvgm`. A typical Debian or Ubuntu environment uses `pkg-config`, `libcairo2-dev`, `libpango1.0-dev`, `ffmpeg`, `texlive-latex-extra`, `texlive-fonts-recommended`, `texlive-science`, `dvisvgm` and the Python development headers.

Install [Geist and Geist Mono](https://github.com/vercel/geist-font) and [STIXGeneral](https://www.stixfonts.org/) where Pango can find the families `Geist`, `Geist Mono` and `STIXGeneral`. The renderer checks those names. On Linux the original STIX family is available as `fonts-stix`. Font and renderer versions can affect antialiasing, glyph metrics and compressed bytes.

From the directory containing `render.py`, run the following in a shell.

```sh
sha256sum -c SHA256SUMS
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python -B mechanics.py
python -B render.py
```

The last command renders the seven scenes in order and checks the final stream and chapter durations. It writes `DARC-I-film.mp4` beside the sources. It keeps intermediate movies, TeX and previews in `.build/`. A rerender replaces the output for the requested resolution. The 1080p film has 4,440 frames. A small timed-text or data stream represents MP4 chapter marks.

### Editing

The commands below sample local chapter times in seconds, render a smaller draft, then demonstrate rerendering one HD chapter after a complete HD render.

```sh
python -B render.py --width 960 --stills 2@16 3@25 4@17 5@10 5@19 6@7 7@11.5
python -B render.py --width 960 --fps 12
python -B render.py --shot 5
python -B render.py --join
```

The first command puts PNGs in `.build/qa/`. Chapter numbers start at one. The smaller draft has a separate filename. Rebuild every chapter affected by a shared code change before joining.

| File | Contents |
|---|---|
| `mechanics.py` | Deformation and calibration, opacity, reflection, contours, both proportional families and numerical checks |
| `ink.py` | Manim geometry, colours, Pango text, MathTex and timing |
| `darc.py` | The projected material patch and the coupled stretch experiment |
| `inference.py` | The equivariance diagram, orbit test and incompatible quarter-turn |
| `limits.py` | The stabiliser, coset of solutions and two cases for strain |
| `film.py` | Manim scenes, chapter order and durations |
| `render.py` | Rendering, preview frames, lossless concatenation of encoded clips and stream checks |
| `requirements.txt` | Tested Python package versions |

The scripts use a 1920 by 1080 coordinate grid. Manim draws the vector geometry and mathematical glyphs afresh at each time. Every position contour uses the same unit scale horizontally and vertically. Angular plots have separate, labelled scales. The opening grid is an orthographic view of a schematic three-dimensional surface.

## Numerical checks

The self-test checks 101 stretches and 201 rotation angles. It compares the two routes through calibration, including a second non-diagonal map and another change in height. It also checks the stabiliser, the coset formula and the metrics of both target families.

## Scope

The [Lean proofs and numerical reference implementation](../../formal/) are in the same repository. The film illustrates the theorem for calibrated data. Its plots are synthetic. Numerical checks of this rendering code are distinct from the Lean verification of the underlying mathematics.
