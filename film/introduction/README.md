# DARC I · A gummy bear under tension

**Chris von Csefalvay**

Deformation–Appearance Reciprocity and Consistency

A patch on a gummy bear doubles in width. A flash catches it from straight ahead, then from a little to one side. The change in brightness gives us a second clue about the stretch. A black dot shows how a half-turn can escape both measurements.

The film runs for 78 seconds at 1920 × 1080 and 30 frames per second. It is silent and has six chapter marks. [Visual transcript](TRANSCRIPT.md)

## Reproduction

Run the commands in the directory containing `render_intro.py`. In the repository this is `film/introduction/`, which shares `ink.py`, `mechanics.py`, `assets/HCLTech.svg`, `requirements.txt` and the licence with `../source/`. The standalone archive includes these files locally.

The release used Linux on ARM64, Python 3.12.3, Blender 4.0.2 with Cycles on the CPU, Manim Community 0.19.0 with Cairo, FFmpeg and FFprobe 6.1.1, and Geist Sans registered with Pango as `Geist`. Install the regular, medium, semibold and bold faces. Manim needs the Cairo and Pango development libraries and pkg-config when building its Python bindings. This film uses no TeX.

**1. Build the mould.** The geometry step used NumPy 2.4.1, SciPy 1.17.1 and scikit-image 0.26.0 in a separate Python environment. The sampling interval below yields 161,998 vertices and 323,992 triangles on the reference system.

```sh
python3 -m venv .build/geometry
.build/geometry/bin/python -m pip install numpy==2.4.1 scipy==1.17.1 scikit-image==0.26.0
.build/geometry/bin/python -B mould.py --step 0.015
```

**2. Render the 167 poses.** Blender needs NumPy. The script builds the studio, lighting, material and bubbles from scratch. The reference run used two CPU threads. No external model or texture is needed.

```sh
blender -b --factory-startup -t 2 --python-exit-code 4 --python studio.py -- --bake
```

Completed images in `.build/bear/` are reused. For a fresh bake after changing the geometry, materials or motion, move that directory aside first. Use the full bake for matching frames. Rendering an isolated pose can change Blender’s generated texture coordinates.

**3. Render the film.** The runner checks the source data before rendering and verifies the picture track, duration and chapters after encoding. It writes `DARC-I-introduction.mp4` next to the script.

```sh
requirements=requirements.txt
test -f "$requirements" || requirements=../source/requirements.txt
python3 -m venv .build/animation
. .build/animation/bin/activate
python -m pip install -r "$requirements"
python -B checks.py
python -B render_intro.py
```

To inspect individual frames, use a chapter number and seconds within that chapter. Previews appear in `.build/qa/`. The last two commands below replace one full-resolution chapter and rebuild the film after a complete render.

```sh
python -B render_intro.py --width 960 --stills 1@6.9 3@4 3@11 4@18 5@12 6@6
python -B render_intro.py --shot 4
python -B render_intro.py --join
```

## Link to the DARC I example

The bear gives the viewer a point of reference. Its shape and highlights come from a three-dimensional Blender scene. The measurements in the diagrams come from the calibrated example in `mechanics.py`. No measurements were extracted from the rendered sweet. The triangle mesh belongs to the film’s artwork.

- The central horizontal scale of the mould is `s`. The depth there scales by `1/s`. The continuous warp preserves local volume. The projected white oval locates the example patch schematically.
- In the close-up the horizontal wavelength grows by `s` while relief shrinks by `1/s`. Horizontal slopes therefore scale by `1/s²`. The two violet rays obey the law of reflection at the marked points.
- The flash and camera share a direction. The bars show specular response on one linear scale, at fixed incident irradiance. For `s = 2`, the ratio to the initial response is 8 at normal incidence and approximately 0.004425 at `arctan(1/4)`, displayed as 14°. These values depend on the example’s fixed normal, attached relief, slope distribution and masking law.
- Each dot samples a viewing direction proportional to `(x,y,1)`. Purple marks directions near or above half of the current peak, with a smooth transition through that threshold. The pattern describes a range of angles. The bars carry the absolute comparison.
- The initial footprint and corrected slope precision are `C = diag(1, 1/4)` and `K = diag(16, 16)`. The stretch gives `D = diag(4, 1/4)` and `L = diag(64, 16)`. A quarter-turn of the optical pattern alone gives `L′ = diag(16, 64)`. Both individual determinants still scale by four. The joint determinant `det(D + L′)` is 1285, whereas `4 det(C + K)` is 1105. This rules out a common deformation under the model. The discrepancy alone cannot tell us why.
- For the compatible pair, `M = diag(2, 1)` and `-M` give identical observations. The extra off-centre mark distinguishes them. The comparison concerns the two final measurements. A match establishes consistency and leaves the actual path open.

## Licence

© 2026 Chris von Csefalvay. MIT licence. The HCLTech name, logo and “Supercharging Progress” tagline are marks of HCL Technologies Limited. The licence grants no rights to these marks.
