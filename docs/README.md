# DARC project page

Open [index.html](index.html) in a browser. Drag any of the three [Stanford Bunny views](index.html#lacquer) to rotate all three together. The views show the lacquered surface, its specular reflection and a choice of deformation measures. The overview below them offers three reading levels. The worked examples, README and proof reader work offline. Links to the repository and the literature open external sites.

The contents link directly to Parts I–IV. The proof reader covers 971 indexed theorems across 116 Lean modules, including 104 theorems in Part III and 376 in Part IV. Each entry shows the source, statement, proof and direct dependencies in the index.

In Part II, [position a second camera](index.html#ambiguity) to see which deformations it can distinguish. The camera experiments use a moulded flower, a model racing tyre with and without a painted tread mark, and a monarch butterfly. Click the shaded mount or focus the scene and use the arrow keys. The energy calculations refer to the elastic backing.

[Inspect the knot](index.html#braid) with the magnifier. Toggle the orange tracer and switch between the two material rotations.

In the [copper experiment](index.html#copper), watch the arms repeat the bend with the grips in view. Compare the wrist spacing and test whether the leading edge passes through the slit. Choose **Marks** to compare two printed crosses in a calibrated perspective view. Hide them and switch trials again. Play and the slider work independently of scrolling.

In Part III, [follow one scale on the koi](index.html#koi). The two bends give the same specular return at the mark, yet the traction increases in one case and decreases in the other. Choose **Show comparison** to go straight to the completed bends. Drag either graph to compare the bends at the same instant, or choose **Replay** to watch the sequence again.

Choose **Stress** or **Displacement** to follow the field lines on A and B. Every three seconds, a tracer runs against the field in A and along it in B. The lines stay still when you pause, inspect a bend or enable reduced motion. Choose **Off** to hide them.

The [Poisson’s ratio example](index.html#poisson) keeps the optical readings fixed while varying the material law. The slider starts at zero and samples −0.75 to 0.49 in steps of 0.01. The open endpoint at 0.5 marks the excluded upper limit. The proof covers the full interval $-1<\nu_{\mathrm P}<1/2$.

- [Stretching energy and sharp bounds](../formal/DARCIII/Poisson.lean)
- [Energy and uniqueness for a calibrated record](../formal/DARCIII/PoissonEvidence.lean)
- [Pulling a uniformly compressed sheet](../formal/DARCIII/PoissonExamples.lean)

In Part IV, [choose a side view](index.html#next-view). Compare **Opposite answers** with **Same energy**. Both views leave two possible turns. Only the second determines the energy at every turn in this example.

## Source

Edit [page.html](page.html) for the text, [comparison.html](comparison.html) for the comparison of measured forms, [app.js](app.js) for the interactive figures and proof reader, and [style.css](style.css) for the layout. The build also reads the [programme README](../README.md), [citation](../CITATION.cff), [formal indexes](../formal/data/) and [Lean files](../formal/).

The six interactive figures below each have a matching HTML fragment, stylesheet and script. The build embeds them and their data directly in the page.

- [Bunny](bunny.html) uses the [Stanford Bunny](https://graphics.stanford.edu/data/3Dscanrep/) from the Stanford Computer Graphics Laboratory, the [lacquer shader](lacquer.frag) and [mesh and motion data](assets/bunny-data.bin).
- [Camera experiments](turns.html) embed the [camera and object renderers](camera/). The comparison uses the rendered pixels of the current hypotheses and observation.
- [Climbing rope](rope.html) uses three 2632 × 1400 path-traced views of the same 24-strand sheath. [Blender source and rendering instructions](braid/) describe the weave, twisted yarns and filament geometry. The magnifier reads the current image at full resolution.
- [Copper sheet](copper.html) draws the two articulated Franka Panda arms, die and sheet into a shared depth buffer. [Mesh and trajectory sources](panda/) give the joint limits, mount positions, tab dimensions and wrist transforms. The build reads the [HCLTech wordmark](assets/hcltech-logo.svg) from the [official vector artwork](https://www.hcltech.com/themes/custom/hcltech/images/hcltech-logo.svg). The name and mark belong to HCL Technologies Limited.
- [Koi](koi.html) uses [mesh and motion data](assets/koi-data.bin) and the [studio and scale textures](assets/koi-studio.bin). The graphs use the original membrane law at zero Poisson’s ratio.
- [Camera selection](sight.html) draws the detector, compatible rotations and energy curve in SVG. The [script](sight.js) solves the side equations with floating-point arithmetic. The [mathematical result](../formal/DARCIVContinuum/Optima.lean) uses exact reals.

The bunny and koi use WebGL 2 when available and include a software renderer. Their scripts decode the compressed records with the browser’s DecompressionStream API.

The [bunny preview](assets/bunny-preview.webp) stays in place until the first frame is drawn. It comes from the software renderer at the starting pose (frame 33). To reproduce it, open the page in Chromium with WebGL disabled, reduced motion enabled and a 1440 × 900 viewport. Export the 1650 × 491 canvas with `document.querySelector('.bunny-stage canvas').toDataURL('image/webp', 0.9)` and save the decoded bytes.

The Panda meshes are adapted from [MuJoCo Menagerie](https://github.com/google-deepmind/mujoco_menagerie/tree/0b8773ab17a2472e819ac366cd9f73d4df352435/franka_emika_panda), derived from Franka’s ROS description. The [Apache 2.0 licence](assets/panda-LICENSE.txt) accompanies the simplified meshes. The embedded [Geist font](assets/geist-LICENSE.txt) retains its SIL Open Font License.

## Social cards

Open Graph and Twitter use the [wide koi card](assets/DARC-koi-og.jpg) (1200 × 630). The [square card](assets/DARC-koi-square.jpg) (1080 × 1080) is available for posts. The [wide](assets/DARC-koi-og-2x.png) and [square](assets/DARC-koi-square-2x.png) PNG originals stay in the repository. If the wide card moves, update both absolute image URLs in [page.html](page.html) and the files copied by [build_site.sh](../build_site.sh).

## Reproduction

The reference build uses Python 3.13, Pandoc 3.8, Python-Markdown 3.8.2 and Beautiful Soup 4.14.2. With Pandoc on the path, run these commands from the repository root. Keep the Python environment outside the checkout for the complete manifest check.

```sh
python3 -m pip install Markdown==3.8.2 beautifulsoup4==4.14.2
python3 docs/build.py --check
```

Omit `--check` to regenerate the page after editing. The generator checks the formal manifest, declaration ranges and links. The [root verifier](../VERIFICATION.md) performs the Lean build, audit and kernel replay.

The optional [browser checks](check_figures.py) open the generated file offline in Chromium and WebKit at desktop and phone sizes. They check the bunny preview, summary position, wrist spacing, slit clearance, printed measurements, koi controls, field lines, tracer timing, reduced motion, graph layout and readings.

```sh
python3 -m pip install playwright==1.58.0
python3 -m playwright install chromium webkit
python3 docs/check_figures.py
```

For a release, stage the intended files, including the regenerated page. From a clean working tree with no unstaged changes, update the root manifest using Git and GNU Coreutils.

```sh
git ls-files -z -- ':!SHA256SUMS' | LC_ALL=C sort -z | xargs -0 sha256sum --binary | sed 's/ \*/  /' > SHA256SUMS
git add SHA256SUMS
sh build_site.sh
```

### GitHub Pages

The [deployment workflow](../.github/workflows/pages.yml) checks both manifests and runs [publish.py](publish.py) with Python 3.10 or later. This step uses only the standard library. It stages the article, citation, JPEG cards, [sitemap](https://hcltech-robotics.github.io/DARC/sitemap.xml) and supporting files under `.cache/site/` for the `gh-pages` branch. The Part I films and manuscript material stay outside the site.

The hosted page includes the prose, MathML and source links in the first HTML response. All three reading levels remain visible without JavaScript. With JavaScript, selecting a theorem opens the proof reader and loads the index on first use. The knot, koi and arm data load when their figures approach the viewport. The bunny can draw in a worker. The standalone [index.html](index.html) retains its embedded data, scripts and fonts for offline use.

Run the same browser checks against the deployed edition with the following command.

```sh
python3 docs/check_figures.py --url https://hcltech-robotics.github.io/DARC/
```
