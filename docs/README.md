# DARC project page

Open [index.html](index.html) in a browser. The page contains the four interactive examples, three reading levels, the README and the 576 public theorems with their Lean sources and dependencies. It works offline. Links to the repository and the literature open external sites.

## Source

Edit [page.html](page.html) for the text, [comparison.html](comparison.html) for the comparison of measured forms, [app.js](app.js) for the interactive figures and proof reader, and [style.css](style.css) for the layout. The build also reads the [programme README](../README.md), [citation](../CITATION.cff), [formal indexes](../formal/data/) and [Lean files](../formal/).

The [interactive model](gel.html) uses [gel.js](gel.js) for mechanics and rendering, [turn.js](turn.js) for the local optical experiment and [gel.css](gel.css) for layout. The [cast](assets/gel-3d.bin) is a compressed 3D surface and a set of interior sample positions. The site embeds the cast, fonts, code and proof data so that the page works from a local file. The 3D demonstration requires a browser with DecompressionStream support.

The spring network has 881 particles on a 2 mm lattice. Each pair of occupied neighbours in a 3 × 3 × 3 stencil shares a Hookean spring with stiffness 10 N/m. The paw grips hold through the thickness. Each additional grip holds a local group of particles near the surface point you drag. Each drag applies a translation parallel to the screen, expressed in the original material frame. Damped relaxation updates the free particles in three dimensions. Each particle stays within 10 mm of its original position. For a grip, the permitted translations lie in the intersection of the displacement balls of the particles it holds, including their existing displacement when the grip was added. Free particles are projected back into their balls at each update. The same bound is checked on the surface after interpolating displacements. The travel readout reports the largest surface displacement. This illustrative bound is neither a strain threshold nor a failure law.

The optional tension map gives the maximum positive spring tension through each original front-to-back material column, with bounded cubic interpolation between columns. Red starts at 30 mN. The peak readout uses all 8,603 springs. These are illustrative parameters. This model does not implement contact or guarantee orientation preservation under extreme pulls.

### Selecting a local Gaussian

A click on either bear chooses the nearest visible triangle at the selected pixel. Its barycentric coordinates identify the same material point A on the reference and deformed surfaces. The initial point lies on the belly. Both views rotate together under stationary lighting. The view controls have no effect on the spring network or the local optical test.

A carries a model Gaussian with tangent-plane standard deviation σ = 1.2 mm. We fit two local differentials to corresponding offsets from A, before and after the pull. The fit weights each reference vertex within 3σ by its area share, a Gaussian window and the alignment of its normal with the selected normal. We exclude alignments below 0.35. A singular neighbourhood falls back to the triangle edges. Writing the reference differential as J₀ = Q₀ R₀, the vectors in J₁ R₀⁻¹ give the deformed images of an orthonormal reference basis. The local matrix F expresses these vectors in an orthonormal tangent frame with the first axis along the first image. The sign check compares local orientation with that of the picked face.

The bear overlays project the one-standard-deviation contours into the current view. The first plot shows the intrinsic contours of C = σ²I and D = σ²FFᵀ face on. The diameters are 2σ times the singular values of F. A rigid change of viewing angle can foreshorten the projected ellipses without changing either diameter in the plot.

For fixed microscopic relief, each trial has the form F R(θ). The comparison uses synthetic measurements and holds the spatial footprint fixed over the trial. No rendered pixels enter the test. If the local determinant is nonpositive or the smaller singular value falls to 0.12 or less, the display pauses the comparison. This display threshold has no role in the theorems.

The embedded [Geist font](assets/geist-LICENSE.txt) retains its SIL Open Font License.

## Reproduction

The reference build uses Python 3.13, Pandoc 3.8, Python-Markdown 3.8.2 and Beautiful Soup 4.14.2. With Pandoc on the path, run these commands from the repository root. Keep the Python environment outside the checkout for the complete manifest check.

```sh
python3 -m pip install Markdown==3.8.2 beautifulsoup4==4.14.2
python3 docs/build.py --check
```

Omit `--check` to regenerate the page after editing. The generator checks the formal manifest, declaration ranges and links. The [root verifier](../VERIFICATION.md) performs the Lean build, audit and kernel replay.

For a release, stage the intended files, including the regenerated page. From a clean working tree with no unstaged changes, update the root manifest using Git and GNU Coreutils.

```sh
git ls-files -z -- ':!SHA256SUMS' | LC_ALL=C sort -z | xargs -0 sha256sum --binary | sed 's/ \*/  /' > SHA256SUMS
git add SHA256SUMS
sh build_site.sh
```

The [deployment workflow](../.github/workflows/pages.yml) checks the manifests and publishes the staged page and citation from `.cache/site/` to the `gh-pages` branch. The Part I films and manuscript material are outside the site.
