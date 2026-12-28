# DARC project page

Open [index.html](index.html) in a browser. Drag any of the three [Stanford Bunny views](index.html#lacquer) to rotate all three together. The views show the lacquered surface, its specular reflection and a choice of deformation measures. The overview below them offers three reading levels. The worked examples, README and proof reader work offline. Links to the repository and the literature open external sites.

The 70 Lean modules include three that extend Part III to isotropic plates. The proof reader covers 595 indexed theorems, including 104 in Part III. Each entry shows the source, statement, proof and direct dependencies in the index.

In Part II, [choose a measurement](index.html#ambiguity) and test which rotations it rules out. In Part III, [follow one scale on the koi](index.html#koi). The two bends give the same specular return at the mark, yet the traction increases in one case and decreases in the other. Drag either graph to compare the bends at the same instant.

The [Poisson’s ratio example](index.html#poisson) keeps the optical readings fixed while varying the material law. The slider starts at zero and samples −0.75 to 0.49 in steps of 0.01. The open endpoint at 0.5 marks the excluded upper limit. The proof covers the full interval $-1<\nu_{\mathrm P}<1/2$.

- [Stretching energy and sharp bounds](../formal/DARCIII/Poisson.lean)
- [Energy and uniqueness for a calibrated record](../formal/DARCIII/PoissonEvidence.lean)
- [Pulling a uniformly compressed sheet](../formal/DARCIII/PoissonExamples.lean)

## Source

Edit [page.html](page.html) for the text, [comparison.html](comparison.html) for the comparison of measured forms, [app.js](app.js) for the interactive figures and proof reader, and [style.css](style.css) for the layout. The build also reads the [programme README](../README.md), [citation](../CITATION.cff), [formal indexes](../formal/data/) and [Lean files](../formal/).

The three interactive figures each have a matching HTML fragment, stylesheet and script. The build embeds them and their data directly in the page.

- [Bunny](bunny.html) uses the [Stanford Bunny](https://graphics.stanford.edu/data/3Dscanrep/) from the Stanford Computer Graphics Laboratory, the [lacquer shader](lacquer.frag) and [mesh and motion data](assets/bunny-data.bin).
- [Measurement dial](turns.html) draws the probes and compatible rotations in SVG.
- [Koi](koi.html) uses [mesh and motion data](assets/koi-data.bin) and the [studio and scale textures](assets/koi-studio.bin). The graphs use the original membrane law at zero Poisson’s ratio.

The bunny and koi use WebGL 2 when available and include a software renderer. Their scripts decode the compressed records with the browser’s DecompressionStream API.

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
