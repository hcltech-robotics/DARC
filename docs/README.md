# DARC project page

Open [index.html](index.html) in a browser. The page opens with a programme overview at three reading levels. It includes worked examples from Parts I–III, the README and all 576 public theorems with their Lean sources and dependencies. It works offline. Links to the repository and the literature open external sites.

## Source

Edit [page.html](page.html) for the text, [comparison.html](comparison.html) for the comparison of measured forms, [app.js](app.js) for the interactive figures and proof reader, and [style.css](style.css) for the layout. The build also reads the [programme README](../README.md), [citation](../CITATION.cff), [formal indexes](../formal/data/) and [Lean files](../formal/).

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
