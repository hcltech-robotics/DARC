#!/bin/sh
# Stage only the verified page, citation and social cards.
set -eu
cd "$(dirname "$0")"
sha256sum --strict --quiet --check SHA256SUMS
(cd formal && sha256sum --strict --quiet --check SHA256SUMS)

site=.cache/site
mkdir -p "$site/assets"
cp docs/index.html "$site/"
cp CITATION.cff docs/assets/DARC-koi-og.jpg docs/assets/DARC-koi-square.jpg "$site/assets/"
touch "$site/.nojekyll"
