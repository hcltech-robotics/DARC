#!/bin/sh
# Stage only the verified single-page site and its citation.
set -eu
cd "$(dirname "$0")"
sha256sum --strict --quiet --check SHA256SUMS
(cd formal && sha256sum --strict --quiet --check SHA256SUMS)

site=.cache/site
mkdir -p "$site/assets"
cp docs/index.html "$site/"
cp CITATION.cff "$site/assets/"
touch "$site/.nojekyll"
