#!/bin/sh
# Stage only the public page and its media for the gh-pages branch.
set -eu
cd "$(dirname "$0")"
site=.build/site
mkdir -p "$site/assets"
cp -R docs/. "$site/"
touch "$site/.nojekyll"
cp CITATION.cff DARC-I-figures.pdf film/DARC-I-introduction.png \
  film/DARC-I-introduction.mp4 film/DARC-I-film.mp4 "$site/assets/"
