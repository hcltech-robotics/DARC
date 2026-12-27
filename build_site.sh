#!/bin/sh
# Stage only the public page and its media, without duplicating the films in Git.
set -eu
cd "$(dirname "$0")"
site=.build/site
mkdir -p "$site/assets"
cp -R docs/. "$site/"
cp CITATION.cff DARC-I-figures.pdf film/DARC-I-introduction.png \
  film/DARC-I-introduction.mp4 film/DARC-I-film.mp4 "$site/assets/"
