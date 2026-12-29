#!/bin/sh
# Stage the hosted edition of the verified standalone article.
set -eu
cd "$(dirname "$0")"
sha256sum --strict --quiet --check SHA256SUMS
(cd formal && sha256sum --strict --quiet --check SHA256SUMS)

python3 -B docs/publish.py
