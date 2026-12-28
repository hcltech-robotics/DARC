#!/usr/bin/env bash
# Build from source on x86-64 Linux. See README.md for dependencies.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
output=${1:-"$here/out"}
mkdir -p "$output"
cd "$output"

# The pinned wheel contains the Intel Open Image Denoise 1.x C library.
lib=${OIDN_DIR:-"$here/deps/oidn/lib.linux.x64"}
lib=$(cd "$lib" && pwd)
export LD_LIBRARY_PATH="$PWD:$lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
ln -sf "$lib/libOpenImageDenoise.so.1.4.3" libOpenImageDenoise.so.1
gcc -O3 "$here/denoise.c" ./libOpenImageDenoise.so.1 -o denoise -lm

blender -b --factory-startup -t 8 --python-exit-code 1 -P "$here/weave.py" -- \
    "${WIDTH:-2632}" "${SAMPLES:-13}" 06b knot "${DETAIL:-1}"

for state in 0 6 b; do
    name=knot-$state
    read -r width height <<<"$(identify -format '%w %h' "$name.png")"
    convert "$name.png" "$name-a0001.png" -depth 32 -define quantum:format=floating-point rgb:- |
        ./denoise "$width" "$height" |
        convert -size "${width}x${height}" -depth 32 -define quantum:format=floating-point \
            rgb:- -depth 8 "$name-d.png"
    convert "$name-d.png" -quality 87 -define webp:method=5 "$name.webp"
done
