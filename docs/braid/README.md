# Overhand knot

This Cycles scene renders the same orthographic view for all three frames. The cubic centreline in `curve.py` comes from the original DARC knot. A parallel-transport frame carries twelve clockwise and twelve anticlockwise bundles around it, each with seven three-ply yarns and finer filament curves. The two-over/two-under pattern continues through the crossings.

Only the polyester tracer material changes. `knot-0.webp` marks carrier 0 and `knot-6.webp` marks carrier 6, half a turn away along the same braid family. The two unmarked hypotheses share `knot-b.webp`. All three frames use the same camera, lights, seed and geometry. The scene illustrates optical ambiguity with a prescribed centreline and weave.

## Rebuild

Run the commands below from this directory on x86-64 Linux with Blender 4.3.2, GCC, ImageMagick with WebP support and Python 3 with pip. The pinned wheel supplies Intel Open Image Denoise 1.4.3. The script links its C library directly.

```sh
python3 -m pip install --no-deps --target deps oidn==0.2.1
bash render.sh out
```

The script leaves the 2632 × 1400 WebP files, Cycles colour and albedo passes and denoised PNGs in `out/`. To preview all three states at reduced detail, run `WIDTH=940 SAMPLES=4 DETAIL=0 bash render.sh preview`. Detail levels 0, 1 and 2 use one, five and eight fine fibres per yarn. The published scene uses level 1.

Copy the three full-resolution images to the page assets before rebuilding.

```sh
cp out/knot-0.webp ../assets/rope-knot.webp
cp out/knot-6.webp ../assets/rope-half.webp
cp out/knot-b.webp ../assets/rope-blue.webp
```
