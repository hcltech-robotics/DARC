"""Render the four editable figures and the plate with Typst 0.14.2."""
from pathlib import Path
import os
import subprocess
import sys

root = Path(__file__).resolve().parent
os.chdir(root)
# Reproduce the figure plate on this toolchain. A caller may set a later epoch.
os.environ.setdefault("SOURCE_DATE_EPOCH", "1798329600")  # 27 December 2026 UTC

def run(*cmd):
    subprocess.run(cmd, check=True)

def compile_file(src, out):
    run("typst", "compile", "--root", ".", src, out)

run(sys.executable, "-B", "figures/sample.py")
for figure in ("correspondence", "stretch", "wrong-axis", "stabiliser"):
    path = "figures/" + figure
    for ext in (".pdf", ".svg"):
        compile_file(path + ".typ", path + ext)

compile_file("preview.typ","DARC-I-figures.pdf")
run("typst", "compile", "--root", ".", "--ppi", "160", "preview.typ", "DARC-I-figures.png")
