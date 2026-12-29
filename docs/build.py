"""Build the self-contained DARC page from the checkout. No network needed."""

import argparse
import json
import re
import runpy
import zlib
import subprocess
import xml.etree.ElementTree as ET
from pathlib import Path
from hashlib import sha256
from base64 import b64encode
from urllib.parse import quote

import markdown
from bs4 import BeautifulSoup

if not __debug__:
    raise SystemExit("Use normal Python mode to keep all source checks enabled.")
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument(
    "--check", action="store_true", help="Compare with docs/index.html without writing"
)
args = parser.parse_args()
dev = Path(__file__).resolve().parent
root = dev.parent
base = dev / "assets"


def get(p):
    return p.read_text(encoding="utf8")


def fetch(path):
    return (root / path).read_bytes()


for line in get(root / "formal/SHA256SUMS").splitlines():
    digest, name = line.split("  ", 1)
    assert sha256(fetch("formal/" + name)).hexdigest() == digest, name


def records(n):
    return [json.loads(x) for x in fetch("formal/data/" + n + ".jsonl").decode().splitlines()]


# Use the source inventories from the Part III and Part IV verifiers.
optimisation = runpy.run_path(str(root / "formal/IIItools/check.py"))["inventory"]()
views = runpy.run_path(str(root / "formal/IVtools/check.py"))["inventory"]()
g = {t["theorem"]: t for t in records("theorem-dependencies")}
db = {}
byfile = {}
indexes = ("theorems", "signed-theorems", "optimisation-theorems", "view-theorems")
for ix, f in enumerate(indexes, 1):
    batch = records(f)
    if ix == 4:
        assert {t["theorem"] for t in batch} == views.keys()
    elif ix == 3:
        assert {t["theorem"] for t in batch} == optimisation.keys()
    else:
        assert len(batch) == [352, 139][ix - 1]
    for t in batch:
        n = t["theorem"]
        path = t["source_file"]
        b = fetch("formal/" + path)
        assert n not in db and g[n]["module"] == t["module"]
        assert sha256(b).hexdigest() == t["file_sha256"]
        assert (
            "\n".join(b.decode().splitlines()[t["start_line"] - 1 : t["end_line"]]).strip()
            == t["declaration"].strip()
        )
        db[n] = dict(
            n=n,
            p=ix,
            m=t["module"],
            f=path,
            s=t["statement"],
            a=t["start_line"],
            b=t["end_line"],
            d=t["declaration"],
            u=g[n]["uses"],
        )
        byfile.setdefault("formal/" + path, n)
assert len(db) == 352 + 139 + len(optimisation) + len(views) and db.keys() == g.keys() and all(ref in db for t in db.values() for ref in t["u"])


def proof(k):
    ns = [n for n in db if n.endswith("." + k) or n == k]
    assert len(ns) == 1, (k, ns)
    return ns[0]


for path, name in {
    "DARCOptics/Correspondence": "Symmetry.correspondence",
    "DARCII/Correspondence": "Signed.signed_observability",
    "DARCIII/Response": "Evidence.unique_response_iff",
    "DARCIII/Blind": "Blind.opposite_slopes",
    "DARCIII/Evidence": "Evidence.raw_costs_iff",
    "DARCIII/Assembly": "Batch.robust_iff",
    "DARCIII/Filter": "Proposal.check_iff",
    "DARCIII/Poisson": "Poisson.oriented_range",
    "DARCIII/PoissonEvidence": "Evidence.poisson_costs_iff",
    "DARCIII/PoissonExamples": "Poisson.half_compression_ratio",
    "DARCIVContinuum/Optima": "Continuum.Optima.costs",
    "DARCIVContinuum/Scan": "Continuum.scan_spec",
}.items():
    key = "formal/" + path + ".lean"
    assert db[proof(name)]["f"] == path + ".lean"
    byfile[key] = proof(name)


def source_link(n):
    # The in-page proof reader intercepts these links when scripts are enabled.
    t = db[n]
    return ("https://github.com/hcltech-robotics/DARC/blob/main/formal/"
            + quote(t["f"]) + f'#L{t["a"]}-L{t["b"]}')


def ref(match):
    n = proof(match[1])
    return (
        '<a href="'
        + source_link(n)
        + '" data-proof="'
        + n
        + '" aria-haspopup="dialog" title="'
        + n
        + '">'
        + match[2]
        + "</a>"
    )


def uri(kind, s):
    return "data:" + kind + ";base64," + b64encode(s).decode("ascii")


def make_math(src):
    pattern = re.compile(r"\\begin\{equation\*\}(.+?)\\end\{equation\*\}|\$([^$\n]+)\$([,.!?]?)")
    eqs = list(pattern.finditer(src))

    def raw(m):
        return (m[1] or m[2]).strip()

    def marked(m):
        mark = "$$" if m[1] else "$"
        return mark + raw(m) + mark

    parsed = subprocess.run(
        [
            "pandoc",
            "-f",
            "markdown",
            "-t",
            "html5",
            "--mathml",
            "--wrap=none",
            "--fail-if-warnings",
        ],
        input="\n\n".join(map(marked, eqs)).encode(),
        capture_output=True,
    )
    if parsed.returncode or parsed.stderr:
        raise RuntimeError(parsed.stderr.decode())
    output = re.findall(r"<math .*?</math>", parsed.stdout.decode(), re.S)
    assert len(output) == len(eqs), (len(output), len(eqs))
    it = iter(output)

    def rendered(m):
        z = next(it)
        assert all(k not in z for k in ["<merror", "\\begin{equation"])
        if m[2] and m[3]:
            return '<span class="math-end">' + z + m[3] + "</span>"
        return z

    return pattern.sub(rendered, src)


def embed(page, name, content):
    marker = "@@" + name.upper() + "@@"
    assert page.count(marker) == 1 and content.strip(), f"Missing or duplicate figure input: {name}"
    return page.replace(marker, content)


page = get(dev / "page.html").replace("@@COUNT@@", str(len(db)))
figures = ("bunny", "koi", "turns", "rope", "copper", "sight")
for name in figures:
    page = embed(page, name, get(dev / (name + ".html")).rstrip())
page = re.sub(r"\[\[([^|]+)\|([^\]]+)\]\]", ref, page)
page = page.replace("@@COMPARE@@", get(dev / "comparison.html"))
page = make_math(page)
page = re.sub(r'  <link rel="preload"[^>]*>\s*', "\n", page)
page = page.replace("assets/darc.svg", uri("image/svg+xml", (base / "darc.svg").read_bytes()))
css = get(dev / "style.css").replace(
    "assets/geist-latin.woff2", uri("font/woff2", (base / "geist-latin.woff2").read_bytes())
)
for name in figures:
    css += get(dev / (name + ".css"))
for name in ("bunny-preview", "rope-knot", "rope-half", "rope-blue"):
    page = embed(page, name, uri("image/webp", (base / (name + ".webp")).read_bytes()))
css += "/* Franka Panda, adapted from MuJoCo Menagerie, link meshes reduced and repacked.\n" + get(base / "panda-LICENSE.txt").replace("*/", "* /") + " */\n"
css += "/* " + get(base / "geist-LICENSE.txt").replace("*/", "* /") + " */\n"
page = page.replace('<link rel="stylesheet" href="style.css">', "<style>" + css + "</style>")
page = page.replace(
    "assets/CITATION.cff", uri("text/plain", (root / "CITATION.cff").read_bytes())
).replace(" download>Download CITATION.cff", ' download="CITATION.cff">Download CITATION.cff')
raw = get(root / "README.md")
for p in re.findall(r"\]\(([^)]+)\)", raw):
    if p.startswith("https://") or p == "CITATION.cff":
        continue
    assert (root / p).is_file(), p
body = BeautifulSoup(markdown.markdown(raw, extensions=["fenced_code", "tables"]), "html.parser")
body.h1.name = "h2"
for a in body.select("a[href]"):
    p = a["href"]
    if p in byfile:
        a["data-proof"] = byfile[p]
        a["href"] = source_link(byfile[p])
        a["aria-haspopup"] = "dialog"
    elif p == "CITATION.cff":
        a["href"] = uri("text/plain", (root / "CITATION.cff").read_bytes())
        a["download"] = "CITATION.cff"
    elif p.startswith("https:"):
        a["target"] = "_blank"
        a["rel"] = "noreferrer noopener"
    elif p == "LICENSE" or p.endswith((".md", ".toml")):
        a["href"] = "https://github.com/hcltech-robotics/DARC/blob/main/" + p
        a["target"] = "_blank"
        a["rel"] = "noreferrer noopener"
    else:
        a.unwrap()
page = page.replace("@@README@@", str(body)).replace(
    "@@RAWDOC@@", uri("text/markdown", raw.encode())
)
page = page.replace(
    "@@DB@@",
    json.dumps(list(db.values()), ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/"),
).replace("@@APP@@", get(dev / "app.js"))
for name in figures:
    page = embed(page, name + "-js", get(dev / (name + ".js")))
objects = ("camera", "flower", "tyre", "butterfly")
page = embed(page, "objects", "\n".join(get(dev / "camera" / (name + ".js")) for name in objects))
logo = ET.parse(base / "hcltech-logo.svg")
assert logo.getroot().get("viewBox") == "0 0 153 28"
paths = " ".join(p.attrib["d"] for p in logo.iter("{http://www.w3.org/2000/svg}path"))
assert re.fullmatch(r"[A-Za-z0-9., +\-]+", paths)
page = embed(page, "wordmark", paths)
page = embed(page, "panda-model", get(dev / "panda" / "model.js"))
page = embed(page, "panda-path", get(dev / "panda" / "path.json").strip())
# Inline the compact local-frame data without requiring a JS decompressor.
model = zlib.decompress((base / "panda.bin").read_bytes())
page = embed(page, "panda-data", b64encode(model).decode("ascii"))
page = embed(page, "lacquer", get(dev / "lacquer.frag"))
for name in ("bunny-data", "koi-studio", "koi-data"):
    packed = (base / (name + ".bin")).read_bytes()
    page = embed(page, name, b64encode(packed).decode("ascii"))
assert "@@" not in page
assert not re.search(r"(?i)(<video|\.mp4|/film/|<iframe)", page)
dest = dev / "index.html"
data = page.encode("utf-8")
if args.check:
    if not dest.is_file() or dest.read_bytes() != data:
        raise SystemExit(
            "The page is out of date. Run python3 docs/build.py with the documented tool versions."
        )
else:
    dest.write_bytes(data)
print(
    f"Checked {len(db)} theorem sources. {dest.name}: {len(data)} bytes, SHA-256 {sha256(data).hexdigest()}"
)
