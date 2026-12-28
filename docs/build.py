"""Build the self-contained DARC page from the checkout. No network needed."""

import argparse
import json
import re
import subprocess
from pathlib import Path
from hashlib import sha256
from base64 import b64encode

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


g = {t["theorem"]: t for t in records("theorem-dependencies")}
db = {}
byfile = {}
for ix, f in enumerate(("theorems", "signed-theorems", "optimisation-theorems"), 1):
    batch = records(f)
    assert len(batch) == [352, 139, 85][ix - 1]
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
assert len(db) == 576 and all(ref in db for t in db.values() for ref in t["u"])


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
}.items():
    key = "formal/" + path + ".lean"
    assert db[proof(name)]["f"] == path + ".lean"
    byfile[key] = proof(name)


def ref(match):
    n = proof(match[1])
    return (
        '<a href="#proof/'
        + n
        + '" data-proof="'
        + n
        + '" aria-haspopup="dialog" title="'
        + n
        + '">'
        + match[2]
        + "</a>"
    )


def fig(w, rx, hx, hy, label, alt):
    c = w // 2
    s = f'<div class="pose"><svg viewBox="0 0 {w} 240" role="img" aria-label="{alt}">'
    s += f'<ellipse cx="{c}" cy="120" rx="{rx}" ry="100" fill="#f3effb" stroke="#5f1ebe" stroke-width="2.4"/>'
    s += f'<circle class="point" cx="{c + hx}" cy="{120 - hy}" r="12" fill="#17151c" stroke="#fff" stroke-width="4"/></svg>{label}</div>'
    return s


def strip():
    return (
        '<div class="sequence">'
        + fig(
            260,
            100,
            64,
            0,
            "Initial patch",
            "A circular footprint. The optional mark lies to the right of the centre.",
        )
        + '<div class="sep"><svg class="arrow" viewBox="0 0 64 20" aria-hidden="true"><path d="M2 10h59m-9-8 9 8-9 8"/></svg></div>'
        + fig(
            460,
            200,
            128,
            0,
            "Stretch alone",
            "After stretching, the horizontal distance from the centre doubles.",
        )
        + '<div class="sep"><span>or</span></div>'
        + fig(
            460,
            200,
            0,
            64,
            "Turn, then stretch",
            "The same horizontal ellipse. A preceding quarter-turn places the mark above the centre.",
        )
        + "</div>"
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


page = get(dev / "page.html")
page = re.sub(r"\[\[([^|]+)\|([^\]]+)\]\]", ref, page)
page = page.replace("@@STRIP@@", strip()).replace("@@COMPARE@@", get(dev / "comparison.html"))
page = make_math(page)
page = re.sub(r'  <link rel="preload"[^>]*>\s*', "\n", page)
css = get(dev / "style.css").replace(
    "assets/geist-latin.woff2", uri("font/woff2", (base / "geist-latin.woff2").read_bytes())
)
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
        a["href"] = "#proof/" + byfile[p]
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
