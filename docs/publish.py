"""Stage the Pages edition from the verified, self-contained offline article."""
from base64 import b64encode
from pathlib import Path
from hashlib import sha256
import re
import shutil
import zlib

DOCS = Path(__file__).resolve().parent
ASSETS = DOCS / "assets"
SITE = DOCS.parent / ".cache/site"


def replace_once(html, original, hosted):
    if html.count(original) != 1:
        raise ValueError("Embedded asset absent or duplicated for " + hosted[:80])
    return html.replace(original, hosted)


def publish():
    assets = SITE / "assets"
    assets.mkdir(parents=True, exist_ok=True)
    html = (DOCS / "index.html").read_text(encoding="utf-8")
    def asset(name, data):
        (assets / name).write_bytes(data)
        return "assets/" + name + "?v=" + sha256(data).hexdigest()[:12]

    # Keep the preview eager. The three knot images already use data-src.
    for name, media in (
        ("darc.svg", "image/svg+xml"),
        ("geist-latin.woff2", "font/woff2"),
        ("bunny-preview.webp", "image/webp"),
        ("rope-knot.webp", "image/webp"),
        ("rope-half.webp", "image/webp"),
        ("rope-blue.webp", "image/webp"),
    ):
        data = (ASSETS / name).read_bytes()
        url = asset(name, data)
        html = replace_once(html, f"data:{media};base64," + b64encode(data).decode(), url)
        if media == "font/woff2":
            preload = f'<link rel="preload" href="{url}" as="font" type="font/woff2" crossorigin>'
            html = replace_once(html, "<style>@font-face", preload + "\n  <style>@font-face")

    # Same model bytes as the offline reader. The koi and the arms are
    # requested only as their figures approach the viewport.
    for key in ("bunny-data", "koi-studio", "koi-data", "panda-data"):
        data = (zlib.decompress((ASSETS / "panda.bin").read_bytes())
                if key == "panda-data" else (ASSETS / (key + ".bin")).read_bytes())
        tag = f'<script type="application/octet-stream" id="{key}"'
        url = asset(key + ".bin", data)
        html = replace_once(html, tag + ">" + b64encode(data).decode() + "</script>",
                            tag + f' data-src="{url}"></script>')

    # Fetch the proof table only on demand. The article's static proof links
    # already lead to the corresponding source lines.
    key = '<script type="application/json" id="index">'
    start = html.index(key) + len(key)
    table = html[start:html.index("</script>", start)]
    url = asset("proofs.json", table.encode("utf-8"))
    html = replace_once(html, key + table, key[:-1] + f' data-src="{url}">')

    # Preserve execution order. The bunny renderer reuses its own script URL
    # as a worker without a blob URL or a second rendering implementation.
    def script(match):
        url = asset(match[1], match[2].encode("utf-8"))
        return f'<script defer src="{url}"></script>'

    html = re.sub(r'<script data-file="([a-z]+\.js)">(.*?)</script>', script, html, flags=re.S)
    if '<script data-file=' in html or '<script defer src="assets/bunny.js?' not in html:
        raise ValueError("Check deferred scripts and the bunny renderer URL")

    # Retain the server-rendered prose, equations and citations.
    canonical, = re.findall(r'<link rel="canonical" href="([^"]+)">', html)
    if not canonical.startswith("https://") or not canonical.endswith("/"):
        raise ValueError("Expected the public HTTPS project URL")
    size = len(html.encode("utf-8"))
    if size >= 2_000_000 or "data:image/webp;base64," in html:
        raise ValueError("Check the hosted page for large embedded assets")
    (SITE / "index.html").write_text(html, encoding="utf-8")
    (SITE / "sitemap.xml").write_text(
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        f'  <url><loc>{canonical}</loc></url>\n'
        '</urlset>\n', encoding="utf-8")
    for name in ("DARC-koi-og.jpg", "DARC-koi-square.jpg"):
        shutil.copyfile(ASSETS / name, assets / name)
    shutil.copyfile(DOCS.parent / "CITATION.cff", assets / "CITATION.cff")
    (SITE / ".nojekyll").touch()
    print(f"Hosted article: {size:,} bytes. Staged in {SITE}.")


if __name__ == "__main__":
    publish()
