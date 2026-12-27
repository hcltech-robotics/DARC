"""Create a six-frame contact sheet from the completed 1080p DARC I film."""
from pathlib import Path
from fractions import Fraction
import av
from PIL import Image
from PIL.PngImagePlugin import PngInfo

root = Path(__file__).resolve().parent
w, h, gap = 736, 414, 4
sheet = Image.new("RGB", (2*w+gap, 3*h+2*gap), "#D4D4D4")
with av.open(str(root / "DARC-I-film.mp4")) as movie:
    stream = movie.streams.video[0]
    stream.thread_count = 2
    assert stream.average_rate == 30 and stream.frames == 4440
    for i, t in enumerate(("3.1", "37.90", "66.15", "105.1", "115.0", "139.25")):
        target = Fraction(t)
        movie.seek(int(target/stream.time_base), stream=stream, backward=True)
        frame = next(f for f in movie.decode(video=0) if f.pts * stream.time_base >= target)
        image = frame.to_image().resize((w,h), Image.Resampling.LANCZOS)
        sheet.paste(image, ((i%2)*(w+gap),(i//2)*(h+gap)))
tags = PngInfo()
tags.add_text("Title", "DARC I")
tags.add_text("Author", "Chris von Csefalvay")
tags.add_text("Copyright", "2026 Chris von Csefalvay. MIT licence. HCLTech marks excluded.")
sheet.save(root / "DARC-I-preview.png", pnginfo=tags, optimize=True)
