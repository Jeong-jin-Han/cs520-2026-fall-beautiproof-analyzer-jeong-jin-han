"""Rebuild docs/img/pair.png from the current pairs report, so the first figure always shows
what the analyzer says now.   python3 smoke/figure.py <pairs.html>"""
import os, subprocess, sys, tempfile
from PIL import Image, ImageChops

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
h = open(sys.argv[1]).read()
def sec(name):
    i = h.find(f'<section id="{name}">'); j = h.find('<section', i + 10)
    return h[i:j if j > 0 else h.find('</body>')]
page = h[:h.find('<body>') + 6] + sec('even_add_clean').replace('<details class="case">', '<details class="case" open>') \
    + sec('even_add_messy') + '</body></html>'
d = tempfile.mkdtemp()
src, png = os.path.join(d, "pair.html"), os.path.join(d, "pair.png")
open(src, "w").write(page)
S = 2  # device pixels per CSS pixel, so the figure stays sharp when the PDF shows it large
subprocess.run(["google-chrome", "--headless=new", "--disable-gpu", "--no-sandbox", "--virtual-time-budget=8000",
                f"--force-device-scale-factor={S}", "--window-size=1000,700", f"--screenshot={png}", "file://" + src], capture_output=True, timeout=120)
im = Image.open(png).convert("RGB")
box = ImageChops.difference(im, Image.new("RGB", im.size, (255, 255, 255))).getbbox()
if box:
    l, t, r, b = box
    im = im.crop((max(l - 16 * S, 0), max(t - 12 * S, 0), min(r + 16 * S, im.width), min(b + 12 * S, im.height)))
out = os.path.join(ROOT, "docs", "img", "pair.png")
im.save(out)
print(out)
