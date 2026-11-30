"""Render the overview figure: docs/img/overview.html → docs/img/overview.png (design doc
figure 1 and the README).   python3 smoke/overview.py"""
import os, subprocess, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "docs", "img", "overview.html")
PNG = os.path.join(ROOT, "docs", "img", "overview.png")
S = 3  # device pixels per CSS pixel: the figure is printed across the full text width

with tempfile.TemporaryDirectory() as prof:   # a fresh profile: works on drives without symlinks
    subprocess.run(["google-chrome", "--headless=new", "--disable-gpu", "--no-sandbox", "--hide-scrollbars",
                    f"--user-data-dir={prof}", "--virtual-time-budget=4000", f"--force-device-scale-factor={S}",
                    "--window-size=1000,468", f"--screenshot={PNG}", "file://" + SRC],
                   capture_output=True, timeout=120)
print(PNG)
