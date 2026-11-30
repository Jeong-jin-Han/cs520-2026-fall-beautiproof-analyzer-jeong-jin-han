"""docs/design.md → docs/design.pdf (markdown → HTML → headless Chrome)."""
import os, re, subprocess, markdown
here = os.path.dirname(os.path.abspath(__file__))
body = markdown.markdown(open(os.path.join(here, "design.md")).read(), extensions=["tables", "fenced_code"])
css = """
@page{size:A4;margin:15mm 16mm}
body{font:10pt/1.46 'Noto Sans KR','Noto Sans CJK KR',system-ui,sans-serif;color:#111;word-break:keep-all;overflow-wrap:break-word}
p,li,td,th,figcaption{text-wrap:pretty}
h1{font-size:15pt;margin:0 0 .2rem;word-break:keep-all;text-wrap:balance} h2{font-size:11.5pt;margin:.8rem 0 .25rem;break-after:avoid}
h1+p{color:#555;font-size:9pt;word-break:keep-all}
p{margin:.35rem 0;text-align:justify;text-justify:inter-character} code{font-size:8.6pt;background:#f3f3f3;padding:0 .2em;border-radius:3px;text-justify:none}
pre{background:#f6f6f6;padding:.5rem .7rem;font-size:8pt;border-radius:4px}
table{border-collapse:collapse;font-size:8.3pt;margin:.4rem 0;width:100%}
td,th{border-bottom:1px solid #ddd;padding:.18rem .35rem;text-align:left;vertical-align:top} th{background:#f5f5f5}
figure{margin:.6rem 0;text-align:center} figcaption{font-size:8.6pt;color:#555;margin-top:.25rem;text-wrap:balance} figcaption.long{text-align:justify;text-justify:inter-character;text-wrap:pretty}
img{display:block;width:100%;margin:0 auto;border:1px solid #ddd;border-radius:4px}
"""
# figures: a numbered caption from the alt text
n = 0
def figure(m):
    global n; n += 1
    long = " class='long'" if len(m[1]) > 80 else ""   # a caption of several lines is justified like the body
    return f'<figure><img alt="{m[1]}" src="{m[2]}"><figcaption{long}>그림 {n}. {m[1]}</figcaption></figure>'
body = re.sub(r'<p><img alt="([^"]*)" src="([^"]*)" ?/?></p>', figure, body)
# the reference list: smaller and tighter than body text; the appendix starts on a new page
if "<h2>참고문헌</h2>" in body:
    head, rest = body.split("<h2>참고문헌</h2>", 1)
    k = rest.find("<h2>")
    refs, tail = (rest, "") if k < 0 else (rest[:k], rest[k:])
    # a URL breaks only after a slash, never at a hyphen inside it (copying it keeps the same characters)
    refs = re.sub(r"https?://[^\s<]+", lambda m: "<wbr>".join(f"<span class='nw'>{x}</span>" for x in re.findall(r"[^/]*/+|[^/]+$", m[0])), refs)
    body = head + "<h2>참고문헌</h2><div class='refs'>" + refs + "</div>" + tail
body = body.replace("<h2>부록", "<h2 style='page-break-before:always'>부록")
# the appendices: denser tables, so each appendix keeps to one page
k = body.find("<h2 style='page-break-before:always'>부록")
if k >= 0:
    body = body[:k] + "<div class='appx'>" + body[k:] + "</div>"
css += ".appx table{font-size:7.5pt} .appx td,.appx th{padding:.2rem .4rem;line-height:1.36}"
# line breaks: inline code breaks only at its spaces (never inside --sigs), a body table stays on one page,
# and a glossary term keeps to one line
def nowrap_tokens(m):
    def tok(t):   # a long path may still break after a slash, or a justified line before it stretches
        return t.replace("/", "/<wbr>") if len(t) > 18 and "/" in t else f"<span class='nw'>{t}</span>"
    return "<code>" + re.sub(r"\S+", lambda x: tok(x[0]), m[1]) + "</code>"
parts = re.split(r"(<pre>.*?</pre>)", body, flags=re.S)
body = "".join(x if x.startswith("<pre>") else re.sub(r"<code>(.*?)</code>", nowrap_tokens, x, flags=re.S) for x in parts)
# a parenthesis holding code may start a new line: "정했다(rule_decisions)" is not one unbreakable word
body = re.sub(r"([\uac00-\ud7a3])\((<code>)", r"\1<wbr>(\2", body)
k = body.find("부록 B")
if k >= 0:
    body = body[:k] + body[k:].replace("<table>", "<table class='terms'>", 1)
css += ".nw{white-space:nowrap} table{break-inside:avoid} .appx table{break-inside:auto} .terms td:first-child{white-space:nowrap}"
css += (".video{display:flex;align-items:center;gap:.7rem;border:1px solid #d6d6d6;border-left:4px solid #1f2937;border-radius:6px;"
        "padding:.38rem .7rem;margin:.45rem 0 .25rem;background:#fafafa;font-size:9pt;line-height:1.35}"
        ".video .play{flex:none;width:1.7rem;height:1.7rem;border-radius:50%;background:#1f2937;color:#fff;font-size:.75rem;"
        "display:flex;align-items:center;justify-content:center;padding-left:.12rem}"
        ".video .what{flex:1;color:#333} .video .what b{color:#111} .video .len{color:#666;font-size:8.4pt;margin-left:.25rem}"
        ".video .watch{flex:none;border:1px solid #1f2937;border-radius:999px;padding:.12rem .7rem;color:#1f2937;"
        "text-decoration:none;font-weight:600;font-size:8.6pt}")
css += ".refs p{font-size:8pt;margin:.05rem 0;line-height:1.3;text-align:left}"
html = f"<!doctype html><html><head><meta charset='utf-8'><title>BeautiProof: 커널은 증명이 맞는지 본다. 우리는 사람이 따라갈 수 있는지 본다.</title><style>{css}</style></head><body>{body}</body></html>"
out_html = os.path.join(here, "_design.html")
open(out_html, "w").write(html)
pdf = os.path.join(here, "design.pdf")
subprocess.run(["google-chrome", "--headless=new", "--disable-gpu", "--no-sandbox", "--no-pdf-header-footer",
                f"--print-to-pdf={pdf}", "file://" + out_html], check=True, capture_output=True)
os.remove(out_html)
print(pdf)
