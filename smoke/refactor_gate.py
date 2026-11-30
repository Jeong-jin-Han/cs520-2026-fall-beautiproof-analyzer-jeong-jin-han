"""Refactor gate: detect repeated proof structure, rewrite it, and let Lean confirm.

  python3 smoke/refactor_gate.py <file.lean> [<project dir>]

D1  nested `cases h with | intro a h => cases h with | intro b h => …`
    → `obtain ⟨a, b, h⟩ := h`, applied automatically.
D2  repeated step templates (anti-unification over tokens) → a tactic to register.
GO  only if the rewritten file has no Lean errors and every theorem statement is unchanged.
"""
import os, re, subprocess, sys, collections

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def binary_for(project):
    tc = open(os.path.join(project, "lean-toolchain")).read().strip().split(":")[-1].lstrip("v")
    here = open(os.path.join(ROOT, "lean-toolchain")).read().strip().split(":")[-1].lstrip("v")
    d = ROOT if tc == here else os.path.join(ROOT, "tmp", f"tc-{tc}")
    return os.path.join(d, ".lake/build/bin/beautiproof"), d

def sigs(path, project):
    exe, cwd = binary_for(project)
    env = dict(os.environ, LEAN_PATH=os.path.join(project, ".lake/build/lib/lean"))
    p = subprocess.run([exe, os.path.abspath(path), "--sigs"], cwd=cwd, env=env,
                       capture_output=True, text=True, timeout=900)
    return p.returncode, sorted(p.stdout.splitlines()), p.stderr

# ---------- D1: obtain chains ----------
CASES = re.compile(r"^(\s*)cases (\S+) with\s*$")
INTRO = re.compile(r"^(\s*)\| intro (.+) =>\s*$")

def indent(l): return len(l) - len(l.lstrip())

def obtain_chains(lines):
    """Rewrite every maximal chain of length ≥ 2. Returns (new lines, [(line, names)])."""
    out, found, i = [], [], 0
    while i < len(lines):
        names, j, h, base = [], i, None, None
        while j + 1 < len(lines):
            mc, mi = CASES.match(lines[j]), INTRO.match(lines[j + 1])
            if not (mc and mi) or (h is not None and mc.group(2) != h):
                break
            parts = mi.group(2).split()
            if base is None: base = indent(lines[j])
            names += parts[:-1]; h = parts[-1]; j += 2
        depth = (j - i) // 2
        if depth >= 2:
            body_indent = indent(lines[j]) if j < len(lines) else base + 2
            out.append(" " * base + f"obtain ⟨{', '.join(names + [h])}⟩ := {CASES.match(lines[i]).group(2)}")
            k = j
            while k < len(lines) and (not lines[k].strip() or indent(lines[k]) >= body_indent):
                out.append(" " * base + lines[k][body_indent:] if lines[k].strip() else "")
                k += 1
            found.append((i + 1, names + [h]))
            i = k
        else:
            out.append(lines[i]); i += 1
    return out, found

# ---------- D2: repeated templates by anti-unification ----------
TOK = re.compile(r"(?:[^\W\d]|_)[\w.'₀-₉]*|=>|:=|<;>|\S")
KEEP = {"apply", "exact", "obtain", "cases", "intro", "have", "rw", "simp", "constructor",
        "left", "right", "Exists.intro", "Or.inl", "Or.inr", ".", ":=", "⟨", "⟩", "(", ")", ",", "with", "|", "=>"}

def shape(line):
    return tuple(t if t in KEEP else "_" for t in TOK.findall(line.strip()))

def templates(lines, k=2, min_count=3):
    groups = collections.defaultdict(list)
    for i in range(len(lines) - k + 1):
        w = [lines[i + d] for d in range(k)]
        if any(not l.strip() or l.strip().startswith("--") for l in w): continue
        if len({indent(l) for l in w}) != 1: continue
        key = tuple(shape(l) for l in w)
        if all(s.count("_") == len(s) for s in key): continue
        groups[key].append(i)
    res = []
    for key, occ in groups.items():
        if len(occ) < min_count: continue
        # anti-unify: same token in every occurrence stays, otherwise a hole
        toks = [[TOK.findall(lines[i + d].strip()) for d in range(k)] for i in occ]
        tmpl, holes = [], 0
        for d in range(k):
            row = []
            for pos in range(len(toks[0][d])):
                vals = {t[d][pos] for t in toks}
                if len(vals) == 1: row.append(vals.pop())
                else: holes += 1; row.append(f"?{holes}")
            tmpl.append(" ".join(row))
        generic = {"apply", "exact", ".", "cases", "with", "|", "intro", "=", ">", "=>", "(", ")", ","}
        concrete = [t for row in tmpl for t in row.split() if t not in generic and not t.startswith("?")]
        if 1 <= holes <= 3 and concrete:
            res.append((len(occ), tmpl, [i + 1 for i in occ]))
    return sorted(res, key=lambda r: -r[0])

if __name__ == "__main__":
    path = os.path.abspath(sys.argv[1])
    project = os.path.abspath(sys.argv[2]) if len(sys.argv) > 2 else os.path.dirname(os.path.dirname(path))
    src = open(path).read().splitlines()
    new, found = obtain_chains(src)
    print(f"D1 obtain chains: {len(found)}")
    for ln, names in found:
        print(f"   L{ln}: cases×{len(names)} → obtain ⟨{', '.join(names)}⟩")
    out = os.path.join(ROOT, "tmp", "refactor", os.path.basename(path))
    os.makedirs(os.path.dirname(out), exist_ok=True)
    open(out, "w").write("\n".join(new) + "\n")
    print(f"   lines {len(src)} → {len(new)}   ({out})")

    print("D2 repeated templates (register as a tactic):")
    for n, tmpl, where in templates(src)[:5]:
        print(f"   ×{n}  " + "  ;  ".join(tmpl) + f"   at L{', L'.join(map(str, where[:6]))}")

    print("Lean check")
    rc0, s0, _ = sigs(path, project)
    rc1, s1, err = sigs(out, project)
    ok = [("original elaborates", rc0 == 0), ("rewrite elaborates (no errors)", rc1 == 0),
          ("every statement unchanged", s0 == s1 and len(s0) > 0), ("something was rewritten", len(found) > 0)]
    for name, good in ok: print(f"  {'PASS' if good else 'FAIL'}  {name}")
    if rc1 != 0: print(err[:800])
    if s0 != s1: print("   changed:", sorted(set(s0) ^ set(s1))[:4])
    print("\nGO" if all(g for _, g in ok) else "\nNO-GO")
    sys.exit(0 if all(g for _, g in ok) else 1)
