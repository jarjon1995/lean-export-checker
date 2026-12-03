#!/usr/bin/env python3
"""Grade k0 against the arena's expected outcomes (accept / reject / either)."""
import glob, os, sys, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k11 as k0

ROOT = glob.glob("/workspace/leanarena/lean-kernel-arena-*")[0]

def expected(yaml_text, key):
    import re
    m = re.search(r"^%s:\s*(.+)$" % key, yaml_text, re.M)
    return m.group(1).strip() if m else None

rows = []
for y in sorted(glob.glob(os.path.join(ROOT, "tests", "**", "*.yaml"), recursive=True)):
    text = open(y, encoding="utf-8").read()
    f = expected(text, "file"); out = expected(text, "outcome")
    if not f: continue
    p = os.path.join(ROOT, f)
    name = os.path.relpath(y, ROOT)
    try:
        L, errs = k0.check(p)
        verdict = "reject" if errs else "accept"
        why = "; ".join(f"{k}:{m}" for k, m in errs[:2])
    except Exception as e:
        verdict = "crash"; why = repr(e)
    rows.append((name, out, verdict, why))

tally = collections.Counter()
for name, out, verdict, why in rows:
    if out == "either":
        res = "either"
    elif out == verdict:
        res = "ok"
    elif out == "reject" and verdict == "accept":
        res = "SOUNDNESS-HOLE"
    elif out == "accept" and verdict == "reject":
        res = "COMPLETENESS-HOLE"
    else:
        res = verdict
    tally[res] += 1
    print(f"{res:18s} {out:7s} -> {verdict:7s} {name}" + (f"   [{why}]" if res != "ok" and why else ""))
print()
print(dict(tally))
