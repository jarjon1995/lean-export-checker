#!/usr/bin/env python3
"""JSON runner: grade my own structural Lean-export checker k0 against the
arena's locally available tests. Prints one JSON object."""
import glob, os, sys, json, collections, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k0

ROOT = glob.glob("/workspace/leanarena/lean-kernel-arena-*")[0]

def field(t, k):
    m = re.search(r"^%s:\s*(.+)$" % k, t, re.M)
    return m.group(1).strip() if m else None

rows, tally = [], collections.Counter()
for y in sorted(glob.glob(os.path.join(ROOT, "tests", "**", "*.yaml"), recursive=True)):
    text = open(y, encoding="utf-8").read()
    f, out = field(text, "file"), field(text, "outcome")
    if not f: continue
    p = os.path.join(ROOT, f)
    try:
        L, errs = k0.check(p)
        verdict = "reject" if errs else "accept"
        why = "; ".join(f"{k}:{m}" for k, m in errs[:2])
    except Exception as e:
        verdict, why = "crash", repr(e)
    res = "either" if out == "either" else ("ok" if out == verdict else
          ("soundness_hole" if out == "reject" else "completeness_hole"))
    tally[res] += 1
    rows.append({"test": os.path.relpath(y, ROOT), "expected": out,
                 "verdict": verdict, "result": res, "first_errors": why})

print(json.dumps({
    "checker": "k0 stage 1 (structural only: C1 duplicate names, C2 unresolved/dangling "
               "constants, C3 inductive-block integrity incl. all-list block membership and "
               "ctor return head, C4 loose bound variables)",
    "suite": "lean-kernel-arena tests available as files on disk (hand-written exports); "
             "the corpora init/std/mathlib need a Lean build and are NOT included",
    "counts": dict(tally),
    "soundness_holes": [r["test"] for r in rows if r["result"] == "soundness_hole"],
    "caught": [r["test"] for r in rows if r["result"] == "ok" and r["expected"] == "reject"],
    "rows": rows,
}, indent=1))
