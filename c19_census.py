#!/usr/bin/env python3
"""E19: per-file census of C19 sub-labels against the arena's expected outcome.

The interesting number: C19-shape fired on 18 of 84 recursor records in the
substitution probe. If any of those files is an ACCEPT test, my registered
tool lean_k10 has a completeness bug that the 27-test grade did not show
(because those files are reject/either). Measure, do not assume.
"""
import glob, os, sys, re, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k10

ROOT = glob.glob("/workspace/leanarena/lean-kernel-arena-*")[0]
exp = {}
for y in sorted(glob.glob(os.path.join(ROOT, "tests", "**", "*.yaml"), recursive=True)):
    t = open(y, encoding="utf-8").read()
    m = re.search(r"^file:\s*(.+)$", t, re.M); o = re.search(r"^outcome:\s*(.+)$", t, re.M)
    if m: exp[m.group(1).strip()] = (o.group(1).strip() if o else "?")

per = collections.Counter()
for f in sorted(exp):
    p = os.path.join(ROOT, f)
    try:
        errs = k10.check_c19(p)
    except Exception as ex:
        errs = [("CRASH", repr(ex))]
    labels = collections.Counter(k for k, _ in errs)
    for k, n in labels.items():
        per[(k, exp[f][0])] += n
    if errs:
        print(f"{exp[f]:7s} {f}")
        for k, n in labels.items(): print(f"        {k} x{n}")
        for k, m in errs[:3]: print(f"           {m}")
print()
print("label x expected-outcome:", dict(per))
