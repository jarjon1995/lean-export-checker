#!/usr/bin/env python3
"""E22: my lookup was blind, not the data. ctor.numFields came back None on most
rules, so both censuses above were comparing against None. Print the real ctor
record keys, then check the structural invariant I actually care about: every
rule's ctor must be declared in the same inductive block."""
import glob, os, sys, re, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k6, k8, k10
ROOT = glob.glob("/workspace/leanarena/lean-kernel-arena-*")[0]
exp = {}
for y in sorted(glob.glob(os.path.join(ROOT, "tests", "**", "*.yaml"), recursive=True)):
    t = open(y, encoding="utf-8").read()
    m = re.search(r"^file:\s*(.+)$", t, re.M); o = re.search(r"^outcome:\s*(.+)$", t, re.M)
    if m: exp[m.group(1).strip()] = (o.group(1).strip() if o else "?")
ck = collections.Counter(); missing = []; n = 0
for f in sorted(exp):
    E,L,D,IND,consts = k6.load(os.path.join(ROOT,f))
    for blk in IND:
        for c in blk.get("ctors",[]):
            if isinstance(c, dict): ck[tuple(sorted(c.keys()))]+=1
        ids = {c.get("name") for c in blk.get("ctors",[]) if isinstance(c,dict)}
        for rec in blk.get("recs",[]):
            if not isinstance(rec,dict): continue
            for r in rec.get("rules",[]):
                if not isinstance(r,dict): continue
                n += 1
                if r.get("ctor") not in ids:
                    missing.append((exp[f], f, "rec %s rule ctor %s not in block ctors %s" % (rec.get("name"), r.get("ctor"), sorted(x for x in ids)[:8])))
print("ctor record key shapes:", dict(ck))
print("rules:", n, "rules whose ctor is not declared in the block:", len(missing))
for m in missing[:10]: print("  ", m)
