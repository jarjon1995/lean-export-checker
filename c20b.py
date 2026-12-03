#!/usr/bin/env python3
"""E21: refine the binder census. My first guess (lambdas == ctor fields) failed on
86 of 86 rules, so the rule evidently abstracts more than the fields. Test the
actual identity: stripped lambdas == numMotives + numParams + numIndices + nfields.
Also name the one rule whose declared nfields disagrees with its ctor's nfields."""
import glob, os, sys, re, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k6, k8, k10

ROOT = glob.glob("/workspace/leanarena/lean-kernel-arena-*")[0]
exp = {}
for y in sorted(glob.glob(os.path.join(ROOT, "tests", "**", "*.yaml"), recursive=True)):
    t = open(y, encoding="utf-8").read()
    m = re.search(r"^file:\s*(.+)$", t, re.M); o = re.search(r"^outcome:\s*(.+)$", t, re.M)
    if m: exp[m.group(1).strip()] = (o.group(1).strip() if o else "?")

def strip_count(E, e, limit=2000):
    k = 0
    while k < limit:
        n = E.get(e, {})
        if "lam" in n: e = n["lam"]["body"]; k += 1; continue
        if "mdata" in n: e = n["mdata"]["expr"]; k += 1; continue
        break
    return k, e

stats = collections.Counter(); bad = []; off = []
for f in sorted(exp):
    p = os.path.join(ROOT, f)
    E, L, D, IND, consts = k6.load(p)
    for blk in IND:
        cn = {c.get("name"): c for c in blk.get("ctors", []) if isinstance(c, dict)}
        for rec in blk.get("recs", []):
            if not isinstance(rec, dict): continue
            prem = (rec.get("numMotives",1) + rec.get("numParams",0) + rec.get("numIndices",0))
            for r in rec.get("rules", []):
                if not isinstance(r, dict): continue
                c = cn.get(r.get("ctor"))
                nf = c.get("numFields") if c else None
                nlam, head = strip_count(E, r.get("rhs"))
                stats["eq" if nlam == prem + (nf or 0) else "NEQ"] += 1
                if nlam != prem + (nf or 0):
                    off.append((exp[f], f, "prem=%s nf=%s lambdas=%s" % (prem, nf, nlam)))
                if r.get("nfields") != nf:
                    bad.append((exp[f], f, "ctor %s: ctor.numFields=%s rule.nfields=%s lambdas=%s prem=%s"
                                % (r.get("ctor"), nf, r.get("nfields"), nlam, prem)))
print("identity lambdas == motives+params+indices+nfields:", dict(stats))
for o in off[:8]: print("  ", o)
print("rules whose nfields != ctor nfields:", len(bad))
for b in bad: print("  ", b)
