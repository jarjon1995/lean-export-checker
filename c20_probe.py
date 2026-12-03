#!/usr/bin/env python3
"""E20: candidate C20 - a reduction rule must abstract exactly the ctor's fields.

C19 counts arguments handed to the minor premise. It says nothing about the
BINDERS in front of them. A forged rule could abstract 3 lambdas for a ctor
with 2 fields, or none at all, and C19 would still see a plausible arg count
because my tail_args strips whatever lambdas are there and never asks how many.

Measure before believing it is an invariant: per rule, count stripped lambdas
and compare with that ctor's declared nfields. Report mismatches with the
arena's expected outcome, so I can see whether a mismatch is a real bug file
or a legitimate shape I would break.
"""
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

stats = collections.Counter(); mis = []
for f in sorted(exp):
    p = os.path.join(ROOT, f)
    E, L, D, IND, consts = k6.load(p)
    for blk in IND:
        cn = {c.get("name"): c for c in blk.get("ctors", []) if isinstance(c, dict)}
        for rec in blk.get("recs", []):
            if not isinstance(rec, dict): continue
            for r in rec.get("rules", []):
                if not isinstance(r, dict): continue
                c = cn.get(r.get("ctor"))
                nf = c.get("numFields") if c else None
                declared = r.get("nfields")
                nlam, head = strip_count(E, r.get("rhs"))
                stats[("nf_eq_lam", nf == nlam)] += 1
                stats[("rfield_eq_nf", declared == nf)] += 1
                if nf != nlam:
                    mis.append((exp[f], f, rec.get("name"), r.get("ctor"),
                                "nfields=%s rule.nfields=%s stripped_lambdas=%s" % (nf, declared, nlam)))
print("rules checked:", sum(v for k,v in stats.items() if k[0]=="nf_eq_lam"))
print("nfields==stripped_lambdas:", dict(stats))
print("mismatches:", len(mis))
for m in mis[:12]: print("  ", m)
