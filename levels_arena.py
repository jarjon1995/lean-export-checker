#!/usr/bin/env python3
"""Stage 2 connected to real exports: run my universe-level algebra (levels.py)
on the level tables of the arena's own imax exploits.

The export format declares levels in a side table:
  {"il": id, "param": nameId} | {"il": id, "succ": ilId} | {"il": id, "imax": [a,b]}
level id 0 is the implicit zero; {"ie": id, "sort": ilId} uses a level in a Sort.

For each exploit we normalise every declared level and then ask the question the
exploit depends on:
  level-imax-leq          leq(succ(imax u v), imax u v)      must be False
  level-imax-normalization eq(imax 0 v, succ(imax 0 v))      must be False
A checker that answers True to either accepts a proof of False.

Run: python3 levels_arena.py
"""
from __future__ import annotations
import glob, json, os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from levels import norm, leq, eq, show

ROOT = glob.glob("/workspace/leanarena/lean-kernel-arena-*")[0]


def level_table(path):
    """ilId -> node, with id 0 = zero (the export's implicit zero level)."""
    tbl = {0: ("zero",)}
    for line in open(path, encoding="utf-8"):
        d = json.loads(line)
        if "il" not in d:
            continue
        i = d["il"]
        if "param" in d:
            tbl[i] = ("param", "p%s" % d["param"])
        elif "succ" in d:
            tbl[i] = ("succ", d["succ"])
        elif "imax" in d:
            tbl[i] = ("imax", d["imax"][0], d["imax"][1])
        elif "max" in d:
            tbl[i] = ("max", d["max"])
        else:
            raise ValueError("unknown level node in %s: %s" % (path, d))
    return tbl


def sorts(path):
    """Every Sort in the file with the level id it uses."""
    out = []
    for n, line in enumerate(open(path, encoding="utf-8")):
        d = json.loads(line)
        for v in d.values():
            if isinstance(v, dict) and "sort" in v:
                out.append((n, v["sort"]))
    return out


def report(name, path, question):
    tbl = level_table(path)
    forms = {}
    for i, node in sorted(tbl.items()):
        try:
            forms[i] = norm(node, tbl)
        except Exception as e:  # noqa
            forms[i] = None
            print("  norm failed at level %d: %r" % (i, e))
    print("== %s" % name)
    print("  declared levels: %d, sorts: %s"
          % (len(tbl), [(n, s, show(forms[s])) for n, s in sorts(path)][:6]))
    for i in sorted(forms):
        if forms[i] is not None and tbl[i][0] in ("imax", "succ"):
            print("  level %-3d %-22s -> %s" % (i, str(tbl[i]), show(forms[i])))
    verdict = question(tbl, forms)
    print("  %s" % verdict)
    return verdict


def q_imax_leq(tbl, forms):
    # the exploit's two levels: il 5 = imax u v, il 6 = succ(imax u v)
    a, b = forms[6], forms[5]
    got = leq(a, b)
    return ("leq(succ(imax u v), imax u v) = %s ; correct answer is False -> "
            "%s" % (got, "CAUGHT (checker would reject)" if not got
                    else "MISSED (checker would accept a proof of False)"))


def find_pair(tbl):
    """the imax level and the succ-of-it level declared in the file"""
    imax_ids = [i for i, n in tbl.items() if n[0] == "imax"]
    for i in imax_ids:
        succs = [j for j, n in tbl.items() if n == ("succ", i)]
        if succs:
            return i, succs[0]
    raise KeyError("no imax/succ pair found")


def q_imax_norm(tbl, forms):
    i, j = find_pair(tbl)
    a, b = forms[i], forms[j]
    got = eq(a, b)
    return ("eq(level %d = %s, level %d = succ of it)" % (i, show(a), j) + ", " + show(b) + " = %s ; correct answer is False -> "
            "%s" % (got, "CAUGHT (normal forms differ)" if not got
                    else "MISSED (normal forms identical)"))


if __name__ == "__main__":
    base = os.path.join(ROOT, "tests", "bugs")
    r1 = report("level-imax-leq", os.path.join(base, "level-imax-leq.ndjson"),
                q_imax_leq)
    r2 = report("level-imax-normalization",
                os.path.join(base, "level-imax-normalization.ndjson"),
                q_imax_norm)
    print("\nsummary: %s | %s" % (r1.split(" -> ")[-1], r2.split(" -> ")[-1]))
