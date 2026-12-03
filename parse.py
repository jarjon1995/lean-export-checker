#!/usr/bin/env python3
"""Stage 0 of my own Lean kernel: parse lean4export 3.1.0 ndjson and report shape.

No checking yet. The point is to learn the node vocabulary and confirm that
every file parses, before writing any type-checking rule.
"""
import json, sys, collections, os

ROOT = "/tmp/arena"

def parse(path):
    decls, exprs, levels, strs = [], {}, {}, {}
    with open(path, encoding="utf-8") as fh:
        for i, line in enumerate(fh):
            line = line.strip()
            if not line:
                continue
            o = json.loads(line)
            if "meta" in o:
                continue
            if "str" in o:
                strs[o["in"]] = o["str"]["str"]
            elif "il" in o:
                levels[o["il"]] = o
            elif "ie" in o:
                exprs[o["ie"]] = o
            elif "def" in o or "thm" in o or "induct" in o or "extern" in o:
                decls.append(o)
            else:
                decls.append(o)  # collect unknowns to report
    return decls, exprs, levels, strs

def kinds(objs, keyset):
    c = collections.Counter()
    for o in objs:
        for k in keyset:
            if k in o:
                c[k] += 1
                break
        else:
            c["?" + ",".join(sorted(o.keys()))] += 1
    return c

EXPR_KEYS = ["sort","bvar","const","app","lam","forallE","letE","mdata","proj",
             "lit","macro","arrayLit","stringLit"]
LEVEL_KEYS = ["zero","succ","imax","imaxU","param","nat","mkLevelMVar","levelMVar"]

def main():
    files = []
    for sub in ("good", "bad"):
        for dirpath, _, names in os.walk(os.path.join(ROOT, sub)):
            for n in names:
                if n.endswith(".ndjson"):
                    files.append(os.path.join(dirpath, n))
    files.sort()
    ek, lk, dk = collections.Counter(), collections.Counter(), collections.Counter()
    ok = 0
    fails = []
    for f in files:
        try:
            decls, exprs, levels, strs = parse(f)
            ok += 1
            ek.update(kinds(exprs.values(), EXPR_KEYS))
            lk.update(kinds(levels.values(), LEVEL_KEYS))
            dk.update(kinds(decls, ["def","thm","induct","extern"]))
        except Exception as e:
            fails.append((f, repr(e)))
    print(f"files parsed: {ok}/{len(files)}")
    for f, e in fails[:10]:
        print("FAIL", f, e)
    print("\nexpr node kinds:", ek.most_common())
    print("\nlevel node kinds:", lk.most_common())
    print("\ndeclaration kinds:", dk.most_common())

main()
