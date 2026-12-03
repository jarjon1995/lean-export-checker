#!/usr/bin/env python3
"""Stage 0 against the LOCAL arena checkout: which tests are runnable from
files already on disk, and what node vocabulary do they contain."""
import json, os, re, collections, glob

ROOT = glob.glob("/workspace/leanarena/lean-kernel-arena-*")[0]
TD = os.path.join(ROOT, "tests")

def yaml_field(text, key):
    m = re.search(r"^%s:\s*(.+)$" % key, text, re.M)
    return m.group(1).strip() if m else None

EXPR_KEYS = ["sort","bvar","const","app","lam","forallE","letE","mdata","proj",
             "lit","macro","arrayLit","stringLit"]
LEVEL_KEYS = ["zero","succ","imax","imaxU","param","nat","levelMVar","mkLevelMVar"]
DECL_KEYS = ["def","thm","induct","extern"]

def kinds(objs, keyset):
    c = collections.Counter()
    for o in objs:
        for k in keyset:
            if k in o:
                c[k] += 1; break
        else:
            c["?" + ",".join(sorted(o.keys()))] += 1
    return c

tests = []
for y in sorted(glob.glob(os.path.join(TD, "**", "*.yaml"), recursive=True)):
    text = open(y, encoding="utf-8").read()
    outcome = yaml_field(text, "outcome")
    f = yaml_field(text, "file")
    if f:
        p = os.path.join(ROOT, f)
        tests.append((os.path.relpath(y, ROOT), outcome, p, os.path.exists(p)))

have = [t for t in tests if t[3]]
print(f"test yaml files: {len(tests)}, with ndjson on disk: {len(have)}")
print("outcome counts (on-disk):", collections.Counter(t[1] for t in have))
missing = [t for t in tests if not t[3]]
print("needing a Lean build (no file:):", len(missing))

ek, lk, dk, unknown = collections.Counter(), collections.Counter(), collections.Counter(), []
decl_total = 0
for name, outcome, p, _ in have:
    exprs, levels, decls = {}, {}, []
    for line in open(p, encoding="utf-8"):
        line = line.strip()
        if not line: continue
        o = json.loads(line)
        if "meta" in o or "str" in o or "il" in o and False: continue
        if "il" in o: levels[o["il"]] = o
        elif "ie" in o: exprs[o["ie"]] = o
        elif any(k in o for k in DECL_KEYS): decls.append(o)
        elif "meta" not in o: decls.append(o)
    decl_total += len(decls)
    ek.update(kinds(exprs.values(), EXPR_KEYS))
    lk.update(kinds(levels.values(), LEVEL_KEYS))
    dk.update(kinds(decls, DECL_KEYS))
    for o in decls:
        if not any(k in o for k in DECL_KEYS):
            unknown.append((name, sorted(o.keys())))

print(f"\ntotal declarations across on-disk tests: {decl_total}")
print("\nexpr node kinds:", ek.most_common())
print("\nlevel node kinds:", lk.most_common())
print("\ndecl kinds:", dk.most_common())
print("\nunknown decl records:", len(unknown))
for u in unknown[:5]: print("  ", u)
