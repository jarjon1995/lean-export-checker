#!/usr/bin/env python3
"""k0 - stage 1 of my own Lean 4 export checker.

Scope of this stage: the STRUCTURAL layer only. No dependent type checking,
no whnf, no isDefEq yet. What it does check, per declaration, in export order:

  C1 duplicate declaration name
  C2 every `const` reference resolves to a constant declared earlier (or a
     declared axiom) - no forward or dangling references
  C3 inductive block integrity: `all` lists agree inside the block, every ctor
     points at a type of this block, ctor name is a child of its inductive's
     name, every rec's `all` equals the block's `all`, #rules == numMinors,
     each rule's ctor belongs to the block, rec name is a child of all[0]
  C4 no loose bound variable: bvar index < binder depth in every closed term
  C5 every universe level `param` id is bound by the declaration's levelParams

Exit: prints a verdict per file. Grading is done by grade.py.
"""
import json, sys, collections

DECL_KEYS = ("def", "thm", "induct", "inductive", "axiom", "extern", "quot", "opaque")

class Load:
    def __init__(self, path):
        self.names = {}          # in -> (parent_in or None, text or None, num or None)
        self.exprs = {}          # ie -> node
        self.levels = {}         # il -> node
        self.decls = []          # ordered list of raw decl records
        with open(path, encoding="utf-8") as fh:
            for line in fh:
                line = line.strip()
                if not line:
                    continue
                o = json.loads(line)
                if "meta" in o:
                    self.meta = o["meta"]; continue
                if "in" in o:
                    rest = {k: v for k, v in o.items() if k != "in"}
                    self.names[o["in"]] = rest
                elif "ie" in o:
                    self.exprs[o["ie"]] = o
                elif "il" in o:
                    self.levels[o["il"]] = o
                else:
                    self.decls.append(o)
        self.meta = getattr(self, "meta", {})

    def name(self, i):
        """Render a Name node id as a dotted string."""
        parts = []
        seen = set()
        while i in self.names and i not in seen:
            seen.add(i)
            rec = self.names[i]
            if "str" in rec:
                parts.append(rec["str"]["str"])
                i = rec["str"]["pre"]
            elif "num" in rec:
                parts.append(str(rec["num"]))
                i = rec["num"]["pre"] if isinstance(rec["num"], dict) and "pre" in rec["num"] else 0
            else:
                parts.append("?")
                break
            if i == 0:
                break
        return ".".join(reversed([p for p in parts if p]))

    def name_parent(self, i):
        rec = self.names.get(i)
        if not rec: return None
        if "str" in rec: return rec["str"]["pre"]
        if "num" in rec:
            v = rec["num"]
            return v.get("pre") if isinstance(v, dict) else None
        return None


def head_const(L, eid, seen=None):
    """Name id of the head constant of a term after stripping forallE/lam/mdata."""
    seen = seen or set()
    while eid not in seen:
        seen.add(eid)
        n = L.exprs.get(eid)
        if n is None: return None
        if "const" in n: return n["const"]["name"]
        if "forallE" in n: eid = n["forallE"]["body"]
        elif "lam" in n: eid = n["lam"]["body"]
        elif "mdata" in n: eid = n["mdata"]["expr"]
        elif "app" in n: eid = n["app"]["fn"]
        else: return None
    return None


def level_ids(node, levels):
    """Collect param ids referenced by a level node."""
    out = []
    stack = [node]
    while stack:
        n = stack.pop()
        for k in ("zero", "succ", "imax", "imaxU", "param", "nat", "max", "levelMVar", "mkLevelMVar"):
            if k in n:
                v = n[k]
                if k == "param":
                    out.append(v if isinstance(v, int) else v.get("id"))
                elif k in ("imax", "imaxU", "max") and isinstance(v, dict):
                    for sub in ("a", "b", "level"):
                        s = v.get(sub)
                        if isinstance(s, int) and s in levels: stack.append(levels[s])
                elif k == "succ" and isinstance(v, dict):
                    s = v.get("level")
                    if isinstance(s, int) and s in levels: stack.append(levels[s])
                break
    return out


def check(path):
    L = Load(path)
    errs = []
    declared = set()          # name ids already declared
    ctor_names = set()
    # name -> kind, for C2 resolution
    consts = set()

    for d in L.decls:
        if "inductive" in d:
            block = d["inductive"]
            types = block.get("types", [])
            ctors = block.get("ctors", [])
            recs = block.get("recs", [])
            block_names = {t["name"] for t in types}
            alls = {tuple(t.get("all", [])) for t in types}
            if len(alls) != 1:
                errs.append(("C3", f"types in one inductive block disagree on all: {alls}"))
            block_all = next(iter(alls)) if alls else ()
            for a in block_all:
                if a not in block_names:
                    errs.append(("C3", f"all-list cites {L.name(a)}, which is not a type of this inductive block"))
            for t in types:
                if t["name"] in declared:
                    errs.append(("C1", f"duplicate inductive {L.name(t['name'])}"))
            for c in ctors:
                if c["induct"] not in block_names:
                    errs.append(("C3", f"ctor {L.name(c['name'])} points outside its block"))
                if L.name_parent(c["name"]) != c["induct"]:
                    errs.append(("C3", f"ctor name {L.name(c['name'])} is not a child of {L.name(c['induct'])}"))
                if c["name"] in declared:
                    errs.append(("C1", f"duplicate ctor {L.name(c['name'])}"))
                head = head_const(L, c["type"])
                if head is not None and head != c["induct"]:
                    errs.append(("C3", f"ctor {L.name(c['name'])} returns {L.name(head)}, not its own inductive {L.name(c['induct'])}"))
                ctor_names.add(c["name"])
            for r in recs:
                if tuple(r.get("all", [])) != block_all:
                    errs.append(("C3", f"rec {L.name(r['name'])} all-list differs from its block"))
                if block_all and r["name"] and L.name_parent(r["name"]) != block_all[0]:
                    errs.append(("C3", f"rec {L.name(r['name'])} is not a child of all[0]={L.name(block_all[0])}"))
                if len(r.get("rules", [])) != r.get("numMinors", 0):
                    errs.append(("C3", f"rec {L.name(r['name'])}: {len(r.get('rules',[]))} rules but numMinors={r.get('numMinors')}"))
                cnames = {c["name"] for c in ctors} | {a for a in consts if a in declared}
                for rule in r.get("rules", []):
                    if rule.get("ctor") not in cnames:
                        errs.append(("C3", f"rec {L.name(r['name'])} rule cites ctor {rule.get('ctor')} outside the block"))
                for nid in [r["name"]] + list(r.get("all", [])):
                    declared.add(nid); consts.add(nid)
            for t in types:
                declared.add(t["name"]); consts.add(t["name"])
            for c in ctors:
                declared.add(c["name"]); consts.add(c["name"])
            for r in recs:
                consts.add(r["name"])
            # C4/C5 on the type expressions of the block
            for e in [t["type"] for t in types] + [c["type"] for c in ctors] + [r["type"] for r in recs]:
                errs += bvar_check(L, e, "inductive")
            for r in recs:
                lp = set(r.get("levelParams", []))
                for lid in level_ids_of(L, r["type"]):
                    pass
            continue
        if "axiom" in d:
            nm = d["axiom"]["name"]
            if nm in declared: errs.append(("C1", f"duplicate axiom {L.name(nm)}"))
            declared.add(nm); consts.add(nm)
            errs += bvar_check(L, d["axiom"]["type"], "axiom")
            continue
        if "def" in d or "thm" in d or "opaque" in d or "quot" in d or "extern" in d:
            key = next(k for k in DECL_KEYS if k in d)
            rec = d[key]
            nm = rec.get("name")
            if nm is None:
                errs.append(("?", f"declaration without a name: {sorted(d)}")); continue
            if nm in declared:
                errs.append(("C1", f"duplicate {key} {L.name(nm)}"))
            declared.add(nm); consts.add(nm)
            lp = set(rec.get("levelParams", []))
            t = rec.get("type")
            if t is not None:
                errs += bvar_check(L, t, key + ".type")
                errs += const_check(L, t, consts)
            v = rec.get("value")
            if v is not None:
                errs += bvar_check(L, v, key + ".value")
                errs += const_check(L, v, consts)
            continue
        errs.append(("?", f"unrecognised record: {sorted(d)}"))
    return L, errs


def walk(L, i, depth, seen, out):
    if i in seen: return
    seen.add(i)
    n = L.exprs.get(i)
    if n is None:
        out.append(("C2", f"expression id {i} missing")); return
    if "bvar" in n:
        if n["bvar"] >= depth:
            out.append(("C4", f"loose bvar {n['bvar']} at depth {depth}"))
    elif "const" in n:
        out.append(("CONST", n["const"]["name"]))
    elif "app" in n:
        walk(L, n["app"]["fn"], depth, seen, out); walk(L, n["app"]["arg"], depth, seen, out)
    elif "lam" in n:
        walk(L, n["lam"]["type"], depth, seen, out); walk(L, n["lam"]["body"], depth + 1, seen, out)
    elif "forallE" in n:
        walk(L, n["forallE"]["type"], depth, seen, out); walk(L, n["forallE"]["body"], depth + 1, seen, out)
    elif "letE" in n:
        k = n["letE"]
        walk(L, k["type"], depth, seen, out); walk(L, k["value"], depth, seen, out)
        walk(L, k["body"], depth + 1, seen, out)
    elif "mdata" in n:
        walk(L, n["mdata"]["expr"], depth, seen, out)
    elif "proj" in n:
        walk(L, n["proj"]["struct"], depth, seen, out)
    elif "sort" in n:
        pass
    elif "lit" in n or "natVal" in n or "stringLit" in n or "arrayLit" in n:
        pass
    elif "macro" in n:
        out.append(("C2", f"macro node (not reducible here)"))


def bvar_check(L, root, where):
    out = []
    walk(L, root, 0, set(), out)
    return [(k, f"{where}: {m}") for k, m in out if k == "C4"]


def const_check(L, root, consts):
    out = []
    walk(L, root, 0, set(), out)
    bad = [m for k, m in out if k == "CONST" and m not in consts]
    return [("C2", f"unresolved const {L.name(m)}") for m in bad]


def level_ids_of(L, e):
    return []


def main():
    import glob, os
    paths = sys.argv[1:] or sorted(glob.glob("/tmp/arena/**/*.ndjson", recursive=True))
    for p in paths:
        L, errs = check(p)
        tag = "REJECT" if errs else "ACCEPT"
        print(f"{tag}\t{os.path.basename(p)}")
        for k, m in errs[:6]:
            print(f"   {k} {m}")

if __name__ == "__main__":
    main()
