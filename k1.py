#!/usr/bin/env python3
"""k1 - stage 3a of my own Lean 4 export checker: the universe-level plumbing.

Built on k0 (structural layer). Adds three checks that k0 cannot see because
k0 never reads the level side-table or the `us` list of a const node:

  C5  every universe PARAMETER reachable from a declaration's type and value
      (through `sort` nodes and the `us` lists of `const` nodes) must be among
      that declaration's `levelParams`. For an inductive block the parameters
      of the block's types, ctors and recursors must be among the block's own
      declared levelParams.
  C6  every `const` reference to a constant declared in this file carries
      exactly as many level arguments (`us`) as that constant declares
      `levelParams`.
  C8  every universe LEVEL id referenced by a `sort` node or a `us` list
      exists in the level side-table (id 0 = the implicit zero level).

These are still structural in the sense that no term is reduced: they check
that the level bookkeeping is consistent, not that the arithmetic of levels
gives the right answer (that is levels.py, stage 2).

Grading is done by grade1.py.
"""
import json, sys, glob, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k0

LEVEL_CHILD_KEYS = ("succ", "imax", "imaxU", "max")


def level_children(node):
    """Level ids referenced by one level node (not param ids)."""
    out = []
    for k in LEVEL_CHILD_KEYS:
        if k in node:
            v = node[k]
            if isinstance(v, int):
                out.append(v)
            elif isinstance(v, list):
                out += [x for x in v if isinstance(x, int)]
            elif isinstance(v, dict):
                for sub in ("level", "a", "b", "left", "right"):
                    s = v.get(sub)
                    if isinstance(s, int):
                        out.append(s)
    return out


def level_params_of(node):
    """Param ids referenced directly by one level node."""
    if "param" in node:
        v = node["param"]
        return [v if isinstance(v, int) else v.get("id")]
    return []


class LevelIndex:
    """Level side-table with memoised closure over param ids."""

    def __init__(self, levels):
        self.levels = levels          # il -> node
        self._cache = {}

    def params(self, lid):
        """Param ids reachable from level id `lid`; None if the id is dangling."""
        if lid == 0:
            return set()              # implicit zero level: no parameters
        node = self.levels.get(lid)
        if node is None:
            return None
        if lid in self._cache:
            return self._cache[lid]
        self._cache[lid] = set()      # break cycles (malformed but must not hang)
        acc = set(level_params_of(node))
        for sub in level_children(node):
            if sub == 0:
                continue
            if sub not in self.levels:
                acc.add(("dangling", sub))
                continue
            acc |= self.params(sub)
        self._cache[lid] = acc
        return acc


def expr_refs(L, root):
    """Collect (sort level ids, const (name, us) pairs, dangling expr ids)
    reachable from an expression id."""
    sorts, consts, missing = [], [], []
    stack, seen = [root], set()
    while stack:
        i = stack.pop()
        if i in seen:
            continue
        seen.add(i)
        n = L.exprs.get(i)
        if n is None:
            missing.append(i)
            continue
        if "sort" in n:
            v = n["sort"]
            sorts.append(v if isinstance(v, int) else v.get("level", 0))
        elif "const" in n:
            c = n["const"]
            consts.append((c.get("name"), list(c.get("us", []) or [])))
        elif "app" in n:
            stack.append(n["app"]["fn"]); stack.append(n["app"]["arg"])
        elif "lam" in n:
            stack.append(n["lam"]["type"]); stack.append(n["lam"]["body"])
        elif "forallE" in n:
            stack.append(n["forallE"]["type"]); stack.append(n["forallE"]["body"])
        elif "letE" in n:
            k = n["letE"]
            stack += [k["type"], k["value"], k["body"]]
        elif "mdata" in n:
            stack.append(n["mdata"]["expr"])
        elif "proj" in n:
            stack.append(n["proj"]["struct"])
    return sorts, consts, missing


def check(path):
    L = k0.Load(path)
    LI = LevelIndex(L.levels)
    errs = []
    declared = {}        # name id -> number of level params
    order = []           # decls in export order, for the second pass

    # ---- pass 1: record every constant's declared level-param count -------
    for d in L.decls:
        if "inductive" in d:
            b = d["inductive"]
            for t in b.get("types", []):
                declared[t["name"]] = len(t.get("levelParams", []) or [])
            for c in b.get("ctors", []):
                declared[c["name"]] = len(c.get("levelParams", []) or [])
            for r in b.get("recs", []):
                declared[r["name"]] = len(r.get("levelParams", []) or [])
        elif "axiom" in d:
            declared[d["axiom"]["name"]] = len(d["axiom"].get("levelParams", []) or [])
        else:
            key = next((k for k in k0.DECL_KEYS if k in d), None)
            if key and isinstance(d[key], dict) and d[key].get("name") is not None:
                declared[d[key]["name"]] = len(d[key].get("levelParams", []) or [])
        order.append(d)

    # ---- pass 2: check each declaration against what it references -------
    seen_consts = set()

    def check_term(eid, where, lp):
        if eid is None:
            return
        sorts, consts, missing = expr_refs(L, eid)
        for lid in sorts:
            ps = LI.params(lid)
            if ps is None:
                errs.append(("C8", f"{where}: sort cites level id {lid}, absent from the level table"))
                continue
            for p in ps:
                if p not in lp:
                    errs.append(("C5", f"{where}: sort uses undeclared universe parameter {p} (levelParams={sorted(lp)})"))
        for name, us in consts:
            if name in declared and len(us) != declared[name]:
                errs.append(("C6", f"{where}: {L.name(name)} declared with {declared[name]} level params, referenced with {len(us)}"))
            for lid in us:
                ps = LI.params(lid)
                if ps is None:
                    errs.append(("C8", f"{where}: reference to {L.name(name)} cites level id {lid}, absent from the level table"))
                    continue
                for p in ps:
                    if p not in lp:
                        errs.append(("C5", f"{where}: reference to {L.name(name)} uses undeclared universe parameter {p} (levelParams={sorted(lp)})"))

    for d in order:
        if "inductive" in d:
            b = d["inductive"]
            # strict: each item is checked against ITS OWN levelParams, as the
            # official kernel does ("invalid reference to undefined universe
            # level parameter"). A ctor or rec that carries no levelParams field
            # at all falls back to the block union, because lean4export omits an
            # empty list; that fallback is measured, not assumed.
            union = set()
            for grp in (b.get("types", []), b.get("recs", []), b.get("ctors", [])):
                for it in grp:
                    union |= set(it.get("levelParams", []) or [])
            def lp_of(it):
                v = it.get("levelParams")
                return set(v or []) if v is not None else union
            for t in b.get("types", []):
                check_term(t.get("type"), f"inductive {L.name(t['name'])}.type", lp_of(t))
            for c in b.get("ctors", []):
                check_term(c.get("type"), f"ctor {L.name(c['name'])}.type", lp_of(c))
            for r in b.get("recs", []):
                check_term(r.get("type"), f"rec {L.name(r['name'])}.type", lp_of(r))
            continue
        key = next((k for k in k0.DECL_KEYS if k in d), None)
        if not key:
            continue
        rec = d[key]
        lp = set(rec.get("levelParams", []) or [])
        check_term(rec.get("type"), f"{key} {L.name(rec['name'])}.type", lp)
        check_term(rec.get("value"), f"{key} {L.name(rec['name'])}.value", lp)

    L0, errs0 = k0.check(path)
    return L, errs0 + errs


def main():
    paths = sys.argv[1:] or sorted(glob.glob("/tmp/arena/**/*.ndjson", recursive=True))
    for p in paths:
        L, errs = check(p)
        print(("REJECT" if errs else "ACCEPT") + "\t" + os.path.basename(p))
        for k, m in errs[:6]:
            print(f"   {k} {m}")


if __name__ == "__main__":
    main()
