#!/usr/bin/env python3
"""lean_statement_match.py: does a solution export prove exactly the challenge's statements, about the
same definitions, with only the permitted axioms?

    lean_statement_match.py CHALLENGE.ndjson SOLUTION.ndjson|- comparator.json OUT.json

Both inputs are lean4export 3.x ndjson. comparator.json is the file `lake comparator` reads: it must have
"theorem_names" and "permitted_axioms". SOLUTION may be "-" (stdin, e.g. from zstd -dc), so a very large
export is streamed once and never stored. Exit status: 0 = SAME, 1 = DIFFERENCES, anything else = error.

Each expression, level and name gets a structural hash (blake2b-128) from its children's hashes.
Binder names and binder info are left out, so two types that differ only in variable names count as
the same. A constant inside an expression is hashed by its full NAME. What that name means is
checked separately, by comparing declarations:

  presence    every comparator theorem_name is a `thm` in the solution;
  statement   its type hash in the solution equals its type hash in the challenge;
  closure     every constant the challenge statements reach (through types, and definition and
              opaque values; theorems by type only) has the same declaration hash in both files.
              Since each declaration hash covers the names it refers to, equal hashes over the
              whole closure mean the statements mean the same thing in both files;
  axioms      every `axiom` declaration in the solution is in permitted_axioms (an export is
              its theorems' closure, so this covers every axiom any of them uses).

Nothing is executed and no kernel is involved: this checks WHICH statements an export contains,
not whether their proofs are valid. That is the kernels' job. See SPEC.md for what is compared and
what is deliberately ignored.
"""
import hashlib, json, sys

def H(*parts):
    h = hashlib.blake2b(digest_size=16)
    for p in parts:
        if isinstance(p, str): p = p.encode()
        elif isinstance(p, int): p = str(p).encode()
        h.update(len(p).to_bytes(4, "little")); h.update(p)
    return h.digest()

class Table:
    """Dense id -> 16-byte digest. lean4export numbers each kind from 0 upward, in order."""
    def __init__(self): self.b = bytearray(); self.extra = {}
    def put(self, i, d):
        if i * 16 == len(self.b): self.b += d
        else: self.extra[i] = d
    def get(self, i):
        if i * 16 < len(self.b): return bytes(self.b[i * 16:i * 16 + 16])
        return self.extra[i]

class Export:
    def __init__(self, keep_graph):
        self.nm_pre, self.nm_comp = {0: None}, {0: ""}     # name id -> parent id, component
        self.names = Table(); self.names.put(0, H("anon"))
        self.lvls = Table(); self.lvls.put(0, H("zero"))
        self.exprs = Table()
        self.keep = keep_graph
        self.refs = {}            # (challenge only) expr id -> (child expr ids, const name ids)
        self.decls = {}           # full name -> dict(kind, type, hash, deps)
        self.meta = None
        self.lines = 0

    def fullname(self, i):
        parts = []
        while i:
            parts.append(self.nm_comp[i]); i = self.nm_pre[i]
        return ".".join(reversed(parts))

    def lvl(self, o):
        if "succ" in o: return H("succ", self.lvls.get(o["succ"]))
        if "max" in o: return H("max", *[self.lvls.get(x) for x in o["max"]])
        if "imax" in o: return H("imax", *[self.lvls.get(x) for x in o["imax"]])
        if "param" in o: return H("param", self.names.get(o["param"]))
        raise ValueError("unknown level %r" % o)

    def expr(self, o):
        E, kids, consts = self.exprs.get, (), ()
        if "bvar" in o: d = H("bvar", o["bvar"])
        elif "sort" in o: d = H("sort", self.lvls.get(o["sort"]))
        elif "const" in o:
            c = o["const"]; d = H("const", self.names.get(c["name"]), *[self.lvls.get(u) for u in c["us"]]); consts = (c["name"],)
        elif "app" in o:
            a = o["app"]; d = H("app", E(a["fn"]), E(a["arg"])); kids = (a["fn"], a["arg"])
        elif "lam" in o or "forallE" in o:
            k = "lam" if "lam" in o else "forallE"; a = o[k]
            d = H(k, E(a["type"]), E(a["body"])); kids = (a["type"], a["body"])
        elif "letE" in o:
            a = o["letE"]; d = H("letE", E(a["type"]), E(a["value"]), E(a["body"])); kids = (a["type"], a["value"], a["body"])
        elif "natVal" in o: d = H("nat", o["natVal"])
        elif "strVal" in o: d = H("str", o["strVal"])
        elif "mdata" in o:
            a = o["mdata"]; d = E(a["expr"]); kids = (a["expr"],)
        elif "proj" in o:
            a = o["proj"]; d = H("proj", self.names.get(a["typeName"]), a["idx"], E(a["struct"])); kids = (a["struct"],); consts = (a["typeName"],)
        else: raise ValueError("unknown expression %r" % o)
        return d, kids, consts

    def add_decl(self, name_id, kind, type_id, dhash, deps):
        self.decls[self.fullname(name_id)] = {"kind": kind, "type": self.exprs.get(type_id), "hash": dhash, "deps": deps}

    def decl(self, kind, a):
        N, E = self.names.get, self.exprs.get
        lp = [N(x) for x in a.get("levelParams", [])]
        if kind == "thm":
            self.add_decl(a["name"], kind, a["type"], H("thm", *lp, E(a["type"])), (a["type"],))
        elif kind in ("def", "opaque"):
            self.add_decl(a["name"], kind, a["type"], H(kind, *lp, E(a["type"]), E(a["value"])), (a["type"], a["value"]))
        elif kind == "axiom":
            self.add_decl(a["name"], kind, a["type"], H("axiom", *lp, E(a["type"])), (a["type"],))
        elif kind == "quot":
            self.add_decl(a["name"], kind, a["type"], H("quot", a["kind"], *lp, E(a["type"])), (a["type"],))
        elif kind == "inductive":
            parts, deps, members = [], [], []
            for t in a["types"]:
                parts += [N(t["name"]), E(t["type"]), t.get("numParams", 0), t.get("numIndices", 0), *[N(c) for c in t.get("ctors", [])], *[N(x) for x in t.get("levelParams", [])]]
                deps.append(t["type"]); members.append((t["name"], t["type"]))
            for c in a.get("ctors", []):
                parts += [N(c["name"]), E(c["type"]), c.get("numFields", 0)]; deps.append(c["type"]); members.append((c["name"], c["type"]))
            for r in a.get("recs", []):
                parts += [N(r["name"]), E(r["type"])] + [E(x["rhs"]) for x in r.get("rules", [])]
                deps.append(r["type"]); deps += [x["rhs"] for x in r.get("rules", [])]; members.append((r["name"], r["type"]))
            d = H("inductive", *parts)
            for n, t in members: self.add_decl(n, "inductive", t, d, tuple(deps))
        else: raise ValueError("unknown declaration kind %r" % kind)

    def read(self, stream):
        for line in stream:
            self.lines += 1
            o = json.loads(line)
            if "ie" in o:
                i = o["ie"]; d, kids, consts = self.expr(o); self.exprs.put(i, d)
                if self.keep and (kids or consts): self.refs[i] = (kids, consts)
            elif "in" in o:
                i = o["in"]
                if "str" in o: p, c = o["str"]["pre"], o["str"]["str"]
                else: p, c = o["num"]["pre"], str(o["num"]["i"])
                self.nm_pre[i], self.nm_comp[i] = p, c
                self.names.put(i, H("name", self.names.get(p), "s" if "str" in o else "n", c))
            elif "il" in o: self.lvls.put(o["il"], self.lvl(o))
            elif "meta" in o: self.meta = o["meta"]
            else:
                (kind, a), = o.items(); self.decl(kind, a)
        return self

def closure(ch, roots):
    """Constants the challenge statements reach. Theorems contribute only their type."""
    seen, todo, cnames = set(), [], set()
    def walk(eids):
        stack = list(eids)
        while stack:
            e = stack.pop()
            if e in seen: continue
            seen.add(e); r = ch.refs.get(e)
            if r:
                stack.extend(r[0])
                for n in r[1]:
                    fn = ch.fullname(n)
                    if fn not in cnames: cnames.add(fn); todo.append(fn)
    walk(roots)
    while todo:
        d = ch.decls.get(todo.pop())
        if d is not None: walk(d["deps"] if d["kind"] != "thm" else d["deps"][:1])
    return cnames

def main(chal, sol, comp, out):
    c = json.load(open(comp)); targets = c["theorem_names"]; permitted = set(c["permitted_axioms"])
    ch = Export(True).read(open(chal))
    so = Export(False).read(sys.stdin if sol == "-" else open(sol))
    rep = {"challenge": {"meta": ch.meta, "lines": ch.lines, "decls": len(ch.decls)},
           "solution": {"meta": so.meta, "lines": so.lines, "decls": len(so.decls)},
           "targets": len(targets), "permitted_axioms": sorted(permitted)}
    missing, not_thm, stmt_diff, chal_missing = [], [], [], []
    roots = []
    for t in targets:
        cd, sd = ch.decls.get(t), so.decls.get(t)
        if cd is None: chal_missing.append(t); continue
        roots.append(cd["deps"][0])
        if sd is None: missing.append(t)
        elif sd["kind"] != "thm": not_thm.append([t, sd["kind"]])
        elif sd["type"] != cd["type"]: stmt_diff.append(t)
    rep["presence"] = {"missing_in_solution": missing, "not_a_theorem": not_thm, "missing_in_challenge": chal_missing}
    rep["statement"] = {"same": len(targets) - len(missing) - len(not_thm) - len(stmt_diff) - len(chal_missing), "different": stmt_diff}
    tset = set(targets); cl = sorted(closure(ch, roots) - tset)
    cmiss = [n for n in cl if n not in so.decls]
    cdiff = [n for n in cl if n in so.decls and so.decls[n]["hash"] != ch.decls[n]["hash"]] if True else []
    rep["closure"] = {"constants": len(cl), "same": len(cl) - len(cmiss) - len(cdiff),
                      "missing_in_solution": cmiss, "different": cdiff}
    ax = sorted(n for n, d in so.decls.items() if d["kind"] == "axiom")
    rep["axioms"] = {"in_solution": ax, "not_permitted": [a for a in ax if a not in permitted]}
    ok = not (missing or not_thm or stmt_diff or chal_missing or cmiss or cdiff or rep["axioms"]["not_permitted"])
    rep["verdict"] = "SAME" if ok else "DIFFERENCES"
    json.dump(rep, open(out, "w"), indent=1, ensure_ascii=False)
    print("%s: %d targets; missing %d, not theorems %d, statements differ %d, not in challenge %d; closure %d constants, "
          "missing %d, different %d; axioms %s, not permitted %s"
          % (rep["verdict"], len(targets), len(missing), len(not_thm), len(stmt_diff), len(chal_missing), len(cl),
             len(cmiss), len(cdiff), ax, rep["axioms"]["not_permitted"]))
    return 0 if ok else 1

if __name__ == "__main__":
    if len(sys.argv) != 5: sys.exit(__doc__)
    sys.exit(main(*sys.argv[1:]))
