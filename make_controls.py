#!/usr/bin/env python3
"""make_controls.py: doctored copies of a challenge export, to show lean_statement_match.py can fail.

    make_controls.py CHALLENGE.ndjson comparator.json OUTDIR

Run lean_statement_match.py with the challenge as its own solution first (c0: SAME, apart from any
axiom the challenge declares, such as sorryAx), then with each copy below as the solution.
Needs at least three target theorems and one definition that the statements use.

Writes, each with a line saying what was changed (OUTDIR/doctored.txt):
  c1-missing.ndjson     the declaration line of one target theorem removed       -> missing 1
  c2-swapped.ndjson     a later target theorem given an earlier one's type        -> statements differ 1
  c3-closure.ndjson     the value of one definition the statements use replaced  -> closure differs >= 1
"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lean_statement_match import Export, closure

chal, comp, out = sys.argv[1:4]
targets = json.load(open(comp))["theorem_names"]
ch = Export(True).read(open(chal))
by_id = {}                                            # name id of each target / closure def
tset = set(targets)
roots = [ch.decls[t]["deps"][0] for t in targets if t in ch.decls]
cl = closure(ch, roots) - tset
defs = sorted(n for n in cl if ch.decls.get(n, {}).get("kind") == "def")
pick_missing, (sw_a, sw_b) = targets[0], targets[1:3]
pick_def = defs[len(defs) // 2]
lines = open(chal).read().splitlines(True)
def name_of(o):
    (k, a), = o.items(); return k, a, ch.fullname(a["name"]) if "name" in a else None
decl_idx = {}
for i, l in enumerate(lines):
    if l.startswith('{"ie"') or l.startswith('{"in"') or l.startswith('{"il"') or '"ie":' in l[:12] or '"in":' in l[:12] or '"il":' in l[:12]:
        continue
    o = json.loads(l)
    if "meta" in o or "ie" in o or "in" in o or "il" in o: continue
    k, a, n = name_of(o)
    if n in (pick_missing, sw_a, sw_b, pick_def): decl_idx[n] = (i, k, a)
other_val = None
for n in defs:
    if n != pick_def and ch.decls[n]["kind"] == "def": other_val = n; break
def write(fn, repl):
    with open(os.path.join(out, fn), "w") as f:
        for i, l in enumerate(lines):
            if i in repl:
                if repl[i] is not None: f.write(repl[i])
            else: f.write(l)
i, k, a = decl_idx[pick_missing]; write("c1-missing.ndjson", {i: None})
ia, ka, aa = decl_idx[sw_a]; ib, kb, ab = decl_idx[sw_b]
if ia > ib: (ia, ka, aa, sw_a), (ib, kb, ab, sw_b) = (ib, kb, ab, sw_b), (ia, ka, aa, sw_a)
nb = dict(ab); nb["type"] = aa["type"]          # the later theorem gets the earlier one's statement, which is
write("c2-swapped.ndjson", {ib: json.dumps({kb: nb}) + "\n"})   # already defined above it in the file
i, k, a = decl_idx[pick_def]; na = dict(a)
na["value"] = a["type"]   # its own type: an expression already defined above this line, unlike another definition's value
write("c3-closure.ndjson", {i: json.dumps({k: na}) + "\n"})
with open(os.path.join(out, "doctored.txt"), "w") as f:
    f.write("c1-missing: removed the declaration of %s\n" % pick_missing)
    f.write("c2-swapped: gave %s the type of %s (declared earlier in the file)\n" % (sw_b, sw_a))
    f.write("c3-closure: replaced the value of %s (a definition the statements use; %d such definitions) with its own type\n" % (pick_def, len(defs)))
print(open(os.path.join(out, "doctored.txt")).read(), end="")
