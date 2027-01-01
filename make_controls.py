#!/usr/bin/env python3
"""make_controls.py: doctored copies of a challenge export, to show lean_statement_match.py can fail.

    make_controls.py CHALLENGE.ndjson comparator.json OUTDIR

Run lean_statement_match.py with the challenge as its own solution first (c0: SAME, apart from any
axiom the challenge declares, such as sorryAx), then with each copy below as the solution.
Needs at least three target theorems and one definition that the statements use.

Writes, each with a line saying what was changed (OUTDIR/doctored.txt):
  c1-missing.ndjson     the declaration line of one target theorem removed       -> missing 1
  c2-swapped.ndjson     a later target theorem given an earlier one's statement   -> statements differ 1
                        (its type and its ordered universe parameters)
                        (the two targets are chosen so that their statements differ; if no two
                        targets differ, this script stops with exit status 2 instead of writing a
                        control that changes nothing)
  c3-closure.ndjson     the value of one definition the statements use replaced  -> closure differs >= 1
"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lean_statement_match import Export, closure, resolve, display

def fail(msg):
    print("make_controls: " + msg, file=sys.stderr); sys.exit(2)

chal, comp, out = sys.argv[1:4]
targets = json.load(open(comp))["theorem_names"]
ch = Export(True).read(open(chal))
tkeys = []
for t in targets:
    k, why = resolve(ch, t)
    if k is None: fail("target %r is %s in the challenge" % (t, why))
    if k not in tkeys: tkeys.append(k)
if len(tkeys) < 3: fail("needs at least three distinct target theorems, got %d" % len(tkeys))
roots = [ch.decls[k]["deps"][0] for k in tkeys]
cl = closure(ch, roots) - set(tkeys)
defs = sorted((n for n in cl if ch.decls.get(n, {}).get("kind") == "def"), key=display)
if not defs: fail("needs a definition that the target statements use, found none")
def stmt(k): return (ch.decls[k]["type"], ch.decls[k]["lp"])
def distinct_pair(keys):
    for i in range(len(keys)):
        for j in range(i + 1, len(keys)):
            if stmt(keys[i]) != stmt(keys[j]): return keys[i], keys[j]
    return None
pick_missing = tkeys[0]
pair = distinct_pair(tkeys[1:]) or distinct_pair(tkeys)
if pair is None: fail("no two target theorems have different statements, so c2 would change nothing")
sw_a, sw_b = pair
pick_def = defs[len(defs) // 2]
lines = open(chal).read().splitlines(True)
def name_of(o):
    (k, a), = o.items(); return k, a, ch.namekey(a["name"]) if "name" in a else None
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
nb["levelParams"] = aa.get("levelParams", [])    # already defined above it in the file. A statement is the type
write("c2-swapped.ndjson", {ib: json.dumps({kb: nb}) + "\n"})   # and the ordered universe parameters: copy both
i, k, a = decl_idx[pick_def]; na = dict(a)
na["value"] = a["type"]   # its own type: an expression already defined above this line, unlike another definition's value
write("c3-closure.ndjson", {i: json.dumps({k: na}) + "\n"})
with open(os.path.join(out, "doctored.txt"), "w") as f:
    f.write("c1-missing: removed the declaration of %s\n" % display(pick_missing))
    f.write("c2-swapped: gave %s the statement (type and universe parameters) of %s (declared earlier in the file)\n" % (display(sw_b), display(sw_a)))
    f.write("c3-closure: replaced the value of %s (a definition the statements use; %d such definitions) with its own type\n" % (display(pick_def), len(defs)))
print(open(os.path.join(out, "doctored.txt")).read(), end="")
