"""Tests for lean_statement_match.py. Each case changes one thing in a small hand-written export and
checks the report names exactly that change (or, for the cases the tool deliberately ignores, that
it reports SAME). Run: python3 -m unittest discover -s tests"""
import json, os, subprocess, sys, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
TOOL = os.path.join(ROOT, "lean_statement_match.py")
CONTROLS = os.path.join(ROOT, "make_controls.py")
CHAL = os.path.join(HERE, "fixtures", "challenge.ndjson")
COMP = os.path.join(HERE, "fixtures", "comparator.json")

def lines():
    with open(CHAL) as f:
        return f.read().splitlines()

def base_solution():
    """The challenge without its sorryAx axiom: what a real solution export looks like."""
    return [l for l in lines() if '"name":6,' not in l]

def edit(ls, match, repl):
    hits = [i for i, l in enumerate(ls) if match in l]
    assert len(hits) == 1, (match, hits)
    out = list(ls)
    if repl is None: del out[hits[0]]
    else: out[hits[0]] = repl
    return out

class Run:
    def __init__(self, tmp, sol_lines=None, chal_lines=None, comp=None, stdin=False):
        self.tmp = tmp
        chal = self.write("chal.ndjson", chal_lines) if chal_lines is not None else CHAL
        sol = self.write("sol.ndjson", sol_lines if sol_lines is not None else base_solution())
        cp = COMP if comp is None else self.write("comp.json", [json.dumps(comp)])
        out = os.path.join(tmp, "out.json")
        args = [sys.executable, TOOL, chal, "-" if stdin else sol, cp, out]
        if stdin:
            with open(sol) as f: p = subprocess.run(args, stdin=f, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        else:
            p = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.code, self.stdout, self.stderr = p.returncode, p.stdout.decode(), p.stderr.decode()
        self.rep = None
        if os.path.exists(out):
            with open(out) as f: self.rep = json.load(f)
    def write(self, name, ls):
        p = os.path.join(self.tmp, name)
        with open(p, "w") as f: f.write("\n".join(ls) + "\n")
        return p

class T(unittest.TestCase):
    def run_(self, **kw):
        with tempfile.TemporaryDirectory() as d:
            return Run(d, **kw)

    def assertOnly(self, r, **expect):
        """Every difference list is empty except the ones named, which must equal the given value."""
        lists = {"missing": r.rep["presence"]["missing_in_solution"], "not_thm": r.rep["presence"]["not_a_theorem"],
                 "chal_missing": r.rep["presence"]["missing_in_challenge"], "stmt": r.rep["statement"]["different"],
                 "cl_missing": r.rep["closure"]["missing_in_solution"], "cl_diff": r.rep["closure"]["different"],
                 "axioms": r.rep["axioms"]["not_permitted"]}
        for k, v in lists.items():
            self.assertEqual(v, expect.get(k, []), k)
        self.assertEqual(r.rep["verdict"], "DIFFERENCES" if expect else "SAME")
        self.assertEqual(r.code, 1 if expect else 0, r.stderr)

    def test_same(self):
        r = self.run_(); self.assertOnly(r)
        self.assertEqual(r.rep["statement"]["same"], 3)
        self.assertEqual(r.rep["closure"]["constants"], 2)        # P and Q

    def compare_exports(self, target, left, right):
        def read_fixture(name):
            with open(os.path.join(HERE, "fixtures", "lean436", name + ".ndjson"), encoding="utf-8") as f:
                return f.read().splitlines()
        return self.run_(chal_lines=read_fixture(left), sol_lines=read_fixture(right),
                         comp={"theorem_names": [target], "permitted_axioms": []})

    def test_escaped_dot_is_not_a_namespace(self):
        self.assertOnly(self.compare_exports("NS.T", "Nested", "Nested"))
        self.assertOnly(self.compare_exports("NS.T", "Nested", "Dotted"), missing=["NS.T"])

    def test_target_universe_parameter_order(self):
        self.assertOnly(self.compare_exports("index", "LevelUV", "LevelUV"))
        self.assertOnly(self.compare_exports("index", "LevelUV", "LevelVU"), stmt=["index"])

    def test_same_from_stdin(self):
        self.assertOnly(self.run_(stdin=True))

    def test_challenge_against_itself_flags_its_sorryAx(self):
        self.assertOnly(self.run_(sol_lines=lines()), axioms=["sorryAx"])

    def test_binder_name_ignored(self):
        self.assertOnly(self.run_(sol_lines=edit(base_solution(), '"ie":3', '{"forallE":{"binderInfo":"default","body":2,"name":9,"type":2},"ie":3}')))

    def test_binder_info_ignored(self):
        self.assertOnly(self.run_(sol_lines=edit(base_solution(), '"ie":3', '{"forallE":{"binderInfo":"implicit","body":2,"name":4,"type":2},"ie":3}')))

    def test_missing_target(self):
        self.assertOnly(self.run_(sol_lines=edit(base_solution(), '"name":3,', None)), missing=["T2"])

    def test_target_not_a_theorem(self):
        s = edit(base_solution(), '"name":3,', '{"def":{"all":[3],"hints":{"regular":1},"levelParams":[],"name":3,"safety":"safe","type":2,"value":0}}')
        self.assertOnly(self.run_(sol_lines=s), not_thm=[["T2", "def"]])

    def test_statement_differs(self):
        s = edit(base_solution(), '"name":3,', '{"thm":{"all":[3],"levelParams":[],"name":3,"type":3,"value":0}}')
        self.assertOnly(self.run_(sol_lines=s), stmt=["T2"])

    def test_definition_value_differs(self):
        s = edit(base_solution(), '{"natVal":"7","ie":5}', '{"natVal":"8","ie":5}')
        self.assertOnly(self.run_(sol_lines=s), cl_diff=["Q"])

    def test_definition_missing(self):
        s = edit(base_solution(), '"name":8,"safety"', None)
        self.assertOnly(self.run_(sol_lines=s), cl_missing=["Q"])

    def test_unpermitted_axiom(self):
        s = base_solution() + ['{"in":10,"str":{"pre":0,"str":"cheat"}}', '{"axiom":{"isUnsafe":false,"levelParams":[],"name":10,"type":0}}']
        self.assertOnly(self.run_(sol_lines=s), axioms=["cheat"])

    def test_target_not_in_challenge(self):
        r = self.run_(comp={"theorem_names": ["T1", "T2", "T3", "T4"], "permitted_axioms": ["propext"]})
        self.assertOnly(r, chal_missing=["T4"])

    def test_make_controls_each_detected(self):
        with tempfile.TemporaryDirectory() as d:
            p = subprocess.run([sys.executable, CONTROLS, CHAL, COMP, d], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            self.assertEqual(p.returncode, 0, p.stderr.decode())
            def scan(fn):
                with open(os.path.join(d, fn)) as f: return Run(d, sol_lines=f.read().splitlines())
            self.assertOnly(scan("c1-missing.ndjson"), missing=["T1"], axioms=["sorryAx"])
            self.assertOnly(scan("c2-swapped.ndjson"), stmt=["T3"], axioms=["sorryAx"])
            self.assertOnly(scan("c3-closure.ndjson"), cl_diff=["Q"], axioms=["sorryAx"])

    def test_permitted_axiom_with_a_different_type(self):
        # propext keeps its permitted name but gets another type (the constant P, not Sort 0): a name-only check would pass it.
        s = edit(base_solution(), '"name":5,', '{"axiom":{"isUnsafe":false,"levelParams":[],"name":5,"type":2}}')
        r = self.run_(sol_lines=s)
        self.assertEqual(r.rep["axioms"]["differs_from_challenge"], ["propext"])
        self.assertEqual(r.rep["verdict"], "DIFFERENCES"); self.assertEqual(r.code, 1)

    def test_truncated_input_is_an_error_not_a_difference(self):
        s = base_solution(); s[-1] = s[-1][: len(s[-1]) // 2]          # last line cut in half
        r = self.run_(sol_lines=s)
        self.assertEqual(r.code, 2, r.stderr)
        self.assertIsNone(r.rep)

    def test_usage_error_exit_status(self):
        p = subprocess.run([sys.executable, TOOL, CHAL], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertEqual(p.returncode, 2)

    def controls_on(self, chal_lines):
        d = tempfile.mkdtemp()
        cp = os.path.join(d, "chal.ndjson")
        with open(cp, "w") as f: f.write("\n".join(chal_lines) + "\n")
        out = os.path.join(d, "out"); os.mkdir(out)
        p = subprocess.run([sys.executable, CONTROLS, cp, COMP, out], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        return d, cp, out, p

    def test_make_controls_skips_targets_with_the_same_statement(self):
        # T3 given T2's type: the first candidate pair (T2, T3) would be a no-op swap.
        ch = edit(lines(), '"name":7,', '{"thm":{"all":[7],"levelParams":[],"name":7,"type":2,"value":0}}')
        d, cp, out, p = self.controls_on(ch)
        self.assertEqual(p.returncode, 0, p.stderr.decode())
        with tempfile.TemporaryDirectory() as t:
            with open(os.path.join(out, "c2-swapped.ndjson")) as f: r = Run(t, chal_lines=ch, sol_lines=f.read().splitlines())
        self.assertEqual(r.rep["statement"]["different"], ["T2"], r.rep["statement"])   # (T2, T3) now share a statement, so c2 falls back to (T1, T2)

    def test_make_controls_c2_changes_universe_order_too(self):
        # Pavlo's case (review of cb9af73): T2 and T3 have the same type and differ only in the order of their
        # universe parameters, so c2 picks them; it must copy the parameter order as well as the type, or the
        # "swapped" control is identical to the challenge and the scanner rightly says SAME.
        ch = edit(lines(), '"name":3,', '{"thm":{"all":[3],"levelParams":[4,9],"name":3,"type":2,"value":0}}')
        ch = edit(ch, '"name":7,', '{"thm":{"all":[7],"levelParams":[9,4],"name":7,"type":2,"value":0}}')
        d, cp, out, p = self.controls_on(ch)
        self.assertEqual(p.returncode, 0, p.stderr.decode())
        with tempfile.TemporaryDirectory() as t:
            with open(os.path.join(out, "c2-swapped.ndjson")) as f: r = Run(t, chal_lines=ch, sol_lines=f.read().splitlines())
        self.assertEqual(r.rep["statement"]["different"], ["T3"], r.rep["statement"])
        self.assertEqual(r.rep["verdict"], "DIFFERENCES")

    def test_make_controls_refuses_when_no_statements_differ(self):
        ch = edit(lines(), '"name":3,', '{"thm":{"all":[3],"levelParams":[],"name":3,"type":3,"value":0}}')
        ch = edit(ch, '"name":7,', '{"thm":{"all":[7],"levelParams":[],"name":7,"type":3,"value":0}}')
        d, cp, out, p = self.controls_on(ch)
        self.assertEqual(p.returncode, 2)
        self.assertFalse(os.path.exists(os.path.join(out, "c2-swapped.ndjson")))

if __name__ == "__main__":
    unittest.main()
