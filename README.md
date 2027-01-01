# lean-statement-match

Check that a Lean export proves **exactly** the statements a challenge asks for:
- the same theorems;
- the same statements;
- the same definitions underneath them;
- only the permitted axioms.

It needs only Python 3.6 or later, with no packages and no sandbox.

```
python3 lean_statement_match.py Challenge.ndjson Solution.ndjson comparator.json report.json
zstd -dc Solution.ndjson.zst | python3 lean_statement_match.py Challenge.ndjson - comparator.json report.json
```

The inputs are lean4export ndjson files (format 3.x) and the `comparator.json` that `lake comparator` reads. The exit status is 0 when the verdict is `SAME`, 1 when there are `DIFFERENCES`, and 2 for an error (unreadable, malformed or truncated input), so a broken input never looks like a result. `report.json` lists every difference by name.

## Why
Lean's `lake comparator` checks the same things, but it runs the solution in a bubblewrap sandbox, which many clusters and CI runners don't have. A kernel replay alone (`leanchecker`, nanoda, con-leche…) shows the proofs are valid. It doesn't show they prove the statements you were promised. This tool is a second, independent implementation of that statement check. It doesn't share code with Lean's tools, so it can catch a bug in them, and they can catch one in it.

It **does not check proofs**, and it doesn't judge whether a statement means what its name suggests. [SPEC.md](SPEC.md) lists exactly what is compared and what is deliberately ignored.

## Show it can fail, first
`make_controls.py` writes three broken copies of a challenge. Run the tool on each before trusting a `SAME`:

```
python3 make_controls.py Challenge.ndjson comparator.json controls/
python3 lean_statement_match.py Challenge.ndjson Challenge.ndjson   comparator.json c0.json  # SAME except the challenge's own sorryAx
python3 lean_statement_match.py Challenge.ndjson controls/c1-missing.ndjson comparator.json c1.json  # 1 missing
python3 lean_statement_match.py Challenge.ndjson controls/c2-swapped.ndjson comparator.json c2.json  # 1 statement differs
python3 lean_statement_match.py Challenge.ndjson controls/c3-closure.ndjson comparator.json c3.json  # 1 definition differs
```

`python3 -m unittest discover -s tests` runs 20 small cases. Each changes one thing and checks that the report names exactly that change, or that it reports `SAME` where the change is one the tool ignores on purpose (binder names and binder info). Two of them use real Lean 4.36.0 exports (`tests/fixtures/lean436/`): a name containing a dot versus a namespace path, and reordered universe parameters. Both were found in review by Pavlo Tvardovskyi, who also wrote those tests. `make_controls.py` refuses (exit 2) rather than write a control that changes nothing.

## First use: gln
On 31 Dec 2026 version 0.1 of this code, then named `gln_statement_scan.py`, checked the published gln export (constantterm/gln; `comparator.json` at `9924a353`).
- **Inputs:** a 99.7 GB solution, streamed and hashed as it was read, and a 1.08 GB challenge.
- **Result: `SAME`.**
  - All 3,858 targets are present, each with the challenge's statement.
  - The 29,217 constants those statements reach are identical to the challenge's.
  - Only `propext`, `Classical.choice` and `Quot.sound` appear as axioms.
  - The four controls each gave the expected result first.
- **Cost:** peak 34.4 GiB, 3 h 36 min.

The full record is at https://huggingface.co/datasets/Vertice-Criativo/lean-proof-replays/tree/cf6eaf88cb25d93ac49bef500525172946b3431b/evidence/gln-9924a353-x86_64. The index entry is trustless-ai/independent-runs#8. An independent reimplementation reproduced the result, including the ordered universe parameters of all 202 polymorphic targets, so the two cases fixed in 0.2 did not affect it.

That run used Deucalion. Compute for this work was provided on Deucalion (CNCA/FCCN) under project 2026.00071.INOVIA.VERTICECRIATIVO, awarded by FCT through the BSC AI Factory.

## Not done yet
- **Agreement tests against `lake comparator`** on small real exports made by lean4export, for both passing and failing cases. The current tests use hand-written exports.
- **`safety` / `isUnsafe` in the declaration hash,** with a test for each (see SPEC.md).
- **Lower memory for very large challenges.**

## License
CC0 1.0 Universal.
