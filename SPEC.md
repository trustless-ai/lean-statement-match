# What lean_statement_match compares, and what it deliberately ignores

Version 0.1. The code is the scanner that ran on gln on 31 Dec 2026 (`gln_statement_scan.py`, sha256 `e066dbf2…`), renamed. Only its module docstring changed; every line of code is the same.

## Inputs
- **CHALLENGE, SOLUTION:** exports in lean4export's ndjson format, version 3.x (tested on format 3.1.0). Each object is a name (`in`), a level (`il`), an expression (`ie`), a declaration (`thm`, `def`, `opaque`, `axiom`, `quot`, `inductive`) or `meta`. Objects are defined before they are used, so one pass is enough. The solution can be streamed from stdin.
- **comparator.json:** the file `lake comparator` reads. Only `theorem_names` and `permitted_axioms` are used.

## Hashes
Every name, level and expression gets a blake2b-128 digest, computed from a tag and its children's digests, with each part length-prefixed.

| Object | Hashed over | Left out |
|---|---|---|
| name | parent name, string or number component | — |
| level | `zero`, `succ`, `max`, `imax`, `param` (by parameter name) | — |
| `bvar` | de Bruijn index | — |
| `sort` | level | — |
| `const` | full name (as a name digest), universe levels | — |
| `app` | function, argument | — |
| `lam`, `forallE` | binder type, body | **binder name, binder info** |
| `letE` | type, value, body | **binder name, `nondep`** |
| `natVal`, `strVal` | the literal | — |
| `mdata` | the inner expression only | **the metadata itself** |
| `proj` | structure name, field index, expression | — |

Declarations:

| Kind | Hashed over | Left out |
|---|---|---|
| `thm` | level parameter names, type | **the proof** (a kernel's job) |
| `def`, `opaque` | level parameter names, type, value | **reducibility hints, `safety`, `all`** |
| `axiom` | level parameter names, type | **`isUnsafe`** |
| `quot` | kind, level parameter names, type | — |
| `inductive` (the whole mutual block, shared by each type, constructor and recursor in it) | names, types, parameter and index counts, constructor lists, field counts, recursor rule right-hand sides | flags such as `isRec`, `isUnsafe`, `isReflexive`, `numNested` |

## The four checks
1. **Presence:** each name in `theorem_names` is a `thm` in the solution. It is reported as `missing_in_solution` or `not_a_theorem`. A name missing from the challenge is reported as `missing_in_challenge`.
2. **Statement:** each target's type hash is the same in both files.
3. **Closure:** start from the targets' types. Follow every constant they mention. Then follow the type and value of each definition or opaque constant reached, the type of each theorem reached, and every part of each inductive reached. Every constant found must have the same declaration hash in the solution. Each declaration hash covers the names it uses, and the closure covers what those names mean. So equal hashes across the closure mean each statement means the same thing in both files.
4. **Axioms:** every `axiom` declared anywhere in the solution is in `permitted_axioms`. This is stricter than checking only the axioms the targets use.

The verdict is `SAME` only if all four checks come back empty. The exit status is 0 for `SAME`, 1 for `DIFFERENCES`, and anything else is an error.

## What it does not do
- **It does not check proofs.** Run a kernel on the solution for that (Lean's `leanchecker`, nanoda, con-leche…). This tool answers a different question: which statements the file contains.
- **It does not judge what a statement means mathematically.** Whether a definition says what its name suggests is for people to read.
- **Left-out fields, and why.** The fields marked in bold above are left out on purpose:
  - Binder names and info, mdata and reducibility hints don't change what a statement asserts.
  - The `safety` and `isUnsafe` flags are also left out. The kernel does check them: a safe theorem can't use an unsafe constant. But two files that differ only in those flags would still be reported `SAME` here.
  - The inductive flags listed are derived by the kernel from the declaration.
  
  A later version may hash `safety` and `isUnsafe`, with a test for each.
- **Memory.** It keeps one 16-byte digest per object in each file, plus the challenge's expression graph. On gln (challenge 1.08 GB, solution 99.7 GB streamed) the peak was 34.4 GiB, in 3 h 36 min on one core (AMD EPYC 7742, Python 3.6.8).
