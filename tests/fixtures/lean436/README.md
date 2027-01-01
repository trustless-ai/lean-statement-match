# Target identity and universe order

Each pair consists of two separately compiled Lean modules. In the first
pair a namespace path and a single name containing a dot render alike.
In the second pair the ordered universe parameters differ. The two
`#check` lines instantiate the same levels in the same order.

These exports use Lean v4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9)
and lean4export 3.1.0. The test suite reads the checked-in NDJSON and
does not require Lean. To reproduce the fixtures, run the following in
this directory on Linux with the Lean release binaries on PATH.

```sh
set -eu
export LEAN_PATH=.
for name in Nested Dotted LevelUV LevelVU
do
  lean -o "$name.olean" "$name.lean"
  case "$name" in
    Nested) target='NS.T' ;;
    Dotted) target='«NS.T»' ;;
    *) target='index' ;;
  esac
  leanexport "$name" -- "$target" | cmp - "$name.ndjson"
done
```
