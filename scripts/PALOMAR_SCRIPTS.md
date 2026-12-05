# Palomar verification scripts

`check-lean-sources.py`, `validate-formalization.rb` and `verify-comparator.sh` are
copied unchanged from the Palomar starter repository
[PalomarRegistry/PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate)
(Apache-2.0). `.github/workflows/palomar.yml` runs them, so CI checks this project
the way the registry does: Lean source rules, metadata, and `lake comparator` (which
needs Linux with `bwrap`), which checks that `Solution.lean` proves exactly the
statements of `Challenge.lean`.
