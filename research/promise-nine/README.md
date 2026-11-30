# A shared 3-by-3 obstruction for nine side-five circuit tables

This is a reproducibility branch, not an upstream proof submission. It uses
the public project's circuit definitions, restriction lemmas and LRAT checker
at upstream commit `17021a58ffe39b97870dee74a37961814e05f6d0` (Lean 4.36.0).

`PEqualNP.Local.Nine.familyExact` proves that the minimum is **11 gates** for
each of the following tables. The inputs have exactly one active row and one
active column. Gates are AND/OR with fan-in at most two, read earlier wires,
and raw inputs are free. This says nothing about arbitrary inputs, NOT gates,
asymptotic bounds or P versus NP.

| Table | 10-gate upper-bound question | Corresponding lower-bound question |
| ---: | --- | --- |
| 20495459 | L-meta-72539 | L-meta-72540 |
| 20495789 | L-meta-72597 | L-meta-72598 |
| 20497891 | L-meta-72639 | L-meta-72640 |
| 20497901 | L-meta-72645 | L-meta-72646 |
| 24618215 | L-meta-73467 | L-meta-73468 |
| 24618281 | L-meta-73477 | L-meta-73478 |
| 24620391 | L-meta-73615 | L-meta-73616 |
| 24620395 | L-meta-73621 | L-meta-73622 |
| 24689961 | L-meta-73823 | L-meta-73824 |

## The argument

1. Every table contains the same submatrix, up to the order of the chosen
   rows and columns: `010 / 110 / 101`, mask `346` in row-major,
   least-significant-bit-first order. The retained and discarded lines satisfy
   the side conditions of the project's `BorderLower.restrictWithSavings`.
   Hence deleting two rows and two columns saves at least four gates.
   `PromiseCoreFamily.lean` checks the side conditions and the wire renaming,
   so a 10-gate circuit for any of the nine would yield a 6-gate core circuit.
2. `PromiseCoreCert.lean` proves that the core has **no** circuit of at most six
   gates. The formula is the project's `Link.enc2` on the nine promised inputs.
   The LRAT certificate is checked in segments by the Lean kernel; the SAT
   solver, packing script and their output are not trusted as axioms.
3. `PromiseNine.lean` supplies an explicit 11-gate circuit for each table,
   checks all gate bounds and 225 evaluations, and proves leastness. The only
   axioms printed for `familyExact` are `propext`, `Classical.choice`, `Quot.sound`.

This does not claim new priority for any individual table. In particular, see
the independent report [discussion #111014](https://github.com/open-goat/pequalnp-proofs/discussions/111014)
for mask `24618281`, and [PR #108141](https://github.com/open-goat/pequalnp-proofs/pull/108141)
for mask `24689961`.

## Recheck

From the repository root, with the project's pinned dependencies installed:

```sh
cd lean
lake build PEqualNP.MetaComplexity.Helpers.FullBorder PEqualNP.Library.LRAT.PromiseGen
lake env bash ../research/promise-nine/check_core_files.sh PromiseCoreFamily PromiseCoreCert PromiseNine
```

The last command should print the three axioms above. To regenerate the
computational artifacts before rechecking, with Python 3 and CaDiCaL 2.1.2:

```sh
# Starting in lean/
dir=../research/promise-nine
lake env lean --run "$dir/PromiseCoreExport.lean" "$dir/PromiseCore346.cnf"
cadical --lrat --no-binary --plain -q "$dir/PromiseCore346.cnf" "$dir/PromiseCore346.lrat" || test $? -eq 20
python3 "$dir/pack_core_lrat.py"
python3 "$dir/build_family_witnesses.py"
```

The exported DIMACS has 4,930 clauses; its SHA-256 is
`bce5cfee830ff1999e2dce0b858be85f71f084771e5f21e7f54bceeba7195235`.
The trimmed proof uses 5,375 derived clauses. The generated Lean certificate
is larger than the normal single-file upstream limit; this branch does not
bypass that limit, request credit or imply an upstream verdict.
