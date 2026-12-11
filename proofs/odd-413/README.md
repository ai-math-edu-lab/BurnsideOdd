# Odd exponents n ≥ 413

Statement: for every m ≥ 2 and every odd n ≥ 413, the free Burnside group B(m, n) is infinite.

- Entry file: `BurnsideOdd/Odd413.lean`
- Theorem: `BurnsideOdd.Odd413.burnside_infinite_odd_413`
- Mathlib-only form: `BurnsideOdd.Odd413.burnside_infinite_odd_413_plain`
- Nesting constant of the construction: τ = 11
- Modules in the import closure of the entry file: 818 (listed in `MODULES.txt`, in dependency order)

## Check

From the root of the repository:

```
lake exe cache get
lake build BurnsideOdd.Odd413
lake env lean proofs/odd-413/Axioms.lean
```

`bash proofs/odd-413/check.sh` runs the same three commands. Expected output of the last one:

```
'BurnsideOdd.Odd413.burnside_infinite_odd_413' depends on axioms: [propext, Classical.choice, Quot.sound]
'BurnsideOdd.Odd413.burnside_infinite_odd_413_plain' depends on axioms: [propext, Classical.choice, Quot.sound]
```
