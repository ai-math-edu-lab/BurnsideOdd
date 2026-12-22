# Odd exponents n ≥ 377

Statement: for every m ≥ 2 and every odd n ≥ 377, the free Burnside group B(m, n) is infinite.

- Entry file: `BurnsideOdd/Odd377.lean`
- Theorem: `BurnsideOdd.Odd377.burnside_infinite_odd_377`
- Mathlib-only form: `BurnsideOdd.Odd377.burnside_infinite_odd_377_plain`
- Nesting constant of the construction: τ = 10
- Modules in the import closure of the entry file: 1125 (listed in `MODULES.txt`, in dependency order)

## Check

From the root of the repository:

```
lake exe cache get
lake build BurnsideOdd.Odd377
lake env lean proofs/odd-377/Axioms.lean
```

`bash proofs/odd-377/check.sh` runs the same three commands. Expected output of the last one:

```
'BurnsideOdd.Odd377.burnside_infinite_odd_377' depends on axioms: [propext, Classical.choice, Quot.sound]
'BurnsideOdd.Odd377.burnside_infinite_odd_377_plain' depends on axioms: [propext, Classical.choice, Quot.sound]
```
