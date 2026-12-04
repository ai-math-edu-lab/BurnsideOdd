# Odd exponents n ≥ 449

Statement: for every m ≥ 2 and every odd n ≥ 449, the free Burnside group B(m, n) is infinite.

- Entry file: `BurnsideOdd/Odd449.lean`
- Theorem: `BurnsideOdd.Odd449.burnside_infinite_odd_449`
- Mathlib-only form: `BurnsideOdd.Odd449.burnside_infinite_odd_449_plain`
- Nesting constant of the construction: τ = 12
- Modules in the import closure of the entry file: 650 (listed in `MODULES.txt`, in dependency order)

## Check

From the root of the repository:

```
lake exe cache get
lake build BurnsideOdd.Odd449
lake env lean proofs/odd-449/Axioms.lean
```

`bash proofs/odd-449/check.sh` runs the same three commands. Expected output of the last one:

```
'BurnsideOdd.Odd449.burnside_infinite_odd_449' depends on axioms: [propext, Classical.choice, Quot.sound]
'BurnsideOdd.Odd449.burnside_infinite_odd_449_plain' depends on axioms: [propext, Classical.choice, Quot.sound]
```
