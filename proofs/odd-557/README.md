# Odd exponents n ≥ 557

Statement: for every m ≥ 2 and every odd n ≥ 557, the free Burnside group B(m, n) is infinite. This is Theorem 2.1 of Atkarskaya, Rips and Tent (arXiv:2303.15997), with their constants.

- Entry file: `BurnsideOdd/Odd557.lean`
- Theorem: `BurnsideOdd.Odd557.burnside_infinite_odd_557`
- Mathlib-only form: `BurnsideOdd.Odd557.burnside_infinite_odd_557_plain`
- Nesting constant of the construction: τ = 15
- Modules in the import closure of the entry file: 528 (listed in `MODULES.txt`, in dependency order)

## Check

From the root of the repository:

```
lake exe cache get
lake build BurnsideOdd.Odd557
lake env lean proofs/odd-557/Axioms.lean
```

`bash proofs/odd-557/check.sh` runs the same three commands. Expected output of the last one:

```
'BurnsideOdd.Odd557.burnside_infinite_odd_557' depends on axioms: [propext, Classical.choice, Quot.sound]
'BurnsideOdd.Odd557.burnside_infinite_odd_557_plain' depends on axioms: [propext, Classical.choice, Quot.sound]
```
