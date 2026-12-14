# Free Burnside groups of odd exponent in Lean 4

This repository contains Lean 4 proofs, built on Mathlib, of three theorems about the free Burnside group B(m, n): the free group on m generators modulo the normal closure of all n-th powers.

**Author:** Mariia Matveeva. The formalization was developed with the assistance of Claude (Anthropic).

**Papers:**

- *The free Burnside groups of odd exponent I. Exponents at least 449*. Outline of the proof: [arXiv:2612.09287](https://arxiv.org/abs/2612.09287). Full proof: [maidenhead.solutions/projects/burnside](https://maidenhead.solutions/projects/burnside/).
- *The free Burnside groups of odd exponent II. Exponents at least 413*. Outline of the proof: [arXiv:2612.16724](https://arxiv.org/abs/2612.16724). Full proof: [maidenhead.solutions/projects/burnside](https://maidenhead.solutions/projects/burnside/).

## Theorems

For every m ≥ 2, the group B(m, n) is infinite in each of the following cases.

| | Statement | Nesting constant τ | Entry file | Theorem |
|---|---|---|---|---|
| A | every odd n ≥ 557 | 15 | `BurnsideOdd/Odd557.lean` | `BurnsideOdd.Odd557.burnside_infinite_odd_557` |
| B | every odd n ≥ 449 | 12 | `BurnsideOdd/Odd449.lean` | `BurnsideOdd.Odd449.burnside_infinite_odd_449` |
| C | every odd n ≥ 413 | 11 | `BurnsideOdd/Odd413.lean` | `BurnsideOdd.Odd413.burnside_infinite_odd_413` |

Each theorem also has a second form, with the suffix `_plain`, stated with Mathlib terms only. Theorem C, as stated in Lean:

```lean
theorem BurnsideOdd.Odd413.burnside_infinite_odd_413 {m n : ℕ} (hm : 2 ≤ m) (hodd : n % 2 = 1)
    (hn : 413 ≤ n) : Infinite (Burnside m n)

theorem BurnsideOdd.Odd413.burnside_infinite_odd_413_plain (m n : ℕ) (hm : 2 ≤ m) (hodd : Odd n)
    (hn : 413 ≤ n) :
    Infinite (FreeGroup (Fin m) ⧸ Subgroup.normalClosure {g : FreeGroup (Fin m) | ∃ x, g = x ^ n})
```

Here `BurnsideOdd.Burnside m n` (file `BurnsideOdd/Burnside.lean`) is the free group on `Fin m` modulo the normal closure of the set of n-th powers. All three theorems, in both forms, depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The library declares no axioms.

## The proofs

All three proofs follow A. Atkarskaya, E. Rips and K. Tent, *The Burnside problem for odd exponents* (arXiv:2303.15997). That paper builds canonical forms for the elements of B(m, n) by induction on a rank: at each rank new relators are added, and a nesting constant τ controls how the relators of successive ranks sit inside each other. The construction needs n ≥ 36τ + 17.

- **Theorem A** is the theorem of Atkarskaya, Rips and Tent, with their constant τ = 15, which gives 557. Some steps of their paper could not be formalized as printed; the formal proof supplies the missing arguments and replaces the ones that do not work.
- **Theorem B** carries out the same construction with τ = 12, which gives 449. For this value three statements of the induction step need new proofs: the splicing hypothesis IH 11, the count of periodic shifts in Proposition 7.19, and the layout statement of Lemma 7.18.
- **Theorem C** carries out the construction with τ = 11, which gives 413. Most of the proof of Theorem B holds at τ = 11 once the constants are recomputed. Three statements need new arguments: a bound on the periodic shifts of a long occurrence inside a power in the middle of a product, the exclusion of powers in the middle that properly contain no long occurrence, and the induction hypothesis on powers of non-relators. The modules for these are in `BurnsideOdd/Tau11/`.

The written proof of Theorem B, with an appendix on the changes to the paper of Atkarskaya, Rips and Tent, is paper I: an outline of the proof (29 pages) is [arXiv:2612.09287](https://arxiv.org/abs/2612.09287), and the full proof (134 pages) is on the project page [maidenhead.solutions/projects/burnside](https://maidenhead.solutions/projects/burnside/). The written proof of Theorem C is paper II: an outline of the proof (23 pages) is [arXiv:2612.16724](https://arxiv.org/abs/2612.16724), and the full proof (167 pages) is on the same project page.

The three proofs share the construction of the towers of relators and the combinatorics on words (479 modules common to all three), and differ in the case analysis for the chosen τ.

## Checking a theorem

Requirements: [elan](https://github.com/leanprover/elan), which installs the Lean toolchain named in `lean-toolchain`. From the root of the repository:

```
lake exe cache get
lake build BurnsideOdd.Odd413
lake env lean proofs/odd-413/Axioms.lean
```

The last command prints the axioms of the theorem and of its `_plain` form:

```
'BurnsideOdd.Odd413.burnside_infinite_odd_413' depends on axioms: [propext, Classical.choice, Quot.sound]
'BurnsideOdd.Odd413.burnside_infinite_odd_413_plain' depends on axioms: [propext, Classical.choice, Quot.sound]
```

For Theorem A use `BurnsideOdd.Odd557` and `proofs/odd-557/`, for Theorem B `BurnsideOdd.Odd449` and `proofs/odd-449/`. `bash proofs/odd-<N>/check.sh`, for N = 557, 449 or 413, runs the three commands. To replay the kernel check of a compiled theorem, run `lake env leanchecker BurnsideOdd.Odd413` (or `Odd449`, `Odd557`). `lake build` with no target builds the root file `BurnsideOdd.lean`, which imports the three entry files.

Resources: `lake exe cache get` downloads the compiled Mathlib (a few gigabytes of disk). Building one theorem from nothing compiles 528 (Theorem A), 650 (Theorem B) or 818 (Theorem C) modules of this repository and takes several hours on two cores. Most modules need less than 6 GB of memory; the two largest, `BurnsideOdd.BlockG` and `BurnsideOdd.Lay15R`, need up to about 7.5 GB, so a machine with 16 GB of RAM is recommended.

## Layout

- `BurnsideOdd.lean`: root file, imports the three entry files.
- `BurnsideOdd/Burnside.lean`: the definition of `BurnsideOdd.Burnside m n`.
- `BurnsideOdd/Odd557.lean`, `BurnsideOdd/Odd449.lean`, `BurnsideOdd/Odd413.lean`: the entry files, one theorem each with its `_plain` form.
- `BurnsideOdd/Tau11/`: modules used only by the proof of Theorem C (174 files).
- `BurnsideOdd/`: 874 modules in all, the union of the import closures of the three entry files.
- `proofs/odd-557/`, `proofs/odd-449/`, `proofs/odd-413/`: for each theorem, `MODULES.txt` (its import closure, in dependency order), `check.sh` and `Axioms.lean`.

Names of modules and declarations refer to the paper of Atkarskaya, Rips and Tent: `Space718`, `Sp12…` and `Lay15…` to Lemma 7.18 (the layout), `Shifts719` and `Cnt…` to Proposition 7.19 (the count of periodic shifts), `IH<k>` to the k-th induction hypothesis, and `Section<k>…` to Section k.

## Versions

- Lean: `leanprover/lean4:v4.35.0` (file `lean-toolchain`)
- Mathlib: `v4.35.0` (revision `56a005855ea17e0b0958f73ec801ae140b0a1679`, see `lake-manifest.json`)

## License

This project is licensed under the GNU General Public License v3.0. See the file `LICENSE` for the full text.
