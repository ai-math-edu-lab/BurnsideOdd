import BurnsideOdd.Tau10.ExtendedRealization_realize

namespace BurnsideOdd.TenRows

open WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

abbrev PGroup10X (m n : ℕ) (g : Group) := ∀ key ∈ ledger g, ELeaf10X m n key

theorem prepared_leaf_lift {key : Key} (leaf : PLeaf10 m n key) : ELeaf10X m n key :=
  fun k s w r test => leaf k s w r.toRealizedRow test

theorem u_leaf_lift {c : UCase} (leaf : ULeaf10 m n c) : ULeaf10X m n c :=
  fun k s w r site => leaf k s w r.toRealizedRow site

end BurnsideOdd.TenRows
