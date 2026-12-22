import BurnsideOdd.Tau10.RowAssembly_row

namespace BurnsideOdd.TenRows.RowConstruction

open S47 S47h P719a AnchS Sp12E CLB3

abbrev Ordinary (α : Type*) := List α → List α → List α → List α → List α → List α → Prop

abbrev Forward (α : Type*) := List α → List α → List α → List α → List α → List α → List α → List α → List α → Prop

variable {α : Type*} {C : RankCtx α}

def SmallClass (ord : Ordinary α) (C : RankCtx α) : Prop :=
  ∀ a ∈ C.Root, ∀ L u R v, L ++ u ++ R ∈ C.Can → C.MaxOcc L u R → C.IsCompl a u v →
    C.τ * a.length ≤ u.length → u.length + 2*(C.τ*a.length) ≤ C.n*a.length →
    ∃ l d₁ d₂ d₃ rem e₁ e₂ e₃ r, C.Type2 L R v l d₁ d₂ d₃ rem e₁ e₂ e₃ r ∧
      ord a L l d₁ d₂ d₃ ∧ u.length < C.n*a.length

end BurnsideOdd.TenRows.RowConstruction
