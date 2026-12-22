import BurnsideOdd.Tau10.ExtendedRealization_layout
import BurnsideOdd.Tau10.ExtendedRealization_rows

namespace BurnsideOdd.TenRows.ExtendedRealization

open Classical RowConstruction WindowBranches

variable {m n : ℕ}

private def lossFor {k} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
    (a : Layout w) : Family → Prop
  | .E => Empty4Loss a.cuts a.ops a.p
  | .F => PreparedSpelling a.cuts a.ops a.p false ∨ Empty4Loss a.cuts a.ops a.p
  | _ => True

private theorem pack {k} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
    {prep} (r : RealizedRow w prep) (next : SelectedNext r.a.edits) (loss : lossFor r.a r.kind) :
    Nonempty (RealizedRowX w prep) := by
  refine ⟨⟨r,next,?_⟩⟩
  rcases r with ⟨a,t,b,kind,rest⟩
  cases kind <;> exact loss

theorem realize10X (odd : n%2 = 1) (floor : 377 ≤ n) : Realize10X m n := by
  intro k s w prep given hp
  obtain ⟨a,next,sel⟩ := layout_existsX odd floor given prep hp.2.2
  cases prep with
  | false =>
    obtain ⟨r,eq,fam⟩ := u_completeX a odd floor hp sel (trims_exist a).some
    exact pack r (eq ▸ next) (by rw [fam]; trivial)
  | true =>
    obtain ⟨flag,loss,sp⟩ : ∃ f, (f = true → Empty4Loss a.cuts a.ops a.p) ∧
        PreparedSpelling a.cuts a.ops a.p f := sel
    obtain ⟨t⟩ := trims_exist a
    by_cases one : arms a ≤ 1
    · obtain ⟨r,eq,fam⟩ := f_completeX a odd floor hp sp t one
      apply pack r (eq ▸ next)
      rw [fam,eq]
      cases flag
      · exact Or.inl sp
      · exact Or.inr (loss rfl)
    have two : arms a = 2 := by have := (counts_basic a).2.2.1; omega
    cases flag with
    | false =>
      obtain ⟨r,eq,fam⟩ := p_pairX a odd floor hp sp t two
      exact pack r (eq ▸ next) (by rw [fam]; trivial)
    | true =>
      obtain ⟨r,eq,fam⟩ := empty4_pairX a odd floor hp sp t two
      exact pack r (eq ▸ next) (by rw [fam,eq]; exact loss rfl)

end BurnsideOdd.TenRows.ExtendedRealization
