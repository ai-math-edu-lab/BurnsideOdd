import BurnsideOdd.Tau10.RowAssembly_row
import BurnsideOdd.Tau10.MiddlePhase_phase

namespace BurnsideOdd.TenRows.EqualityRows

open Classical WindowBranches RankR Ind S71d

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def InGroup (key : Key) := key ∈ ledger .p6F ∨ key ∈ ledger .p6P ∨ key ∈ ledger .p7Equality

def Full (b : Budget) : Prop :=
  8+b.clips = b.marks+b.flanks+b.arms+b.sides+2*b.periodic+min 1 (b.flanks+b.clips)

theorem full_of_group (r : RealizedRow w true) (key : InGroup (r.kind,Budget.tuple r.b)) :
    Full r.b := by
  simp only [InGroup, ledger, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, Budget.tuple] at key
  unfold Full
  rcases key with h | h | h <;>
    repeat' first | casesm* _ ∨ _ | casesm* _ ∧ _
  all_goals simp_all

theorem saturated {p} (r : RealizedRow w p) (h : Full r.b) :
    (terminal r.trims false).card + (terminal r.trims true).card =
      min 1 (r.b.flanks+r.b.clips) + delta w ∧
    r.a.middleHousing = r.b.periodic ∧
    r.a.splits.card + r.b.clips = r.b.flanks+1+r.b.arms+r.b.sides+r.b.periodic := by
  have := r.tally
  have := r.price
  have := r.housingBound
  have := r.splitBound
  unfold Full at h
  omega

theorem mark_width : w.mark.length ≤ w.V.length := by
  have h := congrArg List.length (MiddlePhase.from_pre w.pre).2.2.2
  change (w.V.rotate w.kr).length = (w.mark++w.G).length at h
  rw [List.length_rotate,List.length_append] at h
  omega

theorem mark_positive : 0 < w.mark.length := by
  have h := w.pre.2.2.1.2.2.1
  have p := List.length_pos_of_ne_nil w.pre.2.2.1.2.1
  change 0 < ((List.replicate w.mm (w.a₀++w.a₁)).flatten++w.a₀).length
  rw [List.length_append,length_flatten_replicate]
  have plen : 0 < (w.a₀++w.a₁).length := by rw [List.length_append]; omega
  have mm : 0 < w.mm := by omega
  exact Nat.add_pos_left (Nat.mul_pos mm plen) _

theorem marks_order {i j : ℕ} (ij : i < j) : start w i + w.mark.length ≤ start w j := by
  have h := Nat.mul_le_mul_right w.V.length (show i+1≤j by omega)
  rw [Nat.add_mul,Nat.one_mul] at h
  have := mark_width (w:=w)
  unfold start
  omega

def chosenCut (a : Layout w) (i : ℕ) := (a.firstSplit i).getD (stop w)

theorem chosen_spec (a : Layout w) {i} (h : i ∈ a.splits) :
    chosenCut a i ∈ a.ordered.map Span.hi ∧ start w i < chosenCut a i ∧
    chosenCut a i < start w i+w.mark.length ∧ chosenCut a i < stop w := by
  have ⟨hg,hs⟩ := Finset.mem_filter.mp h
  have bound := (Finset.mem_filter.mp hg).2
  change start w i+w.mark.length ≤ stop w at bound
  cases he : a.firstSplit i with
  | none => simp [he] at hs
  | some x =>
    have hm := List.mem_of_find?_eq_some he
    have hx := List.find?_some he
    change decide (start w i < x ∧ x < start w i+w.mark.length) = true at hx
    have hx' := of_decide_eq_true hx
    simp only [chosenCut,he,Option.getD_some]
    exact ⟨hm,hx'.1,hx'.2,by omega⟩

theorem chosen_injective (a : Layout w) : Set.InjOn (chosenCut a) (↑a.splits) := by
  intro i hi j hj eq
  have ⟨_,il,ir,_⟩ := chosen_spec a hi
  have ⟨_,jl,jr,_⟩ := chosen_spec a hj
  rcases lt_trichotomy i j with h | h | h
  · have := marks_order (w:=w) h; omega
  · exact h
  · have := marks_order (w:=w) h; omega

end

end BurnsideOdd.TenRows.EqualityRows
