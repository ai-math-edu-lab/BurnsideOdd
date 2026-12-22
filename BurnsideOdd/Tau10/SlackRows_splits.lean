import BurnsideOdd.Tau10.SlackRows_middle

namespace BurnsideOdd.TenRows.SlackRows

open Classical WindowBranches

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def innerCuts (a : Layout w) :=
  [visible w (a.bd 1),visible w (a.bd 2),
   visible w (if a.p.ordinary=[] then a.bd 4 else a.bd 3),visible w (a.bd 5)]

def nominal (a : Layout w) :=
  (if a.clipped false then [] else [visible w a.cuts.s₀,visible w a.cuts.raw]) ++
  innerCuts a ++
  (if a.clipped true then [] else [visible w a.cuts.rawEnd,visible w a.cuts.s₃])

private theorem exclusive (r : RealizedRow w true)
    (key : (r.kind,Budget.tuple r.b) ∈ ledger .p8Slack) :
    r.a.p.ordinary=[] ∨ r.a.p.forward=[] := by
  have src := r.source
  rw [(parameters r key).1] at src
  obtain ⟨h,lit|ord|fwd⟩ := src.2.2.2
  · rw [lit.2.2.2.2.1]; exact Or.inr rfl
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,sp⟩ := ord
    split at sp <;> rw [sp.2] <;> exact Or.inr rfl
  · obtain ⟨_,_,_,_,_,_,sp,_⟩ := fwd
    rw [sp]; exact Or.inl rfl

private theorem nominal_length (r : RealizedRow w true)
    (key : (r.kind,Budget.tuple r.b) ∈ ledger .p8Slack) :
    (nominal r.a).length = 8 - 2*r.b.clips := by
  have e := congrArg (fun t : Tuple => t.2.1) r.counts
  change r.b.clips = bit (r.a.clipped false)+bit (r.a.clipped true) at e
  by_cases l : r.a.clipped false <;> by_cases t : r.a.clipped true <;>
    simp [bit,nominal,innerCuts,l,t] at e ⊢ <;> omega

def chosenCut (a : Layout w) (i : ℕ) := (a.firstSplit i).getD 0

def chargedCuts (a : Layout w) := a.splits.image (chosenCut a)

private theorem assigned {a : Layout w} {i : ℕ} (h : i ∈ a.splits) :
    i ∈ grid w ∧ a.firstSplit i = some (chosenCut a i) ∧
    start w i < chosenCut a i ∧ chosenCut a i < start w i+w.mark.length ∧
    chosenCut a i ∈ a.pieces.map Span.hi := by
  obtain ⟨ig,hs⟩ := Finset.mem_filter.mp h
  cases hc : a.firstSplit i with
  | none => simp [hc] at hs
  | some c =>
    have ok : start w i < c ∧ c < start w i+w.mark.length := by
      simpa using List.find?_some (show (a.ordered.map Span.hi).find? _ = some c from hc)
    have mem := List.mem_of_find?_eq_some (show (a.ordered.map Span.hi).find? _ = some c from hc)
    obtain ⟨I,m,e⟩ := List.mem_map.mp mem
    exact ⟨ig,by simp [chosenCut,hc],by simpa [chosenCut,hc] using ok.1,
      by simpa [chosenCut,hc] using ok.2,
      by simpa [chosenCut,hc] using List.mem_map.mpr ⟨I,(List.mem_filter.mp m).1,e⟩⟩

private theorem mark_le_period (w : WindowBranches.Window s) : w.mark.length ≤ w.V.length := by
  have len := congrArg List.length w.pre.2.2.1.2.2.2.1
  simp only [List.length_rotate,List.length_append] at len
  change (GapMid.pw (w.a₀++w.a₁) w.mm ++ w.a₀).length ≤ w.V.length
  simp only [List.length_append]
  omega

theorem charged_card (a : Layout w) : (chargedCuts a).card = a.splits.card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj same
  have li := assigned hi
  have lj := assigned hj
  have ml := mark_le_period w
  change chosenCut a i = chosenCut a j at same
  have order {p q : ℕ} (h : p<q) : start w p+w.mark.length ≤ start w q := by
    have v := Nat.mul_le_mul_right w.V.length (show p+1≤q by omega)
    simp only [Nat.add_mul,Nat.one_mul] at v
    unfold start; omega
  rcases lt_trichotomy i j with lt|eq|lt
  · have := order lt; omega
  · exact eq
  · have := order lt; omega

set_option maxHeartbeats 800000 in
private theorem charged_subset (r : RealizedRow w true)
    (key : (r.kind,Budget.tuple r.b) ∈ ledger .p8Slack) :
    chargedCuts r.a ⊆ (nominal r.a).toFinset := by
  intro c hc
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
  let a := r.a
  let c := chosenCut a i
  obtain ⟨ig,_,lo,hi',mem⟩ := assigned hi
  have finish := (Finset.mem_filter.mp ig).2
  have startBound : w.q ≤ start w i := by unfold start; omega
  have cq : w.q<c := lt_of_le_of_lt startBound lo
  have ce : c<stop w := lt_of_lt_of_le hi' finish
  have p0 : a.cuts.s₀ ≤ a.cuts.raw := Nat.le_add_right _ _
  have p6 : a.bd 6 = a.cuts.rawEnd := by
    have bound := a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
    change a.cuts.qq ≤ a.cuts.X.length at bound
    rw [a.spell] at bound
    have all : a.p.words.take 6 = a.p.words := by simp [Spelling.words,List.take]
    simp only [Layout.bd,all,project,ProductCuts.rawEnd,Nat.min_eq_right bound]
  have zero : a.p.ordinary=[] → a.bd 3 = a.bd 2 := by
    intro nil
    simp [Layout.bd,Spelling.words,List.take,nil]
  have zero' : a.p.forward=[] → a.bd 4 = a.bd 5 := by
    intro nil
    simp [Layout.bd,Spelling.words,List.take,nil]
  have os := exclusive r key
  change a.p.ordinary=[] ∨ a.p.forward=[] at os
  change c ∈ a.pieces.map Span.hi at mem
  have slots : List.range 6 = [0,1,2,3,4,5] := rfl
  simp [Layout.pieces,slots,Layout.slot,Layout.flank,Layout.span,p6] at mem
  have endSide := a.endSide
  have lower (cl : a.clipped false) : visible w a.cuts.s₀ ≤ w.q ∧ visible w a.cuts.raw ≤ w.q := by
    change a.cuts.raw < w.q ∧ _ at cl
    unfold visible; omega
  have upper (cl : a.clipped true) : stop w ≤ visible w a.cuts.rawEnd ∧ stop w ≤ visible w a.cuts.s₃ := by
    change _ ∧ stop w < a.cuts.rawEnd at cl
    unfold visible; omega
  have endV : visible w (stop w) ≥ stop w := by simp [visible]
  let lpart := if a.clipped false then [] else [visible w a.cuts.s₀,visible w a.cuts.raw]
  let rpart := if a.clipped true then [] else [visible w a.cuts.rawEnd,visible w a.cuts.s₃]
  change c ∈ (lpart ++ innerCuts a ++ rpart).toFinset
  simp only [List.mem_toFinset,List.mem_append]
  have extL (eq : c=visible w a.cuts.s₀ ∨ c=visible w a.cuts.raw) : c∈lpart := by
    by_cases l : a.clipped false
    · obtain ⟨x,y⟩ := lower l
      omega
    · simpa [lpart,l] using eq
  have extR (eq : c=visible w a.cuts.rawEnd ∨ c=visible w a.cuts.s₃) : c∈rpart := by
    by_cases l : a.clipped true
    · obtain ⟨x,y⟩ := upper l
      omega
    · simpa [rpart,l] using eq
  have inner (eq : c=visible w (a.bd 1) ∨ c=visible w (a.bd 2) ∨ c=visible w (a.bd 3) ∨
      c=visible w (a.bd 4) ∨ c=visible w (a.bd 5)) : c∈innerCuts a := by
    by_cases h : a.p.ordinary=[]
    · simpa [innerCuts,h] using (by rw [zero h] at eq; clear * - eq; tauto :
        c=visible w (a.bd 1) ∨ c=visible w (a.bd 2) ∨ c=visible w (a.bd 4) ∨ c=visible w (a.bd 5))
    · simp [innerCuts,h]
      rw [zero' (os.resolve_left h)] at eq
      clear * - eq
      tauto
  rcases mem with x|x|x|x|x|x|x|x|x|x
  · exact Or.inl (Or.inl (extL (Or.inl x)))
  · exact Or.inl (Or.inl (extL (Or.inr x)))
  · exact Or.inl (Or.inr (inner (Or.inl x)))
  · exact Or.inl (Or.inr (inner (Or.inr (Or.inl x))))
  · exact Or.inl (Or.inr (inner (Or.inr (Or.inr (Or.inl x)))))
  · exact Or.inl (Or.inr (inner (Or.inr (Or.inr (Or.inr (Or.inl x))))))
  · exact Or.inl (Or.inr (inner (Or.inr (Or.inr (Or.inr (Or.inr x))))))
  · exact Or.inr (extR (Or.inl x))
  · exact Or.inr (extR (Or.inr x))
  · omega

theorem filled_cuts (r : RealizedRow w true)
    (key : (r.kind,Budget.tuple r.b) ∈ ledger .p8Slack)
    (full : r.a.splits.card = 8-2*r.b.clips) :
    (nominal r.a).Nodup ∧
    ∀ c ∈ nominal r.a, ∃ i ∈ grid w, r.a.firstSplit i = some c ∧
      start w i < c ∧ c < start w i+w.mark.length := by
  have h := charged_subset r key
  have a := Finset.card_le_card h
  have b := (nominal r.a).toFinset_card_le
  rw [charged_card,full,←nominal_length r key] at a
  have card := Nat.le_antisymm b a
  have eq := Finset.eq_of_subset_of_card_le h (by rw [charged_card,full,←nominal_length r key]; exact b)
  refine ⟨List.nodup_iff_length_dedup_eq.mpr ((List.card_toFinset _).symm.trans card),?_⟩
  intro c hc
  have mem : c ∈ chargedCuts r.a := eq ▸ List.mem_toFinset.mpr hc
  obtain ⟨i,inside,rfl⟩ := Finset.mem_image.mp mem
  have hi := assigned inside
  exact ⟨i,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1⟩

theorem vacant_cuts (r : RealizedRow w true)
    (key : (r.kind,Budget.tuple r.b) ∈ ledger .p8Slack)
    (vacant : r.a.middleHousing=0) :
    (nominal r.a).Nodup ∧
    ∀ c ∈ nominal r.a, ∃ i ∈ grid w, r.a.firstSplit i = some c ∧
      start w i < c ∧ c < start w i+w.mark.length := by
  rcases exact_slack r key with h|h|h
  · exact filled_cuts r key h.2.2
  all_goals omega

theorem missing_at_most_one (r : RealizedRow w true)
    (key : (r.kind,Budget.tuple r.b) ∈ ledger .p8Slack) :
    ((nominal r.a).toFinset \ chargedCuts r.a).card +
      ((nominal r.a).length - (nominal r.a).toFinset.card) ≤ 1 := by
  rw [Finset.card_sdiff_of_subset (charged_subset r key),charged_card]
  have b := (nominal r.a).toFinset_card_le
  have a := Finset.card_le_card (charged_subset r key)
  rw [charged_card] at a
  have e := nominal_length r key
  rcases exact_slack r key with h|h|h <;> omega

end

end BurnsideOdd.TenRows.SlackRows
