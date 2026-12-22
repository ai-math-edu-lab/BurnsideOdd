import BurnsideOdd.Tau10.SlackRows_cases

namespace BurnsideOdd.TenRows.SlackRows

open Classical WindowBranches RankR S71d

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem mark_pos (r : RealizedRow w true) : 0<w.mark.length := by
  have pos := List.length_pos_of_ne_nil w.pre.2.2.1.2.1
  change 0<(GapMid.pw (w.a₀++w.a₁) w.mm++w.a₀).length
  simp only [List.length_append,GapMid.length_pw,r.ten]
  omega

private theorem no_housing_empty (r : RealizedRow w true) (i : ℕ) (z : (r.a.slot i).live=0) :
    (r.a.slot i).marks w = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro j hj
  have h := (Finset.mem_filter.mp hj).2
  have p := mark_pos r
  unfold Span.live bit at z
  split at z <;> omega

private theorem housed_read (r : RealizedRow w true)
    (key : (r.kind,Budget.tuple r.b) ∈ ledger .p8Slack)
    {i l e j : ℕ} (lo : r.a.p.near.length ≤ l) (le : l≤e)
    (hi : e ≤ r.a.p.near.length+(interior r.a.p).length)
    (left : r.a.bd i = project r.a.cuts l) (right : r.a.bd (i+1) = project r.a.cuts e)
    (ij : j ∈ (r.a.slot i).marks w) : w.mark <:+: seg r.a.cuts.X l e := by
  obtain ⟨pl,eq,ll,rr⟩ := interior_visible r key
  obtain ⟨inside,below,above⟩ := Finset.mem_filter.mp ij
  change visible w (r.a.bd i) ≤ start w j at below
  change start w j+w.mark.length ≤ visible w (r.a.bd (i+1)) at above
  rw [left] at below
  rw [right] at above
  unfold project visible at above below
  have tr := MiddlePhase.transport r.a.cuts.win.1.2.2.2.1.2.1.1 (pl.le.trans lo) le (hi.trans eq.le)
  change seg (output w) (r.a.cuts.raw+(l-r.a.cuts.pp)) (r.a.cuts.raw+(e-r.a.cuts.pp)) =
    seg r.a.cuts.X l e at tr
  rw [←tr,←r.reads j inside]
  exact seg_sub _ (by omega) (by omega)

private theorem slot_two_read (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b) ∈ ledger .p8Slack) {j : ℕ}
    (ij : j∈(r.a.slot 2).marks w) : w.mark <:+: r.a.p.ordinary := by
  let p := r.a.p
  let L := p.near++p.side₁
  have eq : r.a.cuts.X = L++p.ordinary++(p.side₂++p.forward++p.far) := by
    simpa [L,p,Spelling.words,List.append_assoc] using r.a.spell
  rw [←GapMid.seg_eq eq]
  apply housed_read r key (i:=2) (j:=j) _ (Nat.le_add_right _ _) _ _ _ ij
  all_goals simp [Layout.bd,Spelling.words,List.take,L,p,interior,List.append_assoc,Nat.add_assoc]

private theorem slot_four_read (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b) ∈ ledger .p8Slack) {j : ℕ}
    (ij : j∈(r.a.slot 4).marks w) : w.mark <:+: r.a.p.forward := by
  let p := r.a.p
  let L := p.near++p.side₁++p.ordinary++p.side₂
  have eq : r.a.cuts.X = L++p.forward++p.far := by
    simpa [L,p,Spelling.words,List.append_assoc] using r.a.spell
  rw [←GapMid.seg_eq eq]
  apply housed_read r key (i:=4) (j:=j) _ (Nat.le_add_right _ _) _ _ _ ij
  all_goals simp [Layout.bd,Spelling.words,List.take,L,p,interior,List.append_assoc,Nat.add_assoc]

theorem occupied_donor (r : RealizedRow w true)
    (key : (r.kind,Budget.tuple r.b) ∈ ledger .p8Slack) (floor : 377≤n)
    (used : r.a.middleHousing=1) (h : PrepInput r.a.cuts r.a.ops) :
    (Ordinary r h → w.mark <:+: r.a.p.ordinary) ∧
    (Forward r h → w.mark <:+: r.a.p.forward ∧
      h.u=(List.replicate n h.a).flatten++h.v ∧ r.a.cuts.X=h.P++h.v++h.S) := by
  have occupied : ((r.a.slot 2).marks w ∪ (r.a.slot 4).marks w).Nonempty := by
    apply Finset.card_pos.mp
    change 0<r.a.middleHousing
    omega
  obtain ⟨i,ij⟩ := occupied
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,sp⟩
    have z := no_housing_empty r 4 (slot_zero_of_nil _ (by simp [sp,Spelling.words]))
    rw [z,Finset.union_empty] at ij
    exact slot_two_read r key ij
  · rintro ⟨pre,d,e,ρ,d₂,d₃,v₀,Y,e₁,e₂,K,tail,sp,rs,mid,sub,_⟩
    have z := no_housing_empty r 2 (slot_zero_of_nil _ (by simp [sp,Spelling.words]))
    rw [z,Finset.empty_union] at ij
    have donor := slot_four_read r key ij
    refine ⟨donor,?_⟩
    rw [sp] at donor
    have pow : GapMid.pw (w.a₀++w.a₁) 10 <:+: w.mark := by
      change _ <:+: GapMid.pw (w.a₀++w.a₁) w.mm ++ w.a₀
      rw [r.ten]; exact (List.prefix_append _ _).isInfix
    have orig := h.seam.2.2.2.2.2.2.2.1
    have spell : r.a.cuts.X = (r.a.cuts.left++d++e)++ρ++h.S := by
      rw [orig,mid,rs]; simp only [List.append_assoc]
    exact marked_extension h floor spell sub w.pre.2.2.1.1 (pow.trans donor)

end BurnsideOdd.TenRows.SlackRows
