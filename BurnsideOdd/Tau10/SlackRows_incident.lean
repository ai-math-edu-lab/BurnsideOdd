import BurnsideOdd.Tau10.SlackRows_ordinary_row

namespace BurnsideOdd.TenRows.SlackRows

open Classical GapMid WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem half_full (C : Finset ℕ) (l t : List ℕ) (sub : C⊆(l++t).toFinset)
    (size : l.length+t.length≤C.card+1) :
    (l.Nodup ∧ l.toFinset⊆C) ∨ (t.Nodup ∧ t.toFinset⊆C) := by
  let part := fun a : List ℕ => a.toFinset ∩ C
  have cover : C⊆part l ∪ part t := by
    intro x hx
    have mem := List.mem_toFinset.mp (sub hx)
    rcases List.mem_append.mp mem with h|h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr h,hx⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr h,hx⟩)
  have a := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  have le (v : List ℕ) : (part v).card≤v.length :=
    (Finset.card_le_card (Finset.inter_subset_left : part v⊆v.toFinset)).trans v.toFinset_card_le
  have full (v : List ℕ) (sat : v.length≤(part v).card) : v.Nodup ∧ v.toFinset⊆C := by
    have eq := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : part v⊆v.toFinset)
      (v.toFinset_card_le.trans sat)
    have card := (v.toFinset_card_le).antisymm (eq ▸ sat)
    exact ⟨List.nodup_iff_length_dedup_eq.mpr ((List.card_toFinset _).symm.trans card),
      eq ▸ (Finset.inter_subset_right : part v ⊆ C)⟩
  have := le l
  have := le t
  by_cases good : l.length≤(part l).card
  · exact Or.inl (full l good)
  · exact Or.inr (full t (by omega))

noncomputable def flankCuts (a : Layout w) (d : Bool) : List ℕ :=
  if d then [visible w (a.bd 3),visible w (a.bd 5)] ++
    (if a.clipped true then [] else [visible w a.cuts.rawEnd,visible w a.cuts.s₃])
  else (if a.clipped false then [] else [visible w a.cuts.s₀,visible w a.cuts.raw]) ++
    [visible w (a.bd 1),visible w (a.bd 2)]

open private charged_subset nominal_length assigned from BurnsideOdd.Tau10.SlackRows_splits in
theorem incident_end (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (mid : r.a.p.ordinary≠[]) :
    ∃ d, (flankCuts r.a d).Nodup ∧ ∀ c∈flankCuts r.a d,
      ∃ i∈grid w, r.a.firstSplit i=some c ∧ EqualityRows.Cross w c i := by
  have parts : nominal r.a=flankCuts r.a false++flankCuts r.a true := by
    simp [nominal,flankCuts,innerCuts,mid,List.append_assoc]
  have len := nominal_length r key
  rw [parts,List.length_append] at len
  have sz : (flankCuts r.a false).length+(flankCuts r.a true).length≤(chargedCuts r.a).card+1 := by
    rw [len,charged_card];rcases exact_slack r key with eq|eq|eq <;> omega
  have both := half_full _ _ _ (parts ▸ charged_subset r key) sz
  have choose (d : Bool) (ok : (flankCuts r.a d).Nodup ∧ (flankCuts r.a d).toFinset⊆chargedCuts r.a) :
      ∃ d, (flankCuts r.a d).Nodup ∧ ∀ c∈flankCuts r.a d,
        ∃ i∈grid w, r.a.firstSplit i=some c ∧ EqualityRows.Cross w c i := by
    refine ⟨d,ok.1,?_⟩
    intro c member
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (ok.2 (List.mem_toFinset.mpr member))
    obtain ⟨gr,split,lo,up,_⟩ := assigned hi
    exact ⟨i,gr,split,gr,lo,up⟩
  exact both.elim (choose false) (choose true)

theorem incident_gap_at (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (nil : r.a.p.forward=[]) {v} (don : v∈(r.a.slot 2).marks w) (d : Bool)
    (all : ∀ c∈flankCuts r.a d, ∃ i∈grid w, r.a.firstSplit i=some c ∧ EqualityRows.Cross w c i) :
    if d then (∃ j, EqualityRows.Cross w (r.a.arm true).lo j ∧ v+2≤j)
    else (∃ j, EqualityRows.Cross w (r.a.arm false).hi j ∧ j+2≤v) := by
  obtain ⟨gv,lo,hi⟩ := Finset.mem_filter.mp don
  change visible w (r.a.bd 2)≤start w v at lo
  change start w v+w.mark.length≤visible w (r.a.bd 3) at hi
  obtain ⟨_,_,s₁,s₂⟩ := visible_sides r key
  obtain ⟨one,two,_,_⟩ := visible_sides r key
  have live (j) (h : (r.a.slot j).live=1) : visible w (r.a.bd j)<visible w (r.a.bd (j+1)) := by
    change bit (visible w (r.a.bd j)<visible w (r.a.bd (j+1)))=1 at h
    simpa [bit] using h
  cases d
  · obtain ⟨j,_,sj,cj⟩ := all (visible w (r.a.bd 1)) (by simp [flankCuts])
    obtain ⟨t,_,st,ct⟩ := all (visible w (r.a.bd 2)) (by simp [flankCuts])
    have jt := (split_order sj st (live _ one)).1
    have vt : t<v := by by_contra! le; have := RowConstruction.start_mono w le;exact ct.2.1.not_ge (lo.trans this)
    exact ⟨j,cj,by omega⟩
  · have c : visible w (r.a.bd 4)=visible w (r.a.bd 5) := by simp [Layout.bd,Spelling.words,List.take,nil]
    obtain ⟨t,_,st,ct⟩ := all (visible w (r.a.bd 3)) (by simp [flankCuts])
    obtain ⟨j,_,sj,cj⟩ := all (visible w (r.a.bd 5)) (by simp [flankCuts])
    have tj := (split_order st sj (c ▸ live _ two)).1
    have vt : v<t := by
      by_contra! le
      have := Nat.add_le_add_right (RowConstruction.start_mono w le) w.mark.length
      exact ct.2.2.not_ge (this.trans hi)
    exact ⟨j,cj,by omega⟩

theorem incident_gap (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (mid : r.a.p.ordinary≠[]) (nil : r.a.p.forward=[]) {v} (don : v∈(r.a.slot 2).marks w) :
    (∃ j, EqualityRows.Cross w (r.a.arm false).hi j ∧ j+2≤v) ∨
    (∃ j, EqualityRows.Cross w (r.a.arm true).lo j ∧ v+2≤j) := by
  obtain ⟨d,_,all⟩ := incident_end r key mid
  have place := incident_gap_at r key nil don d all
  cases d
  · exact Or.inl place
  · exact Or.inr place

end BurnsideOdd.TenRows.SlackRows
