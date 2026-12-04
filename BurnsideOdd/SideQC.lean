import BurnsideOdd.SideQB

namespace BurnsideOdd.SideQ

open RankCtx L510 S71 S71b S71c

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {L R R' : List α}

private theorem ess_forward (K : TC.Std C) (hS : C.S ≤ C.τ)
    (H : C.WordHyp θ (L ++ R)) (H' : C.WordHyp θ (L ++ R')) {a y : ℕ}
    (succ : succOf a (TState.ofWord C θ (L ++ R)).labels = some y)
    (hy : EndIn C θ (L ++ R) L y) :
    ((TState.ofWord C θ (L ++ R)).sys C).EssNonIso a y →
      ((TState.ofWord C θ (L ++ R')).sys C).EssNonIso a y := by
  have ax := H.sysAx K.ax
  have ax' := H'.sysAx K.ax
  have lt := ofWord_succOf_lt _ (TState.ofWord_sorted K.ax H) succ
  have al := succOf_mem_self _ succ
  have yl := succOf_mem _ succ
  have yl' := (labels_le_iff K.ax H H' (inX_of_endIn K.ax H hy) (c := y) le_rfl).mp yl
  have det := TState.sys_lenDetect K.ax K.S1 K.Sle K.τS (TState.ofWord_invG K.ax H)
    (TState.ofWord_nodup K.ax H) (TState.ofWord_bounded K.ax H)
  rintro ⟨ρ,nρ,hρ,h⟩
  have both : ∀ c, c = a ∨ c = y → c ∈ (TState.ofWord C θ (L ++ R)).labels ∧ c ≤ y := by
    rintro _ (rfl | rfl)
    · exact ⟨al,lt.le⟩
    · exact ⟨yl,le_rfl⟩
  have labs := fun c hc => both c (hρ c hc)
  have ta := toggle_sub (P := fun c => c ∈ (TState.ofWord C θ (L ++ R)).labels ∧ c ≤ y)
    (both a (Or.inl rfl)) labs
  have ty := toggle_sub (P := fun c => c ∈ (TState.ofWord C θ (L ++ R)).labels ∧ c ≤ y)
    (both y (Or.inr rfl)) labs
  refine ⟨ρ,nρ,hρ,?_⟩
  rcases h with ⟨z,w,B,D,hz,hw,ne⟩ | ⟨z,w,B,D,hz,hw,ne⟩
  · left
    by_cases mem : y ∈ ρ
    · have mem' := (mem_toggle_of_ne lt.ne.symm).mpr mem
      obtain ⟨d,delta⟩ := last_length_difference K H H' hy
      obtain ⟨z',B',hz'⟩ := ax'.exists_side yl' nρ
      obtain ⟨w',D',hw'⟩ := ax'.exists_side yl' (toggle_nodup nρ (j := a))
      have dz := delta ρ nρ labs mem hz hz'
      have dw := delta _ (toggle_nodup nρ) ta mem' hw hw'
      refine ⟨z',w',B',D',hz',hw',fun eq => ne ?_⟩
      apply det y a yl lt.ne ρ (toggle a ρ) ⟨nρ, fun c hc => (labs c hc).1⟩
        ⟨toggle_nodup nρ, fun c hc => (ta c hc).1⟩
        (fun c hc => (mem_toggle_of_ne hc).symm) (by rw [mem_toggle_self nρ]; tauto) z w B D hz hw
      rw [eq] at dz
      omega
    · have mem' : y ∉ toggle a ρ := fun hm => mem ((mem_toggle_of_ne lt.ne.symm).mp hm)
      exact ⟨z,w,B,D,(Seam5.side_agree_noturn K H H' hy nρ labs mem yl le_rfl _ _).mp hz,
        (Seam5.side_agree_noturn K H H' hy (toggle_nodup nρ) ta mem' yl le_rfl _ _).mp hw,ne⟩
  · exact Or.inr ⟨z,w,B,D,(side_before K hS H H' hy nρ labs al lt _ _).mp hz,
      (side_before K hS H H' hy (toggle_nodup nρ) ty al lt _ _).mp hw,ne⟩

theorem ess_prefix (K : TC.Std C) (hS : C.S ≤ C.τ)
    (H : C.WordHyp θ (L ++ R)) (H' : C.WordHyp θ (L ++ R')) {a y : ℕ}
    (succ : succOf a (TState.ofWord C θ (L ++ R)).labels = some y)
    (hy : EndIn C θ (L ++ R) L y) :
    ((TState.ofWord C θ (L ++ R)).sys C).EssNonIso a y ↔
      ((TState.ofWord C θ (L ++ R')).sys C).EssNonIso a y := by
  have succ' := succOf_transfer (TState.ofWord_sorted K.ax H) (TState.ofWord_sorted K.ax H')
    (fun c le => labels_le_iff K.ax H H' (inX_of_endIn K.ax H hy) (c := c) le) succ le_rfl
  exact ⟨ess_forward K hS H H' succ hy, ess_forward K hS H' H succ' hy.transfer⟩

end BurnsideOdd.SideQ
