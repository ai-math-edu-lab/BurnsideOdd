import BurnsideOdd.Sp12X

namespace BurnsideOdd.Sp12X

open RankCtx RankR Ind S71 GapMid Sp12C S47 S47h P719a Final

variable {α : Type*}

def Cuts (C : RankCtx α) (P w S a L M R : List α) : Prop :=
  (∃ D E U v F b, P = L ++ D ∧ S = E ++ R ∧ SideBitC C D ∧ SideBitC C E ∧
    M = U ++ v ++ F ∧ SideBitC C U ∧ SideBitC C F ∧ b ∈ C.Root ∧
    FracPower b v ∧ b.length = a.length ∧ C.n * a.length < w.length + v.length + 24*a.length) ∨
  (∃ U F ρ, M = U ++ F ++ ρ ∧ SideBitC C U ∧ C.Side F ∧ ρ <:+ w ∧
    (U ≠ [] → ∃ D, C.Side D ∧ P = L ++ D) ∧ (ρ ≠ [] → R = S) ∧
    C.n * a.length < w.length + 24*a.length)

private theorem split_tail {m n τ : ℕ} {a w S Rt : Wd m} (ht : TurnTail n τ a w S Rt) :
    ∃ ρ R, Rt = ρ ++ R ∧ ρ <:+ w ∧ R <:+ S ∧ (ρ ≠ [] → R = S) := by
  obtain ⟨s, hs, _, h⟩ := ht
  rcases suffix_append_cases h with h | ⟨r, hr, eq⟩
  · exact ⟨[], Rt, by simp, List.nil_suffix, h, fun ne => (ne rfl).elim⟩
  · exact ⟨r, S, eq, hr.trans hs, List.suffix_refl _, fun _ => rfl⟩

variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))

theorem turn_cuts (hn : 449 ≤ n) {Y X P w S a v : Wd m} (t : TurnG (ctxR T) Y X P w S a v)
    (hw : 12 * a.length ≤ w.length) :
    ∃ L M R, X = L ++ M ++ R ∧ L <+: P ∧ R <:+ S ∧ Cuts (ctxR T) P w S a L M R := by
  let C := ctxR T
  let T' := setData T (D0 T)
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have can : P ++ w ++ S ∈ C.Can := by rw [← t.hA]; exact t.can
  have ha := t.root
  have ap := (ax.root_primitive a ha).length_pos
  have triBit {D : Wd m} (hd : C.Side D) : SideBitC C D := Or.inr ⟨D, hd, List.infix_refl _⟩
  have third {L U F Rt : Wd m} (res : X = L ++ U ++ F ++ Rt) (lp : L <+: P)
      (hu : SideBitC C U) (hf : C.Side F) (tail : TurnTail n 12 a w S Rt)
      (loss : U ≠ [] → ∃ D, C.Side D ∧ P = L ++ D) (big : n*a.length < w.length+24*a.length) :
      ∃ L M R, X = L ++ M ++ R ∧ L <+: P ∧ R <:+ S ∧ Cuts C P w S a L M R := by
    obtain ⟨ρ, R, eq, sub, rs, save⟩ := split_tail tail
    exact ⟨L, U ++ F ++ ρ, R, by rw [res, eq]; simp [List.append_assoc], lp, rs,
      Or.inr ⟨U, F, ρ, rfl, hu, hf, sub, loss, save, big⟩⟩
  obtain ⟨b, hb, fv, bl, mass⟩ : ∃ b ∈ C.Root, FracPower b v ∧ b.length = a.length ∧
      n*a.length ≤ w.length+v.length := by
    rcases t.compl with h | h
    · exact ⟨winv C.inv a, ax.root_inv _ ha, ⟨C.n, (show v <+: GapMid.pw (winv C.inv a) C.n
        from ⟨_, h.append_winv⟩).isInfix⟩, winv_length .., h.length.ge⟩
    · obtain ⟨eq, j, hj⟩ := h
      exact ⟨a, ha, ⟨j, hj.isInfix⟩, rfl, by rw [eq, List.length_append, length_flatten_replicate, ctxR_n]; omega⟩
  have second {L D₁ D₂ D₃ v' E₁ E₂ E₃ R : Wd m}
      (h : C.Type2 P S v L D₁ D₂ D₃ v' E₁ E₂ E₃ R) :
      ∃ L M R, X = L ++ M ++ R ∧ L <+: P ∧ R <:+ S ∧ Cuts C P w S a L M R := by
    have sd : C.Side D₂ := ⟨_, _, _, h.triD, Or.inr (Or.inl rfl)⟩
    have se : C.Side E₁ := ⟨_, _, _, h.triE, Or.inl rfl⟩
    have iD : D₂ <:+: v := h.hv ▸ (List.prefix_append _ _).isInfix.trans (List.prefix_append _ _).isInfix
    have iE : E₁ <:+: v := h.hv ▸ (List.suffix_append _ _).isInfix
    have ld := CanAlt.frac_in_side ax sd hb (S47.frac_sub fv iD) (List.infix_refl _)
    have le := CanAlt.frac_in_side ax se hb (S47.frac_sub fv iE) (List.infix_refl _)
    change D₂.length < 12*b.length at ld
    change E₁.length < 12*b.length at le
    rw [bl] at ld le
    have len := congrArg List.length h.hv
    simp only [List.length_append] at len
    exact ⟨L, D₃ ++ v' ++ E₃, R, by rw [t.hB, h.hres]; simp [List.append_assoc],
      ⟨D₁, h.hL.symm⟩, ⟨E₂, h.hR.symm⟩,
      Or.inl ⟨D₁, E₂, D₃, v', E₃, b, h.hL, h.hR, triBit ⟨_,_,_,h.triD,Or.inl rfl⟩,
        triBit ⟨_,_,_,h.triE,Or.inr (Or.inl rfl)⟩, rfl,
        triBit ⟨_,_,_,h.triD,Or.inr (Or.inr rfl)⟩, triBit ⟨_,_,_,h.triE,Or.inr (Or.inr rfl)⟩,
        hb, S47.frac_sub fv ⟨D₂,E₁,h.hv.symm⟩, bl, by change n*_ < _; omega⟩⟩
  by_cases small : w.length + 24*a.length ≤ n*a.length
  · rcases t.compl with hv | hv
    · obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := ax.lemma_4_25 a ha P w S v can t.max hv hw (by
        change w.length + 2*(12*a.length) ≤ n*a.length; omega)
      exact second h
    · have eq := hv.length
      change w.length = n*a.length + v.length at eq
      omega
  have big : n*a.length < w.length+24*a.length := by omega
  obtain ⟨N, pref, compl⟩ : ∃ N, w <+: GapMid.pw a N ∧ TurnCompl n a w v := by
    rcases t.compl with ⟨z, wz, vz⟩ | hv
    · refine ⟨n, ⟨z,wz⟩, Or.inl ?_⟩
      rw [vz, ctxR_inv, TowerGlue.winv_linv, FreeGroup.invRev_invRev]; exact wz
    · obtain ⟨N, pref⟩ := hv.prefix
      exact ⟨N, pref, Or.inr hv.1⟩
  have leftBlock : ∀ P₀ c, P = P₀ ++ [c] → ¬ FracPower a ([c] ++ w) := by
    intro P₀ c eq hf
    exact List.cons_ne_nil _ _ (t.max.2 [c] [] P₀ S eq (by simp) ⟨a,ha,by simpa using hf⟩).1
  have rightBlock : ∀ S₀ c, S = [c] ++ S₀ → ¬ FracPower a (w ++ [c]) := by
    intro S₀ c eq hf
    exact List.cons_ne_nil _ _ (t.max.2 [] [c] P S₀ (by simp) eq ⟨a,ha,by simpa using hf⟩).2
  have h3 := RankR.ih3 T (by omega)
  rcases FinWide.lemma_4_25_i_genZ T' (sub_cast k) h3 (T'.toTower.sideFree_zero k h3) (by omega)
      ha can leftBlock rightBlock pref hw compl with
      ⟨_,_,_,_,_,_,_,_,_,h⟩ | ⟨L,D,U,F,Rt,h⟩ | ⟨L,F,Rt,h,_⟩
  · exact second ⟨h.hL,h.hR,h.hv,h.hres,h.hne,h.triD,h.triE⟩
  · obtain ⟨D₂,D₃,t₀,tr,eq⟩ := h.triD
    obtain ⟨E₁,E₂,te⟩ := h.triE
    exact third (t.hB.trans h.hres) ⟨D,h.hL.symm⟩
      (Or.inr ⟨D₃,⟨_,_,_,tr,Or.inr (Or.inr rfl)⟩, (show U <+: D₃ from ⟨t₀,eq.symm⟩).isInfix⟩)
      ⟨_,_,_,te,Or.inr (Or.inr rfl)⟩ h.tail (fun _ => ⟨D,⟨_,_,_,tr,Or.inl rfl⟩,h.hL⟩) big
  · obtain ⟨E₁,E₂,te⟩ := h.triE
    exact third (U := []) (by simpa using t.hB.trans h.hres) h.hL (Or.inl rfl)
      ⟨_,_,_,te,Or.inr (Or.inr rfl)⟩ h.tail (fun ne => (ne rfl).elim) big

end BurnsideOdd.Sp12X
