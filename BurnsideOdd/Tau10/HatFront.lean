import BurnsideOdd.Tau10.SideSeparation

namespace BurnsideOdd.Hat19

open FarPre RankCtx L510 S71b Blk TwoPowY TC

variable {α : Type*}

open private inverse_side from BurnsideOdd.FarPreB in
theorem hat_front_free {C : RankCtx α} {θ : ℕ} {A : List α} (K : TC.Std C)
    (hθ : 4*C.S+C.τ+2 ≤ θ) (H : C.WordHyp θ A) {P u S : List α}
    (near : C.LongOcc θ A P u S) {P' g S' : List α} (hat : C.HatOcc P u S P' g S') :
    ∃ G T M₀, S = G ++ T ∧ S' = M₀ ++ T ∧ ¬ C.Sep G := by
  have hs := TState.ofWord_invG K.ax H
  have hBd := TState.ofWord_bounded K.ax H
  obtain ⟨mem,x,k,y,b,eu,hi⟩ := TState.ofWord_occ_of_long K.ax H near
  obtain ⟨_,_,c,hc,hfc,hθc⟩ := near
  subst eu
  obtain ⟨hm₀,hb,hf,hkb⟩ := occAux_data _ _ _ hi
  have hA : P ++ (x ++ k ++ y) ++ S ∈ C.Can := TState.occ_word hi ▸ hs.1
  have hub : (C.τ + 1) * b.length ≤ (x ++ k ++ y).length := by
    simp only [List.length_append]; omega
  have cb : c.length = b.length := K.ax.root_length_eq hb hc hf hfc hub
  obtain ⟨a,v,L,D₁,D₂,D₃,v',E₁,E₂,E₃,R',l,p,ha,hv,tr,eL,eR,ez,hm⟩ := hat
  subst ez
  rcases List.append_eq_append_iff.mp eR with ⟨a',hp,hR⟩ | ⟨c',hE,hS'⟩
  ·
    refine ⟨E₂ ++ a', S', [], by rw [tr.hR, hR, List.append_assoc], by simp, ?_⟩
    by_cases nil : a' = []
    · subst nil
      rw [List.append_nil]
      exact fun sep => not_sep_of_side K.ax ⟨E₁,E₂,E₃,tr.triE,Or.inr (Or.inl rfl)⟩ sep
        (List.infix_refl _)
    · have al : a.length = b.length := K.ax.root_length_eq hb ha hf hv.fracPower hub
      have bd := hBd _ mem _ _ _ _ _ _ hi
      have lb : (4*C.S+C.τ+2)*a.length ≤ (x ++ k ++ y).length := by
        rw [al, ← cb]; exact (Nat.mul_le_mul_right _ hθ).trans hθc
      have ub : (x ++ k ++ y).length + (2*C.S+C.τ+2)*a.length ≤ C.n*a.length := by
        rw [al]
        exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) bd
      have alo : (2*C.S+C.τ+1)*a.length ≤ (x ++ k ++ y).length :=
        (Nat.mul_le_mul_right _ (by omega)).trans lb
      have τlo : C.τ*a.length ≤ (x ++ k ++ y).length :=
        (Nat.mul_le_mul_right _ (by omega)).trans lb
      have bp := (K.ax.root_primitive _ ha).length_pos
      have cost := K.ax.cost_remainder ha hv tr
      have vl := hv.length
      have rem : (C.τ+1)*a.length ≤ v'.length := by
        simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at ub ⊢
        omega
      have un : (x ++ k ++ y).length < C.n*a.length := by
        simp only [Nat.add_mul, Nat.mul_assoc] at ub
        omega
      have lf : C.IsFrac (l ++ v') := isFrac_infix hm.1 ⟨[],p,by simp⟩
      have left := K.ax.no_swallow ha hA hm₀ hv τlo un tr rem ⟨P',eL.symm⟩ lf
      have pfr : C.IsFrac (v' ++ p) := isFrac_infix hm.1 ⟨l,[],by simp [List.append_assoc]⟩
      have plong : E₃.length < p.length := by
        rw [hp, List.length_append]
        have := List.length_pos_of_ne_nil nil
        omega
      obtain ⟨w'',t,R'',py,ew,_,_,_,_,_⟩ := hat_long_shape K.ax ha hA hm₀ hv τlo un tr rem
        ⟨S', eR.symm⟩ pfr plong
      have gv : (l ++ v' ++ p).length ≤ l.length + v.length := by
        have len := tr.length_v
        rw [ew] at len
        rw [py]
        simp only [List.length_append] at len ⊢
        omega
      have gb : (l ++ v' ++ p).length + (3*C.S+C.τ+2)*a.length ≤ C.n*a.length := by
        simp only [Nat.add_mul, Nat.mul_assoc] at lb ⊢
        omega
      have hat' : C.HatOcc P (x ++ k ++ y) S P' (l ++ v' ++ p) S' :=
        ⟨a,v,L,D₁,D₂,D₃,v',E₁,E₂,E₃,R',l,p,ha,hv,tr,eL,eR,rfl,hm⟩
      exact inverse_side K hA hm₀ ha hv.fracPower alo ub gb hat'
        (by rw [tr.hR, hR, List.append_assoc])
  ·
    refine ⟨E₂, R', c', tr.hR, hS', ?_⟩
    exact fun sep => not_sep_of_side K.ax ⟨E₁,E₂,E₃,tr.triE,Or.inr (Or.inl rfl)⟩ sep
      (List.infix_refl _)

end BurnsideOdd.Hat19
