import BurnsideOdd.Rank2J

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Rank2

open Low RankR Ind RankCtx S71 S71b S71c

variable {m n τ : ℕ}

def NoLetterIso (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (θ : ℕ) (A : Wd m) (seq : List ℕ) : Prop :=
  ∀ q, q + 1 < seq.length → ∀ u, OccAt (ctxR T) θ A (pt seq q) u →
    ¬ LBlock τ (win A (pt seq q + u.length) (pt seq (q + 1) - (pt seq q + u.length)))

section Inert

variable (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = can1 n X)

include hT hcan1 in
theorem letter_inert (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n) {θ : ℕ}
    {A : Wd m} (H : (ctxR T).WordHyp θ A) {a f : ℕ}
    (haf : succOf a (TState.ofWord (ctxR T) θ A).labels = some f) {u : Wd m}
    (ho : OccAt (ctxR T) θ A a u) (hblk : LBlock τ (win A (a + u.length) (f - (a + u.length))))
    {γ : List ℕ} (hγ : γ.Nodup) :
    (∀ (z z' : Wd m) (B B' : ℕ), (TState.ofWord (ctxR T) θ A).Side (ctxR T) γ a z B →
      (TState.ofWord (ctxR T) θ A).Side (ctxR T) (toggle f γ) a z' B' → z.length = z'.length) ∧
    (∀ (z z' : Wd m) (B B' : ℕ), (TState.ofWord (ctxR T) θ A).Side (ctxR T) γ f z B →
      (TState.ofWord (ctxR T) θ A).Side (ctxR T) (toggle a γ) f z' B' → z.length = z'.length) := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hBd := TState.ofWord_bounded hC H
  have hS1 := H.S_pos
  have hSle := H.S_le
  have hτS := H.τ_le
  obtain ⟨P, x, k, y, S, b, hu, hoa, -⟩ := ho.state hC H
  obtain ⟨Pf, xf, kf, yf, Sf, bf, hof⟩ := TState.occ_exists hs (succOf_mem _ haf)
  have hle : a + u.length ≤ f := by
    by_contra hc
    rw [show f - (a + u.length) = 0 by omega] at hblk
    unfold win at hblk
    rw [List.take_zero] at hblk
    obtain ⟨M₁, M₂, x0, e, hW, -, hM₁, -, -, -⟩ := hblk
    have := congrArg List.length hW
    simp only [List.length_nil, List.length_append] at this
    exact hM₁ (List.length_eq_zero_iff.mp (by omega))
  rw [hu] at hle hblk
  have hS := h71_gap_split hC H hoa hof hle
  set W := win A (a + (x ++ k ++ y).length) (f - (a + (x ++ k ++ y).length)) with hWdef
  have haf' : a ≠ f := succOf_ne _ hnd haf
  obtain ⟨M₁, M₂, x0, e, hW, he, hM₁, hM₂, hl, hh⟩ := hblk
  have hS' : S = (M₁ ++ (List.replicate e x0 ++ M₂)) ++ ((xf ++ kf ++ yf) ++ Sf) := by
    rw [hS, hW]; simp [List.append_assoc]
  have hblk' : LBlock τ W := ⟨M₁, M₂, x0, e, hW, he, hM₁, hM₂, hl, hh⟩
  obtain ⟨k1, k2⟩ := letter_inert_kept T hT hcan1 hodd hτ hτn hs hnd haf hoa hof
    (LBlock.bdry₁ (by omega) hM₁ hl) hS'
  constructor
  · intro z z' B B' h h'
    by_cases haγ : a ∈ γ
    · have haγ' : a ∈ toggle f γ := (mem_toggle_of_ne haf').mpr haγ
      rw [TState.side_of_mem haγ] at h
      rw [TState.side_of_mem haγ'] at h'
      obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, P₁', S₁', ho₁, hh₁, -⟩ := h
      obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, P₂', S₂', ho₂, hh₂, -⟩ := h'
      have hz : (TState.ofWord (ctxR T) θ A).HatAt (ctxR T) a (γ.erase a) z :=
        ⟨P₁, x₁, k₁, y₁, S₁, b₁, P₁', S₁', ho₁, hh₁⟩
      have hz' : (TState.ofWord (ctxR T) θ A).HatAt (ctxR T) a ((toggle f γ).erase a) z' :=
        ⟨P₂, x₂, k₂, y₂, S₂, b₂, P₂', S₂', ho₂, hh₂⟩
      have hρ : (γ.erase a).Nodup := hγ.erase a
      have haρ : a ∉ γ.erase a := not_mem_erase_self hγ a
      by_cases hfγ : f ∈ γ
      · have et : toggle f γ = γ.erase f := by simp [toggle, hfγ]
        rw [et, List.erase_comm] at hz'
        have hfρ : f ∈ γ.erase a := (List.mem_erase_of_ne (Ne.symm haf')).mpr hfγ
        rw [Blk.hatAt_perm hC hS1 hSle hτS hs (perm_erase_append hfρ) hρ] at hz
        have e' := hat_iso_right_letter T hT hcan1 hodd hτ hτn hs hnd hBd haf hoa hof hblk' hS
          (hρ.erase f) (fun hm => haρ (List.mem_of_mem_erase hm)) (not_mem_erase_self hρ f) hz' hz
        rw [e']
      · have et : toggle f γ = f :: γ := by simp [toggle, hfγ]
        have e2 : (f :: γ).erase a = f :: γ.erase a := by simp [Ne.symm haf']
        rw [et, e2] at hz'
        have hfρ : f ∉ γ.erase a := fun hm => hfγ (List.mem_of_mem_erase hm)
        have hnd' : (f :: γ.erase a).Nodup := List.nodup_cons.mpr ⟨hfρ, hρ⟩
        rw [Blk.hatAt_perm hC hS1 hSle hτS hs (List.perm_append_singleton f _).symm hnd'] at hz'
        have e' := hat_iso_right_letter T hT hcan1 hodd hτ hτn hs hnd hBd haf hoa hof hblk' hS
          hρ haρ hfρ hz hz'
        rw [e']
    · exact k1 γ z z' B B' hγ haγ h h'
  · intro z z' B B' h h'
    by_cases hfγ : f ∈ γ
    · have hfγ' : f ∈ toggle a γ := (mem_toggle_of_ne (Ne.symm haf')).mpr hfγ
      rw [TState.side_of_mem hfγ] at h
      rw [TState.side_of_mem hfγ'] at h'
      obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, P₁', S₁', ho₁, hh₁, -⟩ := h
      obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, P₂', S₂', ho₂, hh₂, -⟩ := h'
      have hz : (TState.ofWord (ctxR T) θ A).HatAt (ctxR T) f (γ.erase f) z :=
        ⟨P₁, x₁, k₁, y₁, S₁, b₁, P₁', S₁', ho₁, hh₁⟩
      have hz' : (TState.ofWord (ctxR T) θ A).HatAt (ctxR T) f ((toggle a γ).erase f) z' :=
        ⟨P₂, x₂, k₂, y₂, S₂, b₂, P₂', S₂', ho₂, hh₂⟩
      have hρ : (γ.erase f).Nodup := hγ.erase f
      have hfρ : f ∉ γ.erase f := not_mem_erase_self hγ f
      by_cases haγ : a ∈ γ
      · have et : toggle a γ = γ.erase a := by simp [toggle, haγ]
        rw [et, List.erase_comm] at hz'
        have haρ : a ∈ γ.erase f := (List.mem_erase_of_ne haf').mpr haγ
        rw [Blk.hatAt_perm hC hS1 hSle hτS hs (perm_erase_append haρ) hρ] at hz
        have e' := hat_iso_left_letter T hT hcan1 hodd hτ hτn hs hnd hBd haf hof hoa hblk' hS
          (hρ.erase a) (fun hm => hfρ (List.mem_of_mem_erase hm)) (not_mem_erase_self hρ a) hz' hz
        rw [e']
      · have et : toggle a γ = a :: γ := by simp [toggle, haγ]
        have e2 : (a :: γ).erase f = a :: γ.erase f := by simp [haf']
        rw [et, e2] at hz'
        have haρ : a ∉ γ.erase f := fun hm => haγ (List.mem_of_mem_erase hm)
        have hnd' : (a :: γ.erase f).Nodup := List.nodup_cons.mpr ⟨haρ, hρ⟩
        rw [Blk.hatAt_perm hC hS1 hSle hτS hs (List.perm_append_singleton a _).symm hnd'] at hz'
        have e' := hat_iso_left_letter T hT hcan1 hodd hτ hτn hs hnd hBd haf hof hoa hblk' hS
          hρ hfρ haρ hz hz'
        rw [e']
    · exact k2 γ z z' B B' hγ hfγ h h'

include hT hcan1 in
theorem noLetterIso_of_cand (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n) {θ : ℕ}
    {A : Wd m} (H : (ctxR T).WordHyp θ A) {lam mm : ℕ → ℕ} {kind : Bool} {seq σ : List ℕ}
    (hc : (TState.ofWord (ctxR T) θ A).Cand (ctxR T) lam mm kind seq σ) :
    NoLetterIso T θ A seq := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  intro q hq u ho hiso
  have hcc := hc.common
  have hsub := hcc.consecutive
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hBd := TState.ofWord_bounded hC H
  have haf := h71_succ_pt hC H hsub hq
  have hal : pt seq q ∈ (TState.ofWord (ctxR T) θ A).labels := succOf_mem_self _ haf
  have hfl : pt seq (q + 1) ∈ (TState.ofWord (ctxR T) θ A).labels := succOf_mem _ haf
  have hne : pt seq q ≠ pt seq (q + 1) := succOf_ne _ hnd haf
  rcases Nat.eq_zero_or_pos q with hq0 | hq1
  · subst hq0
    obtain ⟨ρ, hρ, hρs, hcase⟩ := hcc.c1 (pt seq 0) (pt seq 1) (get_pt (by omega))
      (get_pt (by omega))
    have hρl : ∀ c ∈ ρ, c ∈ (TState.ofWord (ctxR T) θ A).labels := by
      intro c hcρ
      rcases hρs c hcρ with e | e
      · rw [e]; exact hal
      · rw [e]; exact hfl
    obtain ⟨i1, i2⟩ := letter_inert T hT hcan1 hodd hτ hτn H haf ho hiso hρ
    rcases hcase with ⟨z, z', B, B', hz, hz', hzz⟩ | ⟨z, z', B, B', hz, hz', hzz⟩
    · exact hzz (h71_side_eq hC H hfl hal hne hρ hρl hz hz' (i2 z z' B B' hz hz'))
    · exact hzz (h71_side_eq hC H hal hfl (Ne.symm hne) hρ hρl hz hz' (i1 z z' B B' hz hz'))
  · obtain ⟨z, B, hz, hgt⟩ := hcc.c4 (q + 1) (pt seq (q + 1)) (pt seq q) (by omega)
      (get_pt hq) (by rw [Nat.add_sub_cancel]; exact get_pt (by omega))
    rw [Nat.add_sub_cancel] at hgt
    obtain ⟨z₀, B₀, hz₀, hle⟩ := hc.c2 q (pt seq q) hq1 hq (get_pt (by omega))
    obtain ⟨i1, -⟩ := letter_inert T hT hcan1 hodd hτ hτn H haf ho hiso hcc.nodup
    have hl := i1 z₀ z B₀ B hz₀ hz
    obtain ⟨P, x, k, y, S, b, hoc⟩ := TState.occ_exists hs hal
    obtain ⟨hB₀, hB, -, -⟩ := TState.side_toggle_succ hC H.S_pos H.S_le H.τ_le _ hs hnd haf
      hcc.nodup hoc (hBd _ hal _ _ _ _ _ _ hoc) hz₀ hz
    rw [hB₀] at hle
    rw [hB] at hgt
    omega

end Inert

end Rank2

end BurnsideOdd
