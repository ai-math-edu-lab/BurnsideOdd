import BurnsideOdd.GapLongH

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510

section Zone

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

def ZoneSide (W : Wd m) (st e : ℕ) : Prop :=
  ∃ (G D Rest : Wd m) (kind : Bool) (seq σ : List ℕ),
    W = G ++ D ++ Rest ∧ (RankR.ctxR T).Side D ∧ G.length ≤ st ∧
    (RankR.ctxR T).WordHyp (5 * τ + 3) W ∧
    (TState.ofWord (RankR.ctxR T) (5 * τ + 3) W).Cand (RankR.ctxR T) (RankR.thr n τ) RankR.mSeq
      kind seq σ ∧
    pt seq 0 ≤ G.length + D.length ∧ e ≤ pt seq (seq.length - 1)

theorem tauFree_of_side (hC : (RankR.ctxR T).Axioms) {D w : Wd m} (hD : (RankR.ctxR T).Side D)
    (hw : w <:+: D) : (RankR.ctxR T).TauFree w :=
  fun a ha h => hC.side_runs D hD a ha (h.trans hw)

theorem first_le_shift (hC : (RankR.ctxR T).Axioms) {W G D Rest u u' : Wd m} {p f : ℕ}
    (hW : W = G ++ D ++ Rest) (hD : (RankR.ctxR T).Side D) (hGp : G.length ≤ p)
    (hf : f ≤ G.length + D.length) (ho : OccAt (RankR.ctxR T) (5 * τ + 3) W p u)
    (ho' : OccAt (RankR.ctxR T) (5 * τ + 3) W f u') : f ≤ p := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha, hfa, hla⟩ := ho.root
  obtain ⟨a', ha', hfa', -⟩ := ho'.root
  have hov := ho.overlap hC ho' hlt ha hfa ha' hfa'
  rw [Nat.add_mul, Nat.one_mul] at hov
  obtain ⟨t, ht⟩ : ∃ t, t = τ * a.length := ⟨_, rfl⟩
  have hmin : (RankR.ctxR T).τ * min a.length a'.length + min a.length a'.length ≤
      t + a.length := by
    rw [RankR.ctxR_τ]
    have h1 := Nat.min_le_left a.length a'.length
    have h2 := Nat.mul_le_mul_left τ h1
    rw [ht]; omega
  have f1 : (5 * τ + 3) * a.length = 5 * t + 3 * a.length := by rw [ht]; ring
  rw [f1] at hla
  obtain ⟨P, S, hl, hP⟩ := ho
  have hWl' : W.length = G.length + D.length + Rest.length := by
    rw [hW]; simp only [List.length_append]
  obtain ⟨e, he⟩ : ∃ e, e = min (p + u.length) (G.length + D.length) := ⟨_, rfl⟩
  have hpe : p ≤ e := by omega
  have hsU : seg W p e <:+: u := by
    have h1 := seg_sub W (i := p) (j := p + u.length) (i' := p) (j' := e) (le_refl p) (by omega)
    have h2 : seg W P.length (P.length + u.length) = u := seg_eq hl.1
    rw [hP] at h2
    rwa [h2] at h1
  have hsD : seg W p e <:+: D := by
    have h1 := seg_sub W (i := G.length) (j := G.length + D.length) (i' := p) (j' := e)
      (by omega) (by omega)
    have h2 : seg W G.length (G.length + D.length) = D := seg_eq hW
    rwa [h2] at h1
  have hlen : (seg W p e).length = e - p := length_seg W hpe (by omega)
  have hfr := S71.fracPower_infix hfa hsU
  have hlt' := CanAlt.frac_in_side hC hD ha hfr hsD
  rw [hlen, RankR.ctxR_S, ← ht] at hlt'
  omega

theorem cover_mono {W Y u : Wd m} {p K K' : ℕ} (hK : K' ≤ K) (h : Cover T W Y u p K) :
    Cover T W Y u p K' := by
  obtain ⟨Pre, Post, Nw, kind, seq, σ, hW, hprim, hnr, hPre, hend, hocc, H, hc, h0, hlast,
    hfree⟩ := h
  have : K' * Y.length ≤ K * Y.length := Nat.mul_le_mul_right _ hK
  exact ⟨Pre, Post, Nw, kind, seq, σ, hW, hprim, hnr, hPre, by omega,
    fun s hs => hocc s (by omega), H, hc, h0, by omega, hfree⟩

theorem coverA_core (hC : (RankR.ctxR T).Axioms) {W Y u Pre Post : Wd m} {Nw p M e : ℕ}
    (hW : W = Pre ++ pw Y Nw ++ Post) (hY : Primitive Y) (hYR : Y ∉ (RankR.ctxR T).Root)
    (hM : 1 ≤ M) (hp : Pre.length < p)
    (hend : p + (M - 1) * Y.length + u.length < Pre.length + Nw * Y.length)
    (hocc : ∀ s, s < M → OccAt (RankR.ctxR T) (5 * τ + 3) W (p + s * Y.length) u)
    (hZ : p ≤ e → ZoneSide T W Pre.length e) :
    ∃ K, K ≤ M - 1 ∧ (K < M - 1 → e < p + (K + 1) * Y.length) ∧
      (1 ≤ K → Cover T W Y u p K) := by
  have hYl := hY.length_pos
  by_cases hpe : p ≤ e
  swap
  · refine ⟨0, by omega, fun _ => ?_, fun h => absurd h (by omega)⟩
    rw [Nat.zero_add, Nat.one_mul]; omega
  obtain ⟨G, D, Rest, kind, seq, σ, hWG, hD, hG, H, hc, hf0, hlast⟩ := hZ hpe
  have hs := TState.ofWord_sorted hC H
  have hcons := hc.common.consecutive
  have h2 := hc.common.two
  obtain ⟨u', ho'⟩ := OccAt.of_label hC H (hcons.subset (pt_mem (l := seq) (i := 0) (by omega)))
  have ho0 := hocc 0 hM
  rw [Nat.zero_mul, Nat.add_zero] at ho0
  have hfp : pt seq 0 ≤ p := first_le_shift T hC hWG hD (by omega) hf0 ho0 ho'
  obtain ⟨L, hL⟩ : ∃ L, L = pt seq (seq.length - 1) := ⟨_, rfl⟩
  rw [← hL] at hlast
  obtain ⟨K, hK⟩ : ∃ K, K = min (M - 1) ((L - p) / Y.length) := ⟨_, rfl⟩
  have hKY : K * Y.length ≤ L - p := by
    have h1 : K * Y.length ≤ (L - p) / Y.length * Y.length :=
      Nat.mul_le_mul_right _ (by rw [hK]; exact Nat.min_le_right _ _)
    exact h1.trans (Nat.div_mul_le_self _ _)
  have hKM : K ≤ M - 1 := by rw [hK]; exact Nat.min_le_left _ _
  refine ⟨K, hKM, fun hK1 => ?_, fun hK1 => ?_⟩
  · have hKe : K = (L - p) / Y.length := by
      rw [hK] at hK1 ⊢; rw [Nat.min_def] at hK1 ⊢; split_ifs at hK1 ⊢ <;> omega
    have := Nat.lt_div_mul_add (a := L - p) hYl
    rw [← hKe] at this
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · have hmM : K * Y.length ≤ (M - 1) * Y.length := Nat.mul_le_mul_right _ hKM
    refine ⟨Pre, Post, Nw, kind, seq, σ, hW, hY, hYR, hp, by omega,
      fun s hs' => hocc s (by omega), H, hc, hfp, by rw [← hL]; omega, fun hlt => ?_⟩
    have hseg : (W.drop Pre.length).take (pt seq 0 - Pre.length) <:+: D := by
      have e1 : (W.drop Pre.length).take (pt seq 0 - Pre.length) = seg W Pre.length (pt seq 0) :=
        wseg_eq_seg W hlt.le
      rw [e1]
      have h1 := seg_sub W (i := G.length) (j := G.length + D.length) (i' := Pre.length)
        (j' := pt seq 0) (by omega) hf0
      rwa [seg_eq hWG] at h1
    exact tauFree_of_side T hC hD hseg

end Zone

section Mirror

variable {α : Type*}

theorem winv_pw (inv : α → α) (Y : List α) (N : ℕ) : winv inv (pw Y N) = pw (winv inv Y) N := by
  induction N with
  | zero => simp [winv]
  | succ N ih =>
    rw [pw_succ', winv_append, ih, pw_succ]

theorem primitive_winv {inv : α → α} (hinv : ∀ x, inv (inv x) = x) {Y : List α}
    (hY : Primitive Y) : Primitive (winv inv Y) := by
  intro w K hw
  apply hY (winv inv w) K
  have := congrArg (winv inv) hw
  rw [winv_winv hinv] at this
  rw [this]
  exact winv_pw inv w K

end Mirror

section MirrorOcc

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem notRoot_winv (hC : (RankR.ctxR T).Axioms) {V : Wd m} (hV : V ∉ (RankR.ctxR T).Root) :
    winv (RankR.ctxR T).inv V ∉ (RankR.ctxR T).Root := by
  intro h
  apply hV
  have := hC.root_inv _ h
  rwa [winv_winv hC.inv_inv] at this

theorem occAt_winv (hC : (RankR.ctxR T).Axioms) {W u : Wd m} {c : ℕ}
    (h : OccAt (RankR.ctxR T) (5 * τ + 3) W c u) :
    OccAt (RankR.ctxR T) (5 * τ + 3) (winv (RankR.ctxR T).inv W) (W.length - c - u.length)
      (winv (RankR.ctxR T).inv u) := by
  obtain ⟨P, S, hl, hP⟩ := h
  have hWl : W.length = P.length + u.length + S.length := by
    rw [hl.1]; simp only [List.length_append]
  refine ⟨_, _, RankR.longOcc_winv hC hl, ?_⟩
  rw [winv_length]
  omega

end MirrorOcc

end GapMid

end BurnsideOdd
