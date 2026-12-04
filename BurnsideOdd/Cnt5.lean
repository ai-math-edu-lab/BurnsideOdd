import BurnsideOdd.New6D

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.Cnt5

open RankCtx Ind S71 S71b S71c S71d L510 GapMid

section CoverBad

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

def CoverBad (W Y u : Wd m) (p k₁ : ℕ) : Prop :=
  ∃ (Pre Post : Wd m) (Nw : ℕ) (kind : Bool) (seq σ : List ℕ),
    W = Pre ++ GapMid.pw Y Nw ++ Post ∧ Primitive Y ∧ Y ∉ (RankR.ctxR T).Root ∧
    Pre.length < p ∧ p + 4 * Y.length + u.length < Pre.length + Nw * Y.length ∧
    (∀ s, s ≤ 4 → OccAt (RankR.ctxR T) (5 * τ + 3) W (p + s * Y.length) u) ∧
    (RankR.ctxR T).WordHyp (5 * τ + 3) W ∧
    (TState.ofWord (RankR.ctxR T) (5 * τ + 3) W).Cand (RankR.ctxR T) (RankR.thr n τ) RankR.mSeq
      kind seq σ ∧
    pt seq 0 = p ∧ p + 4 * Y.length ≤ pt seq (seq.length - 1) ∧
    3 * k₁ + 1 < seq.length ∧
    (∀ s, s ≤ 3 → pt seq (s * k₁) = p + s * Y.length) ∧
    (∀ d, d + k₁ ≤ 3 * k₁ → pt seq (d + k₁) = pt seq d + Y.length) ∧
    (k₁ = 1 → pt seq 4 = p + 4 * Y.length ∧ ¬ (pt seq 0 ∈ σ ↔ pt seq 1 ∈ σ))

set_option maxHeartbeats 4000000 in
theorem cover4_bad (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) (hn : 36 * τ + 16 ≤ n)
    {W Y u : Wd m} {p K : ℕ} (h : Cover T W Y u p K) (hK : 4 ≤ K) :
    CoverBad T W Y u p 1 ∨ CoverBad T W Y u p 2 := by
  obtain ⟨Pre, Post, Nw, kind, seq, σ, hW, hprim, hnr, hPre, hend, hocc, H, hc, h0, hlast,
    hfree⟩ := h
  obtain ⟨hC, -, hSτ⟩ := RankR.hyps T hn1 hτ hτn
  obtain ⟨hm, h21, hlam, hgap, hbbb⟩ := params T (by omega : 36 * τ + 16 ≤ n)
  have hYl := hprim.length_pos
  have hs := TState.ofWord_sorted hC H
  have hcons := hc.common.consecutive
  have h2 := hc.common.two
  have hK4 : 4 * Y.length ≤ K * Y.length := Nat.mul_le_mul_right _ hK
  have hθ : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3 := by
    show τ + 1 ≤ 5 * τ + 3
    omega
  have hend4 : p + 4 * Y.length + u.length < Pre.length + Nw * Y.length := by omega
  have hocc4 : ∀ s, s ≤ 4 → OccAt (RankR.ctxR T) (5 * τ + 3) W (p + s * Y.length) u :=
    fun s hs4 => hocc s (by omega)
  have hlast4 : p + 4 * Y.length ≤ pt seq (seq.length - 1) := by omega
  have hA : W = Pre ++ (List.replicate Nw Y).flatten ++ Post := hW
  have hmem : ∀ s, s ≤ 4 → ∃ i, i < seq.length ∧ pt seq i = p + s * Y.length := by
    intro s hs4
    have : s * Y.length ≤ 4 * Y.length := Nat.mul_le_mul_right _ hs4
    exact exists_pt_of_between hcons hs (by omega) (occAt_mem hC H (hocc4 s hs4)) (by omega)
      (by omega)
  obtain ⟨ul, hol⟩ := OccAt.of_label hC H (hcons.subset (pt_mem (l := seq) (i := seq.length - 1)
    (by omega)))
  have hendl : p + 4 * Y.length + u.length ≤ pt seq (seq.length - 1) + ul.length := by
    obtain ⟨P₁, S₁, hl₁, hP₁⟩ := hocc4 4 le_rfl
    obtain ⟨P₂, S₂, hl₂, hP₂⟩ := hol
    have := end_mono hl₁ hl₂ (by omega)
    omega
  obtain ⟨d, hd⟩ : ∃ d, d = p + 4 * Y.length + u.length - Pre.length := ⟨_, rfl⟩
  have hdm := Nat.mod_add_div d Y.length
  have hdlt := Nat.mod_lt d hYl
  obtain ⟨i, hi⟩ : ∃ i, i = d / Y.length := ⟨_, rfl⟩
  have hiY : i * Y.length = Y.length * (d / Y.length) := by rw [hi, Nat.mul_comm]
  have hiN : i ≤ Nw := by
    by_contra hc'
    have : Nw * Y.length ≤ i * Y.length := Nat.mul_le_mul_right _ (by omega)
    omega
  have hword : W = Pre ++ GapMid.pw Y i ++ (GapMid.pw Y (Nw - i) ++ Post) := by
    rw [hW, show Nw = i + (Nw - i) by omega, GapMid.pw_add, Nat.add_sub_cancel_left]
    simp only [List.append_assoc]
  have R : Reg (RankR.ctxR T) (5 * τ + 3) W seq Pre Y i :=
    ⟨⟨_, hword⟩, hprim, hnr, hcons, by omega, ⟨ul, hol, by omega⟩, hfree⟩
  have hsR := R.sorted hC H
  obtain ⟨q, hq, hpq⟩ := hmem 0 (by omega)
  rw [Nat.zero_mul, Nat.add_zero] at hpq
  have ho0 : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq q) u := by
    rw [hpq]; simpa using hocc4 0 (by omega)
  obtain ⟨i4, hi4, hp4⟩ := hmem 4 le_rfl
  obtain ⟨k₁, hk, hcl, hrn⟩ := run_of_shifts hC H R hq (J := 3) (by norm_num) ho0 (by omega)
    (by omega) (fun s hs' => by
      obtain ⟨j, hj, e⟩ := hmem s (by omega)
      exact ⟨j, hj, by rw [e, hpq]⟩)
  have h3c := hcl 3 le_rfl
  have hi4gt : q + 3 * k₁ < i4 := lt_of_pt_lt hsR h3c.1 (by rw [hp4, h3c.2, hpq]; omega)
  have p4of : k₁ = 1 → q + 4 < seq.length ∧ pt seq (q + 4) = p + 4 * Y.length := by
    intro hk1
    subst hk1
    have p2 : pt seq (q + 2) = pt seq q + 2 * Y.length := by simpa using (hcl 2 (by norm_num)).2
    have p3 : pt seq (q + 3) = pt seq q + 3 * Y.length := by simpa using (hcl 3 (by norm_num)).2
    have hq4 : q + 4 < seq.length := by omega
    refine ⟨hq4, ?_⟩
    have hle : pt seq (q + 4) ≤ pt seq i4 := pt_le hsR (by omega) hi4
    have hgt : pt seq (q + 3) < pt seq (q + 4) := pt_lt hsR (by omega) hq4
    by_contra hne
    have hlt : pt seq (q + 4) < p + 4 * Y.length := by omega
    obtain ⟨u', ho'⟩ := OccAt.of_label hC H (hcons.subset (pt_mem hq4))
    have hend' := OccAt.lt_end hC hθ ho' (hocc4 4 le_rfl) hlt
    obtain ⟨c', hc'⟩ : ∃ c', c' = pt seq (q + 4) - Y.length := ⟨_, rfl⟩
    have hc'Y : c' + Y.length = pt seq (q + 4) := by omega
    have hsh' : OccAt (RankR.ctxR T) (5 * τ + 3) W c' u' := by
      apply ho'.shift hA (by omega) (by omega) (by omega) (by omega)
      rw [← hc'Y, Nat.add_mod_right]
    have hlab := hsh'.mem_labels hC H
    have hfirst : pt seq 0 ≤ c' := by omega
    have hlastc : c' ≤ pt seq (seq.length - 1) := by
      have := pt_le hsR (show q + 4 ≤ seq.length - 1 by omega) (by omega)
      omega
    obtain ⟨j, hj, hpj⟩ := exists_pt_of_between hcons hs (by omega) hlab hfirst hlastc
    have hj2 : q + 2 < j := lt_of_pt_lt hsR (by omega) (by rw [hpj]; omega)
    have hj3 : j < q + 3 := lt_of_pt_lt hsR hj (by rw [hpj]; omega)
    omega
  have hq0 : q = 0 := by
    by_contra hq0
    have hk1 : k₁ = 1 := by
      by_contra hk2
      have hbd := run_bound hC H hm h21 hlam hgap hbbb hc R (sideShift_holds hC H hSτ)
        (b := q) (k := k₁) (K := 2 * k₁) hk (by omega) (by omega)
        (fun d hd => hrn d (by omega))
      omega
    obtain ⟨hq4, p4⟩ := p4of hk1
    subst hk1
    have p1 : pt seq (q + 1) = pt seq q + Y.length := by simpa using (hcl 1 (by norm_num)).2
    have p2 : pt seq (q + 2) = pt seq q + 2 * Y.length := by simpa using (hcl 2 (by norm_num)).2
    have p3 : pt seq (q + 3) = pt seq q + 3 * Y.length := by simpa using (hcl 3 (by norm_num)).2
    have o1 : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq (q + 1)) u := by
      rw [p1, hpq]; simpa using hocc4 1 (by norm_num)
    have o2 : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq (q + 2)) u := by
      rw [p2, hpq]; exact hocc4 2 (by norm_num)
    have o3 : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq (q + 3)) u := by
      rw [p3, hpq]; exact hocc4 3 (by norm_num)
    have o4 : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq (q + 4)) u := by
      rw [p4]; exact hocc4 4 le_rfl
    exact FloorWide.five_k1G hC H hm h21 hlam hgap hbbb hc hSτ hA (q := q) (u := u) hq4
      (by omega) (by omega) (by omega) (by omega) ho0 o1 o2 o3 o4 (by omega) (by omega)
      (choice_eq hC H hm h21 hlam hc (p := q) (q := q + 1) (by omega) (by omega) (by omega)
        (by omega) ho0 o1)
  subst hq0
  have hk2 : k₁ ≤ 2 := by
    by_contra hk3
    have hbd := run_bound hC H hm h21 hlam hgap hbbb hc R (sideShift_holds hC H hSτ)
      (b := 1) (k := k₁) (K := 2 * k₁ - 1) hk le_rfl (by omega)
      (fun d hd => by
        have := hrn (d + 1) (by omega)
        rwa [show 0 + (d + 1) = 1 + d by omega] at this)
    omega
  have hcl' : ∀ s, s ≤ 3 → pt seq (s * k₁) = p + s * Y.length := by
    intro s hs3
    have := (hcl s hs3).2
    rw [Nat.zero_add, hpq] at this
    exact this
  have hrn' : ∀ d, d + k₁ ≤ 3 * k₁ → pt seq (d + k₁) = pt seq d + Y.length := by
    intro d hd
    have := (hrn d hd).2
    simp only [Nat.zero_add] at this
    exact this
  have common : ∀ k₂, k₁ = k₂ → (k₂ = 1 → pt seq 4 = p + 4 * Y.length ∧
      ¬ (pt seq 0 ∈ σ ↔ pt seq 1 ∈ σ)) → CoverBad T W Y u p k₂ := by
    rintro k₂ rfl hk1
    exact ⟨Pre, Post, Nw, kind, seq, σ, hW, hprim, hnr, by omega, hend4, hocc4, H, hc, hpq,
      hlast4, by omega, hcl', hrn', hk1⟩
  rcases (show k₁ = 1 ∨ k₁ = 2 by omega) with hk1 | hk1
  · left
    refine common 1 hk1 fun _ => ?_
    obtain ⟨hq4, p4⟩ := p4of hk1
    subst hk1
    simp only [Nat.zero_add] at hq4 p4
    refine ⟨p4, fun hA0 => ?_⟩
    have p1 : pt seq 1 = p + Y.length := by simpa using hcl' 1 (by norm_num)
    have p2 : pt seq 2 = p + 2 * Y.length := by simpa using hcl' 2 (by norm_num)
    have p3 : pt seq 3 = p + 3 * Y.length := by simpa using hcl' 3 (by norm_num)
    have o1 : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq (0 + 1)) u := by
      rw [Nat.zero_add, p1]; simpa using hocc4 1 (by norm_num)
    have o2 : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq (0 + 2)) u := by
      rw [Nat.zero_add, p2]; exact hocc4 2 (by norm_num)
    have o3 : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq (0 + 3)) u := by
      rw [Nat.zero_add, p3]; exact hocc4 3 (by norm_num)
    have o4 : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq (0 + 4)) u := by
      rw [Nat.zero_add, p4]; exact hocc4 4 le_rfl
    exact FloorWide.five_k1G hC H hm h21 hlam hgap hbbb hc hSτ hA (q := 0) (u := u) (by omega)
      (by simp only [Nat.zero_add]; omega) (by simp only [Nat.zero_add]; omega)
      (by simp only [Nat.zero_add]; omega) (by simp only [Nat.zero_add]; omega)
      ho0 o1 o2 o3 o4 (by omega) (by simp only [Nat.zero_add]; omega)
      (by simpa using hA0)
  · right
    exact common 2 hk1 fun h => absurd h (by norm_num)

end CoverBad

end BurnsideOdd.Cnt5
