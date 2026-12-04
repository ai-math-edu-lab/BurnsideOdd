import BurnsideOdd.Cnt4B

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.Cnt4

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp Sh719 RunCls

section Generic

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {A : List α} {seq : List ℕ} {Pre X : List α}
  {N : ℕ}

theorem period_from (hC : C.Axioms) (H : C.WordHyp θ A) (hθ : C.τ + 1 ≤ θ)
    (hsub : seq <:+: (TState.ofWord C θ A).labels) {Post : List α}
    (hA : A = Pre ++ (List.replicate N X).flatten ++ Post) (hXl : 0 < X.length) {q k : ℕ}
    (hk : 0 < k) (hkl : q + k < seq.length) (ek : pt seq (q + k) = pt seq q + X.length)
    (h1 : Pre.length < pt seq q)
    (hend : ∀ (c : ℕ) (w : List α), OccAt C θ A c w → c ≤ pt seq q + 2 * X.length →
      c + X.length + w.length < Pre.length + N * X.length)
    (hlast : pt seq q + 3 * X.length ≤ pt seq (seq.length - 1)) :
    ∀ d, d ≤ 2 * k → q + k + d < seq.length ∧ pt seq (q + k + d) = pt seq (q + d) + X.length := by
  have hs : seq.Pairwise (· < ·) := (TState.ofWord_sorted hC H).sublist hsub.sublist
  suffices hQ : ∀ d, d ≤ 2 * k → ∀ d', d' ≤ d →
      q + k + d' < seq.length ∧ pt seq (q + k + d') = pt seq (q + d') + X.length from
    fun d hd => hQ d hd d le_rfl
  intro d
  induction d with
  | zero =>
    intro _ d' hd'
    obtain rfl : d' = 0 := by omega
    exact ⟨by simpa using hkl, by simpa using ek⟩
  | succ d ih =>
    intro hd d' hd'
    have IH := ih (by omega)
    rcases Nat.lt_or_ge d' (d + 1) with hlt | hge
    · exact IH d' (by omega)
    obtain rfl : d' = d + 1 := by omega
    obtain ⟨hkd, hpkd⟩ := IH d le_rfl
    have hd1 : q + d + 1 < seq.length := by omega
    have hpos : pt seq (q + d + 1) ≤ pt seq q + 2 * X.length := by
      by_cases hdk : d + 1 ≤ k
      · have := pt_le hs (show q + d + 1 ≤ q + k by omega) hkl
        omega
      · obtain ⟨h2k, hp2k⟩ := IH k (by omega)
        have := pt_le hs (show q + d + 1 ≤ q + k + k by omega) h2k
        omega
    have h0d : pt seq q ≤ pt seq (q + d) := pt_le hs (by omega) (by omega)
    obtain ⟨w, ow⟩ := OccAt.of_label hC H (hsub.subset (pt_mem hd1))
    obtain ⟨hl, hp⟩ := shift_succ hC H hθ hsub hA hXl (a := q + d) (b := q + k + d) hd1 hkd
      hpkd.symm ow (by omega) (hend _ _ ow hpos) (by omega)
    rw [show q + k + (d + 1) = q + k + d + 1 by omega, show q + (d + 1) = q + d + 1 by omega]
    exact ⟨hl, hp⟩

theorem orbit_from (hC : C.Axioms) (H : C.WordHyp θ A) {lam m : ℕ → ℕ}
    (hm : ∀ p, m p = 1 ∨ m p = 2) (h21 : lam 2 ≤ lam 1)
    (hlam : C.n + (6 * C.S + 4 * C.τ + 6) ≤ lam 2 + 2)
    (hgap : lam 2 + 2 * (C.S + C.τ + 1) ≤ lam 1)
    {kind : Bool} {σ : List ℕ} (hc : (TState.ofWord C θ A).Cand C lam m kind seq σ)
    (hSτ : C.S ≤ C.τ) {Post : List α} (hA : A = Pre ++ (List.replicate N X).flatten ++ Post)
    {q k : ℕ}
    (hper : ∀ d, d ≤ 2 * k → q + k + d < seq.length ∧ pt seq (q + k + d) = pt seq (q + d) + X.length)
    (h1 : Pre.length < pt seq q)
    (hend : ∀ (c : ℕ) (w : List α), OccAt C θ A c w → c ≤ pt seq q + 2 * X.length →
      c + X.length + w.length < Pre.length + N * X.length)
    {j : ℕ} (hj : 1 ≤ q + j) (hjk : j + 3 ≤ 2 * k) : m (q + j + 1) = m (q + k + j + 1) := by
  have hcc := hc.common
  have hsub := hcc.consecutive
  have hs : seq.Pairwise (· < ·) := (TState.ofWord_sorted hC H).sublist hsub.sublist
  have hσl : ∀ c ∈ σ, c ∈ (TState.ofWord C θ A).labels :=
    fun c hcσ => hsub.subset (hcc.sub c hcσ)
  have nσ := hcc.nodup
  obtain ⟨l0, e0⟩ := hper j (by omega)
  obtain ⟨l1, e1⟩ := hper (j + 1) (by omega)
  obtain ⟨l2, e2⟩ := hper (j + 2) (by omega)
  obtain ⟨l3, -⟩ := hper (j + 3) (by omega)
  obtain ⟨hk0, ek0⟩ := hper 0 (by omega)
  obtain ⟨hkk, ekk⟩ := hper k (by omega)
  simp only [Nat.add_zero] at hk0 ek0
  rw [show q + k + (j + 1) = q + k + j + 1 by omega, show q + (j + 1) = q + j + 1 by omega] at e1
  rw [show q + k + (j + 2) = q + k + j + 2 by omega, show q + (j + 2) = q + j + 2 by omega] at e2
  have hp2 : ∀ i, i ≤ q + j + 2 → pt seq i ≤ pt seq q + 2 * X.length := by
    intro i hi
    have := pt_le hs (show i ≤ q + k + k by omega) hkk
    omega
  have hp0 : ∀ i, q ≤ i → i < seq.length → pt seq q ≤ pt seq i :=
    fun i hi hil => pt_le hs hi hil
  obtain ⟨w0, ow0⟩ := OccAt.of_label hC H
    (hsub.subset (pt_mem (show q + j < seq.length by omega)))
  obtain ⟨w1, ow1⟩ := OccAt.of_label hC H
    (hsub.subset (pt_mem (show q + j + 1 < seq.length by omega)))
  obtain ⟨w2, ow2⟩ := OccAt.of_label hC H
    (hsub.subset (pt_mem (show q + j + 2 < seq.length by omega)))
  have q0 := hend _ _ ow0 (hp2 (q + j) (by omega))
  have q1 := hend _ _ ow1 (hp2 (q + j + 1) (by omega))
  have q2 := hend _ _ ow2 (hp2 (q + j + 2) le_rfl)
  have r0 := hp0 (q + j) (by omega) (by omega)
  have r1 := hp0 (q + j + 1) (by omega) (by omega)
  have r2 := hp0 (q + j + 2) (by omega) (by omega)
  have ow0' : OccAt C θ A (pt seq (q + j) + X.length) w0 :=
    ow0.shift hA (by omega) (by omega) (by omega) q0 (Nat.add_mod_right _ _)
  have ow1' : OccAt C θ A (pt seq (q + j + 1) + X.length) w1 :=
    ow1.shift hA (by omega) (by omega) (by omega) q1 (Nat.add_mod_right _ _)
  have ow2' : OccAt C θ A (pt seq (q + j + 2) + X.length) w2 :=
    ow2.shift hA (by omega) (by omega) (by omega) q2 (Nat.add_mod_right _ _)
  have ch0 : pt seq (q + j) ∈ σ ↔ pt seq (q + k + j) ∈ σ :=
    choice_eq hC H hm h21 hlam hc (p := q + j) (q := q + k + j) hj (by omega) (by omega)
      (by omega) ow0 (by rw [e0]; exact ow0')
  have ch1 : pt seq (q + j + 1) ∈ σ ↔ pt seq (q + k + j + 1) ∈ σ :=
    choice_eq hC H hm h21 hlam hc (p := q + j + 1) (q := q + k + j + 1) (by omega) (by omega)
      (by omega) (by omega) ow1 (by rw [e1]; exact ow1')
  have ch2 : pt seq (q + j + 2) ∈ σ ↔ pt seq (q + k + j + 2) ∈ σ :=
    choice_eq hC H hm h21 hlam hc (p := q + j + 2) (q := q + k + j + 2) (by omega) (by omega)
      (by omega) (by omega) ow2 (by rw [e2]; exact ow2')
  have s1 := succ_cand hC H hc (j := q + j) (by omega)
  have s2 := succ_cand hC H hc (j := q + j + 1) (by omega)
  rw [show q + j + 1 + 1 = q + j + 2 by omega] at s2
  have s3 := succ_cand hC H hc (j := q + k + j) (by omega)
  rw [e0, e1] at s3
  have s4 := succ_cand hC H hc (j := q + k + j + 1) (by omega)
  rw [show q + k + j + 1 + 1 = q + k + j + 2 by omega, e1, e2] at s4
  rw [e0] at ch0
  rw [e1] at ch1
  rw [e2] at ch2
  exact label_eq_side hC H hm hgap hc (p := q + j + 1) (q := q + k + j + 1) (by omega)
    (by omega) (by omega) (by omega) ow1 (by rw [e1]; exact ow1') (fun z z' B B' hz hz' =>
      sideShift_holds hC H hSτ ⟨Post, hA⟩ σ nσ hσl (pt seq (q + j)) (pt seq (q + j + 1))
        (pt seq (q + j + 2)) w0 w1 w2 s1 s2 s3 s4 ow0 ow1 ow2 ow0' ow1' ow2' (by omega) q2 ch0
        ch1 ch2 z z' B B' hz (by rw [← e1]; exact hz'))

end Generic

section Late

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

def Cover3Late (W Y u : Wd m) (p : ℕ) : Prop :=
  ∃ (Pre Post : Wd m) (Nw : ℕ) (kind : Bool) (seq σ : List ℕ),
    W = Pre ++ GapMid.pw Y Nw ++ Post ∧ Primitive Y ∧ Y ∉ (RankR.ctxR T).Root ∧
    Pre.length < p ∧ p + 3 * Y.length + u.length < Pre.length + Nw * Y.length ∧
    (∀ s, s ≤ 3 → OccAt (RankR.ctxR T) (5 * τ + 3) W (p + s * Y.length) u) ∧
    (RankR.ctxR T).WordHyp (5 * τ + 3) W ∧
    (TState.ofWord (RankR.ctxR T) (5 * τ + 3) W).Cand (RankR.ctxR T) (RankR.thr n τ) RankR.mSeq
      kind seq σ ∧
    pt seq 0 ≤ p ∧ p + 3 * Y.length ≤ pt seq (seq.length - 1) ∧
    (Pre.length < pt seq 0 →
      (RankR.ctxR T).TauFree ((W.drop Pre.length).take (pt seq 0 - Pre.length))) ∧
    ∃ r, r + 1 < seq.length ∧ pt seq (r + 1) = p ∧ p ≤ Pre.length + Y.length ∧
      pt seq r ≤ Pre.length ∧
      ((pt seq (r + 2) = p + Y.length ∧ RankR.mSeq (r + 2) = RankR.mSeq (r + 3)) ∨
       (pt seq (r + 3) = p + Y.length ∧ RankR.mSeq (r + 2) = RankR.mSeq (r + 4) ∧
         RankR.mSeq (r + 3) = RankR.mSeq (r + 5)))

set_option maxHeartbeats 4000000 in
theorem cover3_late (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) (hn : 36 * τ + 16 ≤ n)
    {W Y u : Wd m} {p K : ℕ} (h : Cover T W Y u p K) (hK : 3 ≤ K) : Cover3Late T W Y u p := by
  obtain ⟨Pre, Post, Nw, kind, seq, σ, hW, hprim, hnr, hPre, hend, hocc, H, hc, h0, hlast,
    hfree, hlt0⟩ := cover3_bad T hn1 hτ hτn hn h hK
  refine ⟨Pre, Post, Nw, kind, seq, σ, hW, hprim, hnr, hPre, hend, hocc, H, hc, h0, hlast, hfree,
    ?_⟩
  obtain ⟨hC, -, hSτ⟩ := RankR.hyps T hn1 hτ hτn
  obtain ⟨hm, h21, hlam, hgap, hbbb⟩ := params T hn
  have hYl := hprim.length_pos
  have hs := TState.ofWord_sorted hC H
  have hcons := hc.common.consecutive
  have hsq : seq.Pairwise (· < ·) := hs.sublist hcons.sublist
  have h2 := hc.common.two
  have hθ : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3 := by
    show τ + 1 ≤ 5 * τ + 3
    omega
  have hA : W = Pre ++ (List.replicate Nw Y).flatten ++ Post := hW
  have hmem : ∀ s, s ≤ 3 → ∃ i, i < seq.length ∧ pt seq i = p + s * Y.length := by
    intro s hs3
    have : s * Y.length ≤ 3 * Y.length := Nat.mul_le_mul_right _ hs3
    exact exists_pt_of_between hcons hs (by omega) (occAt_mem hC H (hocc s hs3)) (by omega)
      (by omega)
  have o0 : OccAt (RankR.ctxR T) (5 * τ + 3) W p u := by simpa using hocc 0 (by norm_num)
  have hpY : p ≤ Pre.length + Y.length := by
    by_contra hpY
    obtain ⟨c, hcY⟩ : ∃ c, c + Y.length = p := ⟨p - Y.length, by omega⟩
    have oc : OccAt (RankR.ctxR T) (5 * τ + 3) W c u :=
      o0.shift hA (by omega) (by omega) (by omega) (by omega) (by rw [← hcY, Nat.add_mod_right])
    rcases Nat.lt_or_ge c (pt seq 0) with hgt | hle
    swap
    · have hcov : Cover T W Y u c 4 := by
        refine ⟨Pre, Post, Nw, kind, seq, σ, hW, hprim, hnr, by omega, by omega, fun s hs4 => ?_,
          H, hc, hle, by omega, hfree⟩
        rcases s with _ | s'
        · simpa using oc
        · have e : c + (s' + 1) * Y.length = p + s' * Y.length := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          rw [e]
          exact hocc s' (by omega)
      have := CovWider.cover_le3_large T hn1 hτ hτn hn hcov
      omega
    · obtain ⟨ul, hol⟩ := OccAt.of_label hC H (hcons.subset (pt_mem (l := seq)
        (i := seq.length - 1) (by omega)))
      have hl0 := pt_le hsq (Nat.zero_le (seq.length - 1)) (by omega)
      have R : Reg (RankR.ctxR T) (5 * τ + 3) W seq Pre Y 0 :=
        ⟨⟨GapMid.pw Y Nw ++ Post, by rw [hW]; simp⟩, hprim, hnr, hcons, by omega,
          ⟨ul, hol, by simp only [Nat.zero_mul, Nat.add_zero]; omega⟩, hfree⟩
      exact R.no_long_before hC H oc (by omega) hgt
  obtain ⟨q, hq, hpq⟩ := hmem 0 (by norm_num)
  simp only [Nat.zero_mul, Nat.add_zero] at hpq
  have hq1 : 1 ≤ q := by
    by_contra hq0
    obtain rfl : q = 0 := by omega
    omega
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hlr : pt seq r < pt seq (r + 1) := pt_lt hsq (by omega) hq
  have or1 : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq (r + 1)) u := by rw [hpq]; exact o0
  have fwd_r : Pre.length < pt seq r →
      ∃ i, i < seq.length ∧ pt seq i = pt seq r + Y.length := by
    intro hr
    obtain ⟨ur, our⟩ := OccAt.of_label hC H (hcons.subset (pt_mem (show r < seq.length by omega)))
    have hendr := OccAt.lt_end hC hθ our or1 hlr
    have oc : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq r + Y.length) ur :=
      our.shift hA hr (by omega) (by omega) (by omega) (Nat.add_mod_right _ _)
    exact exists_pt_of_between hcons hs (by omega) (oc.mem_labels hC H)
      (by have := pt_le hsq (Nat.zero_le r) (by omega); omega) (by omega)
  obtain ⟨i1, hi1, hpi1⟩ := hmem 1 (by norm_num)
  rw [Nat.one_mul] at hpi1
  have hr1 : r + 1 < i1 := lt_of_pt_lt hsq hq (by rw [hpi1, hpq]; omega)
  have hr2le : pt seq (r + 2) ≤ p + Y.length := by
    have := pt_le hsq (show r + 2 ≤ i1 by omega) hi1
    omega
  have hendW : ∀ (c : ℕ) (w : Wd m), OccAt (RankR.ctxR T) (5 * τ + 3) W c w →
      c ≤ p + 2 * Y.length → c + Y.length + w.length < Pre.length + Nw * Y.length := by
    intro c w ow hc2
    obtain ⟨P₁, S₁, hl₁, hP₁⟩ := ow
    obtain ⟨P₂, S₂, hl₂, hP₂⟩ := hocc 2 (by norm_num)
    have := end_mono hl₁ hl₂ (by omega)
    omega
  rcases Nat.lt_or_ge (pt seq (r + 2)) (p + Y.length) with hlt2 | hge2
  ·
    obtain ⟨k, rfl⟩ : ∃ k, i1 = r + 1 + k := ⟨i1 - (r + 1), by omega⟩
    have hk2 : 2 ≤ k := by
      by_contra hk
      obtain rfl : k = 1 := by omega
      rw [show r + 1 + 1 = r + 2 by omega] at hpi1
      omega
    have hper := period_from hC H hθ hcons hA hYl (q := r + 1) (k := k) (by omega) hi1
      (by rw [hpi1, hpq]) (by omega) (fun c w ow hc2 => hendW c w ow (by omega)) (by omega)
    have orb : ∀ j, j + 3 ≤ 2 * k →
        RankR.mSeq (r + 1 + j + 1) = RankR.mSeq (r + 1 + k + j + 1) := fun j hj =>
      orbit_from hC H hm h21 hlam hgap hc hSτ hA hper (by omega)
        (fun c w ow hc2 => hendW c w ow (by omega)) (j := j) (by omega) hj
    rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · obtain rfl : k = 2 := by omega
      have m1 := orb 0 (by norm_num)
      have m2 := orb 1 (by norm_num)
      rw [show r + 1 + 0 + 1 = r + 2 by omega, show r + 1 + 2 + 0 + 1 = r + 4 by omega] at m1
      rw [show r + 1 + 1 + 1 = r + 3 by omega, show r + 1 + 2 + 1 + 1 = r + 5 by omega] at m2
      have hrP : pt seq r ≤ Pre.length := by
        by_contra hr
        obtain ⟨i, hi, hpi⟩ := fwd_r (by omega)
        have hi1' : r + 1 < i := lt_of_pt_lt hsq (by omega) (by rw [hpi]; omega)
        have hi2' : i < r + 1 + 2 := lt_of_pt_lt hsq hi (by rw [hpi, hpi1]; omega)
        obtain rfl : i = r + 2 := by omega
        rcases Nat.eq_zero_or_pos r with hr0 | hr0
        · subst hr0
          exact CovWider.mSeq_24 (by simpa using m1)
        · have hper' := period_from hC H hθ hcons hA hYl (q := r) (k := 2) (by omega)
            (by omega) (by rw [hpi]) (by omega)
            (fun c w ow hc2 => hendW c w ow (by omega)) (by omega)
          have m0 := orbit_from hC H hm h21 hlam hgap hc hSτ hA hper' (by omega)
            (fun c w ow hc2 => hendW c w ow (by omega)) (j := 0) (by omega) (by norm_num)
          rw [show r + 0 + 1 = r + 1 by omega, show r + 2 + 0 + 1 = r + 3 by omega] at m0
          apply hbbb (r + 1) 2 (by norm_num)
          intro j hj
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
          · simpa using m0
          · rw [show r + 1 + 1 = r + 2 by omega, show r + 2 + 2 = r + 4 by omega]; exact m1
          · rw [show r + 1 + 2 = r + 3 by omega, show r + 3 + 2 = r + 5 by omega]; exact m2
      exact ⟨r, hq, hpq, hpY, hrP, Or.inr ⟨by rw [show r + 3 = r + 1 + 2 by omega, hpi1], m1, m2⟩⟩
    · exfalso
      apply hbbb (r + 2) k (by omega)
      intro j hj
      have := orb j (by omega)
      rw [show r + 1 + j + 1 = r + 2 + j by omega,
        show r + 1 + k + j + 1 = r + 2 + j + k by omega] at this
      exact this
  ·
    have hpt2 : pt seq (r + 2) = p + Y.length := by omega
    obtain ⟨i2, hi2, hpi2⟩ := hmem 2 (by norm_num)
    obtain ⟨i3, hi3, hpi3⟩ := hmem 3 le_rfl
    have n1 := next_shift hC H hθ hcons hA (j := r + 1) (u := u) (by omega)
      (by rw [show r + 1 + 1 = r + 2 by omega, hpt2, hpq])
      ⟨i2, hi2, by rw [show r + 1 + 1 = r + 2 by omega, hpt2]; omega⟩
      (by rw [show r + 1 + 1 = r + 2 by omega, hpt2,
        show p + Y.length + Y.length = p + 2 * Y.length by omega]; exact hocc 2 (by norm_num))
      (by omega) (by rw [show r + 1 + 1 = r + 2 by omega, hpt2]; omega)
    rw [show r + 1 + 2 = r + 3 by omega, show r + 1 + 1 = r + 2 by omega] at n1
    obtain ⟨hl3, hpt3⟩ := n1
    have n2 := next_shift hC H hθ hcons hA (j := r + 2) (u := u) (by omega)
      (by rw [show r + 2 + 1 = r + 3 by omega, hpt3])
      ⟨i3, hi3, by rw [show r + 2 + 1 = r + 3 by omega, hpt3, hpt2]; omega⟩
      (by rw [show r + 2 + 1 = r + 3 by omega, hpt3, hpt2,
        show p + Y.length + Y.length + Y.length = p + 3 * Y.length by omega]; exact hocc 3 le_rfl)
      (by omega) (by rw [show r + 2 + 1 = r + 3 by omega, hpt3, hpt2]; omega)
    rw [show r + 2 + 2 = r + 4 by omega, show r + 2 + 1 = r + 3 by omega] at n2
    obtain ⟨hl4, hpt4⟩ := n2
    have hmeq : RankR.mSeq (r + 2) = RankR.mSeq (r + 3) := by
      by_contra hne
      exact CovWider.four_shifts_m23 hC H hm h21 hlam hgap hc hSτ hA (q := r) (u := u) hne
        (by omega) (by omega) (by omega) (by omega) or1
        (by rw [hpt2, show p + Y.length = p + 1 * Y.length by omega]; exact hocc 1 (by norm_num))
        (by rw [hpt3, hpt2, show p + Y.length + Y.length = p + 2 * Y.length by omega]
            exact hocc 2 (by norm_num))
        (by rw [hpt4, hpt3, hpt2,
              show p + Y.length + Y.length + Y.length = p + 3 * Y.length by omega]
            exact hocc 3 le_rfl)
        (by omega) (by omega)
    have hrP : pt seq r ≤ Pre.length := by
      by_contra hr
      obtain ⟨i, hi, hpi⟩ := fwd_r (by omega)
      have hi1' : r + 1 < i := lt_of_pt_lt hsq (by omega) (by rw [hpi]; omega)
      have hi2' : i < r + 2 := lt_of_pt_lt hsq hi (by rw [hpi, hpt2]; omega)
      omega
    exact ⟨r, hq, hpq, hpY, hrP, Or.inl ⟨hpt2, hmeq⟩⟩

end Late

end BurnsideOdd.Cnt4
