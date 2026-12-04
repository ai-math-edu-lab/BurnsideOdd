import BurnsideOdd.Cnt4

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.Cnt4

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp Sh719 RunCls

section Labels

theorem mSeq_first :
    RankR.mSeq 0 = 2 ∧ RankR.mSeq 1 = 1 ∧ RankR.mSeq 2 = 2 ∧ RankR.mSeq 3 = 1 ∧
    RankR.mSeq 4 = 1 ∧ RankR.mSeq 5 = 2 ∧ RankR.mSeq 6 = 2 ∧ RankR.mSeq 7 = 1 ∧
    RankR.mSeq 8 = 1 ∧ RankR.mSeq 9 = 2 := by
  have t1 : tm 1 = true := by simpa [tm_zero] using tm_two_mul_add_one 0
  have t2 : tm 2 = true := by simpa [t1] using tm_two_mul 1
  have m0 : BurnsideOdd.m 0 = 2 := by unfold BurnsideOdd.m; simp [t2]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hBase, -⟩ := m_values
  exact ⟨m0, h1, h2, h3, h4, h5, h6, h7, h8, hBase⟩

theorem mSeq_no_three (i : ℕ) :
    ¬ (RankR.mSeq i = RankR.mSeq (i + 1) ∧ RankR.mSeq (i + 1) = RankR.mSeq (i + 2)) := by
  rintro ⟨e1, e2⟩
  apply m_BBb_free i 1 (by norm_num)
  intro j hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · simpa using e1
  · simpa [show i + 1 + 1 = i + 2 by omega] using e2

end Labels

section Generic

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {A : List α} {seq : List ℕ} {Pre X : List α}
  {N : ℕ}

theorem choice_next (hC : C.Axioms) (H : C.WordHyp θ A) {lam m : ℕ → ℕ}
    {kind : Bool} {σ : List ℕ} (hc : (TState.ofWord C θ A).Cand C lam m kind seq σ)
    (hSτ : C.S ≤ C.τ) {Post : List α} (hA : A = Pre ++ (List.replicate N X).flatten ++ Post)
    {q : ℕ} {u : List α} (hlen : q + 3 < seq.length)
    (e0 : pt seq q + X.length = pt seq (q + 1)) (e1 : pt seq (q + 1) + X.length = pt seq (q + 2))
    (e2 : pt seq (q + 2) + X.length = pt seq (q + 3))
    (o0 : OccAt C θ A (pt seq q) u) (o1 : OccAt C θ A (pt seq (q + 1)) u)
    (o2 : OccAt C θ A (pt seq (q + 2)) u) (o3 : OccAt C θ A (pt seq (q + 3)) u)
    (h1 : Pre.length < pt seq q) (hhi : pt seq (q + 3) + u.length < Pre.length + N * X.length)
    (h12 : pt seq (q + 1) ∈ σ ↔ pt seq (q + 2) ∈ σ) :
    (pt seq (q + 2) ∈ σ ↔ pt seq (q + 3) ∈ σ) := by
  have hcc := hc.common
  have hs : seq.Pairwise (· < ·) := (TState.ofWord_sorted hC H).sublist hcc.consecutive.sublist
  have hσl : ∀ c ∈ σ, c ∈ (TState.ofWord C θ A).labels :=
    fun c hcσ => hcc.consecutive.subset (hcc.sub c hcσ)
  have tl : ∀ (ρ : List ℕ) (c : ℕ), (∀ x ∈ ρ, x ∈ (TState.ofWord C θ A).labels) →
      c ∈ (TState.ofWord C θ A).labels → ∀ x ∈ toggle c ρ, x ∈ (TState.ofWord C θ A).labels := by
    intro ρ c hρ hcl x hx
    by_cases e : x = c
    · rw [e]; exact hcl
    · exact hρ x ((mem_toggle_of_ne e).mp hx)
  have l01 := pt_lt hs (show q < q + 1 by omega) (by omega)
  have l12 := pt_lt hs (show q + 1 < q + 2 by omega) (by omega)
  have l23 := pt_lt hs (show q + 2 < q + 3 by omega) hlen
  have n01 : pt seq q ≠ pt seq (q + 1) := by omega
  have n02 : pt seq q ≠ pt seq (q + 2) := by omega
  have n12 : pt seq (q + 1) ≠ pt seq (q + 2) := by omega
  have nUpper : pt seq (q + 1) ≠ pt seq (q + 3) := by omega
  have n23 : pt seq (q + 2) ≠ pt seq (q + 3) := by omega
  have lab0 := o0.mem_labels hC H
  have lab1 := o1.mem_labels hC H
  have lab2 := o2.mem_labels hC H
  have lab3 := o3.mem_labels hC H
  have hnd := TState.ofWord_nodup hC H
  have hsI := TState.ofWord_invG hC H
  have hBd := TState.ofWord_bounded hC H
  have nσ := hcc.nodup
  by_contra h23
  obtain ⟨za, Ba, hza, hza2⟩ := hc.c2 (q + 1) (pt seq (q + 1)) (by omega) (by omega)
    (get_pt (by omega))
  obtain ⟨zb, Bb, hzb, hzb4⟩ := hcc.c4 (q + 2) (pt seq (q + 2)) (pt seq (q + 1)) (by omega)
    (get_pt (by omega)) (by rw [show q + 2 - 1 = q + 1 by omega]; exact get_pt (by omega))
  rw [show q + 2 - 1 = q + 1 by omega] at hzb4
  obtain ⟨zc, Bc, hzc, hzc2⟩ := hc.c2 (q + 2) (pt seq (q + 2)) (by omega) (by omega)
    (get_pt (by omega))
  obtain ⟨zd, Bd, hzd, hzd4⟩ := hcc.c4 (q + 3) (pt seq (q + 3)) (pt seq (q + 2)) (by omega)
    (get_pt hlen) (by rw [show q + 3 - 1 = q + 2 by omega]; exact get_pt (by omega))
  rw [show q + 3 - 1 = q + 2 by omega] at hzd4
  obtain ⟨P1, x1, k1, y1, S1, b1, -, hoc1, -, -, -⟩ := o1.state hC H
  obtain ⟨P2, x2, k2, y2, S2, b2, -, hoc2, -, -, -⟩ := o2.state hC H
  have eBa : Ba = b1.length := side_B hC H nσ hoc1 hza
  have eBb : Bb = b1.length := side_B hC H (toggle_nodup nσ) hoc1 hzb
  have eBc : Bc = b2.length := side_B hC H nσ hoc2 hzc
  have eBd : Bd = b2.length := side_B hC H (toggle_nodup nσ) hoc2 hzd
  rw [eBa] at hza2
  rw [eBb] at hzb4
  rw [eBc] at hzc2
  rw [eBd] at hzd4
  have hab : za.length < zb.length := by omega
  have hcd : zc.length < zd.length := by omega
  clear hza2 hzb4 hzc2 hzd4
  by_cases h01 : (pt seq q ∈ σ ↔ pt seq (q + 1) ∈ σ)
  ·
    have t1 : za.length = zd.length :=
      shift_side_eq hC H hSτ hc hA (i₀ := q) (i₁ := q + 1) (i₂ := q + 2) (i₃ := q + 3) rfl rfl
        rfl hlen e0 e1 e2 o0 o1 o2 o3 h1 hhi nσ (toggle_nodup nσ) hσl (tl σ _ hσl lab3)
        (by rw [mem_toggle_of_ne nUpper]; exact h01) (by rw [mem_toggle_of_ne n23]; exact h12)
        (by rw [mem_toggle_self nσ]; tauto) hza hzd
    have t2 : zb.length = zc.length :=
      shift_side_eq hC H hSτ hc hA (i₀ := q) (i₁ := q + 1) (i₂ := q + 2) (i₃ := q + 3) rfl rfl
        rfl hlen e0 e1 e2 o0 o1 o2 o3 h1 hhi (toggle_nodup nσ) nσ (tl σ _ hσl lab2) hσl
        (by rw [mem_toggle_of_ne n02]; exact h01) (by rw [mem_toggle_of_ne n12]; exact h12)
        (by rw [mem_toggle_self nσ]; tauto) hzb hzc
    omega
  ·
    obtain ⟨z₂, B₂, hz₂⟩ := TState.side_exists hC H.S_pos H.S_le H.τ_le hsI hnd hBd lab1
      (γ := toggle (pt seq q) σ) (toggle_nodup nσ)
    obtain ⟨z₄, B₄, hz₄⟩ := TState.side_exists hC H.S_pos H.S_le H.τ_le hsI hnd hBd lab1
      (γ := toggle (pt seq q) (toggle (pt seq (q + 2)) σ)) (toggle_nodup (toggle_nodup nσ))
    have s0 := succ_cand hC H hc (j := q) (by omega)
    have s1 := succ_cand hC H hc (j := q + 1) (by omega)
    rw [show q + 1 + 1 = q + 2 by omega] at s1
    have hadd := TState.side_additive hC H.S_pos H.S_le H.τ_le hsI hnd hBd s0 s1
      (c₁ := σ) (c₂ := toggle (pt seq q) σ) (c₃ := toggle (pt seq (q + 2)) σ)
      (c₄ := toggle (pt seq q) (toggle (pt seq (q + 2)) σ)) nσ (toggle_nodup nσ)
      (toggle_nodup nσ) (toggle_nodup (toggle_nodup nσ)) hσl (tl σ _ hσl lab0)
      (tl σ _ hσl lab2) (tl _ _ (tl σ _ hσl lab2) lab0)
      (mem_toggle_of_ne (Ne.symm n01)).symm (mem_toggle_of_ne n12).symm
      (by rw [mem_toggle_of_ne (Ne.symm n01), mem_toggle_of_ne n12])
      (mem_toggle_of_ne n02).symm
      (by rw [mem_toggle_self nσ, mem_toggle_self (toggle_nodup nσ), mem_toggle_of_ne n02])
      (mem_toggle_of_ne (Ne.symm n02)).symm (mem_toggle_of_ne (Ne.symm n02)).symm
      hza hz₂ hzb hz₄
    have t1 : z₂.length = zd.length :=
      shift_side_eq hC H hSτ hc hA (i₀ := q) (i₁ := q + 1) (i₂ := q + 2) (i₃ := q + 3) rfl rfl
        rfl hlen e0 e1 e2 o0 o1 o2 o3 h1 hhi (toggle_nodup nσ) (toggle_nodup nσ)
        (tl σ _ hσl lab0) (tl σ _ hσl lab3)
        (by rw [mem_toggle_self nσ, mem_toggle_of_ne nUpper]; tauto)
        (by rw [mem_toggle_of_ne (Ne.symm n01), mem_toggle_of_ne n23]; exact h12)
        (by rw [mem_toggle_of_ne (Ne.symm n02), mem_toggle_self nσ]; tauto) hz₂ hzd
    have t2 : z₄.length = zc.length :=
      shift_side_eq hC H hSτ hc hA (i₀ := q) (i₁ := q + 1) (i₂ := q + 2) (i₃ := q + 3) rfl rfl
        rfl hlen e0 e1 e2 o0 o1 o2 o3 h1 hhi (toggle_nodup (toggle_nodup nσ)) nσ
        (tl _ _ (tl σ _ hσl lab2) lab0) hσl
        (by rw [mem_toggle_self (toggle_nodup nσ), mem_toggle_of_ne n02]; tauto)
        (by rw [mem_toggle_of_ne (Ne.symm n01), mem_toggle_of_ne n12]; exact h12)
        (by rw [mem_toggle_of_ne (Ne.symm n02), mem_toggle_self nσ]; tauto) hz₄ hzc
    omega

theorem run4_start (hC : C.Axioms) (H : C.WordHyp θ A) {lam m : ℕ → ℕ}
    (hm : ∀ p, m p = 1 ∨ m p = 2) (h21 : lam 2 ≤ lam 1)
    (hlam : C.n + (6 * C.S + 4 * C.τ + 6) ≤ lam 2 + 2)
    (hgap : lam 2 + 2 * (C.S + C.τ + 1) ≤ lam 1)
    {kind : Bool} {σ : List ℕ} (hc : (TState.ofWord C θ A).Cand C lam m kind seq σ)
    (hSτ : C.S ≤ C.τ) {Post : List α} (hA : A = Pre ++ (List.replicate N X).flatten ++ Post)
    {u : List α} (hm1 : m 1 = 1) (hm2 : m 2 = 2) (hlen : 3 < seq.length)
    (e0 : pt seq 0 + X.length = pt seq 1) (e1 : pt seq 1 + X.length = pt seq 2)
    (e2 : pt seq 2 + X.length = pt seq 3)
    (o0 : OccAt C θ A (pt seq 0) u) (o1 : OccAt C θ A (pt seq 1) u)
    (o2 : OccAt C θ A (pt seq 2) u) (o3 : OccAt C θ A (pt seq 3) u)
    (h1 : Pre.length < pt seq 0) (hhi : pt seq 3 + u.length < Pre.length + N * X.length) :
    False := by
  have hcc := hc.common
  have hs : seq.Pairwise (· < ·) := (TState.ofWord_sorted hC H).sublist hcc.consecutive.sublist
  have hσl : ∀ c ∈ σ, c ∈ (TState.ofWord C θ A).labels :=
    fun c hcσ => hcc.consecutive.subset (hcc.sub c hcσ)
  have nσ := hcc.nodup
  have l01 := pt_lt hs (show 0 < 1 by omega) (by omega)
  have l12 := pt_lt hs (show 1 < 2 by omega) (by omega)
  have n01 : pt seq 0 ≠ pt seq 1 := by omega
  have n02 : pt seq 0 ≠ pt seq 2 := by omega
  have lab0 := o0.mem_labels hC H
  have lab1 := o1.mem_labels hC H
  have hnd := TState.ofWord_nodup hC H
  have hsI := TState.ofWord_invG hC H
  have hBd := TState.ofWord_bounded hC H
  have h12 : pt seq 1 ∈ σ ↔ pt seq 2 ∈ σ :=
    choice_eq hC H hm h21 hlam hc (p := 1) (q := 2) (by omega) (by omega) (by omega) (by omega)
      o1 o2
  have h23 : pt seq 2 ∈ σ ↔ pt seq 3 ∈ σ :=
    choice_next hC H hc hSτ hA (q := 0) (u := u) (by simpa using hlen) (by simpa using e0)
      (by simpa using e1) (by simpa using e2) (by simpa using o0) (by simpa using o1)
      (by simpa using o2) (by simpa using o3) (by simpa using h1) (by simpa using hhi)
      (by simpa using h12)
  by_cases h01 : (pt seq 0 ∈ σ ↔ pt seq 1 ∈ σ)
  ·
    have := label_eq_side hC H hm hgap hc (p := 1) (q := 2) (by omega) (by omega) (by omega)
      (by omega) o1 o2 (fun z z' B B' hz hz' =>
        shift_side_eq hC H hSτ hc hA (i₀ := 0) (i₁ := 1) (i₂ := 2) (i₃ := 3) rfl rfl rfl hlen
          e0 e1 e2 o0 o1 o2 o3 h1 hhi nσ nσ hσl hσl h01 h12 h23 hz hz')
    rw [hm1, hm2] at this
    omega
  ·
    obtain ⟨z, z', B, B', hz, hz', hle, -⟩ := hcc.c3 (pt seq 0) (pt seq 1) (get_pt (by omega))
      (get_pt (by omega))
    obtain ⟨P1, x1, k1, y1, S1, b1, -, hoc1, hb1, hfb1, hl1⟩ := o1.state hC H
    obtain ⟨P2, x2, k2, y2, S2, b2, -, hoc2, hb2, hfb2, -⟩ := o2.state hC H
    have hbl : b2.length = b1.length := hC.root_length_eq hb1 hb2 hfb1 hfb2 hl1
    obtain ⟨hB, hI⟩ := hcc.interval hC H.S_pos H.S_le H.τ_le hsI hnd (p := 1) le_rfl
      (get_pt (by omega)) (get_pt (by omega)) hoc1 (hBd _ lab1 _ _ _ _ _ _ hoc1) hz
    have eB' : B' = b1.length := side_B hC H (toggle_nodup nσ) hoc1 hz'
    obtain ⟨w, Bw, hw, hw2⟩ := hc.c2 2 (pt seq 2) (by omega) (by omega) (get_pt (by omega))
    have eBw : Bw = b2.length := side_B hC H nσ hoc2 hw
    have t : z'.length = w.length :=
      shift_side_eq hC H hSτ hc hA (i₀ := 0) (i₁ := 1) (i₂ := 2) (i₃ := 3) rfl rfl rfl hlen
        e0 e1 e2 o0 o1 o2 o3 h1 hhi (toggle_nodup nσ) nσ
        (fun x hx => by
          by_cases e : x = pt seq 0
          · rw [e]; exact lab0
          · exact hσl x ((mem_toggle_of_ne e).mp hx))
        hσl (by rw [mem_toggle_self nσ]; tauto)
        (by rw [mem_toggle_of_ne (Ne.symm n01)]; exact h12)
        (by rw [mem_toggle_of_ne (Ne.symm n02)]; exact h23) hz' hw
    have hbpos : 0 < b1.length := (hC.root_primitive b1 hb1).length_pos
    rw [hB, eB'] at hle
    have hzz : z.length ≤ z'.length := Nat.le_of_mul_le_mul_right hle hbpos
    rw [eBw, hbl, hm2] at hw2
    rw [hm1] at hI
    have hg := Nat.mul_le_mul_right b1.length hgap
    have e : (lam 2 + 2 * (C.S + C.τ + 1)) * b1.length =
        lam 2 * b1.length + 2 * (C.S * b1.length + (C.τ + 1) * b1.length) := by ring
    rw [e] at hg
    omega

theorem next_shift (hC : C.Axioms) (H : C.WordHyp θ A) (hθ : C.τ + 1 ≤ θ)
    (hsub : seq <:+: (TState.ofWord C θ A).labels) {Post : List α}
    (hA : A = Pre ++ (List.replicate N X).flatten ++ Post) {j : ℕ} {u : List α}
    (hj : j + 1 < seq.length) (ej : pt seq j + X.length = pt seq (j + 1))
    (hmem : ∃ i, i < seq.length ∧ pt seq i = pt seq (j + 1) + X.length)
    (ho : OccAt C θ A (pt seq (j + 1) + X.length) u) (h1 : Pre.length < pt seq j)
    (hhi : pt seq (j + 1) + X.length + u.length < Pre.length + N * X.length) :
    j + 2 < seq.length ∧ pt seq (j + 2) = pt seq (j + 1) + X.length := by
  have hlab := TState.ofWord_sorted hC H
  have hs : seq.Pairwise (· < ·) := hlab.sublist hsub.sublist
  obtain ⟨i, hi, hpi⟩ := hmem
  have hXl : 0 < X.length := by
    have := pt_lt hs (show j < j + 1 by omega) hj
    omega
  have hgt : j + 1 < i := lt_of_pt_lt hs hj (by rw [hpi]; omega)
  have hj2 : j + 2 < seq.length := by omega
  refine ⟨hj2, ?_⟩
  have hle : pt seq (j + 2) ≤ pt seq i := pt_le hs (by omega) hi
  have hgt2 : pt seq (j + 1) < pt seq (j + 2) := pt_lt hs (by omega) hj2
  by_contra hne
  have hlt : pt seq (j + 2) < pt seq (j + 1) + X.length := by omega
  obtain ⟨u', ho'⟩ := OccAt.of_label hC H (hsub.subset (pt_mem hj2))
  have hend' := OccAt.lt_end hC hθ ho' ho hlt
  obtain ⟨c', hc'⟩ : ∃ c', c' = pt seq (j + 2) - X.length := ⟨_, rfl⟩
  have hc'Y : c' + X.length = pt seq (j + 2) := by omega
  have hsh' : OccAt C θ A c' u' := by
    apply ho'.shift hA (by omega) (by omega) (by omega) (by omega)
    rw [← hc'Y, Nat.add_mod_right]
  have hlab' := hsh'.mem_labels hC H
  have hfirst : pt seq 0 ≤ c' := by
    have := pt_le hs (Nat.zero_le j) (by omega)
    omega
  have hlastc : c' ≤ pt seq (seq.length - 1) := by
    have := pt_le hs (show j + 2 ≤ seq.length - 1 by omega) (by omega)
    omega
  obtain ⟨k', hk', hpk⟩ := exists_pt_of_between hsub hlab (by omega) hlab' hfirst hlastc
  have hjk : j < k' := lt_of_pt_lt hs (by omega) (by rw [hpk]; omega)
  have hkj : k' < j + 1 := lt_of_pt_lt hs hk' (by rw [hpk]; omega)
  omega

theorem shift_succ (hC : C.Axioms) (H : C.WordHyp θ A) (hθ : C.τ + 1 ≤ θ)
    (hsub : seq <:+: (TState.ofWord C θ A).labels) {Post : List α}
    (hA : A = Pre ++ (List.replicate N X).flatten ++ Post) (hXl : 0 < X.length) {a b : ℕ}
    {u : List α} (ha : a + 1 < seq.length) (hb : b < seq.length)
    (eab : pt seq a + X.length = pt seq b) (ho : OccAt C θ A (pt seq (a + 1)) u)
    (h1 : Pre.length < pt seq a)
    (hhi : pt seq (a + 1) + X.length + u.length < Pre.length + N * X.length)
    (hle : pt seq (a + 1) + X.length ≤ pt seq (seq.length - 1)) :
    b + 1 < seq.length ∧ pt seq (b + 1) = pt seq (a + 1) + X.length := by
  have hlab := TState.ofWord_sorted hC H
  have hs : seq.Pairwise (· < ·) := hlab.sublist hsub.sublist
  have l01 := pt_lt hs (show a < a + 1 by omega) ha
  have hc : OccAt C θ A (pt seq (a + 1) + X.length) u :=
    ho.shift hA (by omega) (by omega) (by omega) hhi (Nat.add_mod_right _ _)
  have hlabc := hc.mem_labels hC H
  obtain ⟨i, hi, hpi⟩ := exists_pt_of_between hsub hlab (by omega) hlabc
    (by have := pt_le hs (Nat.zero_le (a + 1)) ha; omega) hle
  have hbi : b < i := lt_of_pt_lt hs hb (by rw [hpi]; omega)
  have hb1 : b + 1 < seq.length := by omega
  refine ⟨hb1, ?_⟩
  have hle' : pt seq (b + 1) ≤ pt seq i := pt_le hs (by omega) hi
  have hgt : pt seq b < pt seq (b + 1) := pt_lt hs (by omega) hb1
  by_contra hne
  have hlt : pt seq (b + 1) < pt seq (a + 1) + X.length := by omega
  obtain ⟨u', ho'⟩ := OccAt.of_label hC H (hsub.subset (pt_mem hb1))
  have hend' := OccAt.lt_end hC hθ ho' hc hlt
  obtain ⟨c', hc'⟩ : ∃ c', c' = pt seq (b + 1) - X.length := ⟨_, rfl⟩
  have hc'Y : c' + X.length = pt seq (b + 1) := by omega
  have hsh' : OccAt C θ A c' u' := by
    apply ho'.shift hA (by omega) (by omega) (by omega) (by omega)
    rw [← hc'Y, Nat.add_mod_right]
  have hlab' := hsh'.mem_labels hC H
  have hfirst : pt seq 0 ≤ c' := by
    have := pt_le hs (Nat.zero_le a) (by omega)
    omega
  have hlastc : c' ≤ pt seq (seq.length - 1) := by
    have := pt_le hs (show b + 1 ≤ seq.length - 1 by omega) (by omega)
    omega
  obtain ⟨k', hk', hpk⟩ := exists_pt_of_between hsub hlab (by omega) hlab' hfirst hlastc
  have h1k : a < k' := lt_of_pt_lt hs (by omega) (by rw [hpk]; omega)
  have h2k : k' < a + 1 := lt_of_pt_lt hs hk' (by rw [hpk]; omega)
  omega

theorem period_start (hC : C.Axioms) (H : C.WordHyp θ A) (hθ : C.τ + 1 ≤ θ)
    (hsub : seq <:+: (TState.ofWord C θ A).labels) {Post : List α}
    (hA : A = Pre ++ (List.replicate N X).flatten ++ Post) (hXl : 0 < X.length) {k : ℕ}
    (hk : 0 < k) (hkl : k < seq.length) (ek : pt seq k = pt seq 0 + X.length)
    (h1 : Pre.length < pt seq 0)
    (hend : ∀ (c : ℕ) (w : List α), OccAt C θ A c w → c ≤ pt seq 0 + 2 * X.length →
      c + X.length + w.length < Pre.length + N * X.length)
    (hlast : pt seq 0 + 3 * X.length ≤ pt seq (seq.length - 1)) :
    ∀ d, d ≤ 2 * k → k + d < seq.length ∧ pt seq (k + d) = pt seq d + X.length := by
  have hs : seq.Pairwise (· < ·) := (TState.ofWord_sorted hC H).sublist hsub.sublist
  suffices hQ : ∀ d, d ≤ 2 * k → ∀ d', d' ≤ d →
      k + d' < seq.length ∧ pt seq (k + d') = pt seq d' + X.length from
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
    have hd1 : d + 1 < seq.length := by omega
    have hpos : pt seq (d + 1) ≤ pt seq 0 + 2 * X.length := by
      by_cases hdk : d + 1 ≤ k
      · have := pt_le hs hdk hkl
        omega
      · obtain ⟨h2k, hp2k⟩ := IH k (by omega)
        have := pt_le hs (show d + 1 ≤ k + k by omega) h2k
        omega
    have h0d : pt seq 0 ≤ pt seq d := pt_le hs (Nat.zero_le d) (by omega)
    obtain ⟨w, ow⟩ := OccAt.of_label hC H (hsub.subset (pt_mem hd1))
    obtain ⟨hl, hp⟩ := shift_succ hC H hθ hsub hA hXl (a := d) (b := k + d) hd1 hkd hpkd.symm ow
      (by omega) (hend _ _ ow hpos) (by omega)
    rw [show k + (d + 1) = k + d + 1 by omega]
    exact ⟨hl, hp⟩

theorem orbit_label (hC : C.Axioms) (H : C.WordHyp θ A) {lam m : ℕ → ℕ}
    (hm : ∀ p, m p = 1 ∨ m p = 2) (h21 : lam 2 ≤ lam 1)
    (hlam : C.n + (6 * C.S + 4 * C.τ + 6) ≤ lam 2 + 2)
    (hgap : lam 2 + 2 * (C.S + C.τ + 1) ≤ lam 1)
    {kind : Bool} {σ : List ℕ} (hc : (TState.ofWord C θ A).Cand C lam m kind seq σ)
    (hSτ : C.S ≤ C.τ) {Post : List α} (hA : A = Pre ++ (List.replicate N X).flatten ++ Post)
    {k : ℕ} (hper : ∀ d, d ≤ 2 * k → k + d < seq.length ∧ pt seq (k + d) = pt seq d + X.length)
    (h1 : Pre.length < pt seq 0)
    (hend : ∀ (c : ℕ) (w : List α), OccAt C θ A c w → c ≤ pt seq 0 + 2 * X.length →
      c + X.length + w.length < Pre.length + N * X.length)
    {j : ℕ} (hj : 1 ≤ j) (hjk : j + 3 ≤ 2 * k) : m (j + 1) = m (k + (j + 1)) := by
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
  have hp2 : ∀ j', j' ≤ j + 2 → pt seq j' ≤ pt seq 0 + 2 * X.length := by
    intro j' hj'
    have := pt_le hs (show j' ≤ k + k by omega) hkk
    omega
  have hp0 : ∀ j', j' < seq.length → pt seq 0 ≤ pt seq j' :=
    fun j' hj' => pt_le hs (Nat.zero_le j') hj'
  obtain ⟨w0, ow0⟩ := OccAt.of_label hC H (hsub.subset (pt_mem (show j < seq.length by omega)))
  obtain ⟨w1, ow1⟩ := OccAt.of_label hC H (hsub.subset (pt_mem (show j + 1 < seq.length by omega)))
  obtain ⟨w2, ow2⟩ := OccAt.of_label hC H (hsub.subset (pt_mem (show j + 2 < seq.length by omega)))
  have q0 := hend _ _ ow0 (hp2 j (by omega))
  have q1 := hend _ _ ow1 (hp2 (j + 1) (by omega))
  have q2 := hend _ _ ow2 (hp2 (j + 2) le_rfl)
  have r0 := hp0 j (by omega)
  have r1 := hp0 (j + 1) (by omega)
  have r2 := hp0 (j + 2) (by omega)
  have ow0' : OccAt C θ A (pt seq j + X.length) w0 :=
    ow0.shift hA (by omega) (by omega) (by omega) q0 (Nat.add_mod_right _ _)
  have ow1' : OccAt C θ A (pt seq (j + 1) + X.length) w1 :=
    ow1.shift hA (by omega) (by omega) (by omega) q1 (Nat.add_mod_right _ _)
  have ow2' : OccAt C θ A (pt seq (j + 2) + X.length) w2 :=
    ow2.shift hA (by omega) (by omega) (by omega) q2 (Nat.add_mod_right _ _)
  have ch0 : pt seq j ∈ σ ↔ pt seq (k + j) ∈ σ :=
    choice_eq hC H hm h21 hlam hc (p := j) (q := k + j) hj (by omega) (by omega) (by omega) ow0
      (by rw [e0]; exact ow0')
  have ch1 : pt seq (j + 1) ∈ σ ↔ pt seq (k + (j + 1)) ∈ σ :=
    choice_eq hC H hm h21 hlam hc (p := j + 1) (q := k + (j + 1)) (by omega) (by omega)
      (by omega) (by omega) ow1 (by rw [e1]; exact ow1')
  have ch2 : pt seq (j + 2) ∈ σ ↔ pt seq (k + (j + 2)) ∈ σ :=
    choice_eq hC H hm h21 hlam hc (p := j + 2) (q := k + (j + 2)) (by omega) (by omega)
      (by omega) (by omega) ow2 (by rw [e2]; exact ow2')
  have s1 := succ_cand hC H hc (j := j) (by omega)
  have s2 := succ_cand hC H hc (j := j + 1) (by omega)
  rw [show j + 1 + 1 = j + 2 by omega] at s2
  have s3 := succ_cand hC H hc (j := k + j) (by omega)
  rw [show k + j + 1 = k + (j + 1) by omega, e0, e1] at s3
  have s4 := succ_cand hC H hc (j := k + (j + 1)) (by omega)
  rw [show k + (j + 1) + 1 = k + (j + 2) by omega, e1, e2] at s4
  rw [e0] at ch0
  rw [e1] at ch1
  rw [e2] at ch2
  exact label_eq_side hC H hm hgap hc (p := j + 1) (q := k + (j + 1)) (by omega) (by omega)
    (by omega) (by omega) ow1 (by rw [e1]; exact ow1') (fun z z' B B' hz hz' =>
      sideShift_holds hC H hSτ ⟨Post, hA⟩ σ nσ hσl (pt seq j) (pt seq (j + 1)) (pt seq (j + 2))
        w0 w1 w2 s1 s2 s3 s4 ow0 ow1 ow2 ow0' ow1' ow2' (by omega) q2 ch0 ch1 ch2 z z' B B' hz
        (by rw [← e1]; exact hz'))

end Generic

section CoverBad3

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

def Cover3Bad (W Y u : Wd m) (p : ℕ) : Prop :=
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
    pt seq 0 < p

theorem cover3_bad (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) (hn : 36 * τ + 16 ≤ n)
    {W Y u : Wd m} {p K : ℕ} (h : Cover T W Y u p K) (hK : 3 ≤ K) : Cover3Bad T W Y u p := by
  obtain ⟨Pre, Post, Nw, kind, seq, σ, hW, hprim, hnr, hPre, hend, hocc, H, hc, h0, hlast,
    hfree⟩ := cover_mono T (K' := 3) hK h
  refine ⟨Pre, Post, Nw, kind, seq, σ, hW, hprim, hnr, hPre, hend, hocc, H, hc, h0, hlast, hfree,
    ?_⟩
  by_contra hcon
  have hp0 : pt seq 0 = p := by omega
  clear hcon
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
  have hv := mSeq_first
  obtain ⟨i1, hi1, hpi1⟩ := hmem 1 (by norm_num)
  rw [Nat.one_mul] at hpi1
  have hi1pos : 0 < i1 := lt_of_pt_lt hsq (by omega) (by rw [hpi1]; omega)
  have hpt1le : pt seq 1 ≤ p + Y.length := by
    have := pt_le hsq (show 1 ≤ i1 by omega) hi1
    omega
  rcases Nat.lt_or_ge (pt seq 1) (p + Y.length) with hlt1 | hge1
  ·
    have hk2 : 1 < i1 := lt_of_pt_lt hsq (by omega) (by rw [hpi1]; omega)
    have hendW : ∀ (c : ℕ) (w : Wd m), OccAt (RankR.ctxR T) (5 * τ + 3) W c w →
        c ≤ pt seq 0 + 2 * Y.length → c + Y.length + w.length < Pre.length + Nw * Y.length := by
      intro c w ow hc2
      obtain ⟨P₁, S₁, hl₁, hP₁⟩ := ow
      obtain ⟨P₂, S₂, hl₂, hP₂⟩ := hocc 2 (by norm_num)
      have := end_mono hl₁ hl₂ (by omega)
      omega
    have hper := period_start hC H hθ hcons hA hYl (k := i1) hi1pos hi1 (by omega) (by omega)
      hendW (by omega)
    rcases (show i1 = 2 ∨ i1 = 3 ∨ 4 ≤ i1 by omega) with e | e | e
    · subst e
      have := orbit_label hC H hm h21 hlam hgap hc hSτ hA hper (by omega) hendW (j := 1) le_rfl
        (by omega)
      exact CovWider.mSeq_24 (by simpa using this)
    · subst e
      have := orbit_label hC H hm h21 hlam hgap hc hSτ hA hper (by omega) hendW (j := 2)
        (by omega) (by omega)
      have e3 : RankR.mSeq 3 = 1 := hv.2.2.2.1
      have e6 : RankR.mSeq 6 = 2 := hv.2.2.2.2.2.2.1
      have h36 : RankR.mSeq 3 = RankR.mSeq 6 := by simpa using this
      omega
    · apply hbbb 2 i1 (by omega)
      intro j' hj'
      have := orbit_label hC H hm h21 hlam hgap hc hSτ hA hper (by omega) hendW (j := 1 + j')
        (by omega) (by omega)
      rw [show 1 + j' + 1 = 2 + j' by omega, show i1 + (2 + j') = 2 + j' + i1 by omega] at this
      exact this
  have hpt1 : pt seq 1 = p + Y.length := by omega
  obtain ⟨i2, hi2, hpi2⟩ := hmem 2 (by norm_num)
  have o2' : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq (0 + 1) + Y.length) u := by
    rw [Nat.zero_add, hpt1, show p + Y.length + Y.length = p + 2 * Y.length by omega]
    exact hocc 2 (by norm_num)
  obtain ⟨hl2, hpt2⟩ := next_shift hC H hθ hcons hA (j := 0) (u := u) (by omega)
    (by simp only [Nat.zero_add]; omega)
    ⟨i2, hi2, by simp only [Nat.zero_add]; omega⟩ o2' (by omega)
    (by simp only [Nat.zero_add]; omega)
  simp only [Nat.zero_add] at hl2 hpt2
  obtain ⟨i3, hi3, hpi3⟩ := hmem 3 le_rfl
  have o3' : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq (1 + 1) + Y.length) u := by
    rw [hpt2, hpt1, show p + Y.length + Y.length + Y.length = p + 3 * Y.length by omega]
    exact hocc 3 le_rfl
  have f1 : pt seq 1 + Y.length = pt seq (1 + 1) := by rw [hpt2]
  have f2 : pt seq i3 = pt seq (1 + 1) + Y.length := by rw [hpt2]; omega
  have f3 : pt seq (1 + 1) + Y.length + u.length < Pre.length + Nw * Y.length := by
    rw [hpt2]; omega
  obtain ⟨hl3, hpt3⟩ := next_shift hC H hθ hcons hA (j := 1) (u := u) (by omega)
    f1 ⟨i3, hi3, f2⟩ o3' (by omega) f3
  have e3 : pt seq 3 = p + 3 * Y.length := by
    have : pt seq 3 = pt seq 2 + Y.length := hpt3
    omega
  have e2 : pt seq 2 = p + 2 * Y.length := by omega
  exact run4_start hC H hm h21 hlam hgap hc hSτ hA (u := u) hv.2.1 hv.2.2.1 (by omega)
    (by omega) (by omega) (by omega)
    (by rw [hp0]; simpa using hocc 0 (by norm_num))
    (by rw [hpt1]; simpa using hocc 1 (by norm_num))
    (by rw [e2]; exact hocc 2 (by norm_num))
    (by rw [e3]; exact hocc 3 le_rfl) (by omega) (by omega)

end CoverBad3

end BurnsideOdd.Cnt4
