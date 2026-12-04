import BurnsideOdd.Cnt4C

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.Cnt3

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp Sh719 RunCls

theorem lt_length_of_pt_pos {l : List ℕ} {i : ℕ} (h : 0 < pt l i) : i < l.length := by
  by_contra hc
  have e : pt l i = 0 := by
    simp only [pt, List.getElem?_eq_none (show l.length ≤ i by omega), Option.getD_none]
  omega

section Labels

theorem mSeq_eq_succ_odd {i : ℕ} (h : RankR.mSeq i = RankR.mSeq (i + 1)) : i % 2 = 1 := by
  by_contra hi
  obtain ⟨j, rfl⟩ : ∃ j, i = 2 * j := ⟨i / 2, by omega⟩
  have e1 : tm (2 * j + 2) = tm (j + 1) := by
    rw [show 2 * j + 2 = 2 * (j + 1) by ring]; exact tm_two_mul _
  have e2 : tm (2 * j + 1 + 2) = !tm (j + 1) := by
    rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by ring]; exact tm_two_mul_add_one _
  change BurnsideOdd.m (2 * j) = BurnsideOdd.m (2 * j + 1) at h
  unfold BurnsideOdd.m at h
  rw [e1, e2] at h
  cases ht : tm (j + 1) <;> simp [ht] at h

end Labels

section Generic

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {A : List α} {seq : List ℕ} {Pre X : List α}
  {N : ℕ}

theorem choice_next2 (hC : C.Axioms) (H : C.WordHyp θ A) {lam m : ℕ → ℕ}
    {kind : Bool} {σ : List ℕ} (hc : (TState.ofWord C θ A).Cand C lam m kind seq σ)
    (hSτ : C.S ≤ C.τ) {Post : List α} (hA : A = Pre ++ (List.replicate N X).flatten ++ Post)
    {i₀ i₁ i₂ j₀ j₁ j₂ : ℕ} {w₀ w₁ w₂ : List α} (h01 : i₁ = i₀ + 1) (h12 : i₂ = i₁ + 1)
    (g01 : j₁ = j₀ + 1) (g12 : j₂ = j₁ + 1) (hij : i₀ < j₀) (hlen : j₂ < seq.length)
    (e0 : pt seq j₀ = pt seq i₀ + X.length) (e1 : pt seq j₁ = pt seq i₁ + X.length)
    (e2 : pt seq j₂ = pt seq i₂ + X.length)
    (o0 : OccAt C θ A (pt seq i₀) w₀) (o1 : OccAt C θ A (pt seq i₁) w₁)
    (o2 : OccAt C θ A (pt seq i₂) w₂) (o0' : OccAt C θ A (pt seq j₀) w₀)
    (o1' : OccAt C θ A (pt seq j₁) w₁) (o2' : OccAt C θ A (pt seq j₂) w₂)
    (h1 : Pre.length < pt seq i₀)
    (hhi : pt seq i₂ + X.length + w₂.length < Pre.length + N * X.length)
    (c0 : pt seq i₀ ∈ σ ↔ pt seq j₀ ∈ σ) (c1 : pt seq i₁ ∈ σ ↔ pt seq j₁ ∈ σ) :
    (pt seq i₂ ∈ σ ↔ pt seq j₂ ∈ σ) := by
  subst h01 h12 g01 g12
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
  have nσ := hcc.nodup
  have l01 := pt_lt hs (show i₀ < i₀ + 1 by omega) (by omega)
  have l12 := pt_lt hs (show i₀ + 1 < i₀ + 1 + 1 by omega) (by omega)
  have l01' := pt_lt hs (show j₀ < j₀ + 1 by omega) (by omega)
  have l12' := pt_lt hs (show j₀ + 1 < j₀ + 1 + 1 by omega) hlen
  have n02 : pt seq i₀ ≠ pt seq (i₀ + 1 + 1) := by omega
  have n12 : pt seq (i₀ + 1) ≠ pt seq (i₀ + 1 + 1) := by omega
  have n02' : pt seq j₀ ≠ pt seq (j₀ + 1 + 1) := by omega
  have n12' : pt seq (j₀ + 1) ≠ pt seq (j₀ + 1 + 1) := by omega
  have lab2 := o2.mem_labels hC H
  have lab2' := o2'.mem_labels hC H
  by_contra h23
  obtain ⟨za, Ba, hza, hza2⟩ := hc.c2 (i₀ + 1) (pt seq (i₀ + 1)) (by omega) (by omega)
    (get_pt (by omega))
  obtain ⟨zb, Bb, hzb, hzb4⟩ := hcc.c4 (i₀ + 1 + 1) (pt seq (i₀ + 1 + 1)) (pt seq (i₀ + 1))
    (by omega) (get_pt (by omega))
    (by rw [show i₀ + 1 + 1 - 1 = i₀ + 1 by omega]; exact get_pt (by omega))
  rw [show i₀ + 1 + 1 - 1 = i₀ + 1 by omega] at hzb4
  obtain ⟨zc, Bc, hzc, hzc2⟩ := hc.c2 (j₀ + 1) (pt seq (j₀ + 1)) (by omega) (by omega)
    (get_pt (by omega))
  obtain ⟨zd, Bd, hzd, hzd4⟩ := hcc.c4 (j₀ + 1 + 1) (pt seq (j₀ + 1 + 1)) (pt seq (j₀ + 1))
    (by omega) (get_pt hlen)
    (by rw [show j₀ + 1 + 1 - 1 = j₀ + 1 by omega]; exact get_pt (by omega))
  rw [show j₀ + 1 + 1 - 1 = j₀ + 1 by omega] at hzd4
  obtain ⟨P1, x1, k1, y1, S1, b1, -, hoc1, -, -, -⟩ := o1.state hC H
  obtain ⟨P2, x2, k2, y2, S2, b2, -, hoc2, -, -, -⟩ := o1'.state hC H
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
  have s0 := succ_cand hC H hc (j := i₀) (by omega)
  have s1 := succ_cand hC H hc (j := i₀ + 1) (by omega)
  have s0' := succ_cand hC H hc (j := j₀) (by omega)
  have s1' := succ_cand hC H hc (j := j₀ + 1) (by omega)
  rw [e0, e1] at s0'
  rw [e1, e2] at s1'
  have SS := sideShift2_holds (Pre := Pre) (X := X) (N := N) hC H hSτ
  have t1 : za.length = zd.length :=
    SS ⟨Post, hA⟩ σ (toggle (pt seq (j₀ + 1 + 1)) σ) nσ (toggle_nodup nσ) hσl (tl σ _ hσl lab2')
      (pt seq i₀) (pt seq (i₀ + 1)) (pt seq (i₀ + 1 + 1)) w₀ w₁ w₂ s0 s1 s0' s1' o0 o1 o2
      (by rw [← e0]; exact o0') (by rw [← e1]; exact o1') (by rw [← e2]; exact o2') h1 hhi
      (by rw [← e0, mem_toggle_of_ne n02']; exact c0)
      (by rw [← e1, mem_toggle_of_ne n12']; exact c1)
      (by rw [← e2, mem_toggle_self nσ]; tauto) za zd Ba Bd hza (by rw [← e1]; exact hzd)
  have t2 : zb.length = zc.length :=
    SS ⟨Post, hA⟩ (toggle (pt seq (i₀ + 1 + 1)) σ) σ (toggle_nodup nσ) nσ (tl σ _ hσl lab2) hσl
      (pt seq i₀) (pt seq (i₀ + 1)) (pt seq (i₀ + 1 + 1)) w₀ w₁ w₂ s0 s1 s0' s1' o0 o1 o2
      (by rw [← e0]; exact o0') (by rw [← e1]; exact o1') (by rw [← e2]; exact o2') h1 hhi
      (by rw [← e0, mem_toggle_of_ne n02]; exact c0)
      (by rw [← e1, mem_toggle_of_ne n12]; exact c1)
      (by rw [← e2, mem_toggle_self nσ]; tauto) zb zc Bb Bc hzb (by rw [← e1]; exact hzc)
  omega

end Generic

section Late

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

def Cover3LateA (W Y u : Wd m) (p : ℕ) : Prop :=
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
    ∃ r, r + 4 < seq.length ∧ pt seq (r + 1) = p ∧ pt seq (r + 2) = p + Y.length ∧
      pt seq (r + 3) = p + 2 * Y.length ∧ pt seq (r + 4) = p + 3 * Y.length ∧
      p ≤ Pre.length + Y.length ∧ pt seq r ≤ Pre.length ∧
      RankR.mSeq (r + 2) = RankR.mSeq (r + 3) ∧ r % 2 = 1

set_option maxHeartbeats 4000000 in
theorem late_a (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) (hn : 36 * τ + 16 ≤ n)
    {W Y u : Wd m} {p : ℕ} (h : Cnt4.Cover3Late T W Y u p) : Cover3LateA T W Y u p := by
  obtain ⟨Pre, Post, Nw, kind, seq, σ, hW, hprim, hnr, hPre, hend, hocc, H, hc, h0, hlast,
    hfree, r, hr1, hpq, hpY, hrP, hsh⟩ := h
  obtain ⟨hC, -, hSτ⟩ := RankR.hyps T hn1 hτ hτn
  obtain ⟨hm, h21, hlam, hgap, hbbb⟩ := params T hn
  have hYl := hprim.length_pos
  have hs := TState.ofWord_sorted hC H
  have hcons := hc.common.consecutive
  have hsq : seq.Pairwise (· < ·) := hs.sublist hcons.sublist
  have hθ : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3 := by
    show τ + 1 ≤ 5 * τ + 3
    omega
  have hA : W = Pre ++ (List.replicate Nw Y).flatten ++ Post := hW
  have hmem : ∀ s, s ≤ 3 → ∃ i, i < seq.length ∧ pt seq i = p + s * Y.length := by
    intro s hs3
    have : s * Y.length ≤ 3 * Y.length := Nat.mul_le_mul_right _ hs3
    exact exists_pt_of_between hcons hs (by omega) (occAt_mem hC H (hocc s hs3)) (by omega)
      (by omega)
  have hendW : ∀ (c : ℕ) (w : Wd m), OccAt (RankR.ctxR T) (5 * τ + 3) W c w →
      c ≤ p + 2 * Y.length → c + Y.length + w.length < Pre.length + Nw * Y.length := by
    intro c w ow hc2
    obtain ⟨P₁, S₁, hl₁, hP₁⟩ := ow
    obtain ⟨P₂, S₂, hl₂, hP₂⟩ := hocc 2 (by norm_num)
    have := end_mono hl₁ hl₂ (by omega)
    omega
  rcases hsh with ⟨hpt2, hmeq⟩ | ⟨hp3, m24, m35⟩
  ·
    have hr2 : r + 2 < seq.length := lt_length_of_pt_pos (by omega)
    obtain ⟨i2, hi2, hpi2⟩ := hmem 2 (by norm_num)
    obtain ⟨i3, hi3, hpi3⟩ := hmem 3 le_rfl
    have n1 := Cnt4.next_shift hC H hθ hcons hA (j := r + 1) (u := u) (by omega)
      (by rw [show r + 1 + 1 = r + 2 by omega, hpt2, hpq])
      ⟨i2, hi2, by rw [show r + 1 + 1 = r + 2 by omega, hpt2]; omega⟩
      (by rw [show r + 1 + 1 = r + 2 by omega, hpt2,
        show p + Y.length + Y.length = p + 2 * Y.length by omega]; exact hocc 2 (by norm_num))
      (by omega) (by rw [show r + 1 + 1 = r + 2 by omega, hpt2]; omega)
    rw [show r + 1 + 2 = r + 3 by omega, show r + 1 + 1 = r + 2 by omega] at n1
    obtain ⟨hl3, hpt3⟩ := n1
    have n2 := Cnt4.next_shift hC H hθ hcons hA (j := r + 2) (u := u) (by omega)
      (by rw [show r + 2 + 1 = r + 3 by omega, hpt3])
      ⟨i3, hi3, by rw [show r + 2 + 1 = r + 3 by omega, hpt3, hpt2]; omega⟩
      (by rw [show r + 2 + 1 = r + 3 by omega, hpt3, hpt2,
        show p + Y.length + Y.length + Y.length = p + 3 * Y.length by omega]; exact hocc 3 le_rfl)
      (by omega) (by rw [show r + 2 + 1 = r + 3 by omega, hpt3, hpt2]; omega)
    rw [show r + 2 + 2 = r + 4 by omega, show r + 2 + 1 = r + 3 by omega] at n2
    obtain ⟨hl4, hpt4⟩ := n2
    have hodd : (r + 2) % 2 = 1 :=
      mSeq_eq_succ_odd (i := r + 2) (by rw [show r + 2 + 1 = r + 3 by omega]; exact hmeq)
    exact ⟨Pre, Post, Nw, kind, seq, σ, hW, hprim, hnr, hPre, hend, hocc, H, hc, h0, hlast, hfree,
      r, hl4, hpq, hpt2, by rw [hpt3, hpt2]; omega, by rw [hpt4, hpt3, hpt2]; omega, hpY, hrP,
      hmeq, by omega⟩
  ·
    exfalso
    have hr3 : r + 3 < seq.length := lt_length_of_pt_pos (by omega)
    have hper := Cnt4.period_from hC H hθ hcons hA hYl (q := r + 1) (k := 2) (by norm_num)
      (by omega) (by rw [show r + 1 + 2 = r + 3 by omega, hp3, hpq]) (by omega)
      (fun c w ow hc2 => hendW c w ow (by omega)) (by omega)
    have e5 : pt seq (r + 5) = p + 2 * Y.length := by
      have := (hper 2 (by norm_num)).2
      rw [show r + 1 + 2 + 2 = r + 5 by omega, show r + 1 + 2 = r + 3 by omega, hp3] at this
      omega
    have e6 : pt seq (r + 6) = pt seq (r + 4) + Y.length := by
      have := (hper 3 (by norm_num)).2
      rwa [show r + 1 + 2 + 3 = r + 6 by omega, show r + 1 + 3 = r + 4 by omega] at this
    have e7 : pt seq (r + 7) = p + 3 * Y.length := by
      have := (hper 4 (by norm_num)).2
      rw [show r + 1 + 2 + 4 = r + 7 by omega, show r + 1 + 4 = r + 5 by omega, e5] at this
      omega
    have l7 : r + 7 < seq.length := by have := (hper 4 (by norm_num)).1; omega
    have o3 : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq (r + 3)) u := by
      rw [hp3, show p + Y.length = p + 1 * Y.length by omega]; exact hocc 1 (by norm_num)
    have o5 : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq (r + 5)) u := by
      rw [e5]; exact hocc 2 (by norm_num)
    have o7 : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq (r + 7)) u := by
      rw [e7]; exact hocc 3 le_rfl
    obtain ⟨w4, o4⟩ := OccAt.of_label hC H
      (hcons.subset (pt_mem (show r + 4 < seq.length by omega)))
    have l34 := pt_lt hsq (show r + 3 < r + 4 by omega) (by omega)
    have l45 := pt_lt hsq (show r + 4 < r + 5 by omega) (by omega)
    have q4 := hendW _ _ o4 (by omega)
    have o6 : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq (r + 6)) w4 := by
      rw [e6]
      exact o4.shift hA (by omega) (by omega) (by omega) q4 (Nat.add_mod_right _ _)
    have ch35 : pt seq (r + 3) ∈ σ ↔ pt seq (r + 5) ∈ σ :=
      choice_eq hC H hm h21 hlam hc (p := r + 3) (q := r + 5) (by omega) (by omega) (by omega)
        (by omega) o3 o5
    have ch46 : pt seq (r + 4) ∈ σ ↔ pt seq (r + 6) ∈ σ :=
      choice_eq hC H hm h21 hlam hc (p := r + 4) (q := r + 6) (by omega) (by omega) (by omega)
        (by omega) o4 o6
    have e5' : pt seq (r + 5) = pt seq (r + 3) + Y.length := by rw [e5, hp3]; omega
    have e7' : pt seq (r + 7) = pt seq (r + 5) + Y.length := by rw [e7, e5]; omega
    have ch57 : pt seq (r + 5) ∈ σ ↔ pt seq (r + 7) ∈ σ :=
      choice_next2 hC H hc hSτ hA (i₀ := r + 3) (i₁ := r + 4) (i₂ := r + 5) (j₀ := r + 5)
        (j₁ := r + 6) (j₂ := r + 7) (by omega) (by omega) (by omega) (by omega) (by omega) l7
        e5' e6 e7' o3 o4 o5 o5 o6 o7 (by omega) (by rw [e5]; omega) ch35 ch46
    have s3 := succ_cand hC H hc (j := r + 3) (by omega)
    have s4 := succ_cand hC H hc (j := r + 4) (by omega)
    have s5 := succ_cand hC H hc (j := r + 5) (by omega)
    have s6 := succ_cand hC H hc (j := r + 6) (by omega)
    rw [show r + 3 + 1 = r + 4 by omega] at s3
    rw [show r + 4 + 1 = r + 5 by omega] at s4
    rw [show r + 5 + 1 = r + 6 by omega] at s5
    rw [show r + 6 + 1 = r + 7 by omega] at s6
    have m46 : RankR.mSeq (r + 4) = RankR.mSeq (r + 6) :=
      label_eq_side hC H hm hgap hc (p := r + 4) (q := r + 6) (by omega) (by omega) (by omega)
        (by omega) o4 o6 (fun z z' B B' hz hz' =>
          sideShift_holds (Pre := Pre) (X := Y) (N := Nw) hC H hSτ ⟨Post, hA⟩ σ hc.common.nodup
            (fun c hcσ => hcons.subset (hc.common.sub c hcσ))
            (pt seq (r + 3)) (pt seq (r + 4)) (pt seq (r + 5)) u w4 u s3 s4
            (by rw [← e5', ← e6]; exact s5) (by rw [← e6, ← e7']; exact s6)
            o3 o4 o5 (by rw [← e5']; exact o5) (by rw [← e6]; exact o6) (by rw [← e7']; exact o7)
            (by omega) (by rw [e5]; omega) (by rw [← e5']; exact ch35) (by rw [← e6]; exact ch46)
            (by rw [← e7']; exact ch57) z z' B B' hz (by rw [← e6]; exact hz'))
    apply hbbb (r + 2) 2 (by norm_num)
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [show r + 2 + 0 = r + 2 by omega, show r + 2 + 2 = r + 4 by omega]; exact m24
    · rw [show r + 2 + 1 = r + 3 by omega, show r + 3 + 2 = r + 5 by omega]; exact m35
    · rw [show r + 2 + 2 = r + 4 by omega, show r + 4 + 2 = r + 6 by omega]; exact m46

end Late

end BurnsideOdd.Cnt3
