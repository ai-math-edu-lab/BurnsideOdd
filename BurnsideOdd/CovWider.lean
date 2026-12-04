import BurnsideOdd.Cnt5

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.CovWider

open RankCtx Ind S71 S71b S71c S71d L510 GapMid

section Generic

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {A : List α} {seq : List ℕ} {Pre X : List α}
  {N : ℕ}

theorem four_shifts_m23 (hC : C.Axioms) (H : C.WordHyp θ A) {lam m : ℕ → ℕ}
    (hm : ∀ p, m p = 1 ∨ m p = 2) (h21 : lam 2 ≤ lam 1)
    (hlam : C.n + (6 * C.S + 4 * C.τ + 6) ≤ lam 2 + 2)
    (hgap : lam 2 + 2 * (C.S + C.τ + 1) ≤ lam 1)
    {kind : Bool} {σ : List ℕ} (hc : (TState.ofWord C θ A).Cand C lam m kind seq σ)
    (hSτ : C.S ≤ C.τ) {Post : List α} (hA : A = Pre ++ (List.replicate N X).flatten ++ Post)
    {q : ℕ} {u : List α} (hm23 : m (q + 2) ≠ m (q + 3)) (hlen : q + 4 < seq.length)
    (e1 : pt seq (q + 1) + X.length = pt seq (q + 2))
    (e2 : pt seq (q + 2) + X.length = pt seq (q + 3))
    (e3 : pt seq (q + 3) + X.length = pt seq (q + 4))
    (o1 : OccAt C θ A (pt seq (q + 1)) u)
    (o2 : OccAt C θ A (pt seq (q + 2)) u) (o3 : OccAt C θ A (pt seq (q + 3)) u)
    (o4 : OccAt C θ A (pt seq (q + 4)) u) (h1 : Pre.length < pt seq (q + 1))
    (hhi4 : pt seq (q + 4) + u.length < Pre.length + N * X.length) : False := by
  have hcc := hc.common
  have hs : seq.Pairwise (· < ·) := (TState.ofWord_sorted hC H).sublist hcc.consecutive.sublist
  have hσl : ∀ c ∈ σ, c ∈ (TState.ofWord C θ A).labels :=
    fun c hcσ => hcc.consecutive.subset (hcc.sub c hcσ)
  have tl : ∀ c, c ∈ (TState.ofWord C θ A).labels →
      ∀ x ∈ toggle c σ, x ∈ (TState.ofWord C θ A).labels := by
    intro c hcl x hx
    by_cases e : x = c
    · rw [e]; exact hcl
    · exact hσl x ((mem_toggle_of_ne e).mp hx)
  have l12 := pt_lt hs (show q + 1 < q + 2 by omega) (by omega)
  have l23 := pt_lt hs (show q + 2 < q + 3 by omega) (by omega)
  have l34 := pt_lt hs (show q + 3 < q + 4 by omega) hlen
  have ch1 : pt seq (q + 1) ∈ σ ↔ pt seq (q + 2) ∈ σ :=
    choice_eq hC H hm h21 hlam hc (p := q + 1) (q := q + 2) (by omega) (by omega) (by omega)
      (by omega) o1 o2
  have ch2 : pt seq (q + 2) ∈ σ ↔ pt seq (q + 3) ∈ σ :=
    choice_eq hC H hm h21 hlam hc (p := q + 2) (q := q + 3) (by omega) (by omega) (by omega)
      (by omega) o2 o3
  by_cases ch3 : (pt seq (q + 3) ∈ σ ↔ pt seq (q + 4) ∈ σ)
  swap
  ·
    have g2 : seq[q + 3 - 1]? = some (pt seq (q + 2)) := by
      rw [show q + 3 - 1 = q + 2 by omega]; exact get_pt (by omega)
    have g3' : seq[q + 4 - 1]? = some (pt seq (q + 3)) := by
      rw [show q + 4 - 1 = q + 3 by omega]; exact get_pt (by omega)
    obtain ⟨z, B, hz, hzl⟩ := hcc.c4 (q + 3) (pt seq (q + 3)) (pt seq (q + 2)) (by omega)
      (get_pt (by omega)) g2
    obtain ⟨z', B', hz', hz'l⟩ := hcc.c4 (q + 4) (pt seq (q + 4)) (pt seq (q + 3)) (by omega)
      (get_pt hlen) g3'
    rw [show q + 3 - 1 = q + 2 by omega] at hzl
    rw [show q + 4 - 1 = q + 3 by omega] at hz'l
    obtain ⟨w2, B2, hw2, hw2l⟩ := hc.c2 (q + 2) (pt seq (q + 2)) (by omega) (by omega)
      (get_pt (by omega))
    obtain ⟨w3, B3, hw3, hw3l⟩ := hc.c2 (q + 3) (pt seq (q + 3)) (by omega) (by omega)
      (get_pt (by omega))
    obtain ⟨P2, x2, k2, y2, S2, b2, hu2, hoc2, hb2, hfb2, hl2⟩ := o2.state hC H
    obtain ⟨P3, x3, k3, y3, S3, b3, hu3, hoc3, hb3, hfb3, -⟩ := o3.state hC H
    have hbl : b3.length = b2.length := hC.root_length_eq hb2 hb3 hfb2 hfb3 hl2
    have eB : B = b2.length := side_B hC H (toggle_nodup hcc.nodup) hoc2 hz
    have eB' : B' = b2.length := by rw [side_B hC H (toggle_nodup hcc.nodup) hoc3 hz', hbl]
    have eB2 : B2 = b2.length := side_B hC H hcc.nodup hoc2 hw2
    have eB3 : B3 = b2.length := by rw [side_B hC H hcc.nodup hoc3 hw3, hbl]
    have hneUpper : pt seq (q + 1) ≠ pt seq (q + 3) := by omega
    have hne23 : pt seq (q + 2) ≠ pt seq (q + 3) := by omega
    have hne24 : pt seq (q + 2) ≠ pt seq (q + 4) := by omega
    have hne34 : pt seq (q + 3) ≠ pt seq (q + 4) := by omega
    have lab3 := o3.mem_labels hC H
    have lab4 := o4.mem_labels hC H
    have hzw3 : z.length = w3.length :=
      shift_side_eq hC H hSτ hc hA (i₀ := q + 1) (i₁ := q + 2) (i₂ := q + 3) (i₃ := q + 4) rfl rfl
        rfl hlen e1 e2 e3 o1 o2 o3 o4 h1 hhi4 (toggle_nodup hcc.nodup) hcc.nodup
        (tl _ lab3) hσl (by rw [mem_toggle_of_ne hneUpper]; exact ch1)
        (by rw [mem_toggle_of_ne hne23]; exact ch2)
        (by rw [mem_toggle_self hcc.nodup]; tauto) hz hw3
    have hw2z' : w2.length = z'.length :=
      shift_side_eq hC H hSτ hc hA (i₀ := q + 1) (i₁ := q + 2) (i₂ := q + 3) (i₃ := q + 4) rfl rfl
        rfl hlen e1 e2 e3 o1 o2 o3 o4 h1 hhi4 hcc.nodup (toggle_nodup hcc.nodup)
        hσl (tl _ lab4) (by rw [mem_toggle_of_ne hne24]; exact ch1)
        (by rw [mem_toggle_of_ne hne34]; exact ch2)
        (by rw [mem_toggle_self hcc.nodup]; tauto) hw2 hz'
    rw [eB] at hzl
    rw [eB'] at hz'l
    rw [eB2] at hw2l
    rw [eB3] at hw3l
    omega
  exact hm23 (label_eq_side hC H hm hgap hc (p := q + 2) (q := q + 3) (by omega) (by omega)
    (by omega) (by omega) o2 o3 (fun z z' B B' hz hz' =>
      shift_side_eq hC H hSτ hc hA (i₀ := q + 1) (i₁ := q + 2) (i₂ := q + 3) (i₃ := q + 4) rfl
        rfl rfl hlen e1 e2 e3 o1 o2 o3 o4 h1 hhi4 hcc.nodup hcc.nodup hσl hσl ch1 ch2
        ch3 hz hz'))

theorem two_orbit_m24 (hC : C.Axioms) (H : C.WordHyp θ A) {lam m : ℕ → ℕ}
    (hm : ∀ p, m p = 1 ∨ m p = 2) (h21 : lam 2 ≤ lam 1)
    (hlam : C.n + (6 * C.S + 4 * C.τ + 6) ≤ lam 2 + 2)
    (hgap : lam 2 + 2 * (C.S + C.τ + 1) ≤ lam 1)
    {kind : Bool} {σ : List ℕ} (hc : (TState.ofWord C θ A).Cand C lam m kind seq σ)
    (hSτ : C.S ≤ C.τ) {Post : List α} (hA : A = Pre ++ (List.replicate N X).flatten ++ Post)
    {u : List α} (hm24 : m 2 ≠ m 4) (hlen : 6 < seq.length)
    (e3 : pt seq 1 + X.length = pt seq 3) (e4 : pt seq 2 + X.length = pt seq 4)
    (e5 : pt seq 3 + X.length = pt seq 5) (e6 : pt seq 4 + X.length = pt seq 6)
    (o2 : OccAt C θ A (pt seq 2) u) (o4 : OccAt C θ A (pt seq 4) u)
    (h1 : Pre.length < pt seq 1)
    (hhi : pt seq 6 + u.length < Pre.length + N * X.length) : False := by
  have hcc := hc.common
  have hs : seq.Pairwise (· < ·) := (TState.ofWord_sorted hC H).sublist hcc.consecutive.sublist
  have hσl : ∀ c ∈ σ, c ∈ (TState.ofWord C θ A).labels :=
    fun c hcσ => hcc.consecutive.subset (hcc.sub c hcσ)
  have hθ : C.τ + 1 ≤ θ := by have := θ_ge H; omega
  have l12 := pt_lt hs (show 1 < 2 by omega) (by omega)
  obtain ⟨u', o1⟩ := OccAt.of_label hC H (hcc.consecutive.subset (pt_mem (l := seq) (i := 1)
    (by omega)))
  have hend1 := OccAt.lt_end hC hθ o1 o2 l12
  have o3 : OccAt C θ A (pt seq 3) u' :=
    o1.shift hA h1 (by omega) (by omega) (by omega) (by rw [← e3, Nat.add_mod_right])
  have o5 : OccAt C θ A (pt seq 5) u' :=
    o1.shift hA h1 (by omega) (by omega) (by omega)
      (by rw [← e5, ← e3, Nat.add_mod_right, Nat.add_mod_right])
  have chUpper : pt seq 1 ∈ σ ↔ pt seq 3 ∈ σ :=
    choice_eq hC H hm h21 hlam hc (p := 1) (q := 3) (by omega) (by omega) (by omega)
      (by omega) o1 o3
  have ch24 : pt seq 2 ∈ σ ↔ pt seq 4 ∈ σ :=
    choice_eq hC H hm h21 hlam hc (p := 2) (q := 4) (by omega) (by omega) (by omega)
      (by omega) o2 o4
  have ch35 : pt seq 3 ∈ σ ↔ pt seq 5 ∈ σ :=
    choice_eq hC H hm h21 hlam hc (p := 3) (q := 5) (by omega) (by omega) (by omega)
      (by omega) o3 o5
  have s1 := succ_cand hC H hc (j := 1) (by omega)
  have s2 := succ_cand hC H hc (j := 2) (by omega)
  have s3 := succ_cand hC H hc (j := 3) (by omega)
  have s4 := succ_cand hC H hc (j := 4) (by omega)
  exact hm24 (label_eq_side hC H hm hgap hc (p := 2) (q := 4) (by omega) (by omega)
    (by omega) (by omega) o2 o4 (fun z z' B B' hz hz' =>
      sideShift_holds (Pre := Pre) (X := X) (N := N) hC H hSτ ⟨Post, hA⟩ σ hcc.nodup hσl
        (pt seq 1) (pt seq 2) (pt seq 3) u' u u' s1 s2 (by rw [e3, e4]; exact s3)
        (by rw [e4, e5]; exact s4) o1 o2 o3 (by rw [e3]; exact o3) (by rw [e4]; exact o4)
        (by rw [e5]; exact o5) h1 (by rw [e5]; omega) (by rw [e3]; exact chUpper)
        (by rw [e4]; exact ch24) (by rw [e5]; exact ch35) z z' B B' hz (by rw [e4]; exact hz')))

end Generic

section CoverBad

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem mSeq_23 : RankR.mSeq 2 ≠ RankR.mSeq 3 := by
  obtain ⟨-, h2, h3, -⟩ := m_values
  show BurnsideOdd.m 2 ≠ BurnsideOdd.m 3
  omega

theorem mSeq_24 : RankR.mSeq 2 ≠ RankR.mSeq 4 := by
  obtain ⟨-, h2, -, h4, -⟩ := m_values
  show BurnsideOdd.m 2 ≠ BurnsideOdd.m 4
  omega

theorem coverBad1_falseLarge (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) (hn : 36 * τ + 16 ≤ n)
    {W Y u : Wd m} {p : ℕ} : ¬ Cnt5.CoverBad T W Y u p 1 := by
  rintro ⟨Pre, Post, Nw, kind, seq, σ, hW, hprim, hnr, hPre, hend4, hocc4, H, hc, hpq,
    hlast4, hlen, hcl, hrn, hk1⟩
  obtain ⟨hC, -, hSτ⟩ := RankR.hyps T hn1 hτ hτn
  obtain ⟨hm, h21, hlam, hgap, -⟩ := params T hn
  have hA : W = Pre ++ (List.replicate Nw Y).flatten ++ Post := hW
  obtain ⟨p4, -⟩ := hk1 rfl
  have p1 : pt seq 1 = p + Y.length := by simpa using hcl 1 (by norm_num)
  have p2 : pt seq 2 = p + 2 * Y.length := by simpa using hcl 2 (by norm_num)
  have p3 : pt seq 3 = p + 3 * Y.length := by simpa using hcl 3 (by norm_num)
  have o1 : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq (0 + 1)) u := by
    rw [Nat.zero_add, p1]; simpa using hocc4 1 (by norm_num)
  have o2 : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq (0 + 2)) u := by
    rw [Nat.zero_add, p2]; exact hocc4 2 (by norm_num)
  have o3 : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq (0 + 3)) u := by
    rw [Nat.zero_add, p3]; exact hocc4 3 (by norm_num)
  have o4 : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq (0 + 4)) u := by
    rw [Nat.zero_add, p4]; exact hocc4 4 le_rfl
  exact four_shifts_m23 hC H hm h21 hlam hgap hc hSτ hA (q := 0) (u := u)
    (by simpa using mSeq_23) (by omega)
    (by simp only [Nat.zero_add]; omega) (by simp only [Nat.zero_add]; omega)
    (by simp only [Nat.zero_add]; omega) o1 o2 o3 o4 (by simp only [Nat.zero_add]; omega)
    (by simp only [Nat.zero_add]; omega)

theorem coverBad2_falseLarge (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) (hn : 36 * τ + 16 ≤ n)
    {W Y u : Wd m} {p : ℕ} : ¬ Cnt5.CoverBad T W Y u p 2 := by
  rintro ⟨Pre, Post, Nw, kind, seq, σ, hW, hprim, hnr, hPre, hend4, hocc4, H, hc, hpq,
    hlast4, hlen, hcl, hrn, -⟩
  obtain ⟨hC, -, hSτ⟩ := RankR.hyps T hn1 hτ hτn
  obtain ⟨hm, h21, hlam, hgap, -⟩ := params T hn
  have hA : W = Pre ++ (List.replicate Nw Y).flatten ++ Post := hW
  have hs : seq.Pairwise (· < ·) :=
    (TState.ofWord_sorted hC H).sublist hc.common.consecutive.sublist
  have p2 : pt seq 2 = p + Y.length := by simpa using hcl 1 (by norm_num)
  have p4 : pt seq 4 = p + 2 * Y.length := by simpa using hcl 2 (by norm_num)
  have p6 : pt seq 6 = p + 3 * Y.length := by simpa using hcl 3 (by norm_num)
  have e3 : pt seq 3 = pt seq 1 + Y.length := hrn 1 (by norm_num)
  have e4 : pt seq 4 = pt seq 2 + Y.length := hrn 2 (by norm_num)
  have e5 : pt seq 5 = pt seq 3 + Y.length := hrn 3 (by norm_num)
  have e6 : pt seq 6 = pt seq 4 + Y.length := hrn 4 (by norm_num)
  have o2 : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq 2) u := by
    rw [p2]; simpa using hocc4 1 (by norm_num)
  have o4 : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq 4) u := by
    rw [p4]; exact hocc4 2 (by norm_num)
  have l01 := pt_lt hs (show 0 < 1 by omega) (by omega)
  exact two_orbit_m24 hC H hm h21 hlam hgap hc hSτ hA (u := u) mSeq_24 (by omega)
    e3.symm e4.symm e5.symm e6.symm o2 o4 (by omega) (by omega)

theorem cover_le3_large (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) (hn : 36 * τ + 16 ≤ n)
    {W Y u : Wd m} {p K : ℕ} (h : Cover T W Y u p K) : K ≤ 3 := by
  by_contra h3
  rcases Cnt5.cover4_bad T hn1 hτ hτn hn (cover_mono T (K' := 4) (by omega) h) le_rfl with
    hb | hb
  · exact coverBad1_falseLarge T hn1 hτ hτn hn hb
  · exact coverBad2_falseLarge T hn1 hτ hτn hn hb

end CoverBad

end BurnsideOdd.CovWider
