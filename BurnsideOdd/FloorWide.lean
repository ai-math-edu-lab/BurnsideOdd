import BurnsideOdd.ToggleD
import BurnsideOdd.L718B
import BurnsideOdd.ZoneY
import BurnsideOdd.WinLowD
import BurnsideOdd.Cor711S
import BurnsideOdd.GapMid2H
import BurnsideOdd.GapLongI
import BurnsideOdd.ZoneL
import BurnsideOdd.ZoneJ
import BurnsideOdd.CertV

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace FloorWide

open S71 S71b S71c

section Five

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {A : List α} {seq : List ℕ} {Pre X : List α}
  {N : ℕ}

theorem five_k1G (hC : C.Axioms) (H : C.WordHyp θ A) {lam m : ℕ → ℕ}
    (hm : ∀ p, m p = 1 ∨ m p = 2) (h21 : lam 2 ≤ lam 1)
    (hlam : C.n + (6 * C.S + 4 * C.τ + 6) ≤ lam 2 + 2)
    (hgap : lam 2 + 2 * (C.S + C.τ + 1) ≤ lam 1)
    (hbbb : ∀ i p, 0 < p → ¬ ∀ j, j ≤ p → m (i + j) = m (i + j + p))
    {kind : Bool} {σ : List ℕ} (hc : (TState.ofWord C θ A).Cand C lam m kind seq σ)
    (hSτ : C.S ≤ C.τ) {Post : List α} (hA : A = Pre ++ (List.replicate N X).flatten ++ Post)
    {q : ℕ} {u : List α} (hlen : q + 4 < seq.length)
    (e0 : pt seq q + X.length = pt seq (q + 1)) (e1 : pt seq (q + 1) + X.length = pt seq (q + 2))
    (e2 : pt seq (q + 2) + X.length = pt seq (q + 3))
    (e3 : pt seq (q + 3) + X.length = pt seq (q + 4))
    (o0 : OccAt C θ A (pt seq q) u) (o1 : OccAt C θ A (pt seq (q + 1)) u)
    (o2 : OccAt C θ A (pt seq (q + 2)) u) (o3 : OccAt C θ A (pt seq (q + 3)) u)
    (o4 : OccAt C θ A (pt seq (q + 4)) u) (h1 : Pre.length < pt seq q)
    (hhi4 : pt seq (q + 4) + u.length < Pre.length + N * X.length)
    (hA0 : pt seq q ∈ σ ↔ pt seq (q + 1) ∈ σ) : False := by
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
  have l01 := pt_lt hs (show q < q + 1 by omega) (by omega)
  have l12 := pt_lt hs (show q + 1 < q + 2 by omega) (by omega)
  have l23 := pt_lt hs (show q + 2 < q + 3 by omega) (by omega)
  have l34 := pt_lt hs (show q + 3 < q + 4 by omega) hlen
  have hhi3 : pt seq (q + 3) + u.length < Pre.length + N * X.length := by omega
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
        rfl hlen e1 e2 e3 o1 o2 o3 o4 (by omega) hhi4 (toggle_nodup hcc.nodup) hcc.nodup
        (tl _ lab3) hσl (by rw [mem_toggle_of_ne hneUpper]; exact ch1)
        (by rw [mem_toggle_of_ne hne23]; exact ch2)
        (by rw [mem_toggle_self hcc.nodup]; tauto) hz hw3
    have hw2z' : w2.length = z'.length :=
      shift_side_eq hC H hSτ hc hA (i₀ := q + 1) (i₁ := q + 2) (i₂ := q + 3) (i₃ := q + 4) rfl rfl
        rfl hlen e1 e2 e3 o1 o2 o3 o4 (by omega) hhi4 hcc.nodup (toggle_nodup hcc.nodup)
        hσl (tl _ lab4) (by rw [mem_toggle_of_ne hne24]; exact ch1)
        (by rw [mem_toggle_of_ne hne34]; exact ch2)
        (by rw [mem_toggle_self hcc.nodup]; tauto) hw2 hz'
    rw [eB] at hzl
    rw [eB'] at hz'l
    rw [eB2] at hw2l
    rw [eB3] at hw3l
    omega
  have m23 : m (q + 2) = m (q + 3) :=
    label_eq_side hC H hm hgap hc (p := q + 2) (q := q + 3) (by omega) (by omega) (by omega)
      (by omega) o2 o3 (fun z z' B B' hz hz' =>
        shift_side_eq hC H hSτ hc hA (i₀ := q + 1) (i₁ := q + 2) (i₂ := q + 3) (i₃ := q + 4) rfl
          rfl rfl hlen e1 e2 e3 o1 o2 o3 o4 (by omega) hhi4 hcc.nodup hcc.nodup hσl hσl ch1 ch2
          ch3 hz hz')
  have m12ne : m (q + 1) ≠ m (q + 2) := by
    intro e
    apply hbbb (q + 1) 1 (by norm_num)
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact e
    · exact m23
  apply m12ne
  exact label_eq_side hC H hm hgap hc (p := q + 1) (q := q + 2) (by omega) (by omega)
    (by omega) (by omega) o1 o2 (fun z z' B B' hz hz' =>
      shift_side_eq hC H hSτ hc hA (i₀ := q) (i₁ := q + 1) (i₂ := q + 2) (i₃ := q + 3) rfl rfl
        rfl (by omega) e0 e1 e2 o0 o1 o2 o3 h1 hhi3 hcc.nodup hcc.nodup hσl hσl hA0 ch1 ch2
        hz hz')

theorem five_k1W (hC : C.Axioms) (H : C.WordHyp θ A) {lam m : ℕ → ℕ}
    (hm : ∀ p, m p = 1 ∨ m p = 2) (h21 : lam 2 ≤ lam 1)
    (hlam : C.n + (6 * C.S + 4 * C.τ + 6) ≤ lam 2 + 2)
    (hgap : lam 2 + 2 * (C.S + C.τ + 1) ≤ lam 1)
    (hbbb : ∀ i p, 0 < p → ¬ ∀ j, j ≤ p → m (i + j) = m (i + j + p))
    {kind : Bool} {σ : List ℕ} (hc : (TState.ofWord C θ A).Cand C lam m kind seq σ)
    (hSτ : C.S ≤ C.τ) {Post : List α} (hA : A = Pre ++ (List.replicate N X).flatten ++ Post)
    {q : ℕ} {u : List α} (hlen : q + 5 < seq.length)
    (e0 : pt seq q + X.length = pt seq (q + 1)) (e1 : pt seq (q + 1) + X.length = pt seq (q + 2))
    (e2 : pt seq (q + 2) + X.length = pt seq (q + 3))
    (e3 : pt seq (q + 3) + X.length = pt seq (q + 4))
    (e4 : pt seq (q + 4) + X.length = pt seq (q + 5))
    (o0 : OccAt C θ A (pt seq q) u) (o1 : OccAt C θ A (pt seq (q + 1)) u)
    (o2 : OccAt C θ A (pt seq (q + 2)) u) (o3 : OccAt C θ A (pt seq (q + 3)) u)
    (o4 : OccAt C θ A (pt seq (q + 4)) u) (o5 : OccAt C θ A (pt seq (q + 5)) u)
    (h1 : Pre.length < pt seq q)
    (hhi5 : pt seq (q + 5) + u.length < Pre.length + N * X.length) : False := by
  by_cases hA0 : (pt seq q ∈ σ ↔ pt seq (q + 1) ∈ σ)
  · exact five_k1G hC H hm h21 hlam hgap hbbb hc hSτ hA (q := q) (by omega) e0 e1 e2 e3
      o0 o1 o2 o3 o4 h1 (by omega) hA0
  · have hA1 : pt seq (q + 1) ∈ σ ↔ pt seq (q + 1 + 1) ∈ σ :=
      choice_eq hC H hm h21 hlam hc (p := q + 1) (q := q + 1 + 1) (by omega) (by omega)
        (by omega) (by omega) o1 o2
    exact five_k1G hC H hm h21 hlam hgap hbbb hc hSτ hA (q := q + 1) (by omega) e1 e2 e3 e4
      o1 o2 o3 o4 o5 (by omega) hhi5 hA1

end Five

end FloorWide

namespace FloorWide

open RankCtx Ind S71 S71b S71c S71d L510 GapMid

section Run4W

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem thr_gapW (hn : 36 * τ + 16 ≤ n) :
    RankR.thr n τ 2 + 2 * ((RankR.ctxR T).S + (RankR.ctxR T).τ + 1) ≤ RankR.thr n τ 1 := by
  show RankR.thr n τ 2 + 2 * (τ + τ + 1) ≤ RankR.thr n τ 1
  unfold RankR.thr
  simp only [show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true]
  omega

theorem cover_le4W (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) (hn : 36 * τ + 16 ≤ n)
    {W Y u : Wd m} {p K : ℕ} (h : Cover T W Y u p K) : K ≤ 4 := by
  obtain ⟨Pre, Post, Nw, kind, seq, σ, hW, hprim, hnr, hPre, hend, hocc, H, hc, h0, hlast,
    hfree⟩ := h
  obtain ⟨hC, -, hSτ⟩ := RankR.hyps T hn1 hτ hτn
  obtain ⟨hm, h21, hlam, -, hbbb⟩ := params T (by omega : 36 * τ + 16 ≤ n)
  have hgap := thr_gapW T hn
  by_contra hK
  have hYl := hprim.length_pos
  have hs := TState.ofWord_sorted hC H
  have hcons := hc.common.consecutive
  have h2 := hc.common.two
  have hK4 : 5 * Y.length ≤ K * Y.length := Nat.mul_le_mul_right _ (by omega)
  have hmem : ∀ s, s ≤ K → ∃ i, i < seq.length ∧ pt seq i = p + s * Y.length := by
    intro s hsK
    have : s * Y.length ≤ K * Y.length := Nat.mul_le_mul_right _ hsK
    exact exists_pt_of_between hcons hs (by omega) (occAt_mem hC H (hocc s hsK)) (by omega)
      (by omega)
  obtain ⟨ul, hol⟩ := OccAt.of_label hC H (hcons.subset (pt_mem (l := seq) (i := seq.length - 1)
    (by omega)))
  have hendl : p + 5 * Y.length + u.length ≤ pt seq (seq.length - 1) + ul.length := by
    obtain ⟨P₁, S₁, hl₁, hP₁⟩ := hocc 5 (by omega)
    obtain ⟨P₂, S₂, hl₂, hP₂⟩ := hol
    have := end_mono hl₁ hl₂ (by omega)
    omega
  obtain ⟨d, hd⟩ : ∃ d, d = p + 4 * Y.length + u.length - Pre.length := ⟨_, rfl⟩
  have hdm := Nat.mod_add_div d Y.length
  have hdlt := Nat.mod_lt d hYl
  obtain ⟨i, hi⟩ : ∃ i, i = d / Y.length + 1 := ⟨_, rfl⟩
  have hiY : i * Y.length = Y.length * (d / Y.length) + Y.length := by
    rw [hi, Nat.add_mul, Nat.one_mul, Nat.mul_comm]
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
    rw [hpq]; simpa using hocc 0 (by omega)
  obtain ⟨i4, hi4, hp4⟩ := hmem 4 (by omega)
  obtain ⟨i5, hi5, hp5⟩ := hmem 5 (by omega)
  have h45 : i4 < i5 := lt_of_pt_lt hsR hi4 (by rw [hp4, hp5]; omega)
  obtain ⟨k₁, hk, hcl, hrn⟩ := run_of_shifts hC H R hq (J := 4) (by norm_num) ho0 (by omega)
    (by omega) (fun s hs' => by
      obtain ⟨j, hj, e⟩ := hmem s (by omega)
      exact ⟨j, hj, by rw [e, hpq]⟩)
  have h4c := hcl 4 le_rfl
  have eL : i4 = q + 4 * k₁ := eq_of_pt_eq hsR hi4 h4c.1 (by rw [hp4, h4c.2, hpq])
  have hk1 : k₁ = 1 := by
    by_contra hk2
    have hbd := run_bound hC H hm h21 hlam hgap hbbb hc R (sideShift_holds hC H hSτ)
      (b := q + 1) (k := k₁) (K := 3 * k₁ - 1) hk (by omega) (by omega)
      (fun d hd => by
        have := hrn (d + 1) (by omega)
        rwa [show q + (d + 1) = q + 1 + d by omega] at this)
    omega
  subst hk1
  have p1 : pt seq (q + 1) = pt seq q + Y.length := by simpa using (hcl 1 (by norm_num)).2
  have p2 : pt seq (q + 2) = pt seq q + 2 * Y.length := by simpa using (hcl 2 (by norm_num)).2
  have p3 : pt seq (q + 3) = pt seq q + 3 * Y.length := by simpa using (hcl 3 (by norm_num)).2
  have p4 : pt seq (q + 4) = pt seq q + 4 * Y.length := by simpa using (hcl 4 (by norm_num)).2
  have hA : W = Pre ++ (List.replicate Nw Y).flatten ++ Post := hW
  have hsh : ∀ s, s ≤ 5 → OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq q + s * Y.length) u := by
    intro s hs5
    rw [hpq]
    exact hocc s (by omega)
  have hq5 : q + 5 < seq.length := by omega
  have p5 : pt seq (q + 5) = pt seq q + 5 * Y.length := by
    have hle : pt seq (q + 5) ≤ pt seq i5 := pt_le hsR (by omega) hi5
    have hgt : pt seq (q + 4) < pt seq (q + 5) := pt_lt hsR (by omega) hq5
    by_contra hne
    have hlt : pt seq (q + 5) < pt seq q + 5 * Y.length := by omega
    obtain ⟨u', ho'⟩ := OccAt.of_label hC H (hcons.subset (pt_mem hq5))
    have hθ : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3 := by
      show τ + 1 ≤ 5 * τ + 3
      omega
    have hend' := OccAt.lt_end hC hθ ho' (hsh 5 le_rfl) hlt
    have hYle : Y.length ≤ pt seq (q + 5) := by omega
    obtain ⟨c', hc'⟩ : ∃ c', c' = pt seq (q + 5) - Y.length := ⟨_, rfl⟩
    have hc'Y : c' + Y.length = pt seq (q + 5) := by omega
    have hsh' : OccAt (RankR.ctxR T) (5 * τ + 3) W c' u' := by
      apply ho'.shift hA (by omega) (by omega) (by omega) (by omega)
      rw [← hc'Y, Nat.add_mod_right]
    have hlab := hsh'.mem_labels hC H
    have hfirst : pt seq 0 ≤ c' := by omega
    have hlastc : c' ≤ pt seq (seq.length - 1) := by
      have := pt_le hsR (show q + 5 ≤ seq.length - 1 by omega) (by omega)
      omega
    obtain ⟨j, hj, hpj⟩ := exists_pt_of_between hcons hs (by omega) hlab hfirst hlastc
    have hj3 : q + 3 < j := lt_of_pt_lt hsR (by omega) (by rw [hpj]; omega)
    have hj4 : j < q + 4 := lt_of_pt_lt hsR hj (by rw [hpj]; omega)
    omega
  have hNY : pt seq q + 5 * Y.length + u.length < Pre.length + Nw * Y.length := by
    have : 5 * Y.length ≤ K * Y.length := hK4
    omega
  exact FloorWide.five_k1W hC H hm h21 hlam hgap hbbb hc hSτ hA (q := q) (u := u) hq5
    (by omega) (by omega) (by omega) (by omega) (by omega) ho0
    (by rw [p1]; simpa using hsh 1 (by norm_num)) (by rw [p2]; exact hsh 2 (by norm_num))
    (by rw [p3]; exact hsh 3 (by norm_num)) (by rw [p4]; exact hsh 4 (by norm_num))
    (by rw [p5]; exact hsh 5 le_rfl) (by omega) (by omega)

end Run4W

end FloorWide

end BurnsideOdd
