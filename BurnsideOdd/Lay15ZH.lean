import BurnsideOdd.Lay15ZG

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx S71 S71b S71c

section Words

variable {α : Type*} {C : RankCtx α} {θ : ℕ}

set_option maxHeartbeats 1600000 in
theorem short_end (hC : C.Axioms) (h15 : C.τ = 15) (hθ : 48 ≤ θ)
    {W Pu u E₂ R v : List α} {b K : ℕ}
    (hW : W = Pu ++ u ++ E₂ ++ R)
    (hu : OccAt C θ W Pu.length u) (hv : OccAt C θ W b v)
    (hgt : Pu.length < b) (hb : b ≤ Pu.length + u.length + E₂.length)
    (hE : S47.Short C 15 E₂)
    (hR : S47.Short C 17 (S71d.seg W (Pu.length + u.length + E₂.length) K))
    (hend : b + v.length ≤ K) : False := by
  obtain ⟨f, hf, hfv, hθf⟩ := hv.root
  obtain ⟨g, hg, hgu, -⟩ := hu.root
  have fpos : 0 < f.length := S47.root_pos hC hf
  have hov := hu.overlap hC hv hgt hg hgu hf hfv
  rw [h15] at hov
  have hmin : 16 * min g.length f.length ≤ 16 * f.length :=
    Nat.mul_le_mul_left _ (min_le_right _ _)
  have hvl := hv.end_le
  have hve : S71d.seg W b (b + v.length) = v := by
    obtain ⟨P', S', hl, hP'⟩ := hv
    exact S71d.seg_eq hl.1 hP'.symm (by omega)
  have lW : W.length = Pu.length + u.length + E₂.length + R.length := by
    rw [hW]; simp only [List.length_append]
  obtain ⟨e1, he1⟩ : ∃ e1, e1 = max b (Pu.length + u.length) := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ e2, e2 = min (b + v.length) (Pu.length + u.length + E₂.length) := ⟨_, rfl⟩
  have hEe : S71d.seg W (Pu.length + u.length) (Pu.length + u.length + E₂.length) = E₂ :=
    S71d.seg_eq (P := Pu ++ u) (Q := R) (by rw [hW]) (by simp) (by simp)
  have s1 : e2 - e1 < 15 * f.length := by
    by_cases hee : e1 ≤ e2
    · have x1v : S71d.seg W e1 e2 <:+: v := by
        have hs := S71d.seg_sub W (i := b) (j := b + v.length) (i' := e1) (j' := e2)
          (by omega) (by omega)
        rwa [hve] at hs
      have x1E : S71d.seg W e1 e2 <:+: E₂ := by
        have hs := S71d.seg_sub W (i := Pu.length + u.length)
          (j := Pu.length + u.length + E₂.length) (i' := e1) (j' := e2) (by omega) (by omega)
        rwa [hEe] at hs
      have s := hE f hf _ x1E (S71.fracPower_infix hfv x1v)
      rwa [S71d.length_seg W (by omega)] at s
    · have : 0 < 15 * f.length := by omega
      omega
  have s2 : b + v.length - (Pu.length + u.length + E₂.length) < 17 * f.length := by
    by_cases hp : Pu.length + u.length + E₂.length ≤ b + v.length
    · have x2v : S71d.seg W (Pu.length + u.length + E₂.length) (b + v.length) <:+: v := by
        have hs := S71d.seg_sub W (i := b) (j := b + v.length)
          (i' := Pu.length + u.length + E₂.length) (j' := b + v.length) (by omega) le_rfl
        rwa [hve] at hs
      have x2R : S71d.seg W (Pu.length + u.length + E₂.length) (b + v.length) <:+:
          S71d.seg W (Pu.length + u.length + E₂.length) K := S71d.seg_sub W le_rfl hend
      have s := hR f hf _ x2R (S71.fracPower_infix hfv x2v)
      rwa [S71d.length_seg W hvl] at s
    · have : 0 < 17 * f.length := by omega
      omega
  have hθ' : 48 * f.length ≤ θ * f.length := Nat.mul_le_mul_right _ hθ
  omega

end Words

section Ctx

open RankR Ind S71d L510 GapMid L718 RunCls Loc4 Inert

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

set_option maxHeartbeats 3200000 in
theorem c46_left (dec : Wd m → Wd m → Dec10 m) (hT : T.toTower.RelSpecUpTo k)
    (hodd : n%2=1) (h : τ = 15) (hn : 36*τ+17 ≤ n)
    {A Z V a₀ a₁ G Pu u Su E₂ : Wd m} {kr pp qq x₁ K : ℕ}
    (can : A ∈ (rankData T (tieCR T) dec).Can)
    (scan : Z ∈ S47.SCan (ctxR T) ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ)))
    (nr : NonRoot T V) (data : R78Data T V a₀ a₁ G kr τ) (tight : Tight T V)
    (tr : Turned T (tieCR T) Z Pu u Su) (hside : (ctxR T).Side E₂) (hSu : Su = E₂ ++ Z.drop pp)
    (spell : S71d.seg Z x₁ (x₁+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 1).length) =
      Pat (V.rotate kr) (w0 a₀ a₁ τ) 1)
    (hpx : pp ≤ x₁) (hxq : x₁ + 3*V.length + (w0 a₀ a₁ τ).length ≤ qq) (hqZ : qq ≤ Z.length)
    (per : FracPower (V.rotate kr) (S71d.seg Z pp qq))
    (preA : Z.take K <+: A) (hK : x₁ + 3*V.length ≤ K) (hKq : K ≤ qq)
    (exitA : ∀ f z, OccAt (ctxR T) (5*τ+3) A f z → pp < f → f < x₁ + 2*V.length →
      K ≤ f + z.length → False) : False := by
  have hτ : 5 ≤ τ := by omega
  have K0 := ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have hC := K0.ax
  have hτC : (ctxR T).τ = τ := ctxR_τ T
  have D : Loc4.PatD (ctxR T) (V.rotate kr) (w0 a₀ a₁ τ) G (a₀ ++ a₁) :=
    Loc4.patD_rotV T hC nr data
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have tw : τ*(a₀++a₁).length ≤ (w0 a₀ a₁ τ).length := by
    have := D.t_le; rw [ctxR_τ] at this; exact this
  have wle := D.w_le
  rw [yl] at wle
  have l1 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 1
  rw [yl] at l1
  have hull : ∀ c ∈ (ctxR T).Root, ∀ i j, pp ≤ i → j ≤ qq →
      i + V.length + (w0 a₀ a₁ τ).length ≤ j → FracPower c (S71d.seg Z i j) → False := by
    intro c hc i j h1 h2 h3 fc
    have fY : FracPower (V.rotate kr) (S71d.seg Z i j) :=
      S71.fracPower_infix per (S71d.seg_sub Z h1 h2)
    have lt := S71b.frac_window_lt hC D.prim D.notRoot D.root (k := 0)
      (by rw [List.rotate_zero]; exact D.powY) hc fY fc
    rw [S71d.length_seg Z (by omega), yl, hτC] at lt
    omega
  have tightP : S47.Short (ctxR T) 17 (S71d.seg Z pp qq) := by
    intro c hc x hx fx
    by_contra hge
    push Not at hge
    exact not_tight_of_frac T hC nr.1 (fun h => nr.2.2.2 ((mem_root T).1 h)) kr hc
      (S71.fracPower_infix per hx) fx (by rw [h]; exact hge) tight
  have lenZ : Z.length = Pu.length + u.length + Su.length := by
    have := congrArg List.length tr.1.1; simpa only [List.length_append] using this
  have lPu : Pu.length + u.length + E₂.length = pp := by
    rw [hSu, List.length_append, List.length_drop] at lenZ; omega
  obtain ⟨Rd, hRd⟩ : ∃ Rd, Rd = Z.drop pp := ⟨_, rfl⟩
  have hZp : Z = Pu ++ u ++ E₂ ++ Rd := by
    have := tr.1.1
    rw [hSu, ← hRd] at this
    rw [this]; simp only [List.append_assoc]
  have huZ : OccAt (ctxR T) (5*τ+3) Z Pu.length u := ⟨Pu, Su, tr.1, rfl⟩
  have sideS : S47.Short (ctxR T) 15 E₂ := by
    have hS15 : (ctxR T).S = 15 := by rw [ctxR_S]; exact h
    have := S47.side_short hC hside; rwa [hS15] at this
  have noZ : ∀ i v, OccAt (ctxR T) (5*τ+3) Z i v → Pu.length < i →
      i < x₁ + 2*V.length → False := by
    intro i v hov hi1 hi2
    obtain ⟨c, hc, fc, big⟩ := hov.root
    have cpos : 0 < c.length := S47.root_pos hC hc
    have hvl := hov.end_le
    have hve : S71d.seg Z i (i + v.length) = v := by
      obtain ⟨P', S', hl, hP'⟩ := hov
      exact S71d.seg_eq hl.1 hP'.symm (by omega)
    have sub (i' j' : ℕ) (h1 : i ≤ i') (h2 : j' ≤ i + v.length) :
        FracPower c (S71d.seg Z i' j') := by
      apply S71.fracPower_infix fc
      have hs := S71d.seg_sub Z (i := i) (j := i + v.length) (i' := i') (j' := j') h1 h2
      rwa [hve] at hs
    by_cases hip : i ≤ pp
    · by_cases he : x₁ + V.length + (w0 a₀ a₁ τ).length ≤ i + v.length
      · exact hull c hc x₁ (x₁ + V.length + (w0 a₀ a₁ τ).length) hpx (by omega) le_rfl
          (sub _ _ (by omega) he)
      · exact short_end hC (by rw [hτC, h]) (by omega) hZp huZ hov hi1 (by omega) sideS
          (K := x₁ + V.length + (w0 a₀ a₁ τ).length)
          (by rw [lPu]; exact tightP.infix (S71d.seg_sub Z le_rfl (by omega))) (by omega)
    · by_cases he : i + v.length ≤ qq
      · have := tightP c hc v (by rw [← hve]; exact S71d.seg_sub Z (by omega) he) fc
        have : 17 * c.length < (5*τ+3) * c.length := Nat.mul_lt_mul_of_pos_right (by omega) cpos
        omega
      · exact hull c hc (x₁ + 2*V.length) (x₁ + 3*V.length + (w0 a₀ a₁ τ).length) (by omega)
          hxq (by omega) (sub _ _ (by omega) (by omega))
  obtain ⟨A₁, hA₁⟩ := preA
  have lK : (Z.take K).length = K := by rw [List.length_take]; omega
  have noA : ∀ i v, OccAt (ctxR T) (5*τ+3) A i v → Pu.length < i →
      i < x₁ + 2*V.length → False := by
    intro i v hov hi1 hi2
    by_cases hend : i + v.length < K
    · rw [← hA₁] at hov
      have h' := Inert.occAt_back (R := Z.drop K) hov (by rw [lK]; exact hend)
      rw [List.take_append_drop] at h'
      exact noZ i v h' hi1 hi2
    · push Not at hend
      by_cases hip : i ≤ pp
      · obtain ⟨c, hc, fc, big⟩ := hov.root
        have hvl := hov.end_le
        have hve : S71d.seg A i (i + v.length) = v := by
          obtain ⟨P', S', hl, hP'⟩ := hov
          exact S71d.seg_eq hl.1 hP'.symm (by omega)
        have eq : S71d.seg A x₁ (x₁ + V.length + (w0 a₀ a₁ τ).length) =
            S71d.seg Z x₁ (x₁ + V.length + (w0 a₀ a₁ τ).length) := by
          apply S71d.seg_congr (c := K) _ (by omega)
          rw [← hA₁, List.take_left' lK]
        have fA : FracPower c (S71d.seg A x₁ (x₁ + V.length + (w0 a₀ a₁ τ).length)) := by
          apply S71.fracPower_infix fc
          have hs := S71d.seg_sub A (i := i) (j := i + v.length) (i' := x₁)
            (j' := x₁ + V.length + (w0 a₀ a₁ τ).length) (by omega) (by omega)
          rwa [hve] at hs
        rw [eq] at fA
        exact hull c hc x₁ _ hpx (by omega) le_rfl fA
      · exact exitA i v hov (by omega) hi2 hend
  have pre' : Z.take (x₁ + 2*V.length) <+: A := by
    rw [← hA₁]
    have e : Z.take (x₁ + 2*V.length) = (Z.take K).take (x₁ + 2*V.length) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [e]
    exact (List.take_prefix _ _).trans (List.prefix_append _ _)
  exact left_isolated_false T dec hT hodd hτ hn (d := 11*τ+5) (by omega) can scan nr data tr spell
    (by omega) (by rw [l1]; omega) pre' (by omega) noZ noA

set_option maxHeartbeats 3200000 in
theorem c46_right_long (dec : Wd m → Wd m → Dec10 m) (hT : T.toTower.RelSpecUpTo k)
    (hodd : n%2=1) (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {d : ℕ} (hd : 7*τ+4 ≤ d)
    {B Z R V a₀ a₁ G P u S E : Wd m} {kr x xs qq : ℕ}
    (can : B ∈ (rankData T (tieCR T) dec).Can) (rz : R <:+ Z) (rb : R <:+ B)
    (scan : Z ∈ S47.SCan (ctxR T) ((n : ℚ)-d))
    (nr : NonRoot T V) (ht : Tight T V) (data : R78Data T V a₀ a₁ G kr τ)
    (turn : Turned T (tieCR T) Z P u S) (side : SideBit T E)
    (old : S71d.seg Z qq P.length = E) (qP : qq ≤ P.length)
    (spell : S71d.seg Z x (x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 1).length) =
      Pat (V.rotate kr) (w0 a₀ a₁ τ) 1)
    (xe : x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 1).length ≤ qq)
    (period : FracPower (V.rotate kr) (S71d.seg Z xs qq))
    (cutL : xs ≤ Z.length - R.length)
    (cutX : Z.length - R.length + 2*V.length ≤ x) : False := by
  have K := ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have ax := K.ax
  have Dp : Loc4.PatD (ctxR T) (V.rotate kr) (w0 a₀ a₁ τ) G (a₀ ++ a₁) :=
    Loc4.patD_rotV T ax nr data
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have l1 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 1
  have lenZ : Z.length = P.length + u.length + S.length := by
    have := congrArg List.length turn.1.1; simpa only [List.length_append] using this
  obtain ⟨Lz, hLz⟩ := rz
  have lLz : Lz.length = Z.length - R.length := by
    have := congrArg List.length hLz; simp only [List.length_append] at this; omega
  have dropR : Z.drop (Z.length - R.length) = R := by rw [← lLz, ← hLz, List.drop_left]
  obtain ⟨B₁, hB₁⟩ := rb
  have lB₁ : B₁.length = B.length - R.length := by
    have := congrArg List.length hB₁; simp only [List.length_append] at this; omega
  have lBR : R.length ≤ B.length := by
    have := congrArg List.length hB₁; simp only [List.length_append] at this; omega
  have twoLaps : ∀ {W : Wd m} {i : ℕ} {v : Wd m} {lo : ℕ}, OccAt (ctxR T) (5*τ+3) W i v →
      i ≤ lo → lo + 2*V.length ≤ i + v.length →
      FracPower (V.rotate kr) (S71d.seg W lo (lo + 2*V.length)) → False := by
    intro W i v lo hv h1 h2 hper
    obtain ⟨c, hc, fc, -⟩ := hv.root
    obtain ⟨Pv, Sv, ofr, ef⟩ := hv
    have vseg : S71d.seg W i (i+v.length) = v := S71d.seg_eq ofr.1 ef.symm (by rw [ef])
    have sub : S71d.seg W lo (lo + 2*V.length) <:+: v := by
      rw [← vseg]; exact S71d.seg_sub W h1 h2
    have hve : i + v.length ≤ W.length := by
      have := congrArg List.length ofr.1; simp only [List.length_append] at this; omega
    have lt := S71b.frac_window_lt_two ax Dp.prim Dp.notRoot Dp.root (k := 0)
      (by rw [List.rotate_zero]; exact Dp.powY) hc hper (S71.fracPower_infix fc sub)
    rw [S71d.length_seg W (by omega), yl] at lt
    omega
  have perZ : ∀ lo, xs ≤ lo → lo + 2*V.length ≤ qq →
      FracPower (V.rotate kr) (S71d.seg Z lo (lo + 2*V.length)) := fun lo h1 h2 =>
    S71.fracPower_infix period (S71d.seg_sub Z h1 h2)
  have noZ : ∀ i v, OccAt (ctxR T) (5*τ+3) Z i v → x < i + v.length →
      i + v.length < P.length + u.length → False := by
    intro i v hv h1 h2
    by_cases xi : xs ≤ i
    · exact CoreBroad.no_earlier T ax nr ht turn.1 side old period hv xi h2
    · exact twoLaps hv (lo := xs) (by omega) (by omega) (perZ xs le_rfl (by omega))
  have sufX : Z.drop x <:+ B := by
    have e : Z.drop x = (Z.drop (Z.length - R.length)).drop (x - (Z.length - R.length)) := by
      rw [List.drop_drop]; congr 1; omega
    rw [e, dropR]
    exact (List.drop_suffix _ _).trans ⟨B₁, hB₁⟩
  apply right_isolated_false T dec hT hodd hτ hn hd (r := x) can scan nr data turn spell
    (by omega) sufX le_rfl noZ
  intro j f hf h1 h2
  have hZl : Z.length = Lz.length + R.length := by rw [← hLz, List.length_append]
  have hBl : B.length = B₁.length + R.length := by rw [← hB₁, List.length_append]
  by_cases jB : B.length - R.length < j
  · obtain ⟨Pf, Sf, hl, hpf⟩ := hf
    rw [← hB₁] at hl
    obtain ⟨P', hl', hP'⟩ := L510.longOcc_common_suffix (L' := Lz) ax hl (by omega)
    rw [hLz] at hl'
    exact noZ P'.length f ⟨_, _, hl', rfl⟩ (by omega) (by omega)
  · have sB := LayLarge.suf_seg ⟨B₁, hB₁⟩ (k := 2*V.length) (by omega)
    have sZ := LayLarge.suf_seg ⟨Lz, hLz⟩ (k := 2*V.length) (by omega)
    have e : S71d.seg B (B.length - R.length) (B.length - R.length + 2*V.length) =
        S71d.seg Z (Z.length - R.length) (Z.length - R.length + 2*V.length) := by
      rw [sB, sZ]
    have hfe : j + f.length ≤ B.length := hf.end_le
    exact twoLaps hf (lo := B.length - R.length) (by omega) (by omega)
      (by rw [e]; exact perZ _ cutL (by omega))

end Ctx

end BurnsideOdd.Lay15
