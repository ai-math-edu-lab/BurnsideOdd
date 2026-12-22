import BurnsideOdd.Tau10.EqualityRows_scan

namespace BurnsideOdd.TenRows.EqualityRows

open WindowBranches RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {A B : Wd m}

theorem arith_lt85 {sx ex i' L D c N A : ℕ} (h1 : sx ≤ ex) (h3 : ex < i' + 11*c) (h4 : i' ≤ L + D)
    (pL : min ex L - max sx 0 ≤ A/2) (pD : min ex (L+D) - max sx L ≤ 10*c)
    (hA : A = N + 62*c) (f : 377*c ≤ N) (tiny : 11*c ≤ ex - sx) : ex - sx + 85*c ≤ N := by
  omega

theorem arith_gt85 {sx ex j' EM E3 c N A W' : ℕ} (h1 : sx ≤ ex) (h2 : ex ≤ W') (h3 : j' < sx + 11*c)
    (h4 : EM ≤ j') (pE : min ex (EM + E3) - max sx EM ≤ 10*c)
    (pR : min ex W' - max sx (EM + E3) ≤ A/2)
    (hA : A = N + 62*c) (f : 377*c ≤ N) (tiny : 11*c ≤ ex - sx) : ex - sx + 85*c ≤ N := by
  omega

variable {s : Final5.Stage3 m n 10 (k+1)}

set_option maxHeartbeats 800000 in
theorem bounded85 (odd : n%2=1) (floor : 377 ≤ n) {F P x b : Wd m}
    (f : FactorTurn s F P x b) (canF : F ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can) {c₀ : Wd m} {i' j' : ℕ}
    (hmax : (ctxR s.val).MaxOcc (f.W.take i') (S71d.seg f.W i' j') (f.W.drop j'))
    (hj : j' ≤ f.W.length) (hij : i' ≤ j') (hc₀ : c₀ ∈ (ctxR s.val).Root)
    (fc₀ : FracPower c₀ (S71d.seg f.W i' j')) (lenc : c₀.length = b.length)
    (hi : i' ≤ (f.L ++ f.D₃).length) (hjE : (f.L ++ f.D₃ ++ f.M).length ≤ j')
    (hWW : f.W = f.L ++ f.D₃ ++ f.M ++ f.E₃ ++ f.R)
    (small : (j' - i') + 85*b.length ≤ n*b.length) :
    S47.Bounded (ctxR s.val) ((n:ℚ)-85) f.W := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have scan := (ordinary_factor_scan odd floor canF).2
  intro c hc xw hxw fx
  have cp := (ax.root_primitive _ hc).length_pos
  obtain ⟨pre, post, hpp⟩ := hxw
  obtain ⟨sx, hsx⟩ : ∃ v, v = pre.length := ⟨_, rfl⟩
  obtain ⟨ex, hex⟩ : ∃ v, v = pre.length + xw.length := ⟨_, rfl⟩
  have hW' : f.W = pre ++ xw ++ post := hpp.symm
  have Wl := congrArg List.length hW'
  simp only [List.length_append] at Wl
  have xseg : S71d.seg f.W sx ex = xw := by
    have := GapMid.seg_eq hW'; rw [hex, hsx]; exact this
  have fx' : FracPower c (S71d.seg f.W sx ex) := by rw [xseg]; exact fx
  have exW : ex ≤ f.W.length := by omega

  suffices hN : xw.length + 85 * c.length ≤ n * c.length by
    have : ((xw.length + 85 * c.length : ℕ) : ℚ) ≤ ((n * c.length : ℕ) : ℚ) := by exact_mod_cast hN
    push_cast at this
    nlinarith
  by_cases tiny : xw.length < 11 * c.length
  · have := Nat.mul_le_mul_right c.length floor
    omega
  push Not at tiny

  obtain ⟨s', e', g1, g2, g3, g4, hm'⟩ := GapMid.maxOcc_ext (ctxR s.val) f.W
    (show sx ≤ ex by omega) exW ⟨c, hc, fx'⟩
  obtain ⟨ĉ, hĉ, fĉ⟩ := hm'.1
  have fxĉ : FracPower ĉ (S71d.seg f.W sx ex) := S47.frac_sub fĉ (seg_sub _ g1 g2)
  have lĉ : ĉ.length = c.length := ax.root_length_eq hc hĉ fx' fxĉ
    (by rw [GapMid.length_seg _ (by omega) exW]; change 11 * c.length ≤ _; omega)
  have tau : (ctxR s.val).τ = 10 := rfl
  have eqW (i j : ℕ) (h1 : i ≤ j) (h2 : j ≤ f.W.length) :
      f.W.take i ++ S71d.seg f.W i j ++ f.W.drop j = f.W := (GapMid.split3 f.W h1 h2).symm
  have Ll := congrArg List.length hWW
  simp only [List.length_append] at Ll

  have eF : F = f.L ++ (f.D₁ ++ (x ++ f.t) ++ f.S) := by
    have h1 := f.above
    have h2 := congrArg (fun Q => Q ++ (x ++ f.t) ++ f.S) f.two.hL
    simp only [List.append_assoc] at h1 h2 ⊢
    exact h1.trans h2
  have eF' : F = (P ++ (x ++ f.t) ++ f.E₂) ++ f.R := by
    have h1 := f.above
    have h2 := congrArg (fun Q => P ++ (x ++ f.t) ++ Q) f.two.hR
    simp only [List.append_assoc] at h1 h2 ⊢
    exact h1.trans h2
  have Lpre : f.L <+: F := ⟨_, eF.symm⟩
  have Rsuf : f.R <:+ F := ⟨_, eF'.symm⟩
  have bL : ∀ y, y <:+: f.L → FracPower c y → y.length ≤ (n + 62) * c.length / 2 := by
    intro y hy fy
    have h := scan c hc y (hy.trans Lpre.isInfix) fy
    have h' : ((2 * y.length : ℕ) : ℚ) ≤ (((n + 62) * c.length : ℕ) : ℚ) := by
      push_cast; nlinarith
    have h'' : 2 * y.length ≤ (n + 62) * c.length := by exact_mod_cast h'
    omega
  have bR : ∀ y, y <:+: f.R → FracPower c y → y.length ≤ (n + 62) * c.length / 2 := by
    intro y hy fy
    have h := scan c hc y (hy.trans Rsuf.isInfix) fy
    have h' : ((2 * y.length : ℕ) : ℚ) ≤ (((n + 62) * c.length : ℕ) : ℚ) := by
      push_cast; nlinarith
    have h'' : 2 * y.length ≤ (n + 62) * c.length := by exact_mod_cast h'
    omega
  have sideD3 : (ctxR s.val).Side f.D₃ := ⟨_,_,_,f.two.triD,Or.inr (Or.inr rfl)⟩
  have sideE3 : (ctxR s.val).Side f.E₃ := ⟨_,_,_,f.two.triE,Or.inr (Or.inr rfl)⟩
  have bD : ∀ y, y <:+: f.D₃ → FracPower c y → y.length ≤ 10 * c.length := fun y hy fy =>
    (S47.side_short ax sideD3 c hc y hy fy).le
  have bE : ∀ y, y <:+: f.E₃ → FracPower c y → y.length ≤ 10 * c.length := fun y hy fy =>
    (S47.side_short ax sideE3 c hc y hy fy).le
  have segL : S71d.seg f.W 0 f.L.length = f.L := by
    have h' : f.W = [] ++ f.L ++ (f.D₃ ++ f.M ++ f.E₃ ++ f.R) := by
      rw [hWW]; simp only [List.nil_append, List.append_assoc]
    have := GapMid.seg_eq h'; simpa using this
  have segD : S71d.seg f.W f.L.length (f.L.length + f.D₃.length) = f.D₃ := by
    have h' : f.W = f.L ++ f.D₃ ++ (f.M ++ f.E₃ ++ f.R) := by
      rw [hWW]; simp only [List.append_assoc]
    exact GapMid.seg_eq h'
  have segE : S71d.seg f.W (f.L.length + f.D₃.length + f.M.length)
      (f.L.length + f.D₃.length + f.M.length + f.E₃.length) = f.E₃ := by
    have h' : f.W = (f.L ++ f.D₃ ++ f.M) ++ f.E₃ ++ f.R := by rw [hWW]
    have := GapMid.seg_eq h'; simpa only [List.length_append] using this
  have segR : S71d.seg f.W (f.L.length + f.D₃.length + f.M.length + f.E₃.length)
      f.W.length = f.R := by
    have h' : f.W = (f.L ++ f.D₃ ++ f.M ++ f.E₃) ++ f.R ++ [] := by
      rw [hWW, List.append_nil]
    have := GapMid.seg_eq h'
    simp only [List.length_append] at this
    rw [show f.W.length = f.L.length + f.D₃.length + f.M.length + f.E₃.length + f.R.length by
      omega]
    exact this
  have hxl : xw.length = ex - sx := by omega
  have e68 : (n + 62) * c.length = n * c.length + 62 * c.length := by ring
  have f413 := Nat.mul_le_mul_right c.length floor
  have lx := GapMid.length_seg f.W g3 g4
  have hA : f.W.take s' ++ S71d.seg f.W s' e' ++ f.W.drop e' =
      f.W.take i' ++ S71d.seg f.W i' j' ++ f.W.drop j' := (eqW s' e' g3 g4).trans (eqW i' j' hij hj).symm
  have ts' : (f.W.take s').length = s' := by rw [List.length_take]; omega
  have ti' : (f.W.take i').length = i' := by rw [List.length_take]; omega
  have lq := GapMid.length_seg f.W hij hj
  simp only [List.length_append] at hi hjE
  rcases Nat.lt_trichotomy s' i' with lt | eq | gt
  ·
    have over := ax.occ_overlap hA hm' hĉ fĉ hmax hc₀ fc₀ (by rw [ts', ti']; exact lt)
    rw [ts', ti', lx, tau] at over
    have mn : 11 * min ĉ.length c₀.length ≤ 11 * c.length := by
      rw [← lĉ]; exact Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
    have h3 : ex < i' + 11 * c.length := by omega
    have pL := piece_bound segL exW bL fx'
    have pD := piece_bound segD exW bD fx'
    rw [hxl]
    exact arith_lt85 (by omega) h3 hi pL pD e68 f413 (by omega)
  ·
    subst eq
    obtain ⟨_, hu, _⟩ := RankCtx.maxOcc_eq_of_start (A := f.W) (eqW s' e' g3 g4).symm
      (eqW s' j' hij hj).symm hm' hmax rfl
    have hl := congrArg List.length hu
    rw [lx, lq] at hl
    have fx0 : FracPower c₀ (S71d.seg f.W sx ex) := S47.frac_sub fc₀ (seg_sub _ g1 (by omega))
    have lc0 := ax.root_length_eq hc hc₀ fx' fx0
      (by rw [GapMid.length_seg _ (by omega) exW]; change 11 * c.length ≤ _; omega)
    rw [lenc] at lc0
    rw [lc0] at small
    have : ex ≤ j' := by omega
    rw [hxl]
    omega
  ·
    have over := ax.occ_overlap hA.symm hmax hc₀ fc₀ hm' hĉ fĉ (by rw [ts', ti']; exact gt)
    rw [ts', ti', lq, tau] at over
    have mn : 11 * min c₀.length ĉ.length ≤ 11 * c.length := by
      rw [← lĉ]; exact Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
    have h3 : j' < sx + 11 * c.length := by omega
    have pE := piece_bound segE exW bE fx'
    have pR := piece_bound segR exW bR fx'
    rw [hxl]
    exact arith_gt85 (by omega) exW h3 hjE pE pR e68 f413 (by omega)

end BurnsideOdd.TenRows.EqualityRows
