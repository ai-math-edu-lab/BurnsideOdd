import BurnsideOdd.Tau10.EqualityRows_shorter

namespace BurnsideOdd.TenRows.EqualityRows

open WindowBranches RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {A B : Wd m}

theorem what_of_seam (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 377 ≤ n)
    {W P u S' c₀ : Wd m} {i' j' K N₀ : ℕ}
    (H : (ctxR T).WordHyp 53 W) (occ : (ctxR T).LongOcc 53 W P u S')
    (hmax : (ctxR T).MaxOcc (W.take i') (S71d.seg W i' j') (W.drop j'))
    (hj : j' ≤ W.length) (hij : i' ≤ j') (hc₀ : c₀ ∈ (ctxR T).Root)
    (fc₀ : FracPower c₀ (S71d.seg W i' j')) (long : 53 * c₀.length ≤ j' - i')
    (hP : P.length < i')
    (pos : ∀ q, succOf P.length (TState.ofWord (ctxR T) 53 W).labels = some q → K ≤ q)
    (hKi : K ≤ i') (str : S47.Short (ctxR T) 12 (S71d.seg W K i'))
    (hat : j' - i' < N₀ * c₀.length) :
    ∀ q, succOf P.length (TState.ofWord (ctxR T) 53 W).labels = some q →
      ∀ Q l jj r T' c, (TState.ofWord (ctxR T) 53 W).Occ (ctxR T) q Q l jj r T' c →
        (l ++ jj ++ r).length < N₀ * c.length := by
  intro q su Q l jj r T' c o
  have K' := ctxR_std T (by decide) (by omega)
  have lseg := GapMid.length_seg W hij hj
  have oq : OccAt (ctxR T) 53 W i' (S71d.seg W i' j') :=
    ⟨W.take i', W.drop j', ⟨GapMid.split3 W hij hj, hmax, c₀, hc₀, fc₀, by rw [lseg]; exact long⟩,
      by rw [List.length_take]; omega⟩
  have mem := oq.mem_labels K'.ax H
  have sorted := TState.ofWord_sorted K'.ax H
  have qle : q ≤ i' := L510.succOf_le _ sorted su mem hP
  have qge : i' ≤ q := by
    by_contra! lt
    obtain ⟨v, ov⟩ := OccAt.of_label K'.ax H (succOf_mem _ su)
    have ov' := ov
    obtain ⟨Pv, Sv, lv, hq⟩ := ov'
    obtain ⟨cv, hcv, fcv, bigv⟩ := lv.2.2
    have cvp := (K'.ax.root_primitive _ hcv).length_pos
    have over := ov.overlap K'.ax oq lt hcv fcv hc₀ fc₀
    have tau : (ctxR T).τ = 10 := rfl
    rw [tau] at over
    have mn : min cv.length c₀.length ≤ cv.length := Nat.min_le_left _ _
    have vseg : S71d.seg W q (q + v.length) = v := by
      have := GapMid.seg_eq lv.1; rwa [hq] at this
    have lv1 := congrArg List.length lv.1
    simp only [List.length_append] at lv1
    have kq := pos q su
    have piece : (S71d.seg W q (min (q + v.length) i')).length < 12 * cv.length := by
      apply str cv hcv
      · exact seg_sub _ kq (Nat.min_le_right _ _)
      · have sub : S71d.seg W q (min (q + v.length) i') <:+: S71d.seg W q (q + v.length) :=
          seg_sub _ le_rfl (Nat.min_le_left _ _)
        rw [vseg] at sub
        exact S47.frac_sub fcv sub
    rw [GapMid.length_seg W (by omega) (by omega)] at piece
    have : 11 * min cv.length c₀.length ≤ 11 * cv.length := Nat.mul_le_mul_left _ mn
    omega
  have hq : q = i' := le_antisymm qle qge
  subst hq
  obtain ⟨pz, lo⟩ := TState.ofWord_occ K'.ax H o
  have ou : OccAt (ctxR T) 53 W q (l ++ jj ++ r) := ⟨Q, T', lo, pz⟩
  have same := ou.unique oq
  obtain ⟨_, hcR, fcR, _⟩ := occAux_data _ _ _ o
  rw [same] at fcR
  have lc := K'.ax.root_length_eq hc₀ hcR fc₀ fcR
    (by rw [lseg]; change 11 * c₀.length ≤ _; omega)
  rw [same, lseg, lc]
  exact hat

theorem piece_bound {α : Type*} {W Pc c : List α} {s e lo hi B : ℕ}
    (hP : S71d.seg W lo hi = Pc) (he : e ≤ W.length)
    (hB : ∀ y, y <:+: Pc → FracPower c y → y.length ≤ B)
    (fx : FracPower c (S71d.seg W s e)) :
    min e hi - max s lo ≤ B := by
  by_cases h : max s lo ≤ min e hi
  · have sub1 : S71d.seg W (max s lo) (min e hi) <:+: S71d.seg W s e :=
      seg_sub _ (le_max_left _ _) (min_le_left _ _)
    have sub2 : S71d.seg W (max s lo) (min e hi) <:+: Pc := by
      rw [← hP]; exact seg_sub _ (le_max_right _ _) (min_le_right _ _)
    have := hB _ sub2 (S47.frac_sub fx sub1)
    rwa [GapMid.length_seg W h (le_trans (min_le_left _ _) he)] at this
  · omega

theorem arith_lt {sx ex i' L D c N A : ℕ} (h1 : sx ≤ ex) (h3 : ex < i' + 11*c) (h4 : i' ≤ L + D)
    (pL : min ex L - max sx 0 ≤ A/2) (pD : min ex (L+D) - max sx L ≤ 10*c)
    (hA : A = N + 62*c) (f : 377*c ≤ N) (tiny : 11*c ≤ ex - sx) : ex - sx + 106*c ≤ N := by
  omega

theorem arith_gt {sx ex j' EM E3 c N A W' : ℕ} (h1 : sx ≤ ex) (h2 : ex ≤ W') (h3 : j' < sx + 11*c)
    (h4 : EM ≤ j') (pE : min ex (EM + E3) - max sx EM ≤ 10*c)
    (pR : min ex W' - max sx (EM + E3) ≤ A/2)
    (hA : A = N + 62*c) (f : 377*c ≤ N) (tiny : 11*c ≤ ex - sx) : ex - sx + 106*c ≤ N := by
  omega

variable {s : Final5.Stage3 m n 10 (k+1)}

set_option maxHeartbeats 800000 in
theorem bounded_of_seam (odd : n%2=1) (floor : 377 ≤ n) {F P x b : Wd m}
    (f : FactorTurn s F P x b) (canF : F ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can) {c₀ : Wd m} {i' j' : ℕ}
    (hmax : (ctxR s.val).MaxOcc (f.W.take i') (S71d.seg f.W i' j') (f.W.drop j'))
    (hj : j' ≤ f.W.length) (hij : i' ≤ j') (hc₀ : c₀ ∈ (ctxR s.val).Root)
    (fc₀ : FracPower c₀ (S71d.seg f.W i' j')) (lenc : c₀.length = b.length)
    (hi : i' ≤ (f.L ++ f.D₃).length) (hjE : (f.L ++ f.D₃ ++ f.M).length ≤ j')
    (hWW : f.W = f.L ++ f.D₃ ++ f.M ++ f.E₃ ++ f.R)
    (small : (j' - i') + 106*b.length ≤ n*b.length) :
    S47.Bounded (ctxR s.val) ((n:ℚ)-106) f.W := by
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

  suffices hN : xw.length + 106 * c.length ≤ n * c.length by
    have : ((xw.length + 106 * c.length : ℕ) : ℚ) ≤ ((n * c.length : ℕ) : ℚ) := by exact_mod_cast hN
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
    exact arith_lt (by omega) h3 hi pL pD e68 f413 (by omega)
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
    exact arith_gt (by omega) exW h3 hjE pE pR e68 f413 (by omega)

end BurnsideOdd.TenRows.EqualityRows
