import BurnsideOdd.Tau10.WindowLayout_branches
import BurnsideOdd.Sp12XTerminal
import BurnsideOdd.Tau10.WindowLayout_stream

namespace BurnsideOdd.RankPlacement

open RankCtx RankR Ind S71 S71b S71c S71d L510 CanAlt GapMid WinLow Align Sp12X Sp12C RunCls

variable {m n : ℕ}

open private run_stretch from BurnsideOdd.Sp12XStretch in
open Sp12C RunCls in
theorem rankTwo_stretch10 (s : Final5.Stage3 m n 10 1) (odd : n%2=1) (hn : 377 ≤ n)
    {A B A'' E B'' V a₀ a₁ X₁ L₁ R₁ X L₀ M R₀ : Wd m} {kr mm : ℕ}
    (pre : Pre s.val (tieCR s.val) (s.val.dec 1) A B A'' E B'' V a₀ a₁ X₁ kr mm 10 L₁ R₁)
    (hX : X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-115)) (hXe : X=L₀++M++R₀)
    (hL₀ : L₀ <+: A'') (hR₀ : R₀ <:+ B'') (hcZ : Cw s.val (s.val.dec 1) A'' E B''=canRw s.val (tieCR s.val) X) :
    RunStretch s.val (tieCR s.val) X L₀ M (Cw s.val (s.val.dec 1) A'' E B'')
      (q0 s.val (s.val.dec 1) A'' E B'' L₁) (q0 s.val (s.val.dec 1) A'' E B'' L₁ + 10*V.length) := by
  let T := s.val
  change cZ T (tieCR T) (T.dec 1) A'' E B'' = canRw T (tieCR T) X at hcZ
  change RunStretch T (tieCR T) X L₀ M (cZ T (tieCR T) (T.dec 1) A'' E B'')
    (off T (tieCR T) (T.dec 1) A'' E B'' + L₁.length) (off T (tieCR T) (T.dec 1) A'' E B'' + L₁.length + 10*V.length)
  obtain ⟨_,hV,hR,hw,nolong⟩ := pre
  have hrem := noRemHitW_of_noLong T (tieCR T) (X := X) nolong
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hτ : 5 ≤ (10 : ℕ) := by decide
  have hκ : ((n:ℚ)-115) + ((11 * 10 + 5 : ℕ) : ℚ) ≤ n := by norm_num
  have hκ7 : ((n:ℚ)-115) + ((7 * 10 + 4 : ℕ) : ℚ) ≤ (n : ℚ) := by
    have : ((7 * 10 + 4 : ℕ) : ℚ) ≤ ((11 * 10 + 5 : ℕ) : ℚ) := by exact_mod_cast (by omega)
    linarith
  have H := wordHyp_Z T hτ hκ7 hX
  have hVl := hV.1.length_pos

  have e := P719.decomp (cZ T (tieCR T) (T.dec 1) A'' E B'') A'' B''
  have hm : P719.dM (cZ T (tieCR T) (T.dec 1) A'' E B'') A'' B'' =
      P719.mid (RankR.rankData T (tieCR T) (T.dec 1)) A'' E B'' := rfl
  rw [hm, hw] at e
  have hoff : off T (tieCR T) (T.dec 1) A'' E B'' = (P719.lcp (cZ T (tieCR T) (T.dec 1) A'' E B'') A'').length := rfl
  have hpwl : (GapMid.pw V 10).length = 10 * V.length := length_pw _ _
  have e' : cZ T (tieCR T) (T.dec 1) A'' E B'' = (P719.lcp (cZ T (tieCR T) (T.dec 1) A'' E B'') A'' ++ L₁) ++ GapMid.pw V 10 ++
      (R₁ ++ P719.dQ (cZ T (tieCR T) (T.dec 1) A'' E B'') A'' B'') := by
    conv_lhs => rw [e]
    simp only [List.append_assoc]
  have hWs := GapMid.seg_eq e'
  have hCl := congrArg List.length e'
  simp only [List.length_append] at hWs hCl
  rw [hpwl, ← hoff] at hWs
  rw [hpwl, ← hoff] at hCl
  have hMne : P719.dM (cZ T (tieCR T) (T.dec 1) A'' E B'') A'' B'' ≠ [] := by
    rw [hm, hw]; intro h0
    have h1 := congrArg List.length h0
    simp only [List.length_append, hpwl, List.length_nil] at h1
    have : 1 * 1 ≤ 10 * V.length := Nat.mul_le_mul (by omega) hVl
    omega
  have hLpre : ∀ P' : Wd m, P' <+: RankR.canRw T (tieCR T) X → P' <+: L₀ →
      P'.length ≤ off T (tieCR T) (T.dec 1) A'' E B'' + L₁.length := by
    intro P' h1 h2
    rw [← hcZ] at h1
    have := pre_off h1 (h2.trans hL₀)
    omega
  have hRsuf : ∀ S' : Wd m, S' <:+ RankR.canRw T (tieCR T) X → S' <:+ R₀ →
      off T (tieCR T) (T.dec 1) A'' E B'' + L₁.length + 10 * V.length + S'.length ≤
        (RankR.canRw T (tieCR T) X).length := by
    intro S' h1 h2
    rw [← hcZ] at h1 ⊢
    have := suf_dQ h1 (h2.trans hR₀) hMne
    omega
  have hL : ¬ LongInP T (GoodX T (tieCR T) X) (RankR.canRw T (tieCR T) X)
      (off T (tieCR T) (T.dec 1) A'' E B'' + L₁.length)
      (off T (tieCR T) (T.dec 1) A'' E B'' + L₁.length + 10 * V.length) := by
    rintro ⟨L, u, R, a, h1, h2, h3, h4, h5, h6, h7, hg⟩
    exact hrem ⟨L, u, R, a, hcZ.trans h1, h2, h3, h4, h5, h6, h7, hg⟩
  change RunStretch T (tieCR T) X L₀ M (cZ T (tieCR T) (T.dec 1) A'' E B'') _ _
  change cZ T (tieCR T) (T.dec 1) A'' E B'' = _ at hcZ
  rw [hcZ] at hWs hCl ⊢
  exact run_stretch T (tieCR T)
    (physicalTurn_rankTwo T s.property.1 (s.property.2.2 rfl) odd (by decide) (by omega))
    hC hXe H hX.2 hκ hV hR (by decide) hWs (by omega) hL hLpre hRsuf

variable {m n : ℕ} (T : TowerFull m n 10 0 (1 : ℕ∞))

structure RankPlacement10 (A' E B' V : Wd m) (q : ℕ) where
  X : Wd m
  L : Wd m
  d : Wd m
  f : Wd m
  e : Wd m
  R : Wd m
  s : ℕ
  t : ℕ
  pp : ℕ
  qq : ℕ
  D₀ : Wd m
  D₁ : Wd m
  scan : X ∈ S47.SCan (ctxR T) ((n:ℚ)-115)
  old : X = L ++ (d++f++e) ++ R
  inLeft : L <+: A'
  inRight : R <:+ B'
  canon : Cw T (T.dec 1) A' E B' = canRw T (tieCR T) X
  leftRun : P719a.Lr d
  poor : GapMid2.Poor T f
  rightRun : P719a.Lr e
  cut : RunCutAt T (tieCR T) X L (d++f++e) (Cw T (T.dec 1) A' E B') q (q+10*V.length)
    s t pp qq D₀ D₁

variable {T} {A' E B' V : Wd m} {q : ℕ}

end BurnsideOdd.RankPlacement
