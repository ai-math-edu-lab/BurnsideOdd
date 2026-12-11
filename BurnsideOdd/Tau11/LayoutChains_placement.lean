import BurnsideOdd.Tau11.LayoutCheck
import BurnsideOdd.Sp12XTerminal
import BurnsideOdd.Tau11.StreamStage

namespace BurnsideOdd.LayoutChains

open RankCtx RankR Ind S71 S71b S71c S71d L510 CanAlt GapMid WinLow Align Sp12X Sp12C RunCls
variable {m n : ℕ}

open private run_stretch from BurnsideOdd.Sp12XStretch in
open Sp12C RunCls in
theorem rankTwo_stretch11 (s : Final5.Stage3 m n 11 1) (odd : n%2=1) (hn : 413 ≤ n)
    {A B A'' E B'' V a₀ a₁ X₁ L₁ R₁ X L₀ M R₀ : Wd m} {kr mm : ℕ}
    (pre : Pre s.val (tieCR s.val) (s.val.dec 1) A B A'' E B'' V a₀ a₁ X₁ kr mm 11 L₁ R₁)
    (hX : X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-126)) (hXe : X=L₀++M++R₀)
    (hL₀ : L₀ <+: A'') (hR₀ : R₀ <:+ B'') (hcZ : Cw s.val (s.val.dec 1) A'' E B''=canRw s.val (tieCR s.val) X) :
    RunStretch s.val (tieCR s.val) X L₀ M (Cw s.val (s.val.dec 1) A'' E B'')
      (q0 s.val (s.val.dec 1) A'' E B'' L₁) (q0 s.val (s.val.dec 1) A'' E B'' L₁ + 11*V.length) := by
  let T := s.val
  change cZ T (tieCR T) (T.dec 1) A'' E B'' = canRw T (tieCR T) X at hcZ
  change RunStretch T (tieCR T) X L₀ M (cZ T (tieCR T) (T.dec 1) A'' E B'')
    (off T (tieCR T) (T.dec 1) A'' E B'' + L₁.length) (off T (tieCR T) (T.dec 1) A'' E B'' + L₁.length + 11*V.length)
  obtain ⟨_,hV,hR,hw,nolong⟩ := pre
  have hrem := noRemHitW_of_noLong T (tieCR T) (X := X) nolong
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hτ : 5 ≤ (11 : ℕ) := by decide
  have hκ : ((n:ℚ)-126) + ((11 * 11 + 5 : ℕ) : ℚ) ≤ n := by norm_num
  have hκ7 : ((n:ℚ)-126) + ((7 * 11 + 4 : ℕ) : ℚ) ≤ (n : ℚ) := by
    have : ((7 * 11 + 4 : ℕ) : ℚ) ≤ ((11 * 11 + 5 : ℕ) : ℚ) := by exact_mod_cast (by omega)
    linarith
  have H := wordHyp_Z T hτ hκ7 hX
  have hVl := hV.1.length_pos
  have e := P719.decomp (cZ T (tieCR T) (T.dec 1) A'' E B'') A'' B''
  have hm : P719.dM (cZ T (tieCR T) (T.dec 1) A'' E B'') A'' B'' =
      P719.mid (RankR.rankData T (tieCR T) (T.dec 1)) A'' E B'' := rfl
  rw [hm, hw] at e
  have hoff : off T (tieCR T) (T.dec 1) A'' E B'' = (P719.lcp (cZ T (tieCR T) (T.dec 1) A'' E B'') A'').length := rfl
  have hpwl : (GapMid.pw V 11).length = 11 * V.length := length_pw _ _
  have e' : cZ T (tieCR T) (T.dec 1) A'' E B'' = (P719.lcp (cZ T (tieCR T) (T.dec 1) A'' E B'') A'' ++ L₁) ++ GapMid.pw V 11 ++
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
    have : 1 * 1 ≤ 11 * V.length := Nat.mul_le_mul (by omega) hVl
    omega
  have hLpre : ∀ P' : Wd m, P' <+: RankR.canRw T (tieCR T) X → P' <+: L₀ →
      P'.length ≤ off T (tieCR T) (T.dec 1) A'' E B'' + L₁.length := by
    intro P' h1 h2
    rw [← hcZ] at h1
    have := pre_off h1 (h2.trans hL₀)
    omega
  have hRsuf : ∀ S' : Wd m, S' <:+ RankR.canRw T (tieCR T) X → S' <:+ R₀ →
      off T (tieCR T) (T.dec 1) A'' E B'' + L₁.length + 11 * V.length + S'.length ≤
        (RankR.canRw T (tieCR T) X).length := by
    intro S' h1 h2
    rw [← hcZ] at h1 ⊢
    have := suf_dQ h1 (h2.trans hR₀) hMne
    omega
  have hL : ¬ LongInP T (GoodX T (tieCR T) X) (RankR.canRw T (tieCR T) X)
      (off T (tieCR T) (T.dec 1) A'' E B'' + L₁.length)
      (off T (tieCR T) (T.dec 1) A'' E B'' + L₁.length + 11 * V.length) := by
    rintro ⟨L, u, R, a, h1, h2, h3, h4, h5, h6, h7, hg⟩
    exact hrem ⟨L, u, R, a, hcZ.trans h1, h2, h3, h4, h5, h6, h7, hg⟩
  change RunStretch T (tieCR T) X L₀ M (cZ T (tieCR T) (T.dec 1) A'' E B'') _ _
  change cZ T (tieCR T) (T.dec 1) A'' E B'' = _ at hcZ
  rw [hcZ] at hWs hCl ⊢
  exact run_stretch T (tieCR T)
    (physicalTurn_rankTwo T s.property.1 (s.property.2.2 rfl) odd (by decide) (by omega))
    hC hXe H hX.2 hκ hV hR (by decide) hWs (by omega) hL hLpre hRsuf

variable {m n : ℕ} (T : TowerFull m n 11 0 (1 : ℕ∞))

structure RankPlacement11 (A' E B' V : Wd m) (q : ℕ) where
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
  scan : X ∈ S47.SCan (ctxR T) ((n:ℚ)-126)
  old : X = L ++ (d++f++e) ++ R
  inLeft : L <+: A'
  inRight : R <:+ B'
  canon : Cw T (T.dec 1) A' E B' = canRw T (tieCR T) X
  leftRun : P719a.Lr d
  poor : GapMid2.Poor T f
  rightRun : P719a.Lr e
  cut : RunCutAt T (tieCR T) X L (d++f++e) (Cw T (T.dec 1) A' E B') q (q+11*V.length)
    s t pp qq D₀ D₁

variable {T} {A' E B' V : Wd m} {q : ℕ}

namespace RankPlacement11

noncomputable section

variable (g : RankPlacement11 T A' E B' V q)

def leftText := leftWing (Cw T (T.dec 1) A' E B') g.D₀ g.L q g.s g.pp g.qq
def midText := midSlice g.L (g.d++g.f++g.e) g.pp g.qq
def rightText := rightWing (Cw T (T.dec 1) A' E B') g.D₁ g.L (g.d++g.f++g.e) g.R
  (q+11*V.length) g.t g.pp g.qq
def fromCut := q-min q g.s
def toCut := q+11*V.length-min q g.s
def leftPart := seg g.leftText g.fromCut g.toCut
def seamPart := seg g.midText (g.fromCut-g.leftText.length) (g.toCut-g.leftText.length)
def rightPart := seg g.rightText (g.fromCut-(g.leftText.length+g.midText.length))
  (g.toCut-(g.leftText.length+g.midText.length))

theorem spell (win : seg (Cw T (T.dec 1) A' E B') q (q+11*V.length) = GapMid.pw V 11)
    (len : q+11*V.length ≤ (Cw T (T.dec 1) A' E B').length) :
    GapMid.pw V 11 = g.leftPart ++ g.seamPart ++ g.rightPart := by
  obtain ⟨st,tl,_,_,pq,_,eq,_⟩ := g.cut
  have w := window_eq win (by omega) len st tl pq eq g.old
  change GapMid.pw V 11 = seg (g.leftText++g.midText++g.rightText) g.fromCut g.toCut at w
  have le : g.fromCut ≤ g.toCut := by unfold fromCut toCut; omega
  rwa [seg_concat _ _ le,seg_concat _ _ le,List.length_append] at w

end

end RankPlacement11

theorem placement {s : Final5.Stage3 m n 11 1} (odd : n%2=1) (floor : 413 ≤ n)
    (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) :
    Nonempty (RankPlacement11 s.val w.left w.side w.right w.V w.q) := by
  obtain ⟨l,d,f,e,r,eq,lp,rs,ld,pf,le⟩ := LayoutCheck.rank_two_seam odd floor w g
  obtain ⟨fw,_⟩ := g.win.1.2.2.2.1
  have scan := fw.2.2.2.2.1
  have can := fw.2.2.2.2.2.2.1
  have spell : g.X = l ++ (d++f++e) ++ r := by simpa only [List.append_assoc] using eq
  obtain ⟨u,v,p,q,D,E,cut⟩ := rankTwo_stretch11 s odd floor w.pre scan spell lp rs can
  exact ⟨⟨g.X,l,d,f,e,r,u,v,p,q,D,E,scan,spell,lp,rs,can,ld,pf,le,cut⟩⟩

end BurnsideOdd.LayoutChains
