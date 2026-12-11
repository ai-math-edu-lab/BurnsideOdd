import BurnsideOdd.Tau11.LayoutProtected_protR
import BurnsideOdd.Tau11.LayoutProtected_genW

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPROT

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E S47h
open CLPREP.Sp11 (PWin)
open CLPREP (cutAt c0D c4D cntLD cntRD ClipLD ClipRD MMidRD RExD natArmsD natClipsD natMarksD
  natChargeD natArms ArmL ArmR Slot recutL recut1 recut2 recut3 recutR dslot_recut pair)

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
variable (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
variable {P wd S a v W₁ W₂ W₃ D₁ D₂ E₁ E₂ : Wd m}

theorem recut_capL (odd : n % 2 = 1) (floor : 413 ≤ n)
    (slot : Slot w g P wd S a v W₁ W₂ W₃ []) (two : natArms w g W₁ W₂ W₃ [] = 2)
    (ty : (ctxR s.val).Type2 P S v g.left D₁ D₂ W₁ W₂ E₁ E₂ W₃ g.right)
    (hM3 : g.middle = W₁ ++ W₂ ++ W₃) {K : ℕ} (pair : ol (pw w g slot.1.2.1) + 1 ≤ K)
    (inner : ol (pw w g slot.1.2.1) + 3 ≤ K ∨
      ((1 < nrG (pw w g slot.1.2.1) (EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃) ∧
          (recutL g D₁ W₁).length ≤ EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃ ∧
          EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃ ≤ (pw w g slot.1.2.1).qq) ∨
        (¬ (pw w g slot.1.2.1).ev < (pw w g slot.1.2.1).b ∧
          (pw w g slot.1.2.1).l₀.length + (pw w g slot.1.2.1).mid.length < (pw w g slot.1.2.1).qq ∧
          (recutL g D₁ W₁).length < (pw w g slot.1.2.1).qq))) :
    cntLD w g (recutL g D₁ W₁) ≤ K := by
  have hM : g.middle = W₁ ++ W₂ ++ W₃ ++ [] := slot.1.2.2.2.2.1
  obtain ⟨al, ar⟩ := arms_of_two w g two
  have vis := arms_vis w g slot.1.2.1 hM al ar
  obtain ⟨dec, -⟩ := dslot_recut floor slot ty hM3
  obtain ⟨A₀, D, tail, cA, hA₀, sD, nrd⟩ := leftReadR w g floor slot two ty
  have lz : recutL g D₁ W₁ <+: (pw w g slot.1.2.1).X :=
    ⟨recut1 D₁ D₂ W₁ ++ recut2 D₁ D₂ E₁ W₁ W₂ W₃ ++ recut3 E₁ E₂ W₃ ++ [] ++ recutR g E₁ E₂ W₃,
      by rw [show (pw w g slot.1.2.1).X = g.X from rfl, dec]; simp only [List.append_assoc]⟩
  have hl0 : (pw w g slot.1.2.1).pp < (pw w g slot.1.2.1).l₀.length := by
    have := vis.1; dsimp only [CLPREP.Sp11.PWin.near] at this; omega
  by_contra! many
  have hz : ∀ j, zf w (j+1) = zf w j + w.V.length := fun j => by
    simp only [zf, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  obtain ⟨j, hj, lo, hi⟩ : ∃ j, j + K ≤ 10 ∧ max w.q g.raw ≤ zf w j ∧
      zf w (j + K) + w.mark.length ≤ min (w.q + 11*w.V.length) (c0D g (recutL g D₁ W₁)) := by
    by_contra! hcon
    have := Sp12D.inside_card_le (K := K) hz (fun j hj ha hb => absurd hb (not_le.mpr (hcon j hj ha)))
    exact absurd this (not_le.mpr many)
  have zs : zf w (j + K) = zf w j + K * w.V.length := by simp only [zf, Nat.add_mul, Nat.add_assoc]
  have lp := length_pat (pw w g slot.1.2.1).Y (pw w g slot.1.2.1).w K
  have yl : (pw w g slot.1.2.1).Y.length = w.V.length := List.length_rotate ..
  rw [yl] at lp
  have wm : (pw w g slot.1.2.1).w.length = w.mark.length := rfl
  have wp := wpos floor w
  have pq := (pw w g slot.1.2.1).stretch.1.2.2.1
  have c0e := c0D_eq w g slot.1.2.1 (recutL g D₁ W₁)
  have hi1 := le_trans hi (min_le_right _ _)
  have hi2 := le_trans hi (min_le_left _ _)
  rw [zs, c0e] at hi1
  rw [zs] at hi2
  have lo' : g.raw ≤ zf w j := le_trans (le_max_right _ _) lo
  have pl := placeMidL (pw w g slot.1.2.1) floor (K := K) (j := j) (x := zf w j) hj rfl lo'
    (by rw [lp]; dsimp only [pw, zf, AssemblyGeometry.Window.mark, AssemblyGeometry.Window.q, AssemblyGeometry.ProductCuts.raw, CLPREP.Sp11.PWin.c, CLPREP.Sp11.PWin.b, CLPREP.Sp11.PWin.Y, CLPREP.Sp11.PWin.w, CLPREP.Sp11.PWin.q, CLPREP.Sp11.PWin.T, CLPREP.Sp11.PWin.dec] at *; omega)
    (by rw [lp]; dsimp only [pw, zf, AssemblyGeometry.Window.mark, AssemblyGeometry.Window.q, AssemblyGeometry.ProductCuts.raw, CLPREP.Sp11.PWin.c, CLPREP.Sp11.PWin.b, CLPREP.Sp11.PWin.Y, CLPREP.Sp11.PWin.w, CLPREP.Sp11.PWin.q, CLPREP.Sp11.PWin.T, CLPREP.Sp11.PWin.dec] at *; omega)
  apply left_test_atL (pw w g slot.1.2.1) odd floor (Ec := EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃) lz hl0 cA hA₀ pl
    (by rw [lp]
        dsimp only [pw, zf, AssemblyGeometry.Window.mark, AssemblyGeometry.Window.q, AssemblyGeometry.ProductCuts.raw, CLPREP.Sp11.PWin.c, CLPREP.Sp11.PWin.b, CLPREP.Sp11.PWin.Y, CLPREP.Sp11.PWin.w, CLPREP.Sp11.PWin.q, CLPREP.Sp11.PWin.T, CLPREP.Sp11.PWin.dec] at *
        by_cases hpk : g.pp < max g.pp (min (recutL g D₁ W₁).length g.qq)
        · omega
        · omega)
    pair (by rcases inner with h | h; exacts [Or.inl h, Or.inr ⟨h, sD, nrd⟩])

theorem tenLR11 (odd : n % 2 = 1) (floor : 413 ≤ n) (slot : Slot w g P wd S a v W₁ W₂ W₃ [])
    (two : natArms w g W₁ W₂ W₃ [] = 2) : TenLR11 w g P S v W₁ W₂ W₃ := by
  intro D₁ D₂ E₁ E₂ ty hM3 twoR clip nr t
  have hM : g.middle = W₁ ++ W₂ ++ W₃ ++ [] := slot.1.2.2.2.2.1
  obtain ⟨al, ar⟩ := arms_of_two w g two
  have vis := arms_vis w g slot.1.2.1 hM al ar
  have strictO := strict_of_armR w g slot.1.2.1 hM ar
  obtain ⟨alR, arR⟩ := arms_of_twoD w g twoR
  obtain ⟨dec, -⟩ := dslot_recut floor slot ty hM3
  have hEq : EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃ < (pw w g slot.1.2.1).qq ∧ EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃ < (pw w g slot.1.2.1).far := by
    have h := arR; unfold ArmRD at h
    rw [c4D_eq w g slot.1.2.1 rfl] at h
    simp only [AssemblyGeometry.ProductCuts.rawEnd, AssemblyGeometry.ProductCuts.raw] at h
    change _ < min _ (g.s₀ + g.sL.length + (g.qq - g.pp)) at h
    change EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃ < g.qq ∧ EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃ < g.pp + (min (w.q + 11 * w.V.length) (g.s₀ + g.sL.length + (g.qq - g.pp)) - (g.s₀ + g.sL.length))
    simp only [EcR, List.length_nil, Nat.add_zero] at h ⊢
    dsimp only [pw] at h
    omega
  have hLE : (recutL g D₁ W₁).length ≤ EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃ := by simp only [EcR]; omega
  have hll : (pw w g slot.1.2.1).l₀.length ≤ (recutL g D₁ W₁).length := by
    change g.left.length ≤ _; simp only [recutL, List.length_append]; omega
  have hl0 : (pw w g slot.1.2.1).pp < (pw w g slot.1.2.1).l₀.length := by
    have := vis.1; dsimp only [CLPREP.Sp11.PWin.near] at this; omega
  have hnear : (pw w g slot.1.2.1).near < (pw w g slot.1.2.1).l₀.length := vis.1
  have anchR : ¬ (pw w g slot.1.2.1).ev < (pw w g slot.1.2.1).b := fun hb => by
    apply nr; unfold ArmRD at arR
    exact ⟨lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le arR (min_le_left _ _)), hb⟩
  have b := recut_capL w g odd floor slot two ty hM3 (K := ol (pw w g slot.1.2.1) + 1) le_rfl
    (Or.inr (Or.inr ⟨anchR, strictO, by omega⟩))
  have hc : (pw w g slot.1.2.1).c < (pw w g slot.1.2.1).q := clip.1
  by_cases hle : (pw w g slot.1.2.1).leftEnd
  · have o2 : ol (pw w g slot.1.2.1) = 2 := by simp [ol, CLUnprep.outer, hc, hle]
    exact ⟨by omega, fun _ => hle⟩
  · have o1 : ol (pw w g slot.1.2.1) = 1 := by simp [ol, CLUnprep.outer, hc, hle]
    exact ⟨by omega, fun h3 => absurd h3 (by omega)⟩

set_option maxHeartbeats 1600000 in
theorem clip02R11 (odd : n % 2 = 1) (floor : 413 ≤ n) (slot : Slot w g P wd S a v W₁ W₂ W₃ [])
    (two : natArms w g W₁ W₂ W₃ [] = 2) :
    Clip02R11 w g P S v W₁ W₂ W₃ slot.1.2.1 := by
  intro D₁ D₂ E₁ E₂ ty hM3 twoR hl hr weak
  have hM : g.middle = W₁ ++ W₂ ++ W₃ ++ [] := slot.1.2.2.2.2.1
  obtain ⟨al, ar⟩ := arms_of_two w g two
  have vis := arms_vis w g slot.1.2.1 hM al ar
  have strictO := strict_of_armR w g slot.1.2.1 hM ar
  obtain ⟨alR, arR⟩ := arms_of_twoD w g twoR
  obtain ⟨dec, -⟩ := dslot_recut floor slot ty hM3
  have hEq : EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃ < (pw w g slot.1.2.1).qq ∧ EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃ < (pw w g slot.1.2.1).far := by
    have h := arR; unfold ArmRD at h
    rw [c4D_eq w g slot.1.2.1 rfl] at h
    simp only [AssemblyGeometry.ProductCuts.rawEnd, AssemblyGeometry.ProductCuts.raw] at h
    change _ < min _ (g.s₀ + g.sL.length + (g.qq - g.pp)) at h
    change EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃ < g.qq ∧ EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃ < g.pp + (min (w.q + 11 * w.V.length) (g.s₀ + g.sL.length + (g.qq - g.pp)) - (g.s₀ + g.sL.length))
    simp only [EcR, List.length_nil, Nat.add_zero] at h ⊢
    dsimp only [pw] at h
    omega
  have hLE : (recutL g D₁ W₁).length ≤ EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃ := by simp only [EcR]; omega
  have hll : (pw w g slot.1.2.1).l₀.length ≤ (recutL g D₁ W₁).length := by
    change g.left.length ≤ _; simp only [recutL, List.length_append]; omega
  have hl0 : (pw w g slot.1.2.1).pp < (pw w g slot.1.2.1).l₀.length := by
    have := vis.1; dsimp only [CLPREP.Sp11.PWin.near] at this; omega
  have hnear : (pw w g slot.1.2.1).near < (pw w g slot.1.2.1).l₀.length := vis.1
  have hR : (pw w g slot.1.2.1).X = ((recutL g D₁ W₁) ++ recut1 D₁ D₂ W₁ ++ recut2 D₁ D₂ E₁ W₁ W₂ W₃ ++
      recut3 E₁ E₂ W₃ ++ []) ++ recutR g E₁ E₂ W₃ := by change g.X = _; rw [dec]
  have hEc : EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃ + (recutR g E₁ E₂ W₃).length = (pw w g slot.1.2.1).X.length := by
    rw [hR]; simp only [EcR, List.length_append]
  have lz : (recutL g D₁ W₁) <+: (pw w g slot.1.2.1).X :=
    ⟨recut1 D₁ D₂ W₁ ++ recut2 D₁ D₂ E₁ W₁ W₂ W₃ ++ recut3 E₁ E₂ W₃ ++ [] ++ recutR g E₁ E₂ W₃,
      by rw [show (pw w g slot.1.2.1).X = g.X from rfl, dec]; simp only [List.append_assoc]⟩
  obtain ⟨A₀, D', tail, cA, hA₀, sD, nrd⟩ := leftReadR w g floor slot two ty
  obtain ⟨B₀, F, tailR, cB, hB₀, sF, nrdR⟩ := rightReadR w g floor slot two ty
  obtain ⟨xC, yC, eC, hxC, hyC, iC, jC⟩ : ∃ x y, natClipsD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] = x + y ∧ x ≤ 1 ∧
      y ≤ 1 ∧ (x = 1 ↔ ClipLD w g (recutL g D₁ W₁)) ∧ (y = 1 ↔ ClipRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) []) := pair
  obtain ⟨xK, yK, eK, hxK, hyK, iK, jK⟩ : ∃ x y, natChargeD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] = x + y ∧ x ≤ 1 ∧
      y ≤ 1 ∧ (x = 1 ↔ ClipLD w g (recutL g D₁ W₁) ∧ CLPREP.LE w ∧ 0 < cntLD w g (recutL g D₁ W₁)) ∧
      (y = 1 ↔ ClipRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] ∧ RExD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] ∧ 0 < cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) []) := pair
  have eM : natMarksD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] = cntLD w g (recutL g D₁ W₁) + cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] - natChargeD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] := rfl
  have c2 : natClipsD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] = 2 := by have := iC.mpr hl; have := jC.mpr hr; omega
  have kL : xK ≤ cntLD w g (recutL g D₁ W₁) := by
    by_cases h : xK = 1
    · have := (iK.mp h).2.2; omega
    · omega
  have kR : yK ≤ cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] := by
    by_cases h : yK = 1
    · have := (jK.mp h).2.2; omega
    · omega
  obtain ⟨cL1, cL2⟩ := cntLD_le w g slot.1.2.1 (recutL g D₁ W₁)
  obtain ⟨cR1, cR2⟩ := cntRD_le w g slot.1.2.1 (L' := (recutL g D₁ W₁)) (W₁ := recut1 D₁ D₂ W₁)
    (W₂ := recut2 D₁ D₂ E₁ W₁ W₂ W₃) (W₃ := recut3 E₁ E₂ W₃) (W₄ := []) (Ec := EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃) rfl
  have nlR := nlG_le_cntLD w g slot.1.2.1 floor (recutL g D₁ W₁)
  have nrR := nrG_le_cntRD w g slot.1.2.1 floor (L' := (recutL g D₁ W₁)) (W₁ := recut1 D₁ D₂ W₁)
    (W₂ := recut2 D₁ D₂ E₁ W₁ W₂ W₃) (W₃ := recut3 E₁ E₂ W₃) (W₄ := []) (Ec := EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃) rfl
  have tenL : TenLD w g (recutL g D₁ W₁) → cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] = 0 := fun t =>
    cntRD_zero_of_ten w g floor (W₁ := recut1 D₁ D₂ W₁) (W₂ := recut2 D₁ D₂ E₁ W₁ W₂ W₃)
      (W₃ := recut3 E₁ E₂ W₃) (W₄ := []) t
  have tenR : MMidRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] → 0 < cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] → yK = 1 := fun h p => jK.mpr ⟨hr, Or.inr h, p⟩
  have noRE : MMidRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] → ¬ (pw w g slot.1.2.1).rightEnd := fun h =>
    not_re_ten (pw w g slot.1.2.1) floor (by
      have := h.2
      show w.q + w.kr % w.V.length + 10 * w.V.length + w.mark.length ≤ w.q + 11 * w.V.length
      omega)
  have hcL : (pw w g slot.1.2.1).c < (pw w g slot.1.2.1).q := hl.1
  have hcR : (pw w g slot.1.2.1).ev < (pw w g slot.1.2.1).b := hr.2
  have capL : cntLD w g (recutL g D₁ W₁) ≤ ol (pw w g slot.1.2.1) + 3 :=
    recut_capL w g odd floor slot two ty hM3 (K := ol (pw w g slot.1.2.1) + 3) (by omega) (Or.inl le_rfl)
  have capR : nrG (pw w g slot.1.2.1) (EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃) ≤ orr (pw w g slot.1.2.1) + 3 :=
    right_test_gen (pw w g slot.1.2.1) odd floor (Lc := (recutL g D₁ W₁).length) hR hEc hEq.1.le strictO cB hB₀ (by omega)
      (Or.inl le_rfl : orr (pw w g slot.1.2.1) + 3 ≤ orr (pw w g slot.1.2.1) + 3 ∨ _)
  have olv : (CLPREP.LE w → ol (pw w g slot.1.2.1) = 2) ∧ (¬ CLPREP.LE w → ol (pw w g slot.1.2.1) = 1) :=
    ⟨fun h => by simp [ol, CLUnprep.outer, hcL, show (pw w g slot.1.2.1).leftEnd from h],
     fun h => by simp [ol, CLUnprep.outer, hcL, show ¬ (pw w g slot.1.2.1).leftEnd from h]⟩
  have orv : (CLPREP.RE w → orr (pw w g slot.1.2.1) = 2) ∧ (¬ CLPREP.RE w → orr (pw w g slot.1.2.1) = 1) :=
    ⟨fun h => by simp [orr, CLUnprep.outer, hcR, show (pw w g slot.1.2.1).rightEnd from h],
     fun h => by simp [orr, CLUnprep.outer, hcR, show ¬ (pw w g slot.1.2.1).rightEnd from h]⟩
  have rightN : ∀ K', nrG (pw w g slot.1.2.1) (EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃) ≤ orr (pw w g slot.1.2.1) + K' → cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] - yK ≤ K' + 1 := by
    intro K' hb
    by_cases t : MMidRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) []
    · have o1 := orv.2 (noRE t)
      by_cases p : 0 < cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) []
      · have := tenR t p; omega
      · omega
    · have := cR2 t
      by_cases hre : CLPREP.RE w
      · have := orv.1 hre
        by_cases p : 0 < cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) []
        · have := jK.mpr ⟨hr, Or.inl hre, p⟩; omega
        · omega
      · have := orv.2 hre; omega
  have leftN : ∀ K', cntLD w g (recutL g D₁ W₁) ≤ ol (pw w g slot.1.2.1) + K' → cntLD w g (recutL g D₁ W₁) - xK ≤ K' + 1 := by
    intro K' hb
    by_cases hle : CLPREP.LE w
    · have := olv.1 hle
      by_cases p : 0 < cntLD w g (recutL g D₁ W₁)
      · have := iK.mpr ⟨hl, hle, p⟩; omega
      · omega
    · have := olv.2 hle; omega
  rcases weak with wl | wr
  · rcases Nat.lt_or_ge (nlG (pw w g slot.1.2.1) (recutL g D₁ W₁).length) 1 with l0 | l1
    · by_cases t : TenLD w g (recutL g D₁ W₁)
      · have := tenL t; omega
      · have := cL2 t
        have := rightN 3 capR
        omega
    · have one : 0 < nlG (pw w g slot.1.2.1) (recutL g D₁ W₁).length := by omega
      have b := right_testW_gen (pw w g slot.1.2.1) odd floor hR hEc hEq.1.le strictO cB hB₀ (K := orr (pw w g slot.1.2.1) + 2) (by omega)
        (by omega) (blk_right_one_gen (pw w g slot.1.2.1) floor hLE one le_rfl) sF nrdR
      by_cases t : TenLD w g (recutL g D₁ W₁)
      · have := tenL t; omega
      · have := cL2 t
        have := rightN 2 b
        omega
  · rcases Nat.lt_or_ge (nrG (pw w g slot.1.2.1) (EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃)) 1 with r0 | r1
    · have := leftN 3 capL
      have zr : cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] - yK = 0 := by
        by_cases t : MMidRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) []
        · by_cases p : 0 < cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) []
          · have := tenR t p; omega
          · omega
        · have := cR2 t; omega
      omega
    · have one : 0 < nrG (pw w g slot.1.2.1) (EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃) := by omega
      have b := left_testW_gen (pw w g slot.1.2.1) odd floor lz hl0 cA hA₀ (K := ol (pw w g slot.1.2.1) + 2) (by omega)
        (by omega) (blk_left_one_gen (pw w g slot.1.2.1) floor hLE one le_rfl) sD nrd
      have nt : ¬ TenLD w g (recutL g D₁ W₁) := fun t => by have := tenL t; omega
      have := cL2 nt
      have := leftN 2 (by omega)
      have o1 : 1 ≤ orr (pw w g slot.1.2.1) := by
        by_cases h : CLPREP.RE w
        · have := orv.1 h; omega
        · have := orv.2 h; omega
      have := rightN 0 (by omega)
      omega

theorem twoArmProtectR_of2 (odd : n % 2 = 1) (floor : 413 ≤ n) {W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (two0 : natArms w g W₁ W₂ W₃ W₄ = 2)
    (az : AnchZeroR11 w g P S v W₁ W₂ W₃) :
    CLPREP.TwoArmProtectR w g P wd S a v W₁ W₂ W₃ W₄ := by
  intro D₁ D₂ E₁ E₂ ty hM3 h4 twoR
  subst h4
  exact twoArmProtectR_of w g odd floor slot two0 az (clip02R11 w g odd floor slot two0)
    (tenLR11 w g odd floor slot two0) D₁ D₂ E₁ E₂ ty hM3 rfl twoR

end BurnsideOdd.CLPROT
