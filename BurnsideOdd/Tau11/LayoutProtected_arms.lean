import BurnsideOdd.Tau11.LayoutProtected_protR2

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPROT

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E S47h
open CLPREP.Sp11 (PWin)
open CLPREP (cutAt c0D c4D cntLD cntRD ClipLD ClipRD MMidRD RExD natArmsD natClipsD natMarksD
  natChargeD natArms ArmL ArmR Slot pair)

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
variable (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)

def LRd (L : Wd m) : Prop :=
  ∃ A₀ D tail : Wd m, A₀ ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1+1))).Can ∧
    A₀ = L ++ D ++ tail ∧ S47.Short (ctxR s.val) 11 D ∧ ¬ CLUnprep.Reads34 (ctxR s.val) (L ++ D) tail

def RRd (R : Wd m) : Prop :=
  ∃ B₀ F tail : Wd m, B₀ ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1+1))).Can ∧
    winv (ctxR s.val).inv B₀ = winv (ctxR s.val).inv R ++ F ++ tail ∧ S47.Short (ctxR s.val) 11 F ∧
    ¬ CLUnprep.Reads34 (ctxR s.val) (winv (ctxR s.val).inv R ++ F) tail

abbrev EcG (Lx A1 A2 A3 A4 : Wd m) : ℕ := Lx.length + A1.length + A2.length + A3.length + A4.length

variable {P wd S a v W₁ W₂ W₃ W₄ Lx A1 A2 A3 A4 Rx : Wd m}

theorem capLG (odd : n % 2 = 1) (floor : 413 ≤ n)
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (two : natArms w g W₁ W₂ W₃ W₄ = 2)
    (dec : g.X = Lx ++ A1 ++ A2 ++ A3 ++ A4 ++ Rx) (hll : g.left.length ≤ Lx.length)
    (lr : LRd (s := s) Lx) (rr : RRd (s := s) Rx) (twoR : natArmsD w g Lx A1 A2 A3 A4 = 2) {K : ℕ} (pair : ol (pw w g slot.1.2.1) + 1 ≤ K)
    (inner : ol (pw w g slot.1.2.1) + 3 ≤ K ∨
      ((1 < nrG (pw w g slot.1.2.1) (EcG Lx A1 A2 A3 A4) ∧ Lx.length ≤ EcG Lx A1 A2 A3 A4 ∧ EcG Lx A1 A2 A3 A4 ≤ (pw w g slot.1.2.1).qq) ∨
        (¬ (pw w g slot.1.2.1).ev < (pw w g slot.1.2.1).b ∧ (pw w g slot.1.2.1).l₀.length + (pw w g slot.1.2.1).mid.length < (pw w g slot.1.2.1).qq ∧ Lx.length < (pw w g slot.1.2.1).qq))) :
    cntLD w g Lx ≤ K := by
  have hM : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  obtain ⟨al, ar⟩ := arms_of_two w g two
  have vis := arms_vis w g slot.1.2.1 hM al ar
  obtain ⟨A₀, D, tail, cA, hA₀, sD, nrd⟩ := id lr
  have lz : Lx <+: (pw w g slot.1.2.1).X :=
    ⟨A1 ++ A2 ++ A3 ++ A4 ++ Rx,
      by rw [show (pw w g slot.1.2.1).X = g.X from rfl, dec]; simp only [List.append_assoc]⟩
  have hl0 : (pw w g slot.1.2.1).pp < (pw w g slot.1.2.1).l₀.length := by
    have := vis.1; dsimp only [CLPREP.Sp11.PWin.near] at this; omega
  by_contra! many
  have hz : ∀ j, zf w (j+1) = zf w j + w.V.length := fun j => by
    simp only [zf, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  obtain ⟨j, hj, lo, hi⟩ : ∃ j, j + K ≤ 10 ∧ max w.q g.raw ≤ zf w j ∧
      zf w (j + K) + w.mark.length ≤ min (w.q + 11*w.V.length) (c0D g Lx) := by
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
  have c0e := c0D_eq w g slot.1.2.1 Lx
  have hi1 := le_trans hi (min_le_right _ _)
  have hi2 := le_trans hi (min_le_left _ _)
  rw [zs, c0e] at hi1
  rw [zs] at hi2
  have lo' : g.raw ≤ zf w j := le_trans (le_max_right _ _) lo
  have pl := placeMidL (pw w g slot.1.2.1) floor (K := K) (j := j) (x := zf w j) hj rfl lo'
    (by rw [lp]; dsimp only [pw, zf, AssemblyGeometry.Window.mark, AssemblyGeometry.Window.q, AssemblyGeometry.ProductCuts.raw, CLPREP.Sp11.PWin.c, CLPREP.Sp11.PWin.b, CLPREP.Sp11.PWin.Y, CLPREP.Sp11.PWin.w, CLPREP.Sp11.PWin.q, CLPREP.Sp11.PWin.T, CLPREP.Sp11.PWin.dec] at *; omega)
    (by rw [lp]; dsimp only [pw, zf, AssemblyGeometry.Window.mark, AssemblyGeometry.Window.q, AssemblyGeometry.ProductCuts.raw, CLPREP.Sp11.PWin.c, CLPREP.Sp11.PWin.b, CLPREP.Sp11.PWin.Y, CLPREP.Sp11.PWin.w, CLPREP.Sp11.PWin.q, CLPREP.Sp11.PWin.T, CLPREP.Sp11.PWin.dec] at *; omega)
  apply left_test_atL (pw w g slot.1.2.1) odd floor (Ec := EcG Lx A1 A2 A3 A4) lz hl0 cA hA₀ pl
    (by rw [lp]
        dsimp only [pw, zf, AssemblyGeometry.Window.mark, AssemblyGeometry.Window.q, AssemblyGeometry.ProductCuts.raw, CLPREP.Sp11.PWin.c, CLPREP.Sp11.PWin.b, CLPREP.Sp11.PWin.Y, CLPREP.Sp11.PWin.w, CLPREP.Sp11.PWin.q, CLPREP.Sp11.PWin.T, CLPREP.Sp11.PWin.dec] at *
        by_cases hpk : g.pp < max g.pp (min Lx.length g.qq)
        · omega
        · omega)
    pair (by rcases inner with h | h; exacts [Or.inl h, Or.inr ⟨h, sD, nrd⟩])

theorem prot_clipLG (odd : n % 2 = 1) (floor : 413 ≤ n)
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (two : natArms w g W₁ W₂ W₃ W₄ = 2)
    (dec : g.X = Lx ++ A1 ++ A2 ++ A3 ++ A4 ++ Rx) (hll : g.left.length ≤ Lx.length)
    (lr : LRd (s := s) Lx) (rr : RRd (s := s) Rx) (twoR : natArmsD w g Lx A1 A2 A3 A4 = 2) (clip : ClipLD w g Lx)
    (opp : 1 < nrG (pw w g slot.1.2.1) (EcG Lx A1 A2 A3 A4) ∨ (¬ ClipRD w g Lx A1 A2 A3 A4 ∧ ¬ TenLD w g Lx)) :
    cntLD w g Lx ≤ 3 ∧ (cntLD w g Lx = 3 → CLPREP.LE w) := by
  have hM : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  obtain ⟨al, ar⟩ := arms_of_two w g two
  have vis := arms_vis w g slot.1.2.1 hM al ar
  have strictO := strict_of_armR w g slot.1.2.1 hM ar
  obtain ⟨alR, arR⟩ := arms_of_twoD w g twoR
  obtain ⟨A₀, D, tail, cA, hA₀, sD, nrd⟩ := id lr
  have hEq : EcG Lx A1 A2 A3 A4 < (pw w g slot.1.2.1).qq := by
    have h := arR; unfold ArmRD at h
    rw [c4D_eq w g slot.1.2.1 rfl] at h
    simp only [AssemblyGeometry.ProductCuts.rawEnd, AssemblyGeometry.ProductCuts.raw] at h
    change _ < min _ (g.s₀ + g.sL.length + (g.qq - g.pp)) at h
    change EcG Lx A1 A2 A3 A4 < g.qq
    simp only [EcG] at h ⊢
    dsimp only [pw] at h
    omega
  have lz : Lx <+: (pw w g slot.1.2.1).X :=
    ⟨A1 ++ A2 ++ A3 ++ A4 ++ Rx,
      by rw [show (pw w g slot.1.2.1).X = g.X from rfl, dec]; simp only [List.append_assoc]⟩
  have hl0 : (pw w g slot.1.2.1).pp < (pw w g slot.1.2.1).l₀.length := by
    have := vis.1; dsimp only [CLPREP.Sp11.PWin.near] at this; omega
  have anchR : ¬ ClipRD w g Lx A1 A2 A3 A4 →
      ¬ (pw w g slot.1.2.1).ev < (pw w g slot.1.2.1).b := fun h hb => by
    apply h; unfold ArmRD at arR
    exact ⟨lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le arR (min_le_left _ _)), hb⟩
  have b := left_test_gen (pw w g slot.1.2.1) odd floor (Ec := EcG Lx A1 A2 A3 A4) lz hl0 cA hA₀
    (K := ol (pw w g slot.1.2.1) + 1) le_rfl
    (Or.inr ⟨by
      rcases opp with h | ⟨h, -⟩
      · exact Or.inl ⟨h, by simp only [EcG]; omega, hEq.le⟩
      · exact Or.inr ⟨anchR h, strictO, by simp only [EcG] at hEq; omega⟩, sD, nrd⟩)
  obtain ⟨c1, c2⟩ := cntLD_le w g slot.1.2.1 Lx
  have noten : ¬ TenLD w g Lx := by
    rcases opp with h | ⟨-, h⟩
    · intro t
      have z := cntRD_zero_of_ten w g floor (W₁ := A1) (W₂ := A2)
        (W₃ := A3) (W₄ := A4) t
      have := nrG_le_cntRD w g slot.1.2.1 floor (L' := Lx) (W₁ := A1)
        (W₂ := A2) (W₃ := A3) (W₄ := A4) (Ec := EcG Lx A1 A2 A3 A4) rfl
      omega
    · exact h
  have c3 := c2 noten
  have hc : (pw w g slot.1.2.1).c < (pw w g slot.1.2.1).q := clip.1
  by_cases hle : (pw w g slot.1.2.1).leftEnd
  · have o2 : ol (pw w g slot.1.2.1) = 2 := by simp [ol, CLUnprep.outer, hc, hle]
    exact ⟨by omega, fun _ => hle⟩
  · have o1 : ol (pw w g slot.1.2.1) = 1 := by simp [ol, CLUnprep.outer, hc, hle]
    exact ⟨by omega, fun h3 => absurd h3 (by omega)⟩

theorem prot_clipRG (odd : n % 2 = 1) (floor : 413 ≤ n)
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (two : natArms w g W₁ W₂ W₃ W₄ = 2)
    (dec : g.X = Lx ++ A1 ++ A2 ++ A3 ++ A4 ++ Rx) (hll : g.left.length ≤ Lx.length)
    (lr : LRd (s := s) Lx) (rr : RRd (s := s) Rx) (twoR : natArmsD w g Lx A1 A2 A3 A4 = 2) (clip : ClipRD w g Lx A1 A2 A3 A4)
    (opp : 1 < nlG (pw w g slot.1.2.1) Lx.length ∨ ¬ ClipLD w g Lx) :
    cntRD w g Lx A1 A2 A3 A4 ≤ 3 ∧ (cntRD w g Lx A1 A2 A3 A4 = 3 → RExD w g Lx A1 A2 A3 A4) := by
  have hM : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  obtain ⟨al, ar⟩ := arms_of_two w g two
  have vis := arms_vis w g slot.1.2.1 hM al ar
  have strictO := strict_of_armR w g slot.1.2.1 hM ar
  obtain ⟨alR, arR⟩ := arms_of_twoD w g twoR
  obtain ⟨B₀, F, tail, cB, hB₀, sF, nrd⟩ := id rr
  have hEq : EcG Lx A1 A2 A3 A4 < (pw w g slot.1.2.1).qq := by
    have h := arR; unfold ArmRD at h
    rw [c4D_eq w g slot.1.2.1 rfl] at h
    simp only [AssemblyGeometry.ProductCuts.rawEnd, AssemblyGeometry.ProductCuts.raw] at h
    change _ < min _ (g.s₀ + g.sL.length + (g.qq - g.pp)) at h
    change EcG Lx A1 A2 A3 A4 < g.qq
    simp only [EcG] at h ⊢
    dsimp only [pw] at h
    omega
  have hR : (pw w g slot.1.2.1).X = (Lx ++ A1 ++ A2 ++
      A3 ++ A4) ++ Rx := by change g.X = _; rw [dec]
  have hEc : EcG Lx A1 A2 A3 A4 + (Rx).length = (pw w g slot.1.2.1).X.length := by
    rw [hR]; simp only [EcG, List.length_append]
  have hl0 : (pw w g slot.1.2.1).pp < (pw w g slot.1.2.1).l₀.length := by
    have := vis.1; dsimp only [CLPREP.Sp11.PWin.near] at this; omega
  have hll' : (pw w g slot.1.2.1).l₀.length ≤ Lx.length := hll
  have anchL : ¬ ClipLD w g Lx → ¬ (pw w g slot.1.2.1).c < (pw w g slot.1.2.1).q :=
    fun h hc => by
      apply h; unfold ArmLD at alR
      exact ⟨hc, lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le alR (min_le_right _ _))⟩
  have b := right_test_gen (pw w g slot.1.2.1) odd floor (Lc := Lx.length) hR hEc hEq.le strictO
    cB hB₀ (K := orr (pw w g slot.1.2.1) + 1) le_rfl
    (Or.inr ⟨by
      rcases opp with h | h
      · exact Or.inl ⟨h, by simp only [EcG]; omega⟩
      · exact Or.inr ⟨anchL h, hl0, by simp only [EcG]; omega⟩, sF, nrd⟩)
  obtain ⟨c1, c2⟩ := cntRD_le w g slot.1.2.1 (L' := Lx) (W₁ := A1)
    (W₂ := A2) (W₃ := A3) (W₄ := A4) (Ec := EcG Lx A1 A2 A3 A4) rfl
  have c3 := nrG_le_cntRD w g slot.1.2.1 floor (L' := Lx) (W₁ := A1)
    (W₂ := A2) (W₃ := A3) (W₄ := A4) (Ec := EcG Lx A1 A2 A3 A4) rfl
  have hc : (pw w g slot.1.2.1).ev < (pw w g slot.1.2.1).b := clip.2
  have e : nrG (pw w g slot.1.2.1) (EcG Lx A1 A2 A3 A4) ≤ 3 ∧
      (nrG (pw w g slot.1.2.1) (EcG Lx A1 A2 A3 A4) = 3 → CLPREP.RE w) := by
    by_cases hre : (pw w g slot.1.2.1).rightEnd
    · have o2 : orr (pw w g slot.1.2.1) = 2 := by simp [orr, CLUnprep.outer, hc, hre]
      exact ⟨by omega, fun _ => hre⟩
    · have o1 : orr (pw w g slot.1.2.1) = 1 := by simp [orr, CLUnprep.outer, hc, hre]
      exact ⟨by omega, fun h3 => absurd h3 (by omega)⟩
  obtain ⟨b3, e3⟩ := e
  by_cases ten : MMidRD w g Lx A1 A2 A3 A4
  · have nre : ¬ CLPREP.RE w := not_re_ten (pw w g slot.1.2.1) floor (by
      have := ten.2
      show w.q + w.kr % w.V.length + 10 * w.V.length + w.mark.length ≤ w.q + 11 * w.V.length
      omega)
    have b2 : nrG (pw w g slot.1.2.1) (EcG Lx A1 A2 A3 A4) ≤ 2 := by
      by_contra h; exact nre (e3 (by omega))
    exact ⟨by omega, fun _ => Or.inr ten⟩
  · have := c2 ten
    exact ⟨by omega, fun h3 => Or.inl (e3 (by omega))⟩

theorem tenLG (odd : n % 2 = 1) (floor : 413 ≤ n)
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (two : natArms w g W₁ W₂ W₃ W₄ = 2)
    (dec : g.X = Lx ++ A1 ++ A2 ++ A3 ++ A4 ++ Rx) (hll : g.left.length ≤ Lx.length)
    (lr : LRd (s := s) Lx) (rr : RRd (s := s) Rx) (twoR : natArmsD w g Lx A1 A2 A3 A4 = 2) (clip : ClipLD w g Lx) (nr : ¬ ClipRD w g Lx A1 A2 A3 A4) (t : TenLD w g Lx) :
    cntLD w g Lx ≤ 3 ∧ (cntLD w g Lx = 3 → CLPREP.LE w) := by
  have hM : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  obtain ⟨al, ar⟩ := arms_of_two w g two
  have vis := arms_vis w g slot.1.2.1 hM al ar
  have strictO := strict_of_armR w g slot.1.2.1 hM ar
  obtain ⟨alR, arR⟩ := arms_of_twoD w g twoR
  have hEq : EcG Lx A1 A2 A3 A4 < (pw w g slot.1.2.1).qq ∧ EcG Lx A1 A2 A3 A4 < (pw w g slot.1.2.1).far := by
    have h := arR; unfold ArmRD at h
    rw [c4D_eq w g slot.1.2.1 rfl] at h
    simp only [AssemblyGeometry.ProductCuts.rawEnd, AssemblyGeometry.ProductCuts.raw] at h
    change _ < min _ (g.s₀ + g.sL.length + (g.qq - g.pp)) at h
    change EcG Lx A1 A2 A3 A4 < g.qq ∧ EcG Lx A1 A2 A3 A4 < g.pp + (min (w.q + 11 * w.V.length) (g.s₀ + g.sL.length + (g.qq - g.pp)) - (g.s₀ + g.sL.length))
    simp only [EcG] at h ⊢
    dsimp only [pw] at h
    omega
  have hLE : Lx.length ≤ EcG Lx A1 A2 A3 A4 := by simp only [EcG]; omega
  have hll' : (pw w g slot.1.2.1).l₀.length ≤ Lx.length := hll
  have hl0 : (pw w g slot.1.2.1).pp < (pw w g slot.1.2.1).l₀.length := by
    have := vis.1; dsimp only [CLPREP.Sp11.PWin.near] at this; omega
  have hnear : (pw w g slot.1.2.1).near < (pw w g slot.1.2.1).l₀.length := vis.1
  have anchR : ¬ (pw w g slot.1.2.1).ev < (pw w g slot.1.2.1).b := fun hb => by
    apply nr; unfold ArmRD at arR
    exact ⟨lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le arR (min_le_left _ _)), hb⟩
  have b := capLG w g odd floor slot two dec hll lr rr twoR (K := ol (pw w g slot.1.2.1) + 1) le_rfl
    (Or.inr (Or.inr ⟨anchR, strictO, by omega⟩))
  have hc : (pw w g slot.1.2.1).c < (pw w g slot.1.2.1).q := clip.1
  by_cases hle : (pw w g slot.1.2.1).leftEnd
  · have o2 : ol (pw w g slot.1.2.1) = 2 := by simp [ol, CLUnprep.outer, hc, hle]
    exact ⟨by omega, fun _ => hle⟩
  · have o1 : ol (pw w g slot.1.2.1) = 1 := by simp [ol, CLUnprep.outer, hc, hle]
    exact ⟨by omega, fun h3 => absurd h3 (by omega)⟩

set_option maxHeartbeats 1600000 in
theorem clip02G (odd : n % 2 = 1) (floor : 413 ≤ n)
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (two : natArms w g W₁ W₂ W₃ W₄ = 2)
    (dec : g.X = Lx ++ A1 ++ A2 ++ A3 ++ A4 ++ Rx) (hll : g.left.length ≤ Lx.length)
    (lr : LRd (s := s) Lx) (rr : RRd (s := s) Rx) (twoR : natArmsD w g Lx A1 A2 A3 A4 = 2) (hl : ClipLD w g Lx) (hr : ClipRD w g Lx A1 A2 A3 A4)
    (weak : nlG (pw w g slot.1.2.1) Lx.length ≤ 1 ∨ nrG (pw w g slot.1.2.1) (EcG Lx A1 A2 A3 A4) ≤ 1) :
    natMarksD w g Lx A1 A2 A3 A4 ≤ 2 * natClipsD w g Lx A1 A2 A3 A4 := by
  have hM : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  obtain ⟨al, ar⟩ := arms_of_two w g two
  have vis := arms_vis w g slot.1.2.1 hM al ar
  have strictO := strict_of_armR w g slot.1.2.1 hM ar
  obtain ⟨alR, arR⟩ := arms_of_twoD w g twoR
  have hEq : EcG Lx A1 A2 A3 A4 < (pw w g slot.1.2.1).qq ∧ EcG Lx A1 A2 A3 A4 < (pw w g slot.1.2.1).far := by
    have h := arR; unfold ArmRD at h
    rw [c4D_eq w g slot.1.2.1 rfl] at h
    simp only [AssemblyGeometry.ProductCuts.rawEnd, AssemblyGeometry.ProductCuts.raw] at h
    change _ < min _ (g.s₀ + g.sL.length + (g.qq - g.pp)) at h
    change EcG Lx A1 A2 A3 A4 < g.qq ∧ EcG Lx A1 A2 A3 A4 < g.pp + (min (w.q + 11 * w.V.length) (g.s₀ + g.sL.length + (g.qq - g.pp)) - (g.s₀ + g.sL.length))
    simp only [EcG] at h ⊢
    dsimp only [pw] at h
    omega
  have hLE : Lx.length ≤ EcG Lx A1 A2 A3 A4 := by simp only [EcG]; omega
  have hll' : (pw w g slot.1.2.1).l₀.length ≤ Lx.length := hll
  have hl0 : (pw w g slot.1.2.1).pp < (pw w g slot.1.2.1).l₀.length := by
    have := vis.1; dsimp only [CLPREP.Sp11.PWin.near] at this; omega
  have hnear : (pw w g slot.1.2.1).near < (pw w g slot.1.2.1).l₀.length := vis.1
  have hR : (pw w g slot.1.2.1).X = (Lx ++ A1 ++ A2 ++
      A3 ++ A4) ++ Rx := by change g.X = _; rw [dec]
  have hEc : EcG Lx A1 A2 A3 A4 + (Rx).length = (pw w g slot.1.2.1).X.length := by
    rw [hR]; simp only [EcG, List.length_append]
  have lz : Lx <+: (pw w g slot.1.2.1).X :=
    ⟨A1 ++ A2 ++ A3 ++ A4 ++ Rx,
      by rw [show (pw w g slot.1.2.1).X = g.X from rfl, dec]; simp only [List.append_assoc]⟩
  obtain ⟨A₀, D', tail, cA, hA₀, sD, nrd⟩ := id lr
  obtain ⟨B₀, F, tailR, cB, hB₀, sF, nrdR⟩ := id rr
  obtain ⟨xC, yC, eC, hxC, hyC, iC, jC⟩ : ∃ x y, natClipsD w g Lx A1 A2 A3 A4 = x + y ∧ x ≤ 1 ∧
      y ≤ 1 ∧ (x = 1 ↔ ClipLD w g Lx) ∧ (y = 1 ↔ ClipRD w g Lx A1 A2 A3 A4) := pair
  obtain ⟨xK, yK, eK, hxK, hyK, iK, jK⟩ : ∃ x y, natChargeD w g Lx A1 A2 A3 A4 = x + y ∧ x ≤ 1 ∧
      y ≤ 1 ∧ (x = 1 ↔ ClipLD w g Lx ∧ CLPREP.LE w ∧ 0 < cntLD w g Lx) ∧
      (y = 1 ↔ ClipRD w g Lx A1 A2 A3 A4 ∧ RExD w g Lx A1 A2 A3 A4 ∧ 0 < cntRD w g Lx A1 A2 A3 A4) := pair
  have eM : natMarksD w g Lx A1 A2 A3 A4 = cntLD w g Lx + cntRD w g Lx A1 A2 A3 A4 - natChargeD w g Lx A1 A2 A3 A4 := rfl
  have c2 : natClipsD w g Lx A1 A2 A3 A4 = 2 := by have := iC.mpr hl; have := jC.mpr hr; omega
  have kL : xK ≤ cntLD w g Lx := by
    by_cases h : xK = 1
    · have := (iK.mp h).2.2; omega
    · omega
  have kR : yK ≤ cntRD w g Lx A1 A2 A3 A4 := by
    by_cases h : yK = 1
    · have := (jK.mp h).2.2; omega
    · omega
  obtain ⟨cL1, cL2⟩ := cntLD_le w g slot.1.2.1 Lx
  obtain ⟨cR1, cR2⟩ := cntRD_le w g slot.1.2.1 (L' := Lx) (W₁ := A1)
    (W₂ := A2) (W₃ := A3) (W₄ := A4) (Ec := EcG Lx A1 A2 A3 A4) rfl
  have nlR := nlG_le_cntLD w g slot.1.2.1 floor Lx
  have nrR := nrG_le_cntRD w g slot.1.2.1 floor (L' := Lx) (W₁ := A1)
    (W₂ := A2) (W₃ := A3) (W₄ := A4) (Ec := EcG Lx A1 A2 A3 A4) rfl
  have tenL : TenLD w g Lx → cntRD w g Lx A1 A2 A3 A4 = 0 := fun t =>
    cntRD_zero_of_ten w g floor (W₁ := A1) (W₂ := A2)
      (W₃ := A3) (W₄ := A4) t
  have tenR : MMidRD w g Lx A1 A2 A3 A4 → 0 < cntRD w g Lx A1 A2 A3 A4 → yK = 1 := fun h p => jK.mpr ⟨hr, Or.inr h, p⟩
  have noRE : MMidRD w g Lx A1 A2 A3 A4 → ¬ (pw w g slot.1.2.1).rightEnd := fun h =>
    not_re_ten (pw w g slot.1.2.1) floor (by
      have := h.2
      show w.q + w.kr % w.V.length + 10 * w.V.length + w.mark.length ≤ w.q + 11 * w.V.length
      omega)
  have hcL : (pw w g slot.1.2.1).c < (pw w g slot.1.2.1).q := hl.1
  have hcR : (pw w g slot.1.2.1).ev < (pw w g slot.1.2.1).b := hr.2
  have capL : cntLD w g Lx ≤ ol (pw w g slot.1.2.1) + 3 :=
    capLG w g odd floor slot two dec hll lr rr twoR (K := ol (pw w g slot.1.2.1) + 3) (by omega) (Or.inl le_rfl)
  have capR : nrG (pw w g slot.1.2.1) (EcG Lx A1 A2 A3 A4) ≤ orr (pw w g slot.1.2.1) + 3 :=
    right_test_gen (pw w g slot.1.2.1) odd floor (Lc := Lx.length) hR hEc hEq.1.le strictO cB hB₀ (by omega)
      (Or.inl le_rfl : orr (pw w g slot.1.2.1) + 3 ≤ orr (pw w g slot.1.2.1) + 3 ∨ _)
  have olv : (CLPREP.LE w → ol (pw w g slot.1.2.1) = 2) ∧ (¬ CLPREP.LE w → ol (pw w g slot.1.2.1) = 1) :=
    ⟨fun h => by simp [ol, CLUnprep.outer, hcL, show (pw w g slot.1.2.1).leftEnd from h],
     fun h => by simp [ol, CLUnprep.outer, hcL, show ¬ (pw w g slot.1.2.1).leftEnd from h]⟩
  have orv : (CLPREP.RE w → orr (pw w g slot.1.2.1) = 2) ∧ (¬ CLPREP.RE w → orr (pw w g slot.1.2.1) = 1) :=
    ⟨fun h => by simp [orr, CLUnprep.outer, hcR, show (pw w g slot.1.2.1).rightEnd from h],
     fun h => by simp [orr, CLUnprep.outer, hcR, show ¬ (pw w g slot.1.2.1).rightEnd from h]⟩
  have rightN : ∀ K', nrG (pw w g slot.1.2.1) (EcG Lx A1 A2 A3 A4) ≤ orr (pw w g slot.1.2.1) + K' → cntRD w g Lx A1 A2 A3 A4 - yK ≤ K' + 1 := by
    intro K' hb
    by_cases t : MMidRD w g Lx A1 A2 A3 A4
    · have o1 := orv.2 (noRE t)
      by_cases p : 0 < cntRD w g Lx A1 A2 A3 A4
      · have := tenR t p; omega
      · omega
    · have := cR2 t
      by_cases hre : CLPREP.RE w
      · have := orv.1 hre
        by_cases p : 0 < cntRD w g Lx A1 A2 A3 A4
        · have := jK.mpr ⟨hr, Or.inl hre, p⟩; omega
        · omega
      · have := orv.2 hre; omega
  have leftN : ∀ K', cntLD w g Lx ≤ ol (pw w g slot.1.2.1) + K' → cntLD w g Lx - xK ≤ K' + 1 := by
    intro K' hb
    by_cases hle : CLPREP.LE w
    · have := olv.1 hle
      by_cases p : 0 < cntLD w g Lx
      · have := iK.mpr ⟨hl, hle, p⟩; omega
      · omega
    · have := olv.2 hle; omega
  rcases weak with wl | wr
  · rcases Nat.lt_or_ge (nlG (pw w g slot.1.2.1) Lx.length) 1 with l0 | l1
    · by_cases t : TenLD w g Lx
      · have := tenL t; omega
      · have := cL2 t
        have := rightN 3 capR
        omega
    · have one : 0 < nlG (pw w g slot.1.2.1) Lx.length := by omega
      have b := right_testW_gen (pw w g slot.1.2.1) odd floor hR hEc hEq.1.le strictO cB hB₀ (K := orr (pw w g slot.1.2.1) + 2) (by omega)
        (by omega) (blk_right_one_gen (pw w g slot.1.2.1) floor hLE one le_rfl) sF nrdR
      by_cases t : TenLD w g Lx
      · have := tenL t; omega
      · have := cL2 t
        have := rightN 2 b
        omega
  · rcases Nat.lt_or_ge (nrG (pw w g slot.1.2.1) (EcG Lx A1 A2 A3 A4)) 1 with r0 | r1
    · have := leftN 3 capL
      have zr : cntRD w g Lx A1 A2 A3 A4 - yK = 0 := by
        by_cases t : MMidRD w g Lx A1 A2 A3 A4
        · by_cases p : 0 < cntRD w g Lx A1 A2 A3 A4
          · have := tenR t p; omega
          · omega
        · have := cR2 t; omega
      omega
    · have one : 0 < nrG (pw w g slot.1.2.1) (EcG Lx A1 A2 A3 A4) := by omega
      have b := left_testW_gen (pw w g slot.1.2.1) odd floor lz hl0 cA hA₀ (K := ol (pw w g slot.1.2.1) + 2) (by omega)
        (by omega) (blk_left_one_gen (pw w g slot.1.2.1) floor hLE one le_rfl) sD nrd
      have nt : ¬ TenLD w g Lx := fun t => by have := tenL t; omega
      have := cL2 nt
      have := leftN 2 (by omega)
      have o1 : 1 ≤ orr (pw w g slot.1.2.1) := by
        by_cases h : CLPREP.RE w
        · have := orv.1 h; omega
        · have := orv.2 h; omega
      have := rightN 0 (by omega)
      omega

theorem jointG (odd : n % 2 = 1) (floor : 413 ≤ n)
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (two : natArms w g W₁ W₂ W₃ W₄ = 2)
    (dec : g.X = Lx ++ A1 ++ A2 ++ A3 ++ A4 ++ Rx) (hll : g.left.length ≤ Lx.length)
    (lr : LRd (s := s) Lx) (rr : RRd (s := s) Rx) (twoR : natArmsD w g Lx A1 A2 A3 A4 = 2)
    (az : (ArmLD w g Lx → ¬ ClipLD w g Lx → cntLD w g Lx = 0) ∧
      (ArmRD w g Lx A1 A2 A3 A4 → ¬ ClipRD w g Lx A1 A2 A3 A4 → cntRD w g Lx A1 A2 A3 A4 = 0)) :
    natMarksD w g Lx A1 A2 A3 A4 ≤ 2 * natClipsD w g Lx A1 A2 A3 A4 := by
  obtain ⟨zl, zr⟩ := az
  by_cases both : ClipLD w g Lx ∧ ClipRD w g Lx A1 A2 A3 A4
  · by_cases weak : nlG (pw w g slot.1.2.1) Lx.length ≤ 1 ∨ nrG (pw w g slot.1.2.1) (EcG Lx A1 A2 A3 A4) ≤ 1
    · exact clip02G w g odd floor slot two dec hll lr rr twoR both.1 both.2 weak
    · have hl : 1 < nlG (pw w g slot.1.2.1) Lx.length := by omega
      have hr : 1 < nrG (pw w g slot.1.2.1) (EcG Lx A1 A2 A3 A4) := by omega
      exact joint_of_protD w g floor
        ⟨fun _ h => absurd both.1 h, fun hc => prot_clipLG w g odd floor slot two dec hll lr rr twoR hc (Or.inl hr)⟩
        ⟨fun _ h => absurd both.2 h, fun hc => prot_clipRG w g odd floor slot two dec hll lr rr twoR hc (Or.inl hl)⟩
  · refine joint_of_protD w g floor ⟨zl, fun hc => ?_⟩ ⟨zr, fun hc => ?_⟩
    · have nr := fun h => both ⟨hc, h⟩
      by_cases tMid : TenLD w g Lx
      · exact tenLG w g odd floor slot two dec hll lr rr twoR hc nr tMid
      · exact prot_clipLG w g odd floor slot two dec hll lr rr twoR hc (Or.inr ⟨nr, tMid⟩)
    · have nl := fun h => both ⟨h, hc⟩
      exact prot_clipRG w g odd floor slot two dec hll lr rr twoR hc (Or.inr nl)

end BurnsideOdd.CLPROT
