import BurnsideOdd.Tau11.LayoutProtected_arms
import BurnsideOdd.Tau11.LayoutProtected_genW

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPROT

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E S47h
open CLPREP.Sp11 (PWin)
open CLPREP.Sp11.PWin
open CLPREP (cutAt c0D c1D c2D c4D cntLD cntRD ClipLD ClipRD MMidRD RExD natArmsD natClipsD natMarksD
  natChargeD natArms ArmL ArmR Slot pair)

section Blocks
variable {m n r : ℕ}

theorem pat_betweenMid (d : PWin m n r) (hn : 413 ≤ n) {i₀ i₁ : ℕ} (lt : i₀ < i₁) (hMid : i₁ ≤ 10)
    (lo : d.c ≤ d.start i₀) (hi : d.start i₁ + d.w.length ≤ d.b)
    (fits : d.start i₁ + d.w.length ≤ d.q + 11 * d.V.length) :
    d.near ≤ d.pp+(d.start i₀-d.c) ∧ d.pp+(d.start i₁-d.c)+d.w.length ≤ d.far ∧
      ∀ c ∈ (ctxR d.T).Root, ¬ FracPower c (seg d.X (d.pp+(d.start i₀-d.c)) (d.pp+(d.start i₁-d.c)+d.w.length)) := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have st := d.start_add i₀ (i₁-i₀)
  rw [Nat.add_sub_cancel' lt.le] at st
  have yl : d.Y.length=d.V.length := List.length_rotate ..
  have len := length_pat d.Y d.w (i₁-i₀)
  rw [yl] at len
  have pl := placeMidL d hn (j:=i₀) (K:=i₁-i₀) (x := d.start i₀) (by omega) rfl lo (by omega) (by omega)
  have e : d.pp+(d.start i₀-d.c)+(Pat d.Y d.w (i₁-i₀)).length = d.pp+(d.start i₁-d.c)+d.w.length := by
    omega
  refine ⟨pl.near_le, e ▸ pl.le_far, fun c hc fc => ?_⟩
  rw [←e, pl.spell] at fc
  exact CLPREP.Sp11.not_fraction ax (d.patData hn) (by omega) hc fc

theorem xblock_marks (d : PWin m n r) (hn : 413 ≤ n) {i₀ i₁ st : ℕ} (lt : i₀ < i₁) (hMid : i₁ ≤ 10)
    (lo : d.c ≤ d.start i₀) (hi : d.start i₁ + d.w.length ≤ d.b)
    (fits : d.start i₁ + d.w.length ≤ d.q + 11 * d.V.length)
    (hst : st ≤ d.pp+(d.start i₀-d.c)) : XBlock11 d.T d.X d.near d.far st := by
  obtain ⟨n1, e1, nf⟩ := pat_betweenMid d hn lt hMid lo hi fits
  have st := d.start_add i₀ (i₁-i₀)
  rw [Nat.add_sub_cancel' lt.le] at st
  apply xblock_frac11 d.T (i := d.pp+(d.start i₀-d.c)) hst (by omega)
  intro c hc fc
  exact nf c hc (S47.frac_sub fc (seg_sub _ le_rfl e1))

theorem xblockL_marks (d : PWin m n r) (hn : 413 ≤ n) {i₀ i₁ fin : ℕ} (lt : i₀ < i₁) (hMid : i₁ ≤ 10)
    (lo : d.c ≤ d.start i₀) (hi : d.start i₁ + d.w.length ≤ d.b)
    (fits : d.start i₁ + d.w.length ≤ d.q + 11 * d.V.length)
    (hfin : d.pp+(d.start i₁-d.c)+d.w.length ≤ fin) : XBlockL11 d.T d.X d.near d.far fin := by
  obtain ⟨n1, e1, nf⟩ := pat_betweenMid d hn lt hMid lo hi fits
  have st := d.start_add i₀ (i₁-i₀)
  rw [Nat.add_sub_cancel' lt.le] at st
  exact xblockL_frac11 d.T n1 (by omega) hfin nf

end Blocks

section Weak

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
variable (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
variable {P wd S a v W₁ W₂ W₃ W₄ Lx A1 A2 A3 A4 Rx : Wd m}

def CenMark (Lx A1 A2 : Wd m) : Prop :=
  ∃ c, c ≤ 10 ∧ c1D g Lx A1 ≤ zf w c ∧ zf w c + w.mark.length ≤ c2D g Lx A1 A2 ∧
    zf w c + w.mark.length ≤ w.q + 11 * w.V.length

set_option maxHeartbeats 4000000 in
theorem weak_false (odd : n % 2 = 1) (floor : 413 ≤ n)
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (two : natArms w g W₁ W₂ W₃ W₄ = 2)
    (dec : g.X = Lx ++ A1 ++ A2 ++ A3 ++ A4 ++ Rx) (hll : g.left.length ≤ Lx.length)
    (lr : LRd (s := s) Lx) (rr : RRd (s := s) Rx) (twoR : natArmsD w g Lx A1 A2 A3 A4 = 2) (hl : ClipLD w g Lx) (hr : ClipRD w g Lx A1 A2 A3 A4)
    (weak : nlG (pw w g slot.1.2.1) Lx.length ≤ 1 ∨ nrG (pw w g slot.1.2.1) (EcG Lx A1 A2 A3 A4) ≤ 1)
    (cen : CenMark w g Lx A1 A2)
    (sat : natMarksD w g Lx A1 A2 A3 A4 = 2 * natClipsD w g Lx A1 A2 A3 A4) : False := by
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
  obtain ⟨cc, hcMid, hcl, hcr, hcf⟩ := cen
  have wp := wpos floor w
  have vp : 0 < w.V.length := w.pre.2.1.1.length_pos
  have yl : (pw w g slot.1.2.1).Y.length = (pw w g slot.1.2.1).V.length := List.length_rotate ..
  have wy : (pw w g slot.1.2.1).w.length ≤ (pw w g slot.1.2.1).V.length := by
    have := ((pw w g slot.1.2.1).patData floor).w_le; rw [yl] at this; exact this
  have off := Nat.mod_lt (pw w g slot.1.2.1).kr (show 0 < (pw w g slot.1.2.1).V.length from vp)
  have pq : (pw w g slot.1.2.1).pp ≤ (pw w g slot.1.2.1).qq := (pw w g slot.1.2.1).stretch.1.2.2.1
  have cdef : (pw w g slot.1.2.1).c = (pw w g slot.1.2.1).s₀ + (pw w g slot.1.2.1).S₀.length := rfl
  have bdef : (pw w g slot.1.2.1).b = (pw w g slot.1.2.1).c + ((pw w g slot.1.2.1).qq - (pw w g slot.1.2.1).pp) := rfl
  have evdef : (pw w g slot.1.2.1).ev = (pw w g slot.1.2.1).q + 11 * (pw w g slot.1.2.1).V.length := rfl
  have e0 : c0D g Lx = (pw w g slot.1.2.1).c + (max (pw w g slot.1.2.1).pp (min Lx.length (pw w g slot.1.2.1).qq) - (pw w g slot.1.2.1).pp) := rfl
  have e1 : c1D g Lx A1 = (pw w g slot.1.2.1).c + (max (pw w g slot.1.2.1).pp (min (Lx.length + A1.length) (pw w g slot.1.2.1).qq) - (pw w g slot.1.2.1).pp) := rfl
  have e2 : c2D g Lx A1 A2 = (pw w g slot.1.2.1).c + (max (pw w g slot.1.2.1).pp (min (Lx.length + A1.length + A2.length) (pw w g slot.1.2.1).qq) - (pw w g slot.1.2.1).pp) := rfl
  have zc : ∀ i, zf w i = (pw w g slot.1.2.1).start i := fun i => rfl
  have wm : w.mark.length = (pw w g slot.1.2.1).w.length := rfl
  have ecg : EcG Lx A1 A2 A3 A4 = Lx.length + A1.length + A2.length + A3.length + A4.length := rfl
  rw [zc, e1] at hcl
  rw [zc, wm, e2] at hcr
  rw [zc, wm] at hcf
  have sdef : ∀ i, (pw w g slot.1.2.1).start i = (pw w g slot.1.2.1).q + (pw w g slot.1.2.1).kr % (pw w g slot.1.2.1).V.length + i * (pw w g slot.1.2.1).V.length := fun i => rfl
  have hcb : (pw w g slot.1.2.1).start cc + (pw w g slot.1.2.1).w.length ≤ (pw w g slot.1.2.1).b := by omega
  have hcev : (pw w g slot.1.2.1).start cc + (pw w g slot.1.2.1).w.length ≤ (pw w g slot.1.2.1).q + 11 * (pw w g slot.1.2.1).V.length := hcf
  have hcc : (pw w g slot.1.2.1).c ≤ (pw w g slot.1.2.1).start cc := by omega
  have nt : ¬ TenLD w g Lx := by
    rintro ⟨-, h⟩
    have h' := le_trans h (min_le_right _ _)
    rw [zc, wm, e0] at h'
    have mMid := Nat.mul_le_mul_right (pw w g slot.1.2.1).V.length hcMid
    have := sdef cc; have := sdef 10
    omega
  have cl0 := cL2 nt
  have o1L : 1 ≤ ol (pw w g slot.1.2.1) := by
    by_cases h : CLPREP.LE w
    · have := olv.1 h; omega
    · have := olv.2 h; omega
  have o1R : 1 ≤ orr (pw w g slot.1.2.1) := by
    by_cases h : CLPREP.RE w
    · have := orv.1 h; omega
    · have := orv.2 h; omega
  have tot : natMarksD w g Lx A1 A2 A3 A4 ≤ 3 := by
    rcases weak with wl | wr
    ·
      rcases Nat.lt_or_ge (nlG (pw w g slot.1.2.1) Lx.length) 1 with l0 | l1
      ·
        have b := right_testW_gen (pw w g slot.1.2.1) odd floor hR hEc hEq.1.le strictO cB hB₀ (K := orr (pw w g slot.1.2.1) + 2) (by omega)
          (by omega) (fun j₀ x hj hx lo hi => by
            have sj : (pw w g slot.1.2.1).start j₀ = x := hx.symm
            have lp := length_pat (pw w g slot.1.2.1).Y (pw w g slot.1.2.1).w (orr (pw w g slot.1.2.1) + 2)
            rw [yl] at lp
            have m2 : (orr (pw w g slot.1.2.1) + 2) * (pw w g slot.1.2.1).V.length = orr (pw w g slot.1.2.1) * (pw w g slot.1.2.1).V.length + 2 * (pw w g slot.1.2.1).V.length := by ring
            have mBase := Nat.mul_le_mul_right (pw w g slot.1.2.1).V.length (show j₀ ≤ 9 by omega)
            have lt : cc < j₀ := by
              have : (pw w g slot.1.2.1).start cc < (pw w g slot.1.2.1).start j₀ := by have := sdef cc; have := sdef j₀; omega
              have hA := sdef cc; have hB := sdef j₀
              have hmul : cc * (pw w g slot.1.2.1).V.length < j₀ * (pw w g slot.1.2.1).V.length := by omega
              exact Nat.lt_of_mul_lt_mul_right hmul
            refine xblockL_marks (pw w g slot.1.2.1) floor lt (by omega) hcc (by rw [sj]; omega)
              (by have := sdef j₀; omega) (by rw [sj, lp, m2]; (try rw [yl]); omega))
          sF nrdR
        have := rightN 2 b
        omega
      ·
        have one : 0 < nlG (pw w g slot.1.2.1) Lx.length := by omega
        obtain ⟨jl, xl, hjl, hxl, lol, hil, -⟩ := (pw w g slot.1.2.1).span floor (K := 0) one
        have lp0 := length_pat (pw w g slot.1.2.1).Y (pw w g slot.1.2.1).w 0
        have sjl : (pw w g slot.1.2.1).start jl = xl := hxl.symm
        have b := right_testW_gen (pw w g slot.1.2.1) odd floor hR hEc hEq.1.le strictO cB hB₀ (K := orr (pw w g slot.1.2.1) + 1) (by omega)
          (by omega) (fun j₀ x hj hx lo hi => by
            have sj : (pw w g slot.1.2.1).start j₀ = x := hx.symm
            have lp := length_pat (pw w g slot.1.2.1).Y (pw w g slot.1.2.1).w (orr (pw w g slot.1.2.1) + 1)
            rw [yl] at lp
            have m1 : (orr (pw w g slot.1.2.1) + 1) * (pw w g slot.1.2.1).V.length = orr (pw w g slot.1.2.1) * (pw w g slot.1.2.1).V.length + (pw w g slot.1.2.1).V.length := by ring
            have lt : jl < cc := by
              have : (pw w g slot.1.2.1).start jl < (pw w g slot.1.2.1).start cc := by
                change xl + (Pat (pw w g slot.1.2.1).Y (pw w g slot.1.2.1).w 0).length ≤ _ at hil
                rw [lp0] at hil; have := sdef jl; have := sdef cc; omega
              have hA := sdef jl; have hB := sdef cc
              have hmul : jl * (pw w g slot.1.2.1).V.length < cc * (pw w g slot.1.2.1).V.length := by omega
              exact Nat.lt_of_mul_lt_mul_right hmul
            refine xblockL_marks (pw w g slot.1.2.1) floor lt hcMid (by rw [sjl]; change (pw w g slot.1.2.1).c ≤ xl; omega) hcb hcev
              (by rw [lp, m1]; (try rw [yl]); change _ ≤ x at lo; omega))
          sF nrdR
        have := rightN 1 b
        have := leftN 0 (by omega)
        omega
    · rcases Nat.lt_or_ge (nrG (pw w g slot.1.2.1) (EcG Lx A1 A2 A3 A4)) 1 with r0 | r1
      ·
        have b := left_testW_gen (pw w g slot.1.2.1) odd floor lz hl0 cA hA₀ (K := ol (pw w g slot.1.2.1) + 2) (by omega)
          (by omega) (fun j₀ x hj hx lo hi => by
            have sj : (pw w g slot.1.2.1).start j₀ = x := hx.symm
            have hs := (pw w g slot.1.2.1).start_add j₀ (ol (pw w g slot.1.2.1) + 2)
            have lp := length_pat (pw w g slot.1.2.1).Y (pw w g slot.1.2.1).w (ol (pw w g slot.1.2.1) + 2)
            rw [yl] at lp
            have m2 : (ol (pw w g slot.1.2.1) + 2) * (pw w g slot.1.2.1).V.length = ol (pw w g slot.1.2.1) * (pw w g slot.1.2.1).V.length + 2 * (pw w g slot.1.2.1).V.length := by ring
            rw [m2, sj] at hs
            have lt : j₀ + (ol (pw w g slot.1.2.1) + 2) < cc := by
              have : (pw w g slot.1.2.1).start (j₀ + (ol (pw w g slot.1.2.1) + 2)) < (pw w g slot.1.2.1).start cc := by
                rw [hs]; rw [lp, m2] at hi; omega
              have hA := sdef (j₀ + (ol (pw w g slot.1.2.1) + 2)); have hB := sdef cc
              have hmul : (j₀ + (ol (pw w g slot.1.2.1) + 2)) * (pw w g slot.1.2.1).V.length < cc * (pw w g slot.1.2.1).V.length := by omega
              exact Nat.lt_of_mul_lt_mul_right hmul
            exact xblock_marks (pw w g slot.1.2.1) floor lt hcMid (by rw [hs]; change (pw w g slot.1.2.1).c ≤ x at lo; omega) hcb hcev
              (by rw [hs]; (try rw [yl]); omega))
          sD nrd
        have := leftN 2 (by omega)
        have zr : cntRD w g Lx A1 A2 A3 A4 - yK = 0 := by
          by_cases t : MMidRD w g Lx A1 A2 A3 A4
          · by_cases p : 0 < cntRD w g Lx A1 A2 A3 A4
            · have := tenR t p; omega
            · omega
          · have := cR2 t; omega
        omega
      ·
        have one : 0 < nrG (pw w g slot.1.2.1) (EcG Lx A1 A2 A3 A4) := by omega
        obtain ⟨jr, xr, hjr, hxr, lor, hir, -⟩ := (pw w g slot.1.2.1).span floor (K := 0) one
        have lp0 := length_pat (pw w g slot.1.2.1).Y (pw w g slot.1.2.1).w 0
        have sjr : (pw w g slot.1.2.1).start jr = xr := hxr.symm
        have b := left_testW_gen (pw w g slot.1.2.1) odd floor lz hl0 cA hA₀ (K := ol (pw w g slot.1.2.1) + 1) (by omega)
          (by omega) (fun j₀ x hj hx lo hi => by
            have sj : (pw w g slot.1.2.1).start j₀ = x := hx.symm
            have lp := length_pat (pw w g slot.1.2.1).Y (pw w g slot.1.2.1).w (ol (pw w g slot.1.2.1) + 1)
            rw [yl] at lp
            have m1 : (ol (pw w g slot.1.2.1) + 1) * (pw w g slot.1.2.1).V.length = ol (pw w g slot.1.2.1) * (pw w g slot.1.2.1).V.length + (pw w g slot.1.2.1).V.length := by ring
            have lt : cc < jr := by
              have : (pw w g slot.1.2.1).start cc < (pw w g slot.1.2.1).start jr := by
                change _ ≤ xr at lor
                have := sdef cc; have := sdef jr; omega
              have hA := sdef cc; have hB := sdef jr
              have hmul : cc * (pw w g slot.1.2.1).V.length < jr * (pw w g slot.1.2.1).V.length := by omega
              exact Nat.lt_of_mul_lt_mul_right hmul
            have mBase := Nat.mul_le_mul_right (pw w g slot.1.2.1).V.length (show jr ≤ 9 by omega)
            exact xblock_marks (pw w g slot.1.2.1) floor lt (by omega) hcc
              (by rw [sjr]; change xr + (Pat (pw w g slot.1.2.1).Y (pw w g slot.1.2.1).w 0).length ≤ _ at hir; rw [lp0] at hir; omega)
              (by have := sdef jr; omega)
              (by rw [lp, m1] at hi; (try rw [yl]); omega))
          sD nrd
        have := leftN 1 (by omega)
        have := rightN 0 (by omega)
        omega
  rw [sat, c2] at tot
  omega

end Weak

end BurnsideOdd.CLPROT
