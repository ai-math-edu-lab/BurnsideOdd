import BurnsideOdd.Tau11.LayoutOneCore_final

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLK7

open CLONE

open L510 RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X Sp12E S47h
open CLUnprep (arm_test inverse_can Reads34 guard_entry_bound11 occ_segment)
open CLPREP.Sp11 (PWin)
open CLPREP.Sp11.PWin
open CLPROT (ol orr XBlock11 XBlockL11 arm_testW11 xblock_frac11 xblockL_frac11 pat_between11 zf flippedSeg)

section Cuts

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
variable (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)

open CLPREP (cntL cntR c0 c4 ArmL ArmR ClipL ClipR Slot)

theorem clipL_of_block (odd : n % 2 = 1) (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (oc : OneCond w g W₁ W₂ W₃ W₄)
    (clip : ClipL w g) (rd : CLPROT.LeftRead11 w g)
    (blk : ∀ tg : Tight s.val w.V, XBlock11 (CLPROT.pw w g tg).T (CLPROT.pw w g tg).X
      (CLPROT.pw w g tg).near (CLPROT.pw w g tg).far g.left.length) :
    cntL w g ≤ 3 ∧ (cntL w g = 3 → CLPREP.LE w) := by
  have tg : Tight s.val w.V := slot.1.2.1
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨A₀, D, tail, cA, hA₀, sD, nrd⟩ := rd
  have hc : (CLPROT.pw w g tg).c < (CLPROT.pw w g tg).q := clip.1
  have vp : 0 < w.V.length := w.pre.2.1.1.length_pos
  have wp := CLPROT.wpos floor w
  have ol2 : ol (CLPROT.pw w g tg) ≤ 2 := by
    unfold ol CLUnprep.outer; split_ifs <;> omega
  have hp := per_pos w g oc
  have lf : (CLPROT.pw w g tg).l₀.length ≤ (CLPROT.pw w g tg).far := lf_of_per w g tg hp
  have ec : (CLPROT.pw w g tg).c = g.s₀ + g.sL.length := rfl
  have epp : (CLPROT.pw w g tg).pp = g.pp := rfl
  have eqq : (CLPROT.pw w g tg).qq = g.qq := rfl
  have eq0 : (CLPROT.pw w g tg).q = w.q := rfl
  have ewl : (CLPROT.pw w g tg).w.length = w.mark.length := rfl
  have eYl : (CLPROT.pw w g tg).Y.length = w.V.length := List.length_rotate ..
  have eb : (CLPROT.pw w g tg).b = g.rawEnd := rfl
  have eev : (CLPROT.pw w g tg).ev = w.q + 11*w.V.length := rfl
  have es3 : (CLPROT.pw w g tg).s₃ = g.s₃ := rfl
  have eL : (CLPROT.pw w g tg).l₀.length = g.left.length := rfl
  have eraw : g.raw = g.s₀ + g.sL.length := rfl
  have erE : g.rawEnd = g.s₀ + g.sL.length + (g.qq - g.pp) := rfl
  have est : ∀ j, (CLPROT.pw w g tg).start j = w.q + w.kr % w.V.length + j * w.V.length := fun j => rfl
  have ek1 : (CLPROT.pw w g tg).k₁ = max g.pp (min g.left.length g.qq) := rfl
  have ec0 : c0 g = g.s₀ + g.sL.length + (max g.pp (min g.left.length g.qq) - g.pp) := rfl
  have pq : g.pp ≤ g.qq := (CLPROT.pw w g tg).stretch.1.2.2.1
  have off := Nat.mod_lt w.kr vp
  have wv := ((CLPROT.pw w g tg).patData floor).w_le
  rw [eYl, ewl] at wv
  rw [ec, eq0] at hc
  have b : cntL w g ≤ ol (CLPROT.pw w g tg) + 1 := by
    by_contra! many
    have hz : ∀ j, zf w (j+1) = zf w j + w.V.length := fun j => by
      simp only [zf, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    obtain ⟨j, hj, lo, hi⟩ : ∃ j, j + (ol (CLPROT.pw w g tg) + 1) ≤ 10 ∧
        max w.q g.raw ≤ zf w j ∧
        zf w (j + (ol (CLPROT.pw w g tg) + 1)) + w.mark.length ≤
          min (w.q + 11*w.V.length) (c0 g) := by
      by_contra! hcon
      have := Sp12D.inside_card_le (K := ol (CLPROT.pw w g tg) + 1) hz
        (fun j hj ha hb => absurd hb (not_le.mpr (hcon j hj ha)))
      exact absurd this (not_le.mpr many)
    generalize hK : ol (CLPROT.pw w g tg) + 1 = K at hj hi
    have Kle : K ≤ 3 := by omega
    have mono : K * w.V.length ≤ (j + K) * w.V.length := Nat.mul_le_mul_right _ (by omega)
    have zjK : zf w (j + K) = w.q + w.kr % w.V.length + (j + K) * w.V.length := rfl
    rw [zjK, ec0] at hi
    have hi1 : w.q + w.kr % w.V.length + K * w.V.length + w.mark.length ≤ w.q + 11*w.V.length := by
      have := le_trans hi (min_le_left _ _); omega
    have hi2 : w.q + w.kr % w.V.length + K * w.V.length + w.mark.length ≤
        g.s₀ + g.sL.length + (max g.pp (min g.left.length g.qq) - g.pp) := by
      have := le_trans hi (min_le_right _ _); omega
    clear hi lo
    have k1 : max g.pp (min g.left.length g.qq) - g.pp ≤ g.left.length - g.pp ∧
        max g.pp (min g.left.length g.qq) - g.pp ≤ g.qq - g.pp := by omega
    have lp := length_pat (CLPROT.pw w g tg).Y (CLPROT.pw w g tg).w K
    rw [eYl, ewl] at lp
    have pl := (CLPROT.pw w g tg).grid_place floor (j := 0) (K := K) (by omega)
      (by rw [ec, est]; omega) (by rw [est, lp, eb, erE]; omega)
    have room : (CLPROT.pw w g tg).pp + ((CLPROT.pw w g tg).start 0 - (CLPROT.pw w g tg).c) +
        (Pat (CLPROT.pw w g tg).Y (CLPROT.pw w g tg).w K).length ≤ (CLPROT.pw w g tg).l₀.length := by
      rw [epp, est, ec, lp, eL]; omega
    have hst : (CLPROT.pw w g tg).pp + ((CLPROT.pw w g tg).start 0 - (CLPROT.pw w g tg).c) +
        ((ol (CLPROT.pw w g tg))*(CLPROT.pw w g tg).Y.length + (CLPROT.pw w g tg).Y.length) +
        (CLPROT.pw w g tg).w.length = g.pp + (w.q + w.kr % w.V.length - (g.s₀ + g.sL.length)) +
        K * w.V.length + w.mark.length := by
      rw [epp, est, ec, eYl, ewl, ← hK, Nat.succ_mul]; omega
    have xb : XBlock11 (CLPROT.pw w g tg).T (CLPROT.pw w g tg).X (CLPROT.pw w g tg).near
        (CLPROT.pw w g tg).far
        ((CLPROT.pw w g tg).pp + ((CLPROT.pw w g tg).start 0 - (CLPROT.pw w g tg).c) +
          ((ol (CLPROT.pw w g tg))*(CLPROT.pw w g tg).Y.length + (CLPROT.pw w g tg).Y.length) +
          (CLPROT.pw w g tg).w.length) := by
      intro b' v' oc nb bs fb
      have r := room
      rw [epp, est, ec, lp, eL] at r
      rw [hst] at bs
      exact blk tg b' v' oc nb (by omega) fb
    exact left_testW_at (CLPROT.pw w g tg) odd floor cA hA₀ pl room (by omega) lf xb sD nrd
  have hc' : (CLPROT.pw w g tg).c < (CLPROT.pw w g tg).q := clip.1
  by_cases hle : (CLPROT.pw w g tg).leftEnd
  · have o2 : ol (CLPROT.pw w g tg) = 2 := by simp [ol, CLUnprep.outer, hc', hle]
    exact ⟨by omega, fun _ => hle⟩
  · have o1 : ol (CLPROT.pw w g tg) = 1 := by simp [ol, CLUnprep.outer, hc', hle]
    exact ⟨by omega, fun h3 => absurd h3 (by omega)⟩

theorem clipR_of_block (odd : n % 2 = 1) (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (oc : OneCond w g W₁ W₂ W₃ W₄)
    (clip : ClipR w g W₁ W₂ W₃ W₄) (rd : CLPROT.RightRead11 w g)
    (blk : ∀ tg : Tight s.val w.V, XBlockL11 (CLPROT.pw w g tg).T (CLPROT.pw w g tg).X
      (CLPROT.pw w g tg).near (CLPROT.pw w g tg).far (g.left.length + g.middle.length)) :
    cntR w g W₁ W₂ W₃ W₄ ≤ 3 ∧ (cntR w g W₁ W₂ W₃ W₄ = 3 → CLPREP.REx w g W₁ W₂ W₃ W₄) := by
  have tg : Tight s.val w.V := slot.1.2.1
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  have hMe : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄ := slot.1.2.2.2.2.1
  have hlen : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length := by
    rw [hMe]; simp only [List.length_append]
  obtain ⟨B₀, F, tail, cB, hB₀, sF, nrd⟩ := rd
  have vp : 0 < w.V.length := w.pre.2.1.1.length_pos
  have wp := CLPROT.wpos floor w
  have or2 : orr (CLPROT.pw w g tg) ≤ 2 := by
    unfold orr CLUnprep.outer; split_ifs <;> omega
  have hp := per_pos w g oc
  have rcut : (CLPROT.pw w g tg).near ≤ (CLPROT.pw w g tg).l₀.length + (CLPROT.pw w g tg).mid.length :=
    mf_of_per w g tg hlen hp
  have ec : (CLPROT.pw w g tg).c = g.s₀ + g.sL.length := rfl
  have epp : (CLPROT.pw w g tg).pp = g.pp := rfl
  have eqq : (CLPROT.pw w g tg).qq = g.qq := rfl
  have eq0 : (CLPROT.pw w g tg).q = w.q := rfl
  have ewl : (CLPROT.pw w g tg).w.length = w.mark.length := rfl
  have eYl : (CLPROT.pw w g tg).Y.length = w.V.length := List.length_rotate ..
  have eb : (CLPROT.pw w g tg).b = g.rawEnd := rfl
  have eL : (CLPROT.pw w g tg).l₀.length = g.left.length := rfl
  have eM : (CLPROT.pw w g tg).mid.length = g.middle.length := rfl
  have erE : g.rawEnd = g.s₀ + g.sL.length + (g.qq - g.pp) := rfl
  have est : ∀ j, (CLPROT.pw w g tg).start j = w.q + w.kr % w.V.length + j * w.V.length := fun j => rfl
  have ec4 : c4 g W₁ W₂ W₃ W₄ = g.s₀ + g.sL.length +
      (max g.pp (min (g.left.length + W₁.length + W₂.length + W₃.length + W₄.length) g.qq) - g.pp) := rfl
  have pq : g.pp ≤ g.qq := (CLPROT.pw w g tg).stretch.1.2.2.1
  have off := Nat.mod_lt w.kr vp
  have wv := ((CLPROT.pw w g tg).patData floor).w_le
  rw [eYl, ewl] at wv
  have cl1 : c4 g W₁ W₂ W₃ W₄ < w.q + 11*w.V.length := clip.1
  have cl2 : w.q + 11*w.V.length < g.rawEnd := clip.2
  rw [ec4] at cl1
  rw [erE] at cl2
  have E_lt : g.left.length + W₁.length + W₂.length + W₃.length + W₄.length < g.qq := by omega
  have b : (CLPROT.pw w g tg).nr ≤ orr (CLPROT.pw w g tg) + 1 := by
    by_contra! many
    rw [CLPROT.nr_eq w g tg hMe] at many
    have hz : ∀ j, zf w (j+1) = zf w j + w.V.length := fun j => by
      simp only [zf, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    obtain ⟨j, hj, lo, hi⟩ : ∃ j, j + (orr (CLPROT.pw w g tg) + 1) ≤ 9 ∧
        clamp w.q (w.q + 11*w.V.length) (c4 g W₁ W₂ W₃ W₄) ≤ zf w j ∧
        zf w (j + (orr (CLPROT.pw w g tg) + 1)) + w.mark.length ≤
          clamp w.q (w.q + 11*w.V.length) g.rawEnd := by
      by_contra! hcon
      have := Sp12D.inside_card_le (K := orr (CLPROT.pw w g tg) + 1) hz
        (fun j hj ha hb => absurd hb (not_le.mpr (hcon j hj ha)))
      exact absurd this (not_le.mpr many)
    generalize hK : orr (CLPROT.pw w g tg) + 1 = K at hj lo hi
    have Kle : K ≤ 3 := by omega
    have zj : zf w j = w.q + w.kr % w.V.length + j * w.V.length := rfl
    rw [zj, ec4] at lo
    unfold clamp at lo
    clear hi
    obtain ⟨J, hJ⟩ : ∃ J, J + K = 9 := ⟨9 - K, by omega⟩
    have m1 : J * w.V.length + K * w.V.length = 9 * w.V.length := by rw [← Nat.add_mul, hJ]
    have m2 : (J - 2) * w.V.length + 2 * w.V.length = J * w.V.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have m3 : (J - 1) * w.V.length + w.V.length = J * w.V.length := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have m4 : (J - 2) * w.V.length + w.V.length = (J - 1) * w.V.length := by
      rw [← Nat.succ_mul]; congr 1; omega
    have mj : j * w.V.length ≤ J * w.V.length := Nat.mul_le_mul_right _ (by omega)
    have lo' : g.s₀ + g.sL.length + (max g.pp (min (g.left.length + W₁.length + W₂.length + W₃.length + W₄.length) g.qq) - g.pp)
        ≤ w.q + w.kr % w.V.length + J * w.V.length := by omega
    clear lo
    have lp := length_pat (CLPROT.pw w g tg).Y (CLPROT.pw w g tg).w K
    rw [eYl, ewl] at lp
    have pl := (CLPROT.pw w g tg).grid_place floor (j := J) (K := K) (by omega)
      (by rw [ec, est]; omega) (by rw [est, lp, eb, erE]; omega)
    have room : (CLPROT.pw w g tg).l₀.length + (CLPROT.pw w g tg).mid.length ≤
        (CLPROT.pw w g tg).pp + ((CLPROT.pw w g tg).start J - (CLPROT.pw w g tg).c) := by
      rw [eL, eM, epp, est, ec, hlen]; omega
    have hfin : (CLPROT.pw w g tg).pp + ((CLPROT.pw w g tg).start J - (CLPROT.pw w g tg).c) +
        (Pat (CLPROT.pw w g tg).Y (CLPROT.pw w g tg).w K).length -
        ((orr (CLPROT.pw w g tg))*(CLPROT.pw w g tg).Y.length + (CLPROT.pw w g tg).Y.length) -
        (CLPROT.pw w g tg).w.length = g.pp + (w.q + w.kr % w.V.length + J * w.V.length - (g.s₀ + g.sL.length)) := by
      rw [epp, est, ec, eYl, ewl, lp, ← Nat.succ_mul, Nat.succ_eq_add_one, hK]; omega
    have xb : XBlockL11 (CLPROT.pw w g tg).T (CLPROT.pw w g tg).X (CLPROT.pw w g tg).near
        (CLPROT.pw w g tg).far
        ((CLPROT.pw w g tg).pp + ((CLPROT.pw w g tg).start J - (CLPROT.pw w g tg).c) +
          (Pat (CLPROT.pw w g tg).Y (CLPROT.pw w g tg).w K).length -
          ((orr (CLPROT.pw w g tg))*(CLPROT.pw w g tg).Y.length + (CLPROT.pw w g tg).Y.length) -
          (CLPROT.pw w g tg).w.length) := by
      intro s' v' oc sn fs fe'
      have r := room
      rw [eL, eM, epp, est, ec] at r
      rw [hfin] at fs
      exact blk tg s' v' oc sn (by omega) fe'
    exact right_testW_at (CLPROT.pw w g tg) odd floor cB hB₀ pl room (by omega) rcut xb sF nrd
  exact CLPROT.cntR_of_nr w g floor tg hMe clip b

def TermBlockL (W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  OneCond w g W₁ W₂ W₃ W₄ → ClipL w g → ¬ g.s₃ < w.q + 11*w.V.length →
    ¬ w.q + 11*w.V.length < g.rawEnd →
    ∀ tg : Tight s.val w.V, XBlock11 (CLPROT.pw w g tg).T (CLPROT.pw w g tg).X
      (CLPROT.pw w g tg).near (CLPROT.pw w g tg).far g.left.length

def TermBlockR (W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  OneCond w g W₁ W₂ W₃ W₄ → ClipR w g W₁ W₂ W₃ W₄ → ¬ w.q < g.s₀ → ¬ g.raw < w.q →
    ∀ tg : Tight s.val w.V, XBlockL11 (CLPROT.pw w g tg).T (CLPROT.pw w g tg).X
      (CLPROT.pw w g tg).near (CLPROT.pw w g tg).far (g.left.length + g.middle.length)

theorem clipLRes_of (odd : n % 2 = 1) (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (blk : TermBlockL w g W₁ W₂ W₃ W₄) :
    ClipLRes w g W₁ W₂ W₃ W₄ :=
  fun oc cL rd h1 h2 => clipL_of_block w g odd floor slot oc cL rd (blk oc cL h1 h2)

theorem clipRRes_of (odd : n % 2 = 1) (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (blk : TermBlockR w g W₁ W₂ W₃ W₄) :
    ClipRRes w g W₁ W₂ W₃ W₄ :=
  fun oc cR rd h1 h2 => clipR_of_block w g odd floor slot oc cR rd (blk oc cR h1 h2)

end Cuts

end BurnsideOdd.CLK7
