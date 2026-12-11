import BurnsideOdd.Tau11.LayoutProtected_far
import BurnsideOdd.Tau11.LayoutPrepared_leaves

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPROT

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E S47h
open CLPREP.Sp11 (PWin)
open CLPREP (cntL cntR c0 c1 c2 c3 c4 cutAt ArmL ArmR ClipL ClipR natArms Slot inside_clamp_le)

section Inside

theorem inside_ten {z : ℕ → ℕ} {ℓ q e a b : ℕ} :
    (Sp12D.inside z ℓ 10 (max q a) (min e b)).card ≤
      (Sp12D.inside z ℓ 9 (clamp q e a) (clamp q e b)).card +
        (if max q a ≤ z 10 ∧ z 10 + ℓ ≤ min e b then 1 else 0) := by
  classical
  have sub : (Finset.range 10).filter (fun j => max q a ≤ z j ∧ z j + ℓ ≤ min e b) ⊆
      Sp12D.inside z ℓ 9 (clamp q e a) (clamp q e b) := by
    intro j hj
    simp only [Sp12D.inside, Finset.mem_filter, Finset.mem_range] at hj ⊢
    refine ⟨by omega, ?_, ?_⟩ <;> simp only [clamp] <;> omega
  unfold Sp12D.inside
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_le_card sub) 1)
  · rw [Nat.add_zero]; exact Finset.card_le_card sub

theorem inside_empty_after {z : ℕ → ℕ} {ℓ q a e : ℕ} (mono : ∀ j, j ≤ 10 → z j ≤ z 10)
    (pos : 0 < ℓ) (h : z 10 + ℓ ≤ a) : (Sp12D.inside z ℓ 10 (max q a) e).card = 0 := by
  rw [Finset.card_eq_zero]
  unfold Sp12D.inside
  rw [Finset.filter_eq_empty_iff]
  intro j hj hh
  simp only [Finset.mem_range] at hj
  have := mono j (by omega)
  omega

end Inside

section Bridge

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}

def pw (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (tight : Tight s.val w.V) : PWin m n k :=
  ⟨s, w.A, w.B, w.left, w.side, w.right, w.V, w.a₀, w.a₁, w.G, w.L, w.R, g.X, g.left, g.middle,
    g.right, g.sL, g.sR, w.kr, w.mm, g.s₀, g.s₃, g.pp, g.qq, g.win.1, tight⟩

theorem wpos (floor : 413 ≤ n) (w : AssemblyGeometry.Window s) : 0 < w.mark.length := by
  have ax := (RankR.hyps s.val (by omega) (by decide) (by omega)).1
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have len := pat.t_le
  have pos := (ax.root_primitive _ pat.root).length_pos
  change 11*(w.a₀++w.a₁).length ≤ w.mark.length at len
  omega

variable (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (t : Tight s.val w.V)

theorem c0_eq : c0 g = (pw w g t).s₀ + ((pw w g t).S₀.length + ((pw w g t).k₁ - (pw w g t).pp)) := by
  simp only [c0, cutAt, Sp12E.mPos, pw, WinLow.cut1, Nat.add_assoc]

theorem c4_eq {W₁ W₂ W₃ W₄ : Wd m} (hM : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄) :
    c4 g W₁ W₂ W₃ W₄ = (pw w g t).s₀ + (pw w g t).S₀.length + ((pw w g t).k₂ - (pw w g t).pp) := by
  have hl : g.left.length + W₁.length + W₂.length + W₃.length + W₄.length =
      g.left.length + g.middle.length := by
    rw [hM]; simp only [List.length_append]; omega
  simp only [c4, cutAt, Sp12E.mPos, pw, WinLow.cut2, WinLow.cut1, hl]
  omega

noncomputable abbrev zf : ℕ → ℕ := fun j => w.q + w.kr % w.V.length + j * w.V.length

theorem zf_mono : ∀ j, j ≤ 10 → zf w j ≤ zf w 10 := fun j hj => by
  have := Nat.mul_le_mul_right w.V.length hj
  simp only [zf]; omega

theorem nl_eq : (pw w g t).nl = (Sp12D.inside (zf w) w.mark.length 9
    (clamp w.q (w.q + 11*w.V.length) g.raw) (clamp w.q (w.q + 11*w.V.length) (c0 g))).card := by
  rw [c0_eq w g t]; rfl

theorem nr_eq {W₁ W₂ W₃ W₄ : Wd m} (hM : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄) :
    (pw w g t).nr = (Sp12D.inside (zf w) w.mark.length 9
    (clamp w.q (w.q + 11*w.V.length) (c4 g W₁ W₂ W₃ W₄))
    (clamp w.q (w.q + 11*w.V.length) g.rawEnd)).card := by
  rw [c4_eq w g t hM]; rfl

theorem nl_le_cntL (floor : 413 ≤ n) : (pw w g t).nl ≤ cntL w g := by
  rw [nl_eq w g t]
  exact inside_clamp_le (by norm_num) (wpos floor w)

theorem nr_le_cntR (floor : 413 ≤ n) {W₁ W₂ W₃ W₄ : Wd m} (hM : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄) :
    (pw w g t).nr ≤ cntR w g W₁ W₂ W₃ W₄ := by
  rw [nr_eq w g t hM]
  exact inside_clamp_le (by norm_num) (wpos floor w)

theorem cntL_le : cntL w g ≤ (pw w g t).nl +
    (if max w.q g.raw ≤ zf w 10 ∧ zf w 10 + w.mark.length ≤ min (w.q + 11*w.V.length) (c0 g)
      then 1 else 0) := by
  rw [nl_eq w g t]; exact inside_ten

theorem cntR_le {W₁ W₂ W₃ W₄ : Wd m} (hM : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄) :
    cntR w g W₁ W₂ W₃ W₄ ≤ (pw w g t).nr +
    (if max w.q (c4 g W₁ W₂ W₃ W₄) ≤ zf w 10 ∧
        zf w 10 + w.mark.length ≤ min (w.q + 11*w.V.length) g.rawEnd then 1 else 0) := by
  rw [nr_eq w g t hM]; exact inside_ten

theorem cntR_zero_of_ten (floor : 413 ≤ n) {W₁ W₂ W₃ W₄ : Wd m} (pos : c0 g ≤ c4 g W₁ W₂ W₃ W₄)
    (ten : zf w 10 + w.mark.length ≤ c0 g) : cntR w g W₁ W₂ W₃ W₄ = 0 :=
  inside_empty_after (zf_mono w) (wpos floor w) (by simp only [zf] at ten ⊢; omega)

theorem c0_le_c4 {W₁ W₂ W₃ W₄ : Wd m} : c0 g ≤ c4 g W₁ W₂ W₃ W₄ := by
  simp only [c0, c4, cutAt, Sp12E.mPos]
  omega

theorem arms_vis {W₁ W₂ W₃ W₄ : Wd m} (hM : g.middle = W₁ ++ W₂ ++ W₃ ++ W₄)
    (hl : ArmL w g) (hr : ArmR w g W₁ W₂ W₃ W₄) :
    (pw w g t).near < (pw w g t).l₀.length ∧
      (pw w g t).l₀.length + (pw w g t).mid.length ≤ (pw w g t).far := by
  have pq : g.pp ≤ g.qq := (pw w g t).stretch.1.2.2.1
  have hlen : g.left.length + W₁.length + W₂.length + W₃.length + W₄.length =
      g.left.length + g.middle.length := by
    rw [hM]; simp only [List.length_append]; omega
  unfold ArmL at hl
  unfold ArmR at hr
  simp only [AssemblyGeometry.ProductCuts.raw, AssemblyGeometry.ProductCuts.rawEnd, c0, c4, cutAt, Sp12E.mPos, hlen] at hl hr
  change g.pp + (max w.q (g.s₀ + g.sL.length) - (g.s₀ + g.sL.length)) < g.left.length ∧
    g.left.length + g.middle.length ≤ g.pp + (min (w.q + 11*w.V.length)
      (g.s₀ + g.sL.length + (g.qq - g.pp)) - (g.s₀ + g.sL.length))
  omega

theorem arms_of_two {W₁ W₂ W₃ W₄ : Wd m} (two : natArms w g W₁ W₂ W₃ W₄ = 2) :
    ArmL w g ∧ ArmR w g W₁ W₂ W₃ W₄ := by
  unfold natArms at two
  unfold ArmL ArmR
  split_ifs at two with h1 h2 <;> first | exact ⟨h1, h2⟩ | omega

end Bridge

end BurnsideOdd.CLPROT
