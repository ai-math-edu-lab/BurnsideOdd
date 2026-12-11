import BurnsideOdd.Tau11.LayoutPrepared_leaves
import BurnsideOdd.Tau11.LayoutPrepared_sp11_window
import BurnsideOdd.Tau11.LayoutPrepared_sp11_arm

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPREP

open RankCtx RankR Ind GapMid RunCls Sp12C S71 S71d Sp12D Sp12E AssemblyGeometry

section
variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}

def pwin (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (tight : Tight s.val w.V) :
    Sp11.PWin m n k :=
  ⟨s, w.A, w.B, w.left, w.side, w.right, w.V, w.a₀, w.a₁, w.G, w.L, w.R, g.X, g.left, g.middle,
    g.right, g.sL, g.sR, w.kr, w.mm, g.s₀, g.s₃, g.pp, g.qq, g.win.1, tight⟩

theorem three_of_card {z : ℕ → ℕ} {v ℓ N a b : ℕ} (hz : ∀ j, z (j+1) = z j + v)
    (h : 3 ≤ (inside z ℓ N a b).card) : ∃ j, j+2 ≤ N ∧ a ≤ z j ∧ z (j+2) + ℓ ≤ b := by
  by_contra! hc
  have := inside_card_le (K := 2) hz (fun j hj ha hb => absurd hb (not_le.mpr (hc j hj ha)))
  omega

theorem anch_left (odd : n%2=1) (floor : 413 ≤ n) (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    (tight : Tight s.val w.V) (arm : ArmL w g) (nc : ¬ ClipL w g) : cntL w g ≤ 2 := by
  by_contra! h3
  let d := pwin w g tight
  obtain ⟨j, hj, lo, hi⟩ := three_of_card (z := fun j => w.q + w.kr % w.V.length + j*w.V.length)
    (v := w.V.length) (fun j => by simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]) h3
  unfold ArmL at arm
  unfold ClipL at nc
  simp only [c0, cutAt, mPos, ProductCuts.raw] at arm nc hi lo
  have yl : d.Y.length = w.V.length := List.length_rotate ..
  have len2 := length_pat d.Y d.w 2
  rw [yl] at len2
  have dq : d.q = w.q := rfl
  have dc : d.c = g.s₀ + g.sL.length := rfl
  have dw : d.w.length = w.mark.length := rfl
  have ds : d.start j = w.q + w.kr % w.V.length + j*w.V.length := rfl
  have e2 : (j+2)*w.V.length = j*w.V.length + 2*w.V.length := by ring
  apply d.left_three_false odd floor (by rw [dq, dc]; omega) hj (by rw [dc, ds]; omega)
  change d.start j + (Pat d.Y d.w 2).length ≤ g.s₀+(g.sL.length+(max g.pp (min g.left.length g.qq)-g.pp))
  rw [ds, len2, dw]
  omega

theorem anch_right (odd : n%2=1) (floor : 413 ≤ n) (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    (tight : Tight s.val w.V) {W₁ W₂ W₃ W₄ : Wd m}
    (hM : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length)
    (arm : ArmR w g W₁ W₂ W₃ W₄) (nc : ¬ ClipR w g W₁ W₂ W₃ W₄) : cntR w g W₁ W₂ W₃ W₄ ≤ 2 := by
  by_contra! h3
  let d := pwin w g tight
  obtain ⟨j, hj, lo, hi⟩ := three_of_card (z := fun j => w.q + w.kr % w.V.length + j*w.V.length)
    (v := w.V.length) (fun j => by simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]) h3
  unfold ArmR at arm
  unfold ClipR at nc
  simp only [c4, cutAt, mPos, ProductCuts.raw, ProductCuts.rawEnd] at arm nc hi lo
  have yl : d.Y.length = w.V.length := List.length_rotate ..
  have len2 := length_pat d.Y d.w 2
  rw [yl] at len2
  have dq : d.q = w.q := rfl
  have dc : d.c = g.s₀ + g.sL.length := rfl
  have db : d.b = g.s₀ + g.sL.length + (g.qq - g.pp) := rfl
  have dev : d.ev = w.q + 11*w.V.length := rfl
  have dw : d.w.length = w.mark.length := rfl
  have dl : d.l₀.length = g.left.length := rfl
  have dm : d.mid.length = g.middle.length := rfl
  have ds : d.start j = w.q + w.kr % w.V.length + j*w.V.length := rfl
  have e2 : (j+2)*w.V.length = j*w.V.length + 2*w.V.length := by ring
  have dpp : d.pp = g.pp := rfl
  have dqq : d.qq = g.qq := rfl
  apply d.right_three_false odd floor (by rw [db, dev]; omega) hj
  · rw [dc, ds, dl, dm, hM, dpp, dqq]; omega
  · rw [ds, len2, dw, db]; omega

theorem inside_le_succ {z : ℕ → ℕ} {ℓ N q e c l : ℕ} :
    (inside z ℓ (N+1) (max q c) (min e l)).card ≤ (inside z ℓ N (clamp q e c) (clamp q e l)).card +
      (if max q c ≤ z (N+1) ∧ z (N+1) + ℓ ≤ min e l then 1 else 0) := by
  classical
  have sub : inside z ℓ (N+1) (max q c) (min e l) ⊆
      insert (N+1) (inside z ℓ N (clamp q e c) (clamp q e l)) := by
    intro j hj
    simp only [inside, Finset.mem_filter, Finset.mem_range, Finset.mem_insert] at hj ⊢
    by_cases h : j = N+1
    · exact Or.inl h
    · right; simp only [clamp]; omega
  split_ifs with h
  · exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  · have sub' : inside z ℓ (N+1) (max q c) (min e l) ⊆ inside z ℓ N (clamp q e c) (clamp q e l) := by
      intro j hj
      have hj' := sub hj
      rcases Finset.mem_insert.mp hj' with rfl | hj'
      · simp only [inside, Finset.mem_filter, Finset.mem_range] at hj; exact absurd hj.2 h
      · exact hj'
    simpa using Finset.card_le_card sub'

theorem inside_full {z : ℕ → ℕ} {ℓ N a b : ℕ} (h : ∀ j, j ≤ N → a ≤ z j ∧ z j + ℓ ≤ b) :
    (inside z ℓ N a b).card = N+1 := by
  have : inside z ℓ N a b = Finset.range (N+1) := by
    apply Finset.filter_true_of_mem
    intro j hj; exact h j (by simp at hj; omega)
  rw [this, Finset.card_range]

theorem clip_left (odd : n%2=1) (floor : 413 ≤ n) (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    (tight : Tight s.val w.V) (clip : ClipL w g) : cntL w g ≤ 5 ∧ (cntL w g = 5 → LE w) := by
  classical
  let d := pwin w g tight
  have anc := d.fw.2.2.2.2.2.1
  have inst := d.fw.1.1
  obtain ⟨rest, hrest⟩ := anc.2.1.trans inst.2.2.1
  have test := Sp11Arm.left_test d odd floor inst.1 (tail := rest) (by simp [← hrest])
    (K := Sp11Arm.ol d + 3) le_rfl
  have hnl : d.nl = (inside (fun j => w.q + w.kr % w.V.length + j*w.V.length) w.mark.length 9
      (clamp w.q (w.q+11*w.V.length) g.raw) (clamp w.q (w.q+11*w.V.length) (c0 g))).card := by
    show (inside _ _ (11 - 2) (clamp _ _ (g.s₀ + g.sL.length))
      (clamp _ _ (g.s₀ + (g.sL.length + (WinLow.cut1 g.left g.pp g.qq - g.pp))))).card = _
    rw [Sp12E.mPos_cut1]; rfl
  unfold ClipL at clip
  have dc : d.c < d.q := clip.1
  have olv : Sp11Arm.ol d = if LE w then 2 else 1 := by
    simp only [Sp11Arm.ol, Sp11Arm.outer, if_pos dc]; rfl
  have le := inside_le_succ (z := fun j => w.q + w.kr % w.V.length + j*w.V.length)
    (ℓ := w.mark.length) (N := 9) (q := w.q) (e := w.q + 11*w.V.length) (c := g.raw) (l := c0 g)
  change cntL w g ≤ _ at le
  rw [← hnl] at le
  split_ifs at le with hMid
  ·
    have full := inside_full (z := fun j => w.q + w.kr % w.V.length + j*w.V.length)
      (ℓ := w.mark.length) (N := 9) (a := clamp w.q (w.q+11*w.V.length) g.raw)
      (b := clamp w.q (w.q+11*w.V.length) (c0 g)) (fun j hj => by
        have := Nat.mul_le_mul_right w.V.length hj
        simp only [clamp]; omega)
    rw [← hnl] at full
    split_ifs at olv <;> omega
  · split_ifs at olv with hle
    · exact ⟨by omega, fun _ => hle⟩
    · exact ⟨by omega, fun h => by omega⟩

theorem clip_right (odd : n%2=1) (floor : 413 ≤ n) (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    (tight : Tight s.val w.V) {W₁ W₂ W₃ W₄ : Wd m}
    (hM : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length)
    (clip : ClipR w g W₁ W₂ W₃ W₄) :
    cntR w g W₁ W₂ W₃ W₄ ≤ 5 ∧ (cntR w g W₁ W₂ W₃ W₄ = 5 → REx w g W₁ W₂ W₃ W₄) := by
  classical
  let d := pwin w g tight
  have anc := d.fw.2.2.2.2.2.1
  have inst := d.fw.1.1
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨pre, hpre⟩ := anc.2.2.1.trans inst.2.2.2.1
  have rhs : d.inv d.B = d.inv d.r₀ ++ [] ++ d.inv pre := by
    rw [← hpre]; simp [Sp11.PWin.inv, winv_append]
  have test := Sp11Arm.right_test d odd floor inst.2.1 rhs (K := Sp11Arm.orr d + 3) le_rfl
  have hnr : d.nr = (inside (fun j => w.q + w.kr % w.V.length + j*w.V.length) w.mark.length 9
      (clamp w.q (w.q+11*w.V.length) (c4 g W₁ W₂ W₃ W₄))
      (clamp w.q (w.q+11*w.V.length) g.rawEnd)).card := by
    show (inside _ _ (11 - 2) (clamp _ _ (g.s₀ + g.sL.length + (WinLow.cut2 g.left g.middle g.pp g.qq - g.pp)))
      (clamp _ _ (g.s₀ + g.sL.length + (g.qq - g.pp)))).card = _
    rw [Sp12E.mPos_cut2 g.left g.middle W₁ W₂ W₃ W₄ hM]; rfl
  unfold ClipR at clip
  have db : d.ev < d.b := clip.2
  have orv : Sp11Arm.orr d = if RE w then 2 else 1 := by
    simp only [Sp11Arm.orr, Sp11Arm.outer, if_pos db]; rfl
  have le := inside_le_succ (z := fun j => w.q + w.kr % w.V.length + j*w.V.length)
    (ℓ := w.mark.length) (N := 9) (q := w.q) (e := w.q + 11*w.V.length) (c := c4 g W₁ W₂ W₃ W₄)
    (l := g.rawEnd)
  change cntR w g W₁ W₂ W₃ W₄ ≤ _ at le
  rw [← hnr] at le
  split_ifs at le with hMid
  ·
    have mMid : MMidR w g W₁ W₂ W₃ W₄ := hMid
    have nRE : ¬ RE w := by
      rintro ⟨y, hy, b, hb, fr⟩
      have D := d.patData floor
      have yl : d.Y.length = w.V.length := List.length_rotate ..
      have l1 := length_pat d.Y d.w 1
      rw [yl] at l1
      have dw : d.w.length = w.mark.length := rfl
      have fits : d.start 9 + (Pat d.Y d.w 1).length ≤ d.ev := by
        have ds : d.start 9 = w.q + w.kr % w.V.length + 9*w.V.length := rfl
        have dev : d.ev = w.q + 11*w.V.length := rfl
        rw [ds, dev, l1, dw]; obtain ⟨_, h2⟩ := hMid; omega
      have sp := d.pat_spell floor fits
      apply Sp11.not_fraction ax D (le_refl 1) hb
      rw [← sp]
      apply S47.frac_sub fr (seg_sub _ ?_ ?_)
      · have ds : d.start 9 = w.q + w.kr % w.V.length + 9*w.V.length := rfl
        change y ≤ _ at hy; rw [ds]; omega
      · exact fits
    rw [if_neg nRE] at orv
    exact ⟨by omega, fun _ => Or.inr mMid⟩
  · split_ifs at orv with hre
    · exact ⟨by omega, fun _ => Or.inl hre⟩
    · exact ⟨by omega, fun h => by omega⟩

theorem unresCaps (odd : n%2=1) (floor : 413 ≤ n) {w : AssemblyGeometry.Window s} {g : AssemblyGeometry.ProductCuts w}
    (tight : Tight s.val w.V) {W₁ W₂ W₃ W₄ : Wd m}
    (hM : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length) :
    UnresCaps w g W₁ W₂ W₃ W₄ := fun _ =>
  ⟨anch_left odd floor w g tight, clip_left odd floor w g tight,
    anch_right odd floor w g tight hM, clip_right odd floor w g tight hM⟩

theorem slot_mid {w : AssemblyGeometry.Window s} {g : AssemblyGeometry.ProductCuts w} {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) :
    g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length := by
  rw [slot.1.2.2.2.2.1]; simp only [List.length_append]

end

end BurnsideOdd.CLPREP
