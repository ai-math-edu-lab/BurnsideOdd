import BurnsideOdd.Tau11.LayoutPrepared_reduce
import BurnsideOdd.Tau11.LayoutPrepared_countdec

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPREP

open RankCtx RankR Ind Final GapMid RunCls Sp12C S71 S47h Sp12D Sp12E AssemblyGeometry

section Defs

open Classical

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)}

def DSlot (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (L' W₁ W₂ W₃ W₄ R' : Wd m) : Prop :=
  g.X = L' ++ W₁ ++ W₂ ++ W₃ ++ W₄ ++ R' ∧ P719a.SideBitC (ctxR s.val) W₁ ∧
    P719a.SideBitC (ctxR s.val) W₃ ∧ (∃ b ∈ (ctxR s.val).Root, FracPower b W₂) ∧
    (∃ b ∈ (ctxR s.val).Root, FracPower b W₄) ∧ (W₂ = [] ∨ W₄ = [])

def c0D {w : AssemblyGeometry.Window s} (g : AssemblyGeometry.ProductCuts w) (L' : Wd m) : ℕ := cutAt g L'.length
def c1D {w : AssemblyGeometry.Window s} (g : AssemblyGeometry.ProductCuts w) (L' : Wd m) (W₁ : Wd m) : ℕ := cutAt g (L'.length + W₁.length)
def c2D {w : AssemblyGeometry.Window s} (g : AssemblyGeometry.ProductCuts w) (L' : Wd m) (W₁ W₂ : Wd m) : ℕ :=
  cutAt g (L'.length + W₁.length + W₂.length)
def c3D {w : AssemblyGeometry.Window s} (g : AssemblyGeometry.ProductCuts w) (L' : Wd m) (W₁ W₂ W₃ : Wd m) : ℕ :=
  cutAt g (L'.length + W₁.length + W₂.length + W₃.length)
def c4D {w : AssemblyGeometry.Window s} (g : AssemblyGeometry.ProductCuts w) (L' : Wd m) (W₁ W₂ W₃ W₄ : Wd m) : ℕ :=
  cutAt g (L'.length + W₁.length + W₂.length + W₃.length + W₄.length)

noncomputable def cntLD (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (L' : Wd m) : ℕ :=
  (inside (fun j => w.q + w.kr % w.V.length + j*w.V.length) w.mark.length 10
    (max w.q g.raw) (min (w.q + 11*w.V.length) (c0D g L'))).card
noncomputable def cntRD (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (L' : Wd m) (W₁ W₂ W₃ W₄ : Wd m) : ℕ :=
  (inside (fun j => w.q + w.kr % w.V.length + j*w.V.length) w.mark.length 10
    (max w.q (c4D g L' W₁ W₂ W₃ W₄)) (min (w.q + 11*w.V.length) g.rawEnd)).card

def MMidRD (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (L' : Wd m) (W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  max w.q (c4D g L' W₁ W₂ W₃ W₄) ≤ w.q + w.kr % w.V.length + 10*w.V.length ∧
    w.q + w.kr % w.V.length + 10*w.V.length + w.mark.length ≤ min (w.q + 11*w.V.length) g.rawEnd

def RExD (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (L' : Wd m) (W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  RE w ∨ MMidRD w g L' W₁ W₂ W₃ W₄

def ClipLD (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (L' : Wd m) : Prop := g.raw < w.q ∧ w.q < c0D g L'
def ClipRD (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (L' : Wd m) (W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  c4D g L' W₁ W₂ W₃ W₄ < w.q + 11*w.V.length ∧ w.q + 11*w.V.length < g.rawEnd

noncomputable def natClipsD (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (L' : Wd m) (W₁ W₂ W₃ W₄ : Wd m) : ℕ :=
  (if g.raw < w.q ∧ w.q < c0D g L' then 1 else 0) +
    (if c4D g L' W₁ W₂ W₃ W₄ < w.q + 11*w.V.length ∧ w.q + 11*w.V.length < g.rawEnd then 1 else 0)
noncomputable def natArmsD (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (L' : Wd m) (W₁ W₂ W₃ W₄ : Wd m) : ℕ :=
  (if max w.q g.raw < min (w.q + 11*w.V.length) (c0D g L') then 1 else 0) +
    (if max w.q (c4D g L' W₁ W₂ W₃ W₄) < min (w.q + 11*w.V.length) g.rawEnd then 1 else 0)
noncomputable def natSidesD (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (L' : Wd m) (W₁ W₂ W₃ : Wd m) : ℕ :=
  (if cw11 w (c0D g L') < cw11 w (c1D g L' W₁) then 1 else 0) +
    (if cw11 w (c2D g L' W₁ W₂) < cw11 w (c3D g L' W₁ W₂ W₃) then 1 else 0)
noncomputable def natPeriodicD (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (L' : Wd m) (W₁ W₂ W₃ W₄ : Wd m) : ℕ :=
  (if cw11 w (c1D g L' W₁) < cw11 w (c2D g L' W₁ W₂) then 1 else 0) +
    (if cw11 w (c3D g L' W₁ W₂ W₃) < cw11 w (c4D g L' W₁ W₂ W₃ W₄) then 1 else 0)
noncomputable def natChargeD (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (L' : Wd m) (W₁ W₂ W₃ W₄ : Wd m) : ℕ :=
  (if ClipLD w g L' ∧ LE w ∧ 0 < cntLD w g L' then 1 else 0) +
    (if ClipRD w g L' W₁ W₂ W₃ W₄ ∧ RExD w g L' W₁ W₂ W₃ W₄ ∧ 0 < cntRD w g L' W₁ W₂ W₃ W₄ then 1 else 0)
noncomputable def natMarksD (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (L' : Wd m) (W₁ W₂ W₃ W₄ : Wd m) : ℕ :=
  cntLD w g L' + cntRD w g L' W₁ W₂ W₃ W₄ - natChargeD w g L' W₁ W₂ W₃ W₄

end Defs

def PrepCaps11WithD (m n : ℕ) (Sat : SatP m n) : Prop :=
  ∀ k (s : Final5.Stage3 m n 11 (k+1+1)) (w : AssemblyGeometry.Window s), Nonempty (AssemblyGeometry.ProductCuts w) →
    Tight s.val w.V → ¬w.passing → w.prepared →
    MarkGrid w ∨ ∃ (g : AssemblyGeometry.ProductCuts w) (L' W₁ W₂ W₃ W₄ R' : Wd m),
      DSlot w g L' W₁ W₂ W₃ W₄ R' ∧
      Caps (natFlanks w g) (natClipsD w g L' W₁ W₂ W₃ W₄) (natArmsD w g L' W₁ W₂ W₃ W₄)
        (natSidesD w g L' W₁ W₂ W₃) (natPeriodicD w g L' W₁ W₂ W₃ W₄) (natMarksD w g L' W₁ W₂ W₃ W₄)
        (Sat (k+1) s w g)

set_option maxHeartbeats 1600000 in
theorem preparedGeometryWith_of_capsD {m n : ℕ} {Sat : SatP m n} (odd : n % 2 = 1)
    (floor : 413 ≤ n) (caps : PrepCaps11WithD m n Sat) : PreparedGeometryWith m n Sat := by
  intro k s w ne tight pass prep
  unfold PrepCaps11WithD at caps
  rcases caps k s w ne tight pass prep with grid | ⟨g, L', W₁, W₂, W₃, W₄, R', ds, cp⟩
  · exact Or.inl grid
  right
  have vp : 0 < w.V.length := w.pre.2.1.1.length_pos
  obtain ⟨I0, I4, I6, IBase, n0, n1, n2, n3, n4, n5, n6, n7, n8, nBase, cnt, b0, b4, b6, bBase,
      d0, d1, d2, d3, d4, d5, d6, d7, d8, dBase, g0, g1, g2, g3, g4, g5, g6, g7, g8, gBase,
      hpq, hbs, eL, eR, two⟩ :=
    Dec.prep_count_dec s.val (by norm_num) odd (by omega) (by omega) s.property.1 g.win.1
      ds.1 ds.2.1 ds.2.2.1 ds.2.2.2.1 ds.2.2.2.2.1
  have per1 := ds.2.2.2.2.2
  have wpos : 0 < w.mark.length := by
    have ax := (RankR.hyps s.val (by omega) (by decide) (by omega)).1
    have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
    have len := pat.t_le
    have pos := (ax.root_primitive _ pat.root).length_pos
    change 11*(w.a₀++w.a₁).length ≤ w.mark.length at len
    omega
  have hL := inside_clamp_le (z := fun j => w.q + w.kr % w.V.length + j*w.V.length)
    (ℓ := w.mark.length) (N := 11 - 2) (N' := 10) (q := w.q) (e := w.q + 11*w.V.length)
    (c := g.s₀ + g.sL.length) (l := mPos g.s₀ g.pp g.qq g.sL L'.length) (by norm_num) wpos
  obtain ⟨xM, hxM, iM⟩ : ∃ x, x ≤ 1 ∧ (x = 1 ↔ MMidRD w g L' W₁ W₂ W₃ W₄) := by
    classical exact ⟨if MMidRD w g L' W₁ W₂ W₃ W₄ then 1 else 0, ind.1, ind.2⟩
  obtain ⟨hR, hRx⟩ := inside_clamp_succ (z := fun j => w.q + w.kr % w.V.length + j*w.V.length)
    (ℓ := w.mark.length) (N := 9) (q := w.q) (e := w.q + 11*w.V.length)
    (c := mPos g.s₀ g.pp g.qq g.sL
      (L'.length + W₁.length + W₂.length + W₃.length + W₄.length))
    (l := g.s₀ + g.sL.length + (g.qq - g.pp)) wpos hxM (fun h => iM.mp h)
  change _ ≤ cntRD w g L' W₁ W₂ W₃ W₄ - xM at hR
  change xM ≤ cntRD w g L' W₁ W₂ W₃ W₄ at hRx
  have key : 11 ≤ I0 + cntLD w g L' + I4 + I6 + (cntRD w g L' W₁ W₂ W₃ W₄ - xM) + IBase +
      (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + nBase) :=
    le_trans cnt (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hL I0) I4) I6) hR) IBase) _)
  clear hL hR cnt
  obtain ⟨xF, yF, eF, hxF, hyF, iF, jF⟩ : ∃ x y, natFlanks w g = x + y ∧ x ≤ 1 ∧ y ≤ 1 ∧
      (x = 1 ↔ w.q < g.s₀) ∧ (y = 1 ↔ g.s₃ < w.q + 11*w.V.length) := pair
  obtain ⟨xC, yC, eC, hxC, hyC, iC, jC⟩ : ∃ x y, natClipsD w g L' W₁ W₂ W₃ W₄ = x + y ∧ x ≤ 1 ∧
      y ≤ 1 ∧ (x = 1 ↔ g.raw < w.q ∧ w.q < c0D g L') ∧
      (y = 1 ↔ c4D g L' W₁ W₂ W₃ W₄ < w.q + 11*w.V.length ∧ w.q + 11*w.V.length < g.rawEnd) := pair
  obtain ⟨xA, yA, eA, hxA, hyA, iA, jA⟩ : ∃ x y, natArmsD w g L' W₁ W₂ W₃ W₄ = x + y ∧ x ≤ 1 ∧
      y ≤ 1 ∧ (x = 1 ↔ max w.q g.raw < min (w.q + 11*w.V.length) (c0D g L')) ∧
      (y = 1 ↔ max w.q (c4D g L' W₁ W₂ W₃ W₄) < min (w.q + 11*w.V.length) g.rawEnd) := pair
  obtain ⟨xS, yS, eS, hxS, hyS, iS, jS⟩ : ∃ x y, natSidesD w g L' W₁ W₂ W₃ = x + y ∧ x ≤ 1 ∧
      y ≤ 1 ∧ (x = 1 ↔ cw11 w (c0D g L') < cw11 w (c1D g L' W₁)) ∧
      (y = 1 ↔ cw11 w (c2D g L' W₁ W₂) < cw11 w (c3D g L' W₁ W₂ W₃)) := pair
  obtain ⟨xP, yP, eP, hxP, hyP, iP, jP⟩ : ∃ x y, natPeriodicD w g L' W₁ W₂ W₃ W₄ = x + y ∧ x ≤ 1 ∧
      y ≤ 1 ∧ (x = 1 ↔ cw11 w (c1D g L' W₁) < cw11 w (c2D g L' W₁ W₂)) ∧
      (y = 1 ↔ cw11 w (c3D g L' W₁ W₂ W₃) < cw11 w (c4D g L' W₁ W₂ W₃ W₄)) := pair
  obtain ⟨xK, yK, eK, hxK, hyK, iK, jK⟩ : ∃ x y, natChargeD w g L' W₁ W₂ W₃ W₄ = x + y ∧ x ≤ 1 ∧
      y ≤ 1 ∧ (x = 1 ↔ ClipLD w g L' ∧ LE w ∧ 0 < cntLD w g L') ∧
      (y = 1 ↔ ClipRD w g L' W₁ W₂ W₃ W₄ ∧ RExD w g L' W₁ W₂ W₃ W₄ ∧ 0 < cntRD w g L' W₁ W₂ W₃ W₄) := pair
  have eM : natMarksD w g L' W₁ W₂ W₃ W₄ = cntLD w g L' + cntRD w g L' W₁ W₂ W₃ W₄ - natChargeD w g L' W₁ W₂ W₃ W₄ :=
    rfl
  have kL : xK = 1 → (g.raw < w.q ∧ w.q < c0D g L') ∧ 0 < cntLD w g L' := fun h => by
    obtain ⟨c, -, p⟩ := iK.mp h; exact ⟨c, p⟩
  have kR : yK = 1 → (c4D g L' W₁ W₂ W₃ W₄ < w.q + 11*w.V.length ∧
      w.q + 11*w.V.length < g.rawEnd) ∧ 0 < cntRD w g L' W₁ W₂ W₃ W₄ := fun h => by
    obtain ⟨c, -, p⟩ := jK.mp h; exact ⟨c, p⟩
  have x1 : xK = 1 → yK = 1 → xM = 1 := fun h h' => iM.mpr
    (((jK.mp h').2.1).resolve_left (fun r => two (iK.mp h).2.1 r))
  have x2 : 1 ≤ I0 → yK = 1 → xM = 1 := fun h h' => iM.mpr
    (((jK.mp h').2.1).resolve_left (fun r => two (eL h) r))
  have x3 : ¬ (xK = 1 ∧ 1 ≤ IBase) := fun h => two (iK.mp h.1).2.1 (eR h.2)
  have x4 : ¬ (1 ≤ I0 ∧ 1 ≤ IBase) := fun h => two (eL h.1) (eR h.2)
  clear iK jK eL eR two
  have m0 := mPos_lo (s₀ := g.s₀) (pp := g.pp) (qq := g.qq) (S₀ := g.sL) (x := L'.length)
  have m01 := mPos_mono (s₀ := g.s₀) (pp := g.pp) (qq := g.qq) (S₀ := g.sL)
    (show L'.length ≤ L'.length + W₁.length by omega)
  have m12 := mPos_mono (s₀ := g.s₀) (pp := g.pp) (qq := g.qq) (S₀ := g.sL)
    (show L'.length + W₁.length ≤ L'.length + W₁.length + W₂.length by omega)
  have m23 := mPos_mono (s₀ := g.s₀) (pp := g.pp) (qq := g.qq) (S₀ := g.sL)
    (show L'.length + W₁.length + W₂.length ≤
      L'.length + W₁.length + W₂.length + W₃.length by omega)
  have m34 := mPos_mono (s₀ := g.s₀) (pp := g.pp) (qq := g.qq) (S₀ := g.sL)
    (show L'.length + W₁.length + W₂.length + W₃.length ≤
      L'.length + W₁.length + W₂.length + W₃.length + W₄.length by omega)
  have m4 := mPos_hi (s₀ := g.s₀) (S₀ := g.sL) hpq
    (x := L'.length + W₁.length + W₂.length + W₃.length + W₄.length)
  have pe : mPos g.s₀ g.pp g.qq g.sL (L'.length + W₁.length + W₂.length) =
      mPos g.s₀ g.pp g.qq g.sL (L'.length + W₁.length) ∨
      mPos g.s₀ g.pp g.qq g.sL (L'.length + W₁.length + W₂.length + W₃.length + W₄.length) =
      mPos g.s₀ g.pp g.qq g.sL (L'.length + W₁.length + W₂.length + W₃.length) := by
    rcases per1 with h | h <;> simp [h]
  have pos1 : g.raw ≤ c0D g L' := m0
  have pos2 : c0D g L' ≤ c4D g L' W₁ W₂ W₃ W₄ := m01.trans (m12.trans (m23.trans m34))
  have pos3 : c4D g L' W₁ W₂ W₃ W₄ ≤ g.rawEnd := m4
  simp only [Window.q, cw11, c0D, c1D, c2D, c3D, c4D, cutAt, ProductCuts.raw, ProductCuts.rawEnd]
    at iF jF iC jC iA jA iS jS iP jP kL kR m0 m01 m12 m23 m34 m4
  generalize mPos g.s₀ g.pp g.qq g.sL L'.length = l at *
  generalize mPos g.s₀ g.pp g.qq g.sL (L'.length + W₁.length) = l1 at *
  generalize mPos g.s₀ g.pp g.qq g.sL (L'.length + W₁.length + W₂.length) = l2 at *
  generalize mPos g.s₀ g.pp g.qq g.sL (L'.length + W₁.length + W₂.length + W₃.length) = l3 at *
  generalize mPos g.s₀ g.pp g.qq g.sL
    (L'.length + W₁.length + W₂.length + W₃.length + W₄.length) = l4 at *
  have r0 : n0 = xF := by clear * - g0 iF d0 hxF; omega
  have rBase : nBase = yF := by clear * - gBase jF dBase hyF; omega
  have r3 : n3 = xS := by clear * - g3 iS d3 hxS; omega
  have r5 : n5 = yS := by clear * - g5 jS d5 hyS; omega
  have r4 : n4 = xP := by clear * - g4 iP d4 hxP; omega
  have r6 : n6 = yP := by clear * - g6 jP d6 hyP; omega
  have per : xP + yP ≤ 1 := by
    rcases pe with h | h
    · subst h; clear * - iP hxP hyP; omega
    · subst h; clear * - jP hxP hyP; omega
  simp only [clamp] at g1 g2 g7 g8
  have r1 : n1 + xC ≤ 1 := by clear * - g1 iC d1 hxC; omega
  have r8 : n8 + yC ≤ 1 := by clear * - g8 jC d8 hyC hbs; omega
  have r2 : n2 ≤ xA := by clear * - g2 iA d2 hxA m0; omega
  have r7 : n7 ≤ yA := by clear * - g7 jA d7 hyA m4; omega
  have ends : xF + yF + xC + yC ≤ 2 := by clear * - iF jF iC jC hxF hyF hxC hyC hbs; omega
  have clipArms : xC + yC ≤ xA + yA := by
    clear * - iC jC iA jA hxC hyC hxA hyA vp; omega
  have chL : xK ≤ xC := by clear * - kL hxK iC hxC; omega
  have chR : yK ≤ yC := by clear * - kR hyK jC hyC; omega
  have chM : xK + yK ≤ cntLD w g L' + cntRD w g L' W₁ W₂ W₃ W₄ := by clear * - kL kR hxK hyK; omega
  have ch1 : I0 + IBase + xK + yK ≤ 1 + xM := by
    clear * - b0 bBase d0 dBase r0 rBase iF jF kL kR hbs x1 x2 x3 x4 hxK hyK hxM; omega
  have ch2 : 1 ≤ I0 + IBase + xK + yK → 1 ≤ xF + yF + xC + yC := by
    clear * - b0 bBase r0 rBase chL chR d0 dBase; omega
  clear iF jF iC jC iA jA iS jS iP jP kL kR g0 g1 g2 g3 g4 g5 g6 g7 g8 gBase x1 x2 x3 x4 pe m0 m4
    m01 m12 m23 m34
  let b : Budget := ⟨natFlanks w g, natClipsD w g L' W₁ W₂ W₃ W₄, natArmsD w g L' W₁ W₂ W₃ W₄,
    natSidesD w g L' W₁ W₂ W₃, natPeriodicD w g L' W₁ W₂ W₃ W₄, natMarksD w g L' W₁ W₂ W₃ W₄,
    by clear * - eF eC ends; omega, by clear * - eC eA clipArms; omega,
    by clear * - eA hxA hyA; omega, by clear * - eS hxS hyS; omega,
    by clear * - eP per; omega,
    by clear * - key eF eC eA eS eP eM eK r0 r1 r2 r3 r4 r5 r6 r7 r8 rBase b4 b6 ch1 ch2 chM hRx; omega⟩
  refine ⟨g, b, c0D g L', c4D g L' W₁ W₂ W₃ W₄, ⟨pos1, pos2, pos3, rfl, rfl, rfl,
    natChargeD w g L' W₁ W₂ W₃ W₄, ?_, ?_⟩, cp.1, cp.2.1, cp.2.2⟩
  · change natChargeD w g L' W₁ W₂ W₃ W₄ ≤ natClipsD w g L' W₁ W₂ W₃ W₄
    clear * - eK eC chL chR; omega
  · change natMarksD w g L' W₁ W₂ W₃ W₄ + natChargeD w g L' W₁ W₂ W₃ W₄ =
      cntLD w g L' + cntRD w g L' W₁ W₂ W₃ W₄
    clear * - eM eK chM; omega

theorem dslot_of_slot {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)} {w : AssemblyGeometry.Window s}
    {g : AssemblyGeometry.ProductCuts w} {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) : DSlot w g g.left W₁ W₂ W₃ W₄ g.right := by
  obtain ⟨hM, sW1, sW3, f2, f4⟩ := slot.1.2.2.2.2
  refine ⟨?_, sW1, sW3, f2, f4, shape_nil slot.2⟩
  rw [slot.1.1.1.2.2.2.1.1.2.2.2.2.2.1.1, hM]
  simp only [List.append_assoc]

end BurnsideOdd.CLPREP
