import BurnsideOdd.Tau11.LayoutPrepared_type2
import BurnsideOdd.Sp12DB
import BurnsideOdd.Tau11.LayoutSaturated_countdec
import BurnsideOdd.Tau11.LayoutSaturated_five

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLSAT2

open Classical
open RankCtx RankR Ind Final GapMid RunCls Sp12C S71 S47h Sp12D Sp12E AssemblyGeometry CLPREP

theorem ind_of (p : Prop) [Decidable p] :
    ∃ f : ℕ, (if p then 1 else 0) = f ∧ f ≤ 1 ∧ (f = 1 ↔ p) := by
  refine ⟨_, rfl, ?_⟩
  split_ifs with h <;> simp [h]

theorem inside_lt {z : ℕ → ℕ} {ℓ N a b : ℕ} (hℓ : 0 < ℓ) (h : 1 ≤ (inside z ℓ N a b).card) :
    a < b := by
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (inside z ℓ N a b).card)
  simp only [inside, Finset.mem_filter, Finset.mem_range] at hj
  omega

theorem inside_congr {z : ℕ → ℕ} {ℓ N a b a' b' : ℕ} (h1 : a = a') (h2 : b = b') :
    inside z ℓ N a b = inside z ℓ N a' b' := by subst h1; subst h2; rfl

section Defs
variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)}

def RecutPerArm (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    (P wd S a v W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  ∀ D₁ D₂ E₁ E₂, (ctxR s.val).Type2 P S v g.left D₁ D₂ W₁ W₂ E₁ E₂ W₃ g.right →
    g.middle = W₁ ++ W₂ ++ W₃ → W₄ = [] →
    SaturatedD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] →
    (¬ ClipLD w g (recutL g D₁ W₁) → cntLD w g (recutL g D₁ W₁) = 0) ∧
    (ClipLD w g (recutL g D₁ W₁) → cntLD w g (recutL g D₁ W₁) ≤ 3 ∧
      (cntLD w g (recutL g D₁ W₁) = 3 → LE w)) ∧
    (¬ ClipRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] →
      cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] = 0) ∧
    (ClipRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] →
      cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] ≤ 3 ∧
      (cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] = 3 →
        RExD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) []))

end Defs

section Main
variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}

set_option maxHeartbeats 8000000 in
theorem ordinary_of_sat (odd : n % 2 = 1) (floor : 413 ≤ n) {w : AssemblyGeometry.Window s}
    {g : AssemblyGeometry.ProductCuts w} {P wd S a v W₁ W₂ W₃ D₁ D₂ E₁ E₂ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ [])
    (ty : (ctxR s.val).Type2 P S v g.left D₁ D₂ W₁ W₂ E₁ E₂ W₃ g.right)
    (hM : g.middle = W₁ ++ W₂ ++ W₃)
    (sat : SaturatedD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃)
      (recut3 E₁ E₂ W₃) [])
    (per : RecutPerArm w g P wd S a v W₁ W₂ W₃ [])
    (short : wd.length < n * a.length) :
    ∃ A B, OrdinaryPlacement'' w g A B := by
  have ds := dslot_recut floor slot ty hM
  obtain ⟨q, e, t, hq, he, t0, t1, t2, t3, t4, t5, t6, t7, t8, tBase, tMid, mono, wpos, wle, zin,
      ⟨cnt, s3, s5, p0, p4, p6, pBase, eL, eR⟩, hpq, hbs, two⟩ :=
    Dec.prep_count_f s.val (by norm_num) odd (by omega) (by omega) s.property.1 g.win.1
      ds.1 ds.2.1 ds.2.2.1 ds.2.2.2.1 ds.2.2.2.2.1
  obtain ⟨pL0, pL1, pR0, pR1⟩ := per D₁ D₂ E₁ E₂ ty hM rfl sat
  obtain ⟨-, fc2, -, -, mk2⟩ := sat
  subst he
  have hq' : q = w.q := hq
  subst hq'
  have hmk : w.mark = w0 w.a₀ w.a₁ w.mm := rfl
  have vp : 0 < w.V.length := w.pre.2.1.1.length_pos
  generalize hZ : (fun j => w.q + w.kr % w.V.length + j * w.V.length) = Z at cnt s3 s5 p0 p4 p6 pBase eL eR
  have hZj : ∀ j, Z j = w.q + w.kr % w.V.length + j * w.V.length := fun j => by rw [← hZ]
  have hz : ∀ j, Z (j+1) = Z j + w.V.length := fun j => by
    rw [hZj, hZj]; ring
  have zin' : ∀ j, j ≤ 9 → w.q ≤ Z j ∧ Z j + (w0 w.a₀ w.a₁ w.mm).length ≤ w.q + 11 * w.V.length := fun j hj => by
    rw [hZj]; exact zin j (by omega)
  obtain ⟨P0, hP0⟩ : ∃ x, mPos g.s₀ g.pp g.qq g.sL (recutL g D₁ W₁).length = x := ⟨_, rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ x, mPos g.s₀ g.pp g.qq g.sL
      ((recutL g D₁ W₁).length + (recut1 D₁ D₂ W₁).length) = x := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ x, mPos g.s₀ g.pp g.qq g.sL ((recutL g D₁ W₁).length + (recut1 D₁ D₂ W₁).length +
      (recut2 D₁ D₂ E₁ W₁ W₂ W₃).length) = x := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ x, mPos g.s₀ g.pp g.qq g.sL ((recutL g D₁ W₁).length + (recut1 D₁ D₂ W₁).length +
      (recut2 D₁ D₂ E₁ W₁ W₂ W₃).length + (recut3 E₁ E₂ W₃).length) = x := ⟨_, rfl⟩
  have hP4 : mPos g.s₀ g.pp g.qq g.sL ((recutL g D₁ W₁).length + (recut1 D₁ D₂ W₁).length +
      (recut2 D₁ D₂ E₁ W₁ W₂ W₃).length + (recut3 E₁ E₂ W₃).length + ([] : Wd m).length) = P3 := by
    rw [show ∀ x, x + ([] : Wd m).length = x from fun x => rfl, hP3]
  rw [hP0] at t3; rw [hP1] at t4; rw [hP2] at t5; rw [hP3] at t6; rw [hP4] at t7
  obtain ⟨l, hl⟩ : ∃ x, x = g.left.length + (P719.lcp W₁ D₁).length := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ x, x = l + (P719.dM W₁ D₁ D₂).length := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ x, x = d + ((P719.dQ W₁ D₁ D₂).length + W₂.length + (P719.lcp W₃ E₁).length) :=
    ⟨_, rfl⟩
  obtain ⟨e', he'⟩ : ∃ x, x = p + (P719.dM W₃ E₁ E₂).length := ⟨_, rfl⟩
  have eP0 : P0 = g.s₀ + g.sL.length + (max g.pp (min l g.qq) - g.pp) := by
    rw [← hP0, hl]; simp only [mPos, recutL, List.length_append]
  have eP1 : P1 = g.s₀ + g.sL.length + (max g.pp (min d g.qq) - g.pp) := by
    rw [← hP1, hd, hl]; simp only [mPos, recutL, recut1, List.length_append]
  have eP2 : P2 = g.s₀ + g.sL.length + (max g.pp (min p g.qq) - g.pp) := by
    rw [← hP2, hp, hd, hl]; simp only [mPos, recutL, recut1, recut2, List.length_append]
  have eP3 : P3 = g.s₀ + g.sL.length + (max g.pp (min e' g.qq) - g.pp) := by
    rw [← hP3, he', hp, hd, hl]; simp only [mPos, recutL, recut1, recut2, recut3, List.length_append]
  have lde : l ≤ d ∧ d ≤ p ∧ p ≤ e' := by omega
  obtain ⟨i0, hi0⟩ : ∃ x, (inside Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) (t 0) (t 1)).card = x := ⟨_, rfl⟩
  obtain ⟨i2, hi2⟩ : ∃ x, (inside Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) (t 2) (t 3)).card = x := ⟨_, rfl⟩
  obtain ⟨i4, hi4⟩ : ∃ x, (inside Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) (t 4) (t 5)).card = x := ⟨_, rfl⟩
  obtain ⟨i6, hi6⟩ : ∃ x, (inside Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) (t 6) (t 7)).card = x := ⟨_, rfl⟩
  obtain ⟨i7, hi7⟩ : ∃ x, (inside Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) (t 7) (t 8)).card = x := ⟨_, rfl⟩
  obtain ⟨iBase, hiBase⟩ : ∃ x, (inside Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) (t 9) (t 10)).card = x := ⟨_, rfl⟩
  have e67 : t 6 = t 7 := by rw [t6, t7]
  have z6 : i6 = 0 := by rw [← hi6]; exact inside_empty wpos (by rw [e67])
  have hL : i2 ≤ cntLD w g (recutL g D₁ W₁) := by
    rw [← hi2, t2, t3, ← hP0, ← hZ]
    exact inside_clamp_le (N := 11 - 2) (N' := 10) (by norm_num) wpos
  obtain ⟨xM, -, hxM, iM⟩ := ind_of (MMidRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁)
      (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [])
  obtain ⟨hR, hRx⟩ := inside_clamp_succ (z := fun j => w.q + w.kr % w.V.length + j*w.V.length)
    (ℓ := w.mark.length) (N := 9) (q := w.q) (e := w.q + 11*w.V.length)
    (c := mPos g.s₀ g.pp g.qq g.sL ((recutL g D₁ W₁).length + (recut1 D₁ D₂ W₁).length +
      (recut2 D₁ D₂ E₁ W₁ W₂ W₃).length + (recut3 E₁ E₂ W₃).length + ([] : Wd m).length))
    (l := g.s₀ + g.sL.length + (g.qq - g.pp)) wpos hxM (fun h => iM.mp h)
  change _ ≤ cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃)
    (recut3 E₁ E₂ W₃) [] - xM at hR
  change xM ≤ cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃)
    (recut3 E₁ E₂ W₃) [] at hRx
  have hR' : i7 ≤ cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃)
      (recut3 E₁ E₂ W₃) [] - xM := by
    rw [← hi7, t7, t8, ← hZ, ← hP4]
    exact hR
  obtain ⟨xF, yF, eF, hxF, hyF, iF, jF⟩ : ∃ x y, natFlanks w g = x + y ∧ x ≤ 1 ∧ y ≤ 1 ∧
      (x = 1 ↔ w.q < g.s₀) ∧ (y = 1 ↔ g.s₃ < w.q + 11*w.V.length) := pair
  obtain ⟨xC, yC, eC, hxC, hyC, iC, jC⟩ : ∃ x y, natClipsD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁)
      (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] = x + y ∧ x ≤ 1 ∧ y ≤ 1 ∧
      (x = 1 ↔ g.raw < w.q ∧ w.q < c0D g (recutL g D₁ W₁)) ∧
      (y = 1 ↔ c4D g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] <
        w.q + 11*w.V.length ∧ w.q + 11*w.V.length < g.rawEnd) := pair
  obtain ⟨xK, yK, eK, hxK, hyK, iK, jK⟩ : ∃ x y, natChargeD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁)
      (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] = x + y ∧ x ≤ 1 ∧ y ≤ 1 ∧
      (x = 1 ↔ ClipLD w g (recutL g D₁ W₁) ∧ LE w ∧ 0 < cntLD w g (recutL g D₁ W₁)) ∧
      (y = 1 ↔ ClipRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] ∧
        RExD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] ∧
        0 < cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) []) := pair
  have eM : natMarksD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] =
      cntLD w g (recutL g D₁ W₁) + cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃)
        (recut3 E₁ E₂ W₃) [] - natChargeD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃)
        (recut3 E₁ E₂ W₃) [] := rfl
  have hc0 : c0D g (recutL g D₁ W₁) = P0 := hP0
  have hc4 : c4D g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] = P3 := hP4
  have hraw : g.raw = g.s₀ + g.sL.length := rfl
  have hrawE : g.rawEnd = g.s₀ + g.sL.length + (g.qq - g.pp) := rfl
  rw [hc0] at iC
  rw [hc4] at jC
  have kL : xK = 1 → (g.raw < w.q ∧ w.q < P0) ∧ 0 < cntLD w g (recutL g D₁ W₁) := fun h => by
    obtain ⟨c, -, pos⟩ := iK.mp h
    unfold ClipLD at c; rw [hc0] at c; exact ⟨c, pos⟩
  have kR : yK = 1 → (P3 < w.q + 11*w.V.length ∧ w.q + 11*w.V.length < g.rawEnd) ∧
      0 < cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] :=
    fun h => by
      obtain ⟨c, -, pos⟩ := jK.mp h
      unfold ClipRD at c; rw [hc4] at c; exact ⟨c, pos⟩
  have x1 : xK = 1 → yK = 1 → xM = 1 := fun h h' => iM.mpr
    (((jK.mp h').2.1).resolve_left (fun r => two (iK.mp h).2.1 r))
  have x2 : 1 ≤ i0 → yK = 1 → xM = 1 := fun h h' => iM.mpr
    (((jK.mp h').2.1).resolve_left (fun r => two (eL (by omega)) r))
  have x3 : ¬ (xK = 1 ∧ 1 ≤ iBase) := fun h => two (iK.mp h.1).2.1 (eR (by omega))
  have x4 : ¬ (1 ≤ i0 ∧ 1 ≤ iBase) := fun h => two (eL (by omega)) (eR (by omega))
  have a1 : ¬ (1 ≤ i0 ∧ xK = 1) := fun ⟨h, h'⟩ => by
    have lt := inside_lt wpos (show 1 ≤ _ from hi0 ▸ h)
    rw [t0, t1] at lt
    have := (kL h').1
    simp only [clamp, hraw] at lt this
    omega
  have a2 : ¬ (1 ≤ iBase ∧ yK = 1) := fun ⟨h, h'⟩ => by
    have lt := inside_lt wpos (show 1 ≤ _ from hiBase ▸ h)
    rw [tBase, tMid] at lt
    have := (kR h').1
    simp only [clamp, hrawE] at lt this
    omega
  have ch1 : i0 + iBase + xK + yK ≤ 1 + xM := by
    have b0 : i0 ≤ 1 := hi0 ▸ p0
    have bBase : iBase ≤ 1 := hiBase ▸ pBase
    clear * - a1 a2 x1 x2 x3 x4 hxK hyK hxM b0 bBase
    by_cases q1 : 1 ≤ i0 <;> by_cases q2 : 1 ≤ iBase <;> by_cases q3 : xK = 1 <;> by_cases q4 : yK = 1 <;>
      simp_all <;> omega
  have nL : cntLD w g (recutL g D₁ W₁) - xK ≤ 2 * xC := by
    by_cases hc : ClipLD w g (recutL g D₁ W₁)
    · have c1 : xC = 1 := iC.mpr (by unfold ClipLD at hc; rwa [hc0] at hc)
      obtain ⟨b3, e3⟩ := pL1 hc
      by_cases h3 : cntLD w g (recutL g D₁ W₁) = 3
      · have := iK.mpr ⟨hc, e3 h3, by omega⟩; omega
      · omega
    · have := pL0 hc; omega
  have nR : cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] - yK
      ≤ 2 * yC := by
    by_cases hc : ClipRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) []
    · have c1 : yC = 1 := jC.mpr (by unfold ClipRD at hc; rwa [hc4] at hc)
      obtain ⟨b3, e3⟩ := pR1 hc
      by_cases h3 : cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] = 3
      · have := jK.mpr ⟨hc, e3 h3, by omega⟩; omega
      · omega
    · have := pR0 hc; omega
  have chM : xK + yK ≤ cntLD w g (recutL g D₁ W₁) +
      cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] := by
    by_cases p3 : xK = 1 <;> by_cases p4 : yK = 1
    · have := (kL p3).2; have := (kR p4).2; omega
    · have := (kL p3).2; omega
    · have := (kR p4).2; omega
    · omega
  have kC : xK ≤ xC ∧ yK ≤ yC := by
    constructor
    · by_cases p3 : xK = 1
      · have := iC.mpr (kL p3).1; omega
      · omega
    · by_cases p4 : yK = 1
      · have := jC.mpr (kR p4).1; omega
      · omega
  rw [eM, eK, eC] at mk2
  rw [eF, eC] at fc2
  generalize hcL : cntLD w g (recutL g D₁ W₁) = cL at hL nL chM mk2
  generalize hcR : cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃)
    (recut3 E₁ E₂ W₃) [] = cR at hR' hRx nR chM mk2
  obtain ⟨f1, ef1, bf1, if1⟩ := ind_of (FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 1)
  obtain ⟨f2, ef2, bf2, if2⟩ := ind_of (FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 2)
  obtain ⟨f3, ef3, bf3, if3⟩ := ind_of (FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 3)
  obtain ⟨f4, ef4, bf4, if4⟩ := ind_of (FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 4)
  obtain ⟨f5, ef5, bf5, if5⟩ := ind_of (FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 5)
  obtain ⟨f6, ef6, bf6, if6⟩ := ind_of (FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 6)
  obtain ⟨f7, ef7, bf7, if7⟩ := ind_of (FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 7)
  obtain ⟨f8, ef8, bf8, if8⟩ := ind_of (FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 8)
  obtain ⟨fBase, efBase, bfBase, ifBase⟩ := ind_of (FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 9)
  rw [ef1, ef2, ef3, ef4, ef5, ef6, ef7, ef8, efBase, hi0, hi2, hi4, hi6, hi7, hiBase] at cnt
  have z7 : f7 = 0 := by
    have : ¬ FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 7 := by
      rintro ⟨j, hj, h1, h2, hf⟩
      exact hf 6 (by omega) ⟨by rw [e67]; exact h1, by rw [e67]; exact h2⟩
    by_contra h; exact this (if7.mp (by omega))
  have cl12 : f1 + xC ≤ 1 ∧ f2 + xC ≤ 1 := by
    by_cases hx : xC = 1
    · have hr := (iC.mp hx).1
      have n1 : ¬ FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 1 := by
        rintro ⟨j, hj, h1, h2, -⟩
        have := zin' j (by omega)
        rw [t1] at h1; simp only [clamp, hraw] at h1 hr; omega
      have n2 : ¬ FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 2 := by
        rintro ⟨j, hj, h1, h2, -⟩
        have := zin' j (by omega)
        rw [t2] at h1; simp only [clamp, hraw] at h1 hr; omega
      have : f1 ≠ 1 := fun h => n1 (if1.mp h); have : f2 ≠ 1 := fun h => n2 (if2.mp h); omega
    · omega
  have cl89 : f8 + yC ≤ 1 ∧ fBase + yC ≤ 1 := by
    by_cases hx : yC = 1
    · have hr := (jC.mp hx).2
      have n8 : ¬ FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 8 := by
        rintro ⟨j, hj, h1, h2, -⟩
        have := zin' j (by omega)
        rw [t8] at h2; simp only [clamp, hrawE] at h2 hr; omega
      have nBase : ¬ FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 9 := by
        rintro ⟨j, hj, h1, h2, -⟩
        have := zin' j (by omega)
        rw [tBase] at h2; simp only [clamp, hrawE] at h2 hr; omega
      have : f8 ≠ 1 := fun h => n8 (if8.mp h); have : fBase ≠ 1 := fun h => nBase (ifBase.mp h); omega
    · omega
  have b4 : i4 ≤ 1 := hi4 ▸ p4
  have tight : f3 = 1 ∧ f4 = 1 ∧ f5 = 1 ∧ f6 = 1 ∧ i4 = 1 ∧ f8 + yC = 1 ∧
      cL - xK = 2 * xC ∧ cR - yK = 2 * yC := by
    clear * - cnt hL hR' hRx z6 b4 ch1 nL nR chM mk2 kC bf1 bf2 bf3 bf4 bf5 bf6 bf8 bfBase z7 cl12 cl89
      hxC hyC hxK hyK hxM
    omega
  obtain ⟨T3, T4, T5, T6, T41, T8y, eqL, eqR⟩ := tight
  have F3 := if3.mp T3
  have F4 := if4.mp T4
  have F5 := if5.mp T5
  have F6 := if6.mp T6
  have F8 : yC = 0 → FirstC Z (w0 w.a₀ w.a₁ w.mm).length (11 - 2) t 8 := fun h =>
    if8.mp (by clear * - T8y h; omega)
  have sides : xF + xC = 1 ∧ yF + yC = 1 := by
    have l1 : xF + xC ≤ 1 := by
      by_cases h : xF = 1
      · by_cases h' : xC = 1
        · have u1 := iF.mp h; have u2 := (iC.mp h').1; rw [hraw] at u2; clear * - u1 u2; omega
        · clear * - hxF hxC h'; omega
      · clear * - hxF hxC h; omega
    have l2 : yF + yC ≤ 1 := by
      by_cases h : yF = 1
      · by_cases h' : yC = 1
        · have u1 := jF.mp h; have u2 := (jC.mp h').2; rw [hrawE] at u2; clear * - u1 u2 hbs; omega
        · clear * - hyF hyC h'; omega
      · clear * - hyF hyC h; omega
    clear * - l1 l2 fc2; omega
  obtain ⟨j, hj4, sa, sb, m2a, m2b, sc, sd, fa, fd⟩ :=
    five_of_first hz wle mono F3 F4 F5 F6 s3 s5 (by rw [hi4]; exact T41)
  have zj := zin' j (by clear * - hj4; omega)
  have zj1 := zin' (j+1) (by clear * - hj4; omega)
  have zj3 := zin' (j+3) (by clear * - hj4; omega)
  have zj4 := zin' (j+4) (by clear * - hj4; omega)
  have m23 : t 2 ≤ t 3 := mono 2 (by norm_num)
  have m67 : t 6 ≤ t 7 := mono 6 (by norm_num)
  have m78 : t 7 ≤ t 8 := mono 7 (by norm_num)
  have pl : g.pp < l := by
    by_contra h
    have e23 : t 2 = t 3 := by rw [t2, t3, eP0]; simp only [clamp]; clear * - h; omega
    exact fa 2 (by norm_num) ⟨by rw [e23]; exact sa.1, by rw [e23]; exact sa.2⟩
  have eq' : e' < g.qq := by
    by_contra h
    have e68 : t 6 = t 8 := by rw [t6, t8, eP3]; simp only [clamp]; clear * - h hpq; omega
    by_cases hy : yC = 1
    · have := (jC.mp hy).2
      have h8 := t8
      simp only [clamp, hrawE] at h8 this
      clear * - sd e68 zj4 h8 this; omega
    · obtain ⟨j', hj', h1, h2, hf⟩ := F8 (by clear * - hy hyC; omega)
      have := split_uniq hz wle ⟨h1, h2⟩
        (show Z (j+4) < t 8 ∧ t 8 < Z (j+4) + (w0 w.a₀ w.a₁ w.mm).length by rw [← e68]; exact sd)
      subst this
      exact hf 6 (by norm_num) sd
  have rawj : g.raw ≤ Z j := by
    by_contra h
    have h2' : Z j < t 2 := by
      rw [t2]; simp only [clamp]; rw [hraw] at h; clear * - h zj wpos; omega
    exact fa 2 (by norm_num) ⟨h2', by clear * - m23 sa; omega⟩
  have rawE : Z (j+4) + (w0 w.a₀ w.a₁ w.mm).length ≤ g.rawEnd := by
    by_contra h
    by_cases hy : yC = 1
    · have := (jC.mp hy).2; clear * - this h zj4; omega
    · obtain ⟨j', hj', h1, h2, hf⟩ := F8 (by clear * - hy hyC; omega)
      have s8 : Z (j+4) < t 8 ∧ t 8 < Z (j+4) + (w0 w.a₀ w.a₁ w.mm).length := by
        constructor
        · clear * - sd m67 m78; omega
        · rw [t8]; simp only [clamp]; rw [hrawE] at h; clear * - h zj4 wpos; omega
      have := split_uniq hz wle ⟨h1, h2⟩ s8
      subst this
      exact hf 6 (by norm_num) sd
  have c3 : t 3 = g.raw + (l - g.pp) := by
    have h := t3; simp only [clamp] at h; rw [hraw]; clear * - h eP0 sa zj pl lde eq'; omega
  have c4 : t 4 = g.raw + (d - g.pp) := by
    have h := t4; simp only [clamp] at h; rw [hraw]; clear * - h eP1 sb zj1 pl lde eq'; omega
  have c5 : t 5 = g.raw + (p - g.pp) := by
    have h := t5; simp only [clamp] at h; rw [hraw]; clear * - h eP2 sc zj3 pl lde eq'; omega
  have c6 : t 6 = g.raw + (e' - g.pp) := by
    have h := t6; simp only [clamp] at h; rw [hraw]; clear * - h eP3 sd zj4 pl lde eq'; omega
  have hp2 : (P719.dQ W₁ D₁ D₂ ++ W₂ ++ P719.lcp W₃ E₁).length =
      (P719.dQ W₁ D₁ D₂).length + W₂.length + (P719.lcp W₃ E₁).length := by
    simp only [List.length_append]
  have hℓ' : w.mark.length = (w0 w.a₀ w.a₁ w.mm).length := rfl
  have hP0' : P0 = g.raw + (g.left.length + (P719.lcp W₁ D₁).length - g.pp) := by
    rw [hraw]; clear * - eP0 hl pl lde eq'; omega
  have hP3' : P3 = g.raw + (g.left.length + (P719.lcp W₁ D₁).length + (P719.dM W₁ D₁ D₂).length +
      (P719.dQ W₁ D₁ D₂ ++ W₂ ++ P719.lcp W₃ E₁).length + (P719.dM W₃ E₁ E₂).length - g.pp) := by
    rw [hraw, hp2]; clear * - eP3 hl hd hp he' pl lde eq'; omega
  have h6P : t 6 = P3 := by
    rw [hP3', c6, hp2]; clear * - hl hd hp he'; omega
  have P3q : w.q < P3 := by
    rw [hraw] at c6; clear * - c6 eP3 pl lde eq' sd zj4; omega
  clear eP0 eP1 eP2 eP3
  rw [hP0'] at iC
  rw [hcL] at iK
  rw [hcR] at jK
  have cardL : (inside (fun j => w.q + w.kr % List.length w.V + j * List.length w.V) (List.length w.mark) 10
      (max g.raw w.q) (g.raw + (List.length g.left + (P719.lcp W₁ D₁).length - g.pp))).card = cL := by
    rw [← hcL]
    unfold cntLD
    congr 1
    apply inside_congr (max_comm _ _)
    rw [hc0, hP0']
    rw [← hl]
    clear * - sa zj c3
    omega
  have cardR : (inside (fun j => w.q + w.kr % List.length w.V + j * List.length w.V) (List.length w.mark) 10
      (g.raw + (List.length g.left + (P719.lcp W₁ D₁).length + (P719.dM W₁ D₁ D₂).length +
        (P719.dQ W₁ D₁ D₂ ++ W₂ ++ P719.lcp W₃ E₁).length + (P719.dM W₃ E₁ E₂).length - g.pp))
      (min (w.q + 11 * List.length w.V) g.rawEnd)).card = cR := by
    rw [← hcR]
    unfold cntRD
    congr 1
    apply inside_congr _ rfl
    rw [hc4, ← hP3']
    clear * - P3q
    omega
  obtain ⟨A₀, B₀, x, t₀, y, u, Y, Q, seam⟩ := slot.1.2.2.2.1
  refine ⟨A₀, B₀, P, x, t₀, wd, S, y, u, a, v, Y, Q, D₁, D₂, W₁, W₂, E₁, E₂, W₃, seam, short, ty, hM, ?_⟩
  dsimp only
  rw [cardL, cardR, ← hP3']
  have hxK1 : xK ≤ 1 := hxK
  refine ⟨?_, ?_, ⟨⟨fun hc => ?_, fun hc => ?_⟩, fun hc h2 hle => ?_⟩,
    ⟨⟨fun hc => ?_, fun hc => ?_⟩, fun hc h2 => ⟨fun hre => ?_, fun hm => ?_⟩⟩, j, ?_⟩
  · by_cases h : xF = 1
    · exact Or.inl (iF.mp h)
    · exact Or.inr (iC.mp (by omega))
  · by_cases h : yF = 1
    · exact Or.inl (jF.mp h)
    · exact Or.inr (jC.mp (by omega))
  · have := iC.mpr hc; omega
  · have : xC ≠ 1 := fun h => hc (iC.mp h); omega
  · have := iC.mpr hc
    have := iK.mpr ⟨by unfold ClipLD; rw [hc0, hP0']; exact hc, hle, by omega⟩
    omega
  · have := jC.mpr hc; omega
  · have : yC ≠ 1 := fun h => hc (jC.mp h); omega
  · have := jC.mpr hc
    have := jK.mpr ⟨by unfold ClipRD; rw [hc4]; exact hc, Or.inl hre, by omega⟩
    omega
  · have := jC.mpr hc
    have hm' : MMidRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] := by
      unfold MMidRD; rw [hc4]
      exact ⟨by clear * - hm P3q; omega, hm.2⟩
    have := jK.mpr ⟨by unfold ClipRD; rw [hc4]; exact hc, Or.inr hm', by omega⟩
    omega
  · have z0 := hZj j
    have z1 := hZj (j+1)
    have z2 := hZj (j+2)
    have z3 := hZj (j+3)
    have z4 := hZj (j+4)
    rw [hp2, ← hl, ← hd, ← hp, ← he']
    simp only [hraw, hrawE] at c3 c4 c5 c6 rawj rawE ⊢
    clear * - h6P z0 z1 z2 z3 z4 hℓ' pl eq' zj zj4 rawj rawE sa sb sc sd m2a m2b c3 c4 c5 c6
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, by omega, by omega, ⟨by omega, by omega⟩, ⟨?_, ?_⟩⟩
    · rw [← h6P, ← z4]; exact sd.1
    · rw [← h6P, ← z4, hℓ']; exact sd.2

end Main

end BurnsideOdd.CLSAT2
