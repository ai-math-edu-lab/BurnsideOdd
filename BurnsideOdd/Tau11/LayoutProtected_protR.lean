import BurnsideOdd.Tau11.LayoutProtected_recutD

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPROT

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E S47h
open CLPREP.Sp11 (PWin)
open CLPREP (cutAt c0D c4D cntLD cntRD ClipLD ClipRD MMidRD RExD natArmsD natClipsD natMarksD
  natChargeD natArms ArmL ArmR Slot recutL recut1 recut2 recut3 recutR dslot_recut)

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
variable (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)

theorem arms_of_twoD {L' W₁ W₂ W₃ W₄ : Wd m} (two : natArmsD w g L' W₁ W₂ W₃ W₄ = 2) :
    ArmLD w g L' ∧ ArmRD w g L' W₁ W₂ W₃ W₄ := by
  unfold natArmsD at two
  unfold ArmLD ArmRD
  split_ifs at two with h1 h2 <;> first | exact ⟨h1, h2⟩ | omega

theorem leftReadR (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ D₁ D₂ E₁ E₂ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ []) (two : natArms w g W₁ W₂ W₃ [] = 2)
    (ty : (ctxR s.val).Type2 P S v g.left D₁ D₂ W₁ W₂ E₁ E₂ W₃ g.right) :
    ∃ A₀ D tail : Wd m, A₀ ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1+1))).Can ∧
      A₀ = recutL g D₁ W₁ ++ D ++ tail ∧ S47.Short (ctxR s.val) 11 D ∧
      ¬ CLUnprep.Reads34 (ctxR s.val) (recutL g D₁ W₁ ++ D) tail := by
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  have tg := slot.1.2.1
  have hM : g.middle = W₁ ++ W₂ ++ W₃ ++ [] := slot.1.2.2.2.2.1
  obtain ⟨al, ar⟩ := arms_of_two w g two
  have vis := arms_vis w g tg hM al ar
  obtain ⟨A₀, B₀, x, t', y, u, Y, Q, seam⟩ := slot.1.2.2.2.1
  have lgx := (seam_long12 (pw w g tg) floor seam vis).1
  obtain ⟨cA, -, -, -, -, pA, -, -, -, eA, -, -, -, ha, hfw, hmax, hw, -⟩ := seam
  obtain ⟨restA, hrestA⟩ := pA
  obtain ⟨D'', hD⟩ := P719.lcp_prefix_right W₁ D₁
  have e1 : g.left ++ D₁ = recutL g D₁ W₁ ++ D'' := by
    simp only [recutL, List.append_assoc]; rw [hD]
  have hP : P = recutL g D₁ W₁ ++ D'' := by rw [ty.hL, e1]
  have sD : S47.Short (ctxR s.val) 11 D'' :=
    (side11 ax ty.triD).infix ⟨P719.lcp W₁ D₁, [], by rw [List.append_nil, hD]⟩
  have nr := noread11 ax rfl (rest := t' ++ restA) ⟨Q ++ y, by rw [hw, List.append_assoc]⟩ hmax ha hfw lgx
  rw [hP] at nr
  refine ⟨A₀, D'', _, cA, ?_, sD, nr⟩
  rw [← hrestA, eA, hP]; simp only [List.append_assoc]

theorem rightReadR (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ D₁ D₂ E₁ E₂ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ []) (two : natArms w g W₁ W₂ W₃ [] = 2)
    (ty : (ctxR s.val).Type2 P S v g.left D₁ D₂ W₁ W₂ E₁ E₂ W₃ g.right) :
    ∃ B₀ F tail : Wd m, B₀ ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1+1))).Can ∧
      winv (ctxR s.val).inv B₀ = winv (ctxR s.val).inv (recutR g E₁ E₂ W₃) ++ F ++ tail ∧
      S47.Short (ctxR s.val) 11 F ∧
      ¬ CLUnprep.Reads34 (ctxR s.val) (winv (ctxR s.val).inv (recutR g E₁ E₂ W₃) ++ F) tail := by
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  have tg := slot.1.2.1
  have hM : g.middle = W₁ ++ W₂ ++ W₃ ++ [] := slot.1.2.2.2.2.1
  obtain ⟨al, ar⟩ := arms_of_two w g two
  have vis := arms_vis w g tg hM al ar
  obtain ⟨A₀, B₀, x, t', y, u, Y, Q, seam⟩ := slot.1.2.2.2.1
  have lgy := (seam_long12 (pw w g tg) floor seam vis).2
  obtain ⟨-, cB, -, -, -, -, sB, -, -, -, eB, -, -, ha, hfw, hmax, hw, -⟩ := seam
  set inv := (ctxR s.val).inv with hinv
  obtain ⟨preB, hpreB⟩ := sB
  obtain ⟨E'', hE⟩ := P719.dQ_suffix W₃ E₁ E₂
  have e1 : E₂ ++ g.right = E'' ++ recutR g E₁ E₂ W₃ := by
    simp only [recutR, ← List.append_assoc]; rw [hE]
  have hS : S = E'' ++ recutR g E₁ E₂ W₃ := by rw [ty.hR, e1]
  have sE2 : S47.Short (ctxR s.val) 11 E₂ := FinWide.sideBit_short ax (by change 1 ≤ 11; decide) le_rfl
    (Or.inr ⟨E₂, ⟨E₁, E₂, W₃, ty.triE, Or.inr (Or.inl rfl)⟩, List.infix_refl _⟩)
  have sE : S47.Short (ctxR s.val) 11 E'' := sE2.infix ⟨[], P719.dQ W₃ E₁ E₂, by rw [List.nil_append, hE]⟩
  have hB₀ : winv inv B₀ = winv inv (recutR g E₁ E₂ W₃) ++ winv inv E'' ++
      (winv inv y ++ (winv inv u ++ winv inv preB)) := by
    rw [← hpreB, eB, hS]; simp only [winv_append, List.append_assoc]
  have hyw : winv inv y <+: winv inv wd := ⟨winv inv Q ++ winv inv x, by
    rw [hw]; simp only [winv_append, List.append_assoc]⟩
  have lgy' : 12 * (winv inv a).length ≤ (winv inv y).length := by
    rw [winv_length, winv_length]; exact lgy
  have nr := noread11 ax rfl (rest := winv inv u ++ winv inv preB) hyw (ax.maxOcc_winv hmax)
    (ax.root_inv a ha) (fracPower_winv inv hfw) lgy'
  have eS : winv inv S = winv inv (recutR g E₁ E₂ W₃) ++ winv inv E'' := by rw [hS, winv_append]
  rw [eS] at nr
  exact ⟨B₀, winv inv E'', _, cB, hB₀, LayLarge.short_winv s.val ax sE, nr⟩

section Recut

variable {P wd S a v W₁ W₂ W₃ D₁ D₂ E₁ E₂ : Wd m}

abbrev EcR (D₁ D₂ E₁ E₂ W₁ W₂ W₃ : Wd m) : ℕ :=
  (recutL g D₁ W₁).length + (recut1 D₁ D₂ W₁).length + (recut2 D₁ D₂ E₁ W₁ W₂ W₃).length +
    (recut3 E₁ E₂ W₃).length + ([] : Wd m).length

theorem prot_clipLR (odd : n % 2 = 1) (floor : 413 ≤ n)
    (slot : Slot w g P wd S a v W₁ W₂ W₃ []) (two : natArms w g W₁ W₂ W₃ [] = 2)
    (ty : (ctxR s.val).Type2 P S v g.left D₁ D₂ W₁ W₂ E₁ E₂ W₃ g.right)
    (hM3 : g.middle = W₁ ++ W₂ ++ W₃)
    (twoR : natArmsD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] = 2)
    (clip : ClipLD w g (recutL g D₁ W₁))
    (opp : 1 < nrG (pw w g slot.1.2.1) (EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃) ∨
      (¬ ClipRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] ∧
        ¬ TenLD w g (recutL g D₁ W₁))) :
    cntLD w g (recutL g D₁ W₁) ≤ 3 ∧ (cntLD w g (recutL g D₁ W₁) = 3 → CLPREP.LE w) := by
  have hM : g.middle = W₁ ++ W₂ ++ W₃ ++ [] := slot.1.2.2.2.2.1
  obtain ⟨al, ar⟩ := arms_of_two w g two
  have vis := arms_vis w g slot.1.2.1 hM al ar
  have strictO := strict_of_armR w g slot.1.2.1 hM ar
  obtain ⟨alR, arR⟩ := arms_of_twoD w g twoR
  obtain ⟨dec, -⟩ := dslot_recut floor slot ty hM3
  obtain ⟨A₀, D, tail, cA, hA₀, sD, nrd⟩ := leftReadR w g floor slot two ty
  have hEq : EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃ < (pw w g slot.1.2.1).qq := by
    have h := arR; unfold ArmRD at h
    rw [c4D_eq w g slot.1.2.1 rfl] at h
    simp only [AssemblyGeometry.ProductCuts.rawEnd, AssemblyGeometry.ProductCuts.raw] at h
    change _ < min _ (g.s₀ + g.sL.length + (g.qq - g.pp)) at h
    change EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃ < g.qq
    simp only [EcR, List.length_nil, Nat.add_zero] at h ⊢
    dsimp only [pw] at h
    omega
  have lz : recutL g D₁ W₁ <+: (pw w g slot.1.2.1).X :=
    ⟨recut1 D₁ D₂ W₁ ++ recut2 D₁ D₂ E₁ W₁ W₂ W₃ ++ recut3 E₁ E₂ W₃ ++ [] ++ recutR g E₁ E₂ W₃,
      by rw [show (pw w g slot.1.2.1).X = g.X from rfl, dec]; simp only [List.append_assoc]⟩
  have hl0 : (pw w g slot.1.2.1).pp < (pw w g slot.1.2.1).l₀.length := by
    have := vis.1; dsimp only [CLPREP.Sp11.PWin.near] at this; omega
  have anchR : ¬ ClipRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] →
      ¬ (pw w g slot.1.2.1).ev < (pw w g slot.1.2.1).b := fun h hb => by
    apply h; unfold ArmRD at arR
    exact ⟨lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le arR (min_le_left _ _)), hb⟩
  have b := left_test_gen (pw w g slot.1.2.1) odd floor (Ec := EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃) lz hl0 cA hA₀
    (K := ol (pw w g slot.1.2.1) + 1) le_rfl
    (Or.inr ⟨by
      rcases opp with h | ⟨h, -⟩
      · exact Or.inl ⟨h, by simp only [EcR]; omega, hEq.le⟩
      · exact Or.inr ⟨anchR h, strictO, by simp only [EcR] at hEq; omega⟩, sD, nrd⟩)
  obtain ⟨c1, c2⟩ := cntLD_le w g slot.1.2.1 (recutL g D₁ W₁)
  have noten : ¬ TenLD w g (recutL g D₁ W₁) := by
    rcases opp with h | ⟨-, h⟩
    · intro t
      have z := cntRD_zero_of_ten w g floor (W₁ := recut1 D₁ D₂ W₁) (W₂ := recut2 D₁ D₂ E₁ W₁ W₂ W₃)
        (W₃ := recut3 E₁ E₂ W₃) (W₄ := []) t
      have := nrG_le_cntRD w g slot.1.2.1 floor (L' := recutL g D₁ W₁) (W₁ := recut1 D₁ D₂ W₁)
        (W₂ := recut2 D₁ D₂ E₁ W₁ W₂ W₃) (W₃ := recut3 E₁ E₂ W₃) (W₄ := []) (Ec := EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃) rfl
      omega
    · exact h
  have c3 := c2 noten
  have hc : (pw w g slot.1.2.1).c < (pw w g slot.1.2.1).q := clip.1
  by_cases hle : (pw w g slot.1.2.1).leftEnd
  · have o2 : ol (pw w g slot.1.2.1) = 2 := by simp [ol, CLUnprep.outer, hc, hle]
    exact ⟨by omega, fun _ => hle⟩
  · have o1 : ol (pw w g slot.1.2.1) = 1 := by simp [ol, CLUnprep.outer, hc, hle]
    exact ⟨by omega, fun h3 => absurd h3 (by omega)⟩

theorem prot_clipRR (odd : n % 2 = 1) (floor : 413 ≤ n)
    (slot : Slot w g P wd S a v W₁ W₂ W₃ []) (two : natArms w g W₁ W₂ W₃ [] = 2)
    (ty : (ctxR s.val).Type2 P S v g.left D₁ D₂ W₁ W₂ E₁ E₂ W₃ g.right)
    (hM3 : g.middle = W₁ ++ W₂ ++ W₃)
    (twoR : natArmsD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] = 2)
    (clip : ClipRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [])
    (opp : 1 < nlG (pw w g slot.1.2.1) (recutL g D₁ W₁).length ∨ ¬ ClipLD w g (recutL g D₁ W₁)) :
    cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] ≤ 3 ∧
      (cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] = 3 →
        RExD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) []) := by
  have hM : g.middle = W₁ ++ W₂ ++ W₃ ++ [] := slot.1.2.2.2.2.1
  obtain ⟨al, ar⟩ := arms_of_two w g two
  have vis := arms_vis w g slot.1.2.1 hM al ar
  have strictO := strict_of_armR w g slot.1.2.1 hM ar
  obtain ⟨alR, arR⟩ := arms_of_twoD w g twoR
  obtain ⟨dec, -⟩ := dslot_recut floor slot ty hM3
  obtain ⟨B₀, F, tail, cB, hB₀, sF, nrd⟩ := rightReadR w g floor slot two ty
  have hEq : EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃ < (pw w g slot.1.2.1).qq := by
    have h := arR; unfold ArmRD at h
    rw [c4D_eq w g slot.1.2.1 rfl] at h
    simp only [AssemblyGeometry.ProductCuts.rawEnd, AssemblyGeometry.ProductCuts.raw] at h
    change _ < min _ (g.s₀ + g.sL.length + (g.qq - g.pp)) at h
    change EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃ < g.qq
    simp only [EcR, List.length_nil, Nat.add_zero] at h ⊢
    dsimp only [pw] at h
    omega
  have hR : (pw w g slot.1.2.1).X = (recutL g D₁ W₁ ++ recut1 D₁ D₂ W₁ ++ recut2 D₁ D₂ E₁ W₁ W₂ W₃ ++
      recut3 E₁ E₂ W₃ ++ []) ++ recutR g E₁ E₂ W₃ := by change g.X = _; rw [dec]
  have hEc : EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃ + (recutR g E₁ E₂ W₃).length = (pw w g slot.1.2.1).X.length := by
    rw [hR]; simp only [EcR, List.length_append]
  have hl0 : (pw w g slot.1.2.1).pp < (pw w g slot.1.2.1).l₀.length := by
    have := vis.1; dsimp only [CLPREP.Sp11.PWin.near] at this; omega
  have hll : (pw w g slot.1.2.1).l₀.length ≤ (recutL g D₁ W₁).length := by
    change g.left.length ≤ _; simp only [recutL, List.length_append]; omega
  have anchL : ¬ ClipLD w g (recutL g D₁ W₁) → ¬ (pw w g slot.1.2.1).c < (pw w g slot.1.2.1).q :=
    fun h hc => by
      apply h; unfold ArmLD at alR
      exact ⟨hc, lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le alR (min_le_right _ _))⟩
  have b := right_test_gen (pw w g slot.1.2.1) odd floor (Lc := (recutL g D₁ W₁).length) hR hEc hEq.le strictO
    cB hB₀ (K := orr (pw w g slot.1.2.1) + 1) le_rfl
    (Or.inr ⟨by
      rcases opp with h | h
      · exact Or.inl ⟨h, by simp only [EcR]; omega⟩
      · exact Or.inr ⟨anchL h, hl0, by simp only [EcR]; omega⟩, sF, nrd⟩)
  obtain ⟨c1, c2⟩ := cntRD_le w g slot.1.2.1 (L' := recutL g D₁ W₁) (W₁ := recut1 D₁ D₂ W₁)
    (W₂ := recut2 D₁ D₂ E₁ W₁ W₂ W₃) (W₃ := recut3 E₁ E₂ W₃) (W₄ := []) (Ec := EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃) rfl
  have c3 := nrG_le_cntRD w g slot.1.2.1 floor (L' := recutL g D₁ W₁) (W₁ := recut1 D₁ D₂ W₁)
    (W₂ := recut2 D₁ D₂ E₁ W₁ W₂ W₃) (W₃ := recut3 E₁ E₂ W₃) (W₄ := []) (Ec := EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃) rfl
  have hc : (pw w g slot.1.2.1).ev < (pw w g slot.1.2.1).b := clip.2
  have e : nrG (pw w g slot.1.2.1) (EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃) ≤ 3 ∧
      (nrG (pw w g slot.1.2.1) (EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃) = 3 → CLPREP.RE w) := by
    by_cases hre : (pw w g slot.1.2.1).rightEnd
    · have o2 : orr (pw w g slot.1.2.1) = 2 := by simp [orr, CLUnprep.outer, hc, hre]
      exact ⟨by omega, fun _ => hre⟩
    · have o1 : orr (pw w g slot.1.2.1) = 1 := by simp [orr, CLUnprep.outer, hc, hre]
      exact ⟨by omega, fun h3 => absurd h3 (by omega)⟩
  obtain ⟨b3, e3⟩ := e
  by_cases ten : MMidRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) []
  · have nre : ¬ CLPREP.RE w := not_re_ten (pw w g slot.1.2.1) floor (by
      have := ten.2
      show w.q + w.kr % w.V.length + 10 * w.V.length + w.mark.length ≤ w.q + 11 * w.V.length
      omega)
    have b2 : nrG (pw w g slot.1.2.1) (EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃) ≤ 2 := by
      by_contra h; exact nre (e3 (by omega))
    exact ⟨by omega, fun _ => Or.inr ten⟩
  · have := c2 ten
    exact ⟨by omega, fun h3 => Or.inl (e3 (by omega))⟩

end Recut

section Res

variable (P S v W₁ W₂ W₃ : Wd m)

def AnchZeroR11 : Prop :=
  ∀ D₁ D₂ E₁ E₂, (ctxR s.val).Type2 P S v g.left D₁ D₂ W₁ W₂ E₁ E₂ W₃ g.right →
    g.middle = W₁ ++ W₂ ++ W₃ →
    natArmsD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] = 2 →
    (ArmLD w g (recutL g D₁ W₁) → ¬ ClipLD w g (recutL g D₁ W₁) → cntLD w g (recutL g D₁ W₁) = 0) ∧
    (ArmRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] →
      ¬ ClipRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] →
      cntRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] = 0)

def Clip02R11 (t : Tight s.val w.V) : Prop :=
  ∀ D₁ D₂ E₁ E₂, (ctxR s.val).Type2 P S v g.left D₁ D₂ W₁ W₂ E₁ E₂ W₃ g.right →
    g.middle = W₁ ++ W₂ ++ W₃ →
    natArmsD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] = 2 →
    ClipLD w g (recutL g D₁ W₁) →
    ClipRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] →
    (nlG (pw w g t) (recutL g D₁ W₁).length ≤ 1 ∨ nrG (pw w g t) (EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃) ≤ 1) →
    natMarksD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] ≤
      2 * natClipsD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) []

def TenLR11 : Prop :=
  ∀ D₁ D₂ E₁ E₂, (ctxR s.val).Type2 P S v g.left D₁ D₂ W₁ W₂ E₁ E₂ W₃ g.right →
    g.middle = W₁ ++ W₂ ++ W₃ →
    natArmsD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] = 2 →
    ClipLD w g (recutL g D₁ W₁) →
    ¬ ClipRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] →
    TenLD w g (recutL g D₁ W₁) →
    cntLD w g (recutL g D₁ W₁) ≤ 3 ∧ (cntLD w g (recutL g D₁ W₁) = 3 → CLPREP.LE w)

end Res

theorem twoArmProtectR_of (odd : n % 2 = 1) (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (two0 : natArms w g W₁ W₂ W₃ W₄ = 2)
    (az : AnchZeroR11 w g P S v W₁ W₂ W₃) (c02 : Clip02R11 w g P S v W₁ W₂ W₃ slot.1.2.1)
    (ten : TenLR11 w g P S v W₁ W₂ W₃) :
    CLPREP.TwoArmProtectR w g P wd S a v W₁ W₂ W₃ W₄ := by
  intro D₁ D₂ E₁ E₂ ty hM3 h4 twoR
  subst h4
  obtain ⟨zl, zr⟩ := az D₁ D₂ E₁ E₂ ty hM3 twoR
  by_cases both : ClipLD w g (recutL g D₁ W₁) ∧
      ClipRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) []
  · by_cases weak : nlG (pw w g slot.1.2.1) (recutL g D₁ W₁).length ≤ 1 ∨
        nrG (pw w g slot.1.2.1) (EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃) ≤ 1
    · exact c02 D₁ D₂ E₁ E₂ ty hM3 twoR both.1 both.2 weak
    · have hl : 1 < nlG (pw w g slot.1.2.1) (recutL g D₁ W₁).length := by omega
      have hr : 1 < nrG (pw w g slot.1.2.1) (EcR w g D₁ D₂ E₁ E₂ W₁ W₂ W₃) := by omega
      exact joint_of_protD w g floor
        ⟨fun _ h => absurd both.1 h, fun hc => prot_clipLR w g odd floor slot two0 ty hM3 twoR hc (Or.inl hr)⟩
        ⟨fun _ h => absurd both.2 h, fun hc => prot_clipRR w g odd floor slot two0 ty hM3 twoR hc (Or.inl hl)⟩
  · refine joint_of_protD w g floor ⟨zl, fun hc => ?_⟩ ⟨zr, fun hc => ?_⟩
    · have nr := fun h => both ⟨hc, h⟩
      by_cases tMid : TenLD w g (recutL g D₁ W₁)
      · exact ten D₁ D₂ E₁ E₂ ty hM3 twoR hc nr tMid
      · exact prot_clipLR w g odd floor slot two0 ty hM3 twoR hc (Or.inr ⟨nr, tMid⟩)
    · have nl := fun h => both ⟨h, hc⟩
      exact prot_clipRR w g odd floor slot two0 ty hM3 twoR hc (Or.inr nl)

end BurnsideOdd.CLPROT
