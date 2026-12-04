import BurnsideOdd.NewLabC
import BurnsideOdd.CanRwInv

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace CorrT

open TC CertM CertP GapMid S71 S71b S71c TurnProp

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

def MirrorExtraHypT : Prop :=
  ∀ (X : Wd m) (E Em : ℕ ≃ ℕ),
    X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) →
    CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X) →
    CertM.Corr0 (RankR.ctxR T) (5 * τ + 3) (winv (RankR.ctxR T).inv X)
      (turnedX T (winv (RankR.ctxR T).inv X))
      (RankR.canRw T (RankR.tieCR T) (winv (RankR.ctxR T).inv X)) Em
      (CertM.LiveAT T (winv (RankR.ctxR T).inv X)) →
    (∀ x, CertM.LiveAT T X x → Em (RankR.mirLab (RankR.ctxR T) (5 * τ + 3) X x) =
      RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (E x)) →
    ∃ (q₀' : ℕ) (Bk' : ℕ → CanAlt.Blk (Fin m × Bool)),
      CertP.AltDecFull T (winv (RankR.ctxR T).inv X) q₀' Bk' ∧
      (∀ y, CertM.LiveAT T (winv (RankR.ctxR T).inv X) y → y < q₀' → Em y = y) ∧
      (0 < (turnedX T (winv (RankR.ctxR T).inv X)).length →
        Em ((turnedX T (winv (RankR.ctxR T).inv X)).getD 0 0) ≤
          CertP.remPos (winv (RankR.ctxR T).inv X) q₀' Bk' 0)

theorem side_winv {D : Wd m} (h : (RankR.ctxR T).Side D) :
    (RankR.ctxR T).Side (winv (RankR.ctxR T).inv D) := by
  obtain ⟨D₁, D₂, D₃, ht, hD⟩ := h
  refine ⟨_, _, _, RankR.ctxR_tri_winv T D₁ D₂ D₃ ht, ?_⟩
  rcases hD with rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)

theorem mir_img_right (hτ : 4 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ))) {E : ℕ ≃ ℕ}
    (H : CertM.Corr (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (RankR.canRw T (RankR.tieCR T) X)
      E (CertM.LiveT T X)) {x : ℕ} (hx : CertM.LiveT T X x)
    (hall : ∀ c ∈ turnedX T X, c < x) :
    RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (E x) =
      RankR.mirLab (RankR.ctxR T) (5 * τ + 3) X x := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) hn (RankR.tieCR T) hX
  have HX := HR.self
  have K : TC.Std (RankR.ctxR T) := ⟨hC, HX.S_pos, HX.S_le, HX.τ_le⟩
  have hs := TState.ofWord_invG hC HX
  have hnd := TState.ofWord_nodup hC HX
  have hsort := TState.ofWord_sorted hC HX
  have hxσ : x ∉ turnedX T X := fun h => lt_irrefl _ (hall x h)
  obtain ⟨P0, x0, k0, y0, S0, b0, h0⟩ := TState.occ_exists hs hx.1
  obtain ⟨hP0, hl0⟩ := TState.ofWord_occ hC HX h0
  obtain ⟨P', x', b', ho', hb'⟩ := run_keep_right_occ K (turnedX T X) _ hs hnd hsort hall h0
  have hE := H.pos x hx hxσ _ _ _ _ _ _ ho'
  obtain ⟨hM', hb'r, hfb', -⟩ := occAux_data _ _ _ ho'
  have hW : RankR.canRw T (RankR.tieCR T) X = P' ++ (x' ++ k0 ++ y0) ++ S0 :=
    TState.occ_word ho'
  have hlong : (5 * τ + 3) * b'.length ≤ (x' ++ k0 ++ y0).length := by
    rcases Nat.eq_zero_or_pos (turnedX T X).length with ht | ht
    · rw [List.length_eq_zero_iff] at ht
      have ho'' := ho'
      rw [ht] at ho''
      obtain ⟨e1, e2, -, -, -, e6⟩ := TState.occ_unique hC h0 ho''
      obtain ⟨-, -, a₀, ha₀, hfa₀, hθa₀⟩ := hl0
      obtain ⟨-, hb0, hfb0, hkb0⟩ := occAux_data _ _ _ h0
      have ea := hC.root_length_eq hb0 ha₀ hfb0 hfa₀ (by simp only [List.length_append]; omega)
      rw [← e2, e6, ← ea]
      exact hθa₀
    · have := hx.2 (turnedX T X).length ht le_rfl (x' ++ k0 ++ y0) b'.length
        (by rw [List.take_length, TState.side_of_not_mem hxσ]
            exact ⟨P', x', k0, y0, S0, b', ho', rfl, rfl⟩)
      exact this
  have hLC : (RankR.ctxR T).LongOcc (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) P'
      (x' ++ k0 ++ y0) S0 := ⟨hW, hM', b', hb'r, hfb', hlong⟩
  rw [hE, RankR.mirLab_eq hLC, ← hP0, RankR.mirLab_eq hl0]

theorem first_turned_winv (hτ : 5 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m}
    (HX : (RankR.ctxR T).WordHyp (5 * τ + 3) X) (ht : 0 < (turnedX T X).length) :
    ∃ P u S : Wd m, (RankR.ctxR T).LongOcc (5 * τ + 3) X P u S ∧
      P.length = (turnedX T X).getD ((turnedX T X).length - 1) 0 ∧
      0 < (turnedX T (winv (RankR.ctxR T).inv X)).length ∧
      (turnedX T (winv (RankR.ctxR T).inv X)).getD 0 0 = S.length := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hσs : (turnedX T X).Pairwise (· < ·) := S71c.canCfgW_sorted hC HX _ _ _
  have hlast : (turnedX T X).length - 1 < (turnedX T X).length := by omega
  obtain ⟨P, u, S, hl, hP⟩ := RankR.ofWord_label_occ hC HX
    (mem_labels_of_canCfg (getD_mem hlast))
  have hmax : ∀ c ∈ turnedX T X, c ≤ P.length := by
    intro c hc
    rw [hP]
    have hc' : c ∈ (turnedX T X).take ((turnedX T X).length - 1 + 1) := by
      rw [show (turnedX T X).length - 1 + 1 = (turnedX T X).length by omega, List.take_length]
      exact hc
    exact mem_take_le hσs hlast hc'
  obtain ⟨hmem, hmin⟩ := turned_last_first T hτ (by omega) HX hl (by rw [hP]; exact getD_mem hlast)
    hmax
  have HXi := L510.wordHyp_winv hC (RankR.ctxR_can_winv T) HX
  have hσs' : (turnedX T (winv (RankR.ctxR T).inv X)).Pairwise (· < ·) :=
    S71c.canCfgW_sorted hC HXi _ _ _
  have ht' : 0 < (turnedX T (winv (RankR.ctxR T).inv X)).length :=
    List.length_pos_of_mem hmem
  refine ⟨P, u, S, hl, hP, ht', ?_⟩
  have h1 := hmin _ (getD_mem ht')
  have h2 := mem_drop_ge hσs' ht' (show S.length ∈ (turnedX T (winv (RankR.ctxR T).inv X)).drop 0
    by simpa using hmem)
  omega

theorem prefix_fixed (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ))) {E Em : ℕ ≃ ℕ}
    (H : CertM.Corr (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (RankR.canRw T (RankR.tieCR T) X)
      E (CertM.LiveT T X))
    (hrel : ∀ x, CertM.LiveAT T X x → Em (RankR.mirLab (RankR.ctxR T) (5 * τ + 3) X x) =
      RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (E x))
    {q₀' : ℕ} {Bk' : ℕ → CanAlt.Blk (Fin m × Bool)}
    (hA' : CertP.AltDecFull T (winv (RankR.ctxR T).inv X) q₀' Bk') :
    ∀ y, CertM.LiveAT T (winv (RankR.ctxR T).inv X) y → y < q₀' → Em y = y := by
  intro y hy hyq
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have HXi := L510.wordHyp_winv hC (RankR.ctxR_can_winv T) HX
  obtain ⟨hxl, hxy⟩ := CertM.mem_mirLab hC HX HXi hy.1
  set x := RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (winv (RankR.ctxR T).inv X) y with hxdef
  have hxA : CertM.LiveAT T X x := by
    have := (CertM.liveA_winv T hτ (by omega) HX hxl).mp
    rw [hxy] at this
    exact this hy
  have hσs : (turnedX T X).Pairwise (· < ·) := S71c.canCfgW_sorted hC HX _ _ _
  have hall : ∀ c ∈ turnedX T X, c < x := by
    intro c hc
    have ht : 0 < (turnedX T X).length := List.length_pos_of_mem hc
    obtain ⟨P, u, S, hl, hP, ht', hfirst⟩ := first_turned_winv T hτ (by omega) HX ht
    have hlast : (turnedX T X).length - 1 < (turnedX T X).length := by omega
    have hcl : c ≤ P.length := by
      rw [hP]
      have hc' : c ∈ (turnedX T X).take ((turnedX T X).length - 1 + 1) := by
        rw [show (turnedX T X).length - 1 + 1 = (turnedX T X).length by omega, List.take_length]
        exact hc
      exact mem_take_le hσs hlast hc'
    have HXi' := HXi
    obtain ⟨P1, x1, k1, y1, S1, b1, h01⟩ := occ_turned T hC HXi' ht'
    obtain ⟨-, D₁, -, hD⟩ := (hA'.2.2.2.2 ht').2 P1 x1 k1 y1 S1 b1 h01
    have hq0 := q0_le T hC HXi hA' ht'
    obtain ⟨hP1, -⟩ := TState.ofWord_occ hC HXi h01
    have lD := congrArg List.length hD
    simp only [List.length_append, List.length_take] at lD
    rw [hfirst] at hP1
    have hyS : y < S.length := by omega
    have hPl : P.length ∈ (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).labels :=
      (TState.ofWord_occ_of_long hC HX hl).1
    have hmS : RankR.mirLab (RankR.ctxR T) (5 * τ + 3) X P.length = S.length := RankR.mirLab_eq hl
    rcases lt_trichotomy x P.length with h | h | h
    · have := CertM.mirLab_lt hC HX hxl hPl h
      omega
    · rw [h] at hxy; omega
    · omega
  rw [← hxy, hrel x hxA, mir_img_right T (by omega) (by omega) hX H (LiveA.live hxA
    (hσs.imp (fun h => Nat.ne_of_lt h)) _) hall]

end Tower

end CorrT

end BurnsideOdd
