import BurnsideOdd.Seam69F
import BurnsideOdd.GapWindowR
import BurnsideOdd.TieBreak5
import BurnsideOdd.Rank1Sides
import BurnsideOdd.TieBreak2
import BurnsideOdd.ExtraLetter12
import BurnsideOdd.IH4

namespace BurnsideOdd

namespace Final

open Ind RankR

variable {m n τ k : ℕ}

theorem hyp_tieCR (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n)
    (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo k) : Sec6.Hyp (ctx6 T (tieCR T)) := by
  have hn36 : 36 * τ + 14 ≤ n := by omega
  exact
  { cst := Sec6.Consts.iface_lam (ctx6 T (tieCR T)) hn36 rfl rfl rfl (by
      show kapEQ n τ + 4 * (τ : ℚ) = (ctx6 T (tieCR T)).kapE + 4 * (τ : ℚ)
      rw [kapE_eq])
    canPrev_mem := f_canPrev_mem T (tieCR T)
    ih6 := f_ih6 T (tieCR T)
    ih8 := f_ih8 T (tieCR T)
    ih9 := f_ihBase T (tieCR T)
    ih12 := f_ih12 T (tieCR T) (by omega) (by omega)
    ih10 := f_ihMid T (tieCR T) (by omega) (by omega)
    sub_scan := open_sub_scan T (tieCR T) (by omega) (by omega)
    scan_sub := f_scan_sub T (tieCR T)
    scan_mono := f_scan_mono T (tieCR T)
    bounded := f_bounded T (tieCR T) (by omega) (by omega)
    nil_mem := f_nil_mem T (tieCR T) (by omega)
    letter_mem := f_letter_mem T (tieCR T) (by omega) (by omega)
    no_turn_nil := f_no_turn_nil T (tieCR T)
    scan_inv := f_scan_inv T (tieCR T) (by omega) (by omega)
    turn_inv := f_turn_inv T (tieCR T) (by omega) (by omega)
    prod_inv := f_prod_inv T (tieCR T) (by omega) (by omega)
    turn_equiv := f_turn_equiv T (tieCR T)
    inv_turn := f_inv_turn T (tieCR T) (by omega) (by omega)
    lem470 := f_lem470 T (tieCR T) (by omega) (by omega)
    prod_triv := f_prod_triv T (tieCR T) (by omega) (by omega)
    seam_first := f_seam_first T (tieCR T) (by omega) (by omega)
    lem471 := f_lem471 T (tieCR T) (by omega) (by omega)
    cor472 := f_cor472 T (tieCR T) hτ (by omega)
    stab_finite := open2_stab_finite T (tieCR T) (by omega) (by omega) (by omega)
    cor474 := f_cor474 T (tieCR T)
    lemXp := open2_lemXp T (tieCR T) (by omega) (by omega)
    lem476 := f_lem476 T (tieCR T) (by omega) (by omega)
    lem519 := f_lem519 T (tieCR T) (by omega) (by omega)
    prop520 := f_prop520_tieCR_done T hτ hn36 hodd hT
      (rank1Sides_of_eq T (by omega) (by omega))
    canR_turns := f_canR_turns T (tieCR T) (by omega) (by omega)
    rel_cyc := f_rel_cyc T (tieCR T) (by omega)
    bk1 := open_bk1 T (tieCR T) (by omega) (by omega)
    x69d := Seam69.open2_x69d_final T (tieCR T) (by omega) hn36
    x612 := Seam69.open2_x612_final T (tieCR T) (by omega) hn }

theorem l617_tieCR (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n)
    (hT : T.toTower.RelSpecUpTo k) : Sec6.Lemma617Input (ctx6 T (tieCR T)) :=
  l617 T (tieCR T) hτ hn hT

section IH7

variable (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool) (dec : Wd m → Wd m → Dec10 m)

theorem ih7_of_H (H : Sec6.Hyp (ctx6 T tieW)) (L6 : Sec6.Lemma617Input (ctx6 T tieW))
    (canR_inv : ∀ Y ∈ S47.SCan (ctxR T) ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1),
      canRw T tieW (FreeGroup.invRev Y) = FreeGroup.invRev (canRw T tieW Y)) :
    ∀ A, (rankData T tieW dec).can (FreeGroup.invRev A) =
      FreeGroup.invRev ((rankData T tieW dec).can A) := by
  intro A
  rw [can_eq_canFull T tieW dec H]
  obtain ⟨hY, hAY⟩ := H.lamForm_spec A
  set Y := H.lamForm ((ctx6 T tieW).canPrev A) with hYdef
  have hAY' : Sec6.Eqv (ctx6 T tieW).N A Y := Sec6.Hyp.eqv_trans (H.canPrev_eqvN A) hAY
  have hinv : Sec6.Eqv (ctx6 T tieW).N (FreeGroup.invRev A) (FreeGroup.invRev Y) := by
    have hN : (ctx6 T tieW).N.Normal := Sec6.Hyp.N_normal
    have h1 := hN.conj_mem _ (inv_mem hAY') (FreeGroup.mk A)
    show (FreeGroup.mk (FreeGroup.invRev A))⁻¹ * FreeGroup.mk (FreeGroup.invRev Y) ∈ _
    rw [← FreeGroup.inv_mk, ← FreeGroup.inv_mk]
    have e : ((FreeGroup.mk A)⁻¹)⁻¹ * (FreeGroup.mk Y)⁻¹ =
        FreeGroup.mk A * ((FreeGroup.mk A)⁻¹ * FreeGroup.mk Y)⁻¹ * (FreeGroup.mk A)⁻¹ := by group
    rw [e]
    exact h1
  have hYi : FreeGroup.invRev Y ∈ (ctx6 T tieW).SCan (ctx6 T tieW).lam := H.scan_inv _ _ hY
  rw [H.canFull_eq L6 hYi hinv]
  show canRw T tieW (FreeGroup.invRev Y) = FreeGroup.invRev ((ctx6 T tieW).canR Y)
  exact canR_inv Y hY

theorem ih7_of_mirror_H (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n)
    (H : Sec6.Hyp (ctx6 T tieW)) (L6 : Sec6.Lemma617Input (ctx6 T tieW))
    (hM : ∀ Y ∈ S47.SCan (ctxR T) ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1),
      ∃ φ φ' : ℕ → ℕ, MirrorAt T Y φ φ' ∧
        ∀ a ∈ (stW T Y).labels, tieW (FreeGroup.invRev Y) (φ a) = tieW Y a) :
    ∀ A, (rankData T tieW dec).can (FreeGroup.invRev A) =
      FreeGroup.invRev ((rankData T tieW dec).can A) :=
  ih7_of_H T tieW dec H L6 fun Y hY => by
    obtain ⟨φ, φ', h, ht⟩ := hM Y hY
    exact canRw_inv_of_mirror T tieW hτ hn hY h ht

theorem open_ih7_H (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n)
    (H : Sec6.Hyp (ctx6 T tieW)) (L6 : Sec6.Lemma617Input (ctx6 T tieW))
    (htie : TieInv T tieW) :
    ∀ A, (rankData T tieW dec).can (FreeGroup.invRev A) =
      FreeGroup.invRev ((rankData T tieW dec).can A) :=
  ih7_of_mirror_H T tieW dec (by omega) (by omega) H L6 fun Y hY => by
    refine ⟨_, _, mirrorAt_of T hτ hn hY, fun a ha => ?_⟩
    have hC := (hyps T (by omega) (by omega) (by omega)).1
    obtain ⟨P, u, S, h, hP⟩ := ofWord_label_occ hC (wordHyp_of_lam T (by omega) (by omega) hY) ha
    rw [← hP, mirLab_eq h]
    exact htie Y hY P u S h

end IH7

section Comp

variable (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

noncomputable abbrev DT : RankData m := rankData T (tieCR T) dec

theorem comp_relSpec : (setData T (DT T dec)).toTower.RelSpecAt (k + 1) :=
  relSpec T (tieCR T) dec

theorem comp_can_ext : ∀ A, (DT T dec).can A = (DT T dec).can (T.can k A) :=
  can_ext T (tieCR T) dec

theorem comp_ih1 : (DT T dec).Can = (DT T dec).can '' T.Can k :=
  ih1 T (tieCR T) dec

theorem comp_ih2 (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) : (DT T dec).Can ⊆ T.Can k :=
  ih2_of_open T (tieCR T) dec hτ hn

variable (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo k)
include hτ hn hodd hT

theorem comp_ih4 : ∀ A, A ∈ T.Can k →
    (∀ a u : Wd m, (List.replicate n a).flatten ∈ (DT T dec).Rel → FracPower a u →
      u <:+: A → 2 * u.length + (10 * τ + 4) * a.length ≤ n * a.length) →
    A ∈ (DT T dec).Can :=
  ih4_rankR T (tieCR T) dec (by omega) (by omega) (hyp_tieCR T hτ hn hodd hT)
    (l617_tieCR T (by omega) (by omega) hT)

theorem comp_ih6 : ∀ A, A ∈ (DT T dec).Can → (DT T dec).can A = A :=
  ih6_of_hyp T (tieCR T) dec (hyp_tieCR T hτ hn hodd hT) (l617_tieCR T (by omega) (by omega) hT)

theorem comp_ih7 : ∀ A, (DT T dec).can (FreeGroup.invRev A) =
    FreeGroup.invRev ((DT T dec).can A) :=
  open_ih7_H T (tieCR T) dec hτ (by omega) (hyp_tieCR T hτ hn hodd hT)
    (l617_tieCR T (by omega) (by omega) hT) (tieCR_inv T hτ (by omega))

theorem comp_ih8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈
    relN (setData T (DT T dec)).Rel (k + 1) ↔ (DT T dec).can A = (DT T dec).can B :=
  ih8_of_hyp T (tieCR T) dec (hyp_tieCR T hτ hn hodd hT) (l617_tieCR T (by omega) (by omega) hT)

theorem comp_ihBase : ∀ A u, A ∈ (DT T dec).Can → u <:+: A → u ≠ [] →
    FreeGroup.mk u ∉ relN (setData T (DT T dec)).Rel (k + 1) :=
  ih9_of_hyp T (tieCR T) dec (hyp_tieCR T hτ hn hodd hT) (l617_tieCR T (by omega) (by omega) hT)

end Comp

section CompQ

variable (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m) (Qm : Wd m → Prop)

noncomputable abbrev DQ : RankData m := S71d.withDecQ T (DT T dec) Qm

theorem compQ_relSpec : (setData T (DQ T dec Qm)).toTower.RelSpecAt (k + 1) :=
  comp_relSpec T dec
theorem compQ_can_ext : ∀ A, (DQ T dec Qm).can A = (DQ T dec Qm).can (T.can k A) :=
  comp_can_ext T dec
theorem compQ_ih1 : (DQ T dec Qm).Can = (DQ T dec Qm).can '' T.Can k := comp_ih1 T dec
theorem compQ_ih2 (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) : (DQ T dec Qm).Can ⊆ T.Can k :=
  comp_ih2 T dec hτ hn

variable (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo k)
include hτ hn hodd hT

theorem compQ_ih4 : ∀ A, A ∈ T.Can k →
    (∀ a u : Wd m, (List.replicate n a).flatten ∈ (DQ T dec Qm).Rel → FracPower a u →
      u <:+: A → 2 * u.length + (10 * τ + 4) * a.length ≤ n * a.length) →
    A ∈ (DQ T dec Qm).Can :=
  comp_ih4 T dec hτ hn hodd hT
theorem compQ_ih6 : ∀ A, A ∈ (DQ T dec Qm).Can → (DQ T dec Qm).can A = A :=
  comp_ih6 T dec hτ hn hodd hT
theorem compQ_ih7 : ∀ A, (DQ T dec Qm).can (FreeGroup.invRev A) =
    FreeGroup.invRev ((DQ T dec Qm).can A) :=
  comp_ih7 T dec hτ hn hodd hT
theorem compQ_ih8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈
    relN (setData T (DQ T dec Qm)).Rel (k + 1) ↔ (DQ T dec Qm).can A = (DQ T dec Qm).can B :=
  comp_ih8 T dec hτ hn hodd hT
end CompQ

noncomputable abbrev DF (T : TowerFull m n τ 0 (k : ℕ∞)) : RankData m := DT T (T.dec k)

end Final

end BurnsideOdd
