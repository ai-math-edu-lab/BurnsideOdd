import BurnsideOdd.NewLongB

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace TurnProp

open S71 S71b S71c L510

variable {α : Type*}

section GenBlk2

variable {C : RankCtx α} {θ : ℕ} {W Q D v E R a : List α} {ℓ : ℕ}

theorem cover_from_D (hC : C.Axioms) (hS1 : 1 ≤ C.S) (B : BlkF C W Q D v E R a ℓ)
    (hθ : C.S + 2 * (C.τ + 1) ≤ θ) {s : ℕ} {w : List α} (h : OccAt C θ W s w)
    (hs1 : Q.length ≤ s) (hs2 : s < Q.length + D.length) :
    Q.length + D.length + min (ℓ - D.length) v.length ≤ s + w.length := by
  obtain ⟨c, hc, hfc, hθc⟩ := h.root
  have hl := B.len
  have hDl := B.Dl
  have hvl := B.vl
  have hℓ := B.hℓ
  simp only [List.length_append] at hℓ
  have hia := hC.root_inv a B.root
  have hial : (winv C.inv a).length = a.length := winv_length _ _
  have hend := h.end_le
  have hcl := (hC.root_primitive c hc).length_pos
  have hww : win W s w.length = w := h.win
  have hθ' : (C.S + 2 * (C.τ + 1)) * c.length ≤ θ * c.length := Nat.mul_le_mul_right _ hθ
  have e1 : (C.S + 2 * (C.τ + 1)) * c.length = C.S * c.length + 2 * ((C.τ + 1) * c.length) := by
    ring
  have hτc : 0 < (C.τ + 1) * c.length := Nat.mul_pos (by omega) hcl
  have wfrac : ∀ i L, s ≤ i → i + L ≤ s + w.length → FracPower c (win W i L) := by
    intro i L h1 h2
    apply S71.fracPower_infix hfc
    have hsub := win_sub W (i := s) (l := w.length) h1 h2 hend
    rw [hww] at hsub
    exact hsub
  have hDpart : min (s + w.length) (Q.length + D.length) - s < C.S * c.length := by
    have hin : win W s (min (s + w.length) (Q.length + D.length) - s) <:+: D := by
      rw [blk_win B.word B.hℓ (by omega)]
      exact win_in (show Q ++ D ++ v ++ E = Q ++ D ++ (v ++ E) by simp only [List.append_assoc])
        hs1 (by omega)
    have := CanAlt.frac_in_side hC B.sD hc (wfrac _ _ le_rfl (by omega)) hin
    rwa [win_length (by omega)] at this
  rcases Nat.lt_or_ge (min (s + w.length) (Q.length + D.length + min (ℓ - D.length) v.length) -
      max s (Q.length + D.length)) ((C.τ + 1) * a.length) with hsm | hbg
  · exfalso
    rcases Nat.lt_or_ge (s + w.length) (Q.length + D.length + min (ℓ - D.length) v.length + 1)
      with he | he
    · rcases Nat.lt_or_ge (Q.length + D.length) (s + w.length) with hD | hD
      · have hva : FracPower (winv C.inv a)
            (win W (Q.length + D.length) (s + w.length - (Q.length + D.length))) := by
          apply S71.fracPower_infix B.vk
          exact win_sub W le_rfl (by omega) (by omega)
        have hwc := wfrac (Q.length + D.length) (s + w.length - (Q.length + D.length))
          (by omega) (by omega)
        have hwl : (win W (Q.length + D.length) (s + w.length - (Q.length + D.length))).length =
            s + w.length - (Q.length + D.length) := win_length (by omega)
        have := frac_meet hC hia hc hva hwc (by rw [hwl, hial]; omega)
        rw [hwl] at this
        omega
      · omega
    · omega
  · exact (occ_cover hC h hia B.vk (by omega) (by rw [hial]; exact hbg)).2.1

end GenBlk2

end TurnProp

end BurnsideOdd
