import BurnsideOdd.LemH12XG

namespace BurnsideOdd.Certificate

open RankCtx S71 S71b S71c Ind GapMid

section Geometry

variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))
local notation "C" => RankR.ctxR T

theorem old_suffix (ax : (C).Axioms) {W L M R w₁ w₂ w₃ a₂ a₃ : Wd m} {j₁ j₂ j₃ : ℕ}
    (eqW : W = L ++ M ++ R) (mid : P719a.MidForm C M)
    (h₁ : OccAt C 58 W j₁ w₁) (h₂ : OccAt C 58 W j₂ w₂) (h₃ : OccAt C 58 W j₃ w₃)
    (ord₁ : j₁ < j₂) (ord₂ : j₂ < j₃)
    (meet₁ : L.length ≤ j₁ + w₁.length) (meet₃ : j₃ ≤ L.length + M.length)
    (ha₂ : a₂ ∈ (C).Root) (ha₃ : a₃ ∈ (C).Root) (pow₂ : FracPower a₂ w₂) (pow₃ : FracPower a₃ w₃)
    (same : a₃.length = a₂.length) (big : 80*a₃.length < w₃.length) :
    L.length + M.length + 68*a₃.length < j₃ + w₃.length := by
  obtain ⟨s₁,s₂,rho,s₃,r,rfl,empt,b₁,b₂,b₃,hr,fr⟩ := mid
  obtain ⟨_, covers⟩ := Cnt8.seam_three_rho T ax (by decide) eqW empt b₁ b₂ b₃ hr fr h₁ h₂ h₃ ord₁ ord₂ meet₁ meet₃
  have ov := OccAt.overlap_sameRoot ax h₂ h₃ ord₂ ha₂ pow₂ pow₃ same
  let endRho := L.length + s₁.length + s₂.length + rho.length
  let x := max j₃ endRho
  have branch : W = (L ++ (s₁ ++ s₂ ++ rho)) ++ s₃ ++ R := by
    simpa [List.append_assoc] using eqW
  have bLen : (L ++ (s₁ ++ s₂ ++ rho)).length = endRho := by simp [endRho, Nat.add_assoc]
  have st : endRho ≤ x := le_max_right _ _
  have start : j₃ ≤ x := le_max_left _ _
  have xp : x < j₃ + a₃.length := by
    have pos := (ax.root_primitive a₃ ha₃).length_pos
    dsimp [x,endRho]
    omega
  have ww := congrArg List.length eqW
  simp only [List.length_append] at meet₃ ww ⊢
  have fits : x+11*a₃.length ≤ j₃+w₃.length := by omega
  have small : endRho+s₃.length < x+11*a₃.length := by
    by_contra! fit
    have i₁ : win W x (11*a₃.length) <:+: s₃ := TurnProp.win_in branch (by rw [bLen]; exact st) (by rw [bLen]; exact fit)
    obtain ⟨P,S,hh,hp⟩ := h₃
    have i₂ : win W x (11*a₃.length) <:+: w₃ := TurnProp.win_in hh.1 (by omega) (by omega)
    have lim := FinWide.sideBit_short ax (by change 1 ≤ 11; decide) le_rfl b₃ a₃ ha₃ _ i₁ (S71.fracPower_infix pow₃ i₂)
    change _ < 11*a₃.length at lim
    have len := win_length (W := W) (show x+11*a₃.length ≤ W.length by
      have h := congrArg List.length hh.1
      simp only [List.length_append] at h
      omega)
    omega
  dsimp [endRho] at small
  omega

end Geometry

end BurnsideOdd.Certificate
