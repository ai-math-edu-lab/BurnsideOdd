import BurnsideOdd.Tau10.UnpreparedAndEmpty_row
import BurnsideOdd.Tau10.HatFront

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open RankCtx GapMid S47h

variable {α : Type*} {C : RankCtx α}

theorem recovered_onset_prefix (ax : C.Axioms) {a r f e d I J K before after
    donorL donorR rawSuffix S v L d₁ d₂ d₃ rem e₁ e₂ e₃ R : List α}
    (root : a ∈ C.Root) (vertex : C.cls e = C.cls f * C.cls d)
    (turn : C.Type2 (r ++ f) S v L d₁ d₂ d₃ rem e₁ e₂ e₃ R)
    (raw : I ++ GapMid.pw a C.τ ++ rawSuffix ∈ C.Can)
    (host : donorL ++ GapMid.pw a C.τ ++ (K ++ GapMid.pw a C.τ ++ donorR) ∈ C.Can)
    (later : rem = before ++ GapMid.pw a C.τ ++ after)
    (atRaw : I ++ GapMid.pw a C.τ ++ K = r ++ e ++ J)
    (atTurn : d₂ ++ before = d ++ J) :
    I ++ GapMid.pw a C.τ ++ K = L ++ d₃ ++ before := by
  have mix := ax.ih_11 a root _ _ _ _ C.τ le_rfl raw host
  have canonical := ax.can_mem ((r ++ f) ++ v ++ S)
  rw [turn.hres,later] at canonical
  apply ax.left_determined (Z := donorR) root
    (Z' := after ++ e₃ ++ R)
  · simpa only [List.append_assoc] using mix
  · simpa only [List.append_assoc] using canonical
  · have pre := congrArg C.cls turn.hL
    have ray := congrArg C.cls atTurn
    simp only [ax.cls_append] at pre ray
    rw [atRaw]
    calc
      _ = (C.cls r * C.cls f) * (C.cls d * C.cls J) := by
        simp only [ax.cls_append,vertex,mul_assoc]
      _ = _ := by rw [pre,←ray]; simp only [ax.cls_append,← ax.tri_cls _ _ _ turn.triD,mul_assoc]

theorem protected_next (K : TC.Std C) (lim : 4*C.S + C.τ + 2 ≤ θ)
    {Z P u S Q first rest P' hat S' : List α}
    (raw : C.WordHyp θ Z) (guard : C.LongOcc θ Z P u S)
    (cut : S = Q ++ first ++ rest) (sep : C.Sep first)
    (single : C.HatOcc P u S P' hat S') :
    ∃ left, left ≠ [] ∧ S' = left ++ rest := by
  obtain ⟨G,T,N,inp,outside,free⟩ := Hat19.hat_front_free K lim raw guard single
  have eqn : (Q ++ first) ++ rest = G ++ T := cut.symm.trans inp
  have sep' := L510.sep_mono sep (List.suffix_append Q first).isInfix
  rcases List.append_eq_append_iff.mp eqn with ⟨extra,large,_⟩ | ⟨extra,small,tail⟩
  · exact False.elim (free (L510.sep_mono sep' (large ▸ (List.prefix_append _ _).isInfix)))
  · have ne : extra ≠ [] := by
      rintro rfl
      rw [List.append_nil] at small
      exact free (small ▸ sep')
    exact ⟨N ++ extra,by simp [ne],by rw [outside,tail,List.append_assoc]⟩

theorem supported_lengths (K : TC.Std C) {θ : ℕ} {L R R' : List α} {i : ℕ}
    (H : C.WordHyp θ (L ++ R)) (H' : C.WordHyp θ (L ++ R'))
    (guard : L510.EndIn C θ (L ++ R) L i)
    {z₀ z₁ : List α} {b₀ b₁ : ℕ}
    (own : (TState.ofWord C θ (L ++ R)).Side C [i] i z₀ b₀)
    (other : (TState.ofWord C θ (L ++ R')).Side C [i] i z₁ b₁)
    (singleton : z₀.length = z₁.length)
    {ρ : List ℕ} (nd : ρ.Nodup)
    (sub : ∀ j ∈ ρ, j ∈ (TState.ofWord C θ (L ++ R)).labels ∧ j ≤ i) (on : i ∈ ρ)
    {z z' : List α} {b b' : ℕ}
    (src : (TState.ofWord C θ (L ++ R)).Side C ρ i z b)
    (dst : (TState.ofWord C θ (L ++ R')).Side C ρ i z' b') : z.length = z'.length := by
  obtain ⟨d,all⟩ := SideQ.last_length_difference K H H' guard
  have base := all [i] (by simp) (by simpa using (sub i on)) (by simp) own other
  have moved := all ρ nd sub on src dst
  omega

end BurnsideOdd.TenRows.UnpreparedAndEmpty
