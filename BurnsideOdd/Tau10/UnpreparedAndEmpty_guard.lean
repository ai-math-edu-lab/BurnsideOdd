import BurnsideOdd.Tau10.UnpreparedAndEmpty_host

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open RankCtx S71

variable {α : Type*} {C : RankCtx α}

theorem receiver_guard (ax : C.Axioms) (tau : C.τ = 10) (side : C.S = 10)
    {m : ℕ} (hm : 31 ≤ m) {L z J c b d U : List α} (hc : c ∈ C.Root)
    (hb : b ∈ C.Root) (fb : FracPower b z) (core : 11*b.length ≤ z.length)
    (reserve : z.length+31*b.length ≤ C.n*b.length)
    (W : L ++ z ++ (J ++ (GapMid.pw c m ++ d) ++ U) ∈ C.Can)
    (maxW : C.MaxOcc L z (J ++ (GapMid.pw c m ++ d) ++ U)) :
    ∃ P₁ P₂ h S₁ S₂,
      C.HatOcc L z (J ++ (GapMid.pw c m ++ d) ++ U) P₁ h S₁ ∧
      C.HatOcc L z (J ++ (GapMid.pw c 80 ++ d) ++ U) P₂ h S₂ := by
  let N := J ++ GapMid.pw c 10
  let R := fun k => J ++ (GapMid.pw c k ++ d) ++ U
  have sep : C.Sep N := ⟨GapMid.pw c 10,c,hc,⟨10,List.infix_refl _⟩,
    (List.suffix_append _ _).isInfix,by rw [side,GapMid.length_pw]⟩
  have decomp (k : ℕ) (h : 20 ≤ k) :
      R k = (N ++ []) ++ GapMid.pw c C.τ ++ (GapMid.pw c (k-20) ++ (d ++ U)) := by
    have split : k = (10+10)+(k-20) := by omega
    dsimp only [R,N]
    conv_lhs => rw [split,GapMid.pw_add,GapMid.pw_add]
    simp only [tau,List.append_nil,List.append_assoc]
  have hw : (L ++ z ++ J) ++ (GapMid.pw c m ++ d) ++ U ∈ C.Can := by
    simpa only [List.append_assoc] using W
  have hh : L ++ z ++ R 80 ∈ C.Can := by
    simpa only [R,List.append_assoc] using receiver_eighty ax tau hc hm hw
  have ne := ax.sep_ne_nil (by omega) sep
  have first (k : ℕ) (h : 20 ≤ k) : (R k).head? = N.head? := by
    rw [decomp k h,List.append_nil,List.append_assoc,List.head?_append_of_ne_nil _ ne]
  have maxH : C.MaxOcc L z (R 80) := by
    obtain ⟨frac,left,right⟩ := maxOcc_iff_neighbours.mp maxW
    refine maxOcc_iff_neighbours.mpr ⟨frac,left,fun t head => right t ?_⟩
    change (R m).head? = some t
    rwa [first m (by omega),←first 80 (by decide)]
  have c1 : (C.τ+1)*b.length ≤ z.length := by simpa only [tau] using core
  have c2 : z.length+2*(C.τ*b.length) ≤ C.n*b.length := by rw [tau]; omega
  obtain ⟨P₁,h₁,S₁,H₁⟩ := ax.hatOcc_exists W maxW hb fb c1 c2
  obtain ⟨P₂,h₂,S₂,H₂⟩ := ax.hatOcc_exists hh maxH hb fb c1 c2
  refine ⟨P₁,P₂,h₁,S₁,S₂,H₁,?_⟩
  change C.HatOcc L z (R m) P₁ h₁ S₁ at H₁
  change L ++ z ++ R m ∈ C.Can at W
  change C.MaxOcc L z (R m) at maxW
  have retained := H₂
  rw [decomp m (by omega)] at H₁ W maxW
  rw [decomp 80 (by decide)] at H₂
  have eq := Blk.hat_local_right_tau ax (by omega) hc sep W maxW hb fb c1
    (by simpa only [side,tau] using reserve) H₁ H₂
  rwa [eq] at retained

end BurnsideOdd.TenRows.UnpreparedAndEmpty
