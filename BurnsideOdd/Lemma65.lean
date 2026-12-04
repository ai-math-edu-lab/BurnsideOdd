import BurnsideOdd.Cert
import BurnsideOdd.InverseTurn

namespace BurnsideOdd

variable {α : Type*}

theorem prefix_rotate {c t y : List α} {K : ℕ} (hc : 0 < c.length)
    (h : t ++ y <+: (List.replicate K c).flatten) :
    y <+: (List.replicate K (c.rotate t.length)).flatten := by
  have ht : t <+: (List.replicate K c).flatten := (List.prefix_append t y).trans h
  have hword := append_rotate_pow hc ht K
  have h1 : (List.replicate K c).flatten <+:
      t ++ (List.replicate K (c.rotate t.length)).flatten := ⟨t, hword.symm⟩
  exact (List.prefix_append_right_inj t).mp (h.trans h1)

namespace RankCtx

variable {C : RankCtx α} {a L u R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem Axioms.prolong_left (hC : C.Axioms) (ha : a ∈ C.Root) (hv : C.IsCompl a u v)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {x : List α} (hfr : C.IsFrac (x ++ v')) :
    x <:+ (List.replicate x.length (winv C.inv a)).flatten ++ D₂ := by
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hm := (hC.root_primitive _ hc₀).length_pos
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hD₂v : D₂ <+: v := ⟨v' ++ E₁, by rw [T.hv, List.append_assoc]⟩
  have hD₂ : D₂ <+: (List.replicate C.n (winv C.inv a)).flatten := hD₂v.trans hvb
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hfv' : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  have hvl : ∀ i, i < v'.length → v'[i]? = pw (winv C.inv a) (D₂.length + i) := by
    intro i hi
    have hj : D₂.length + i < v.length := by
      rw [T.length_v]
      omega
    have h1' : D₂.length + i < (D₂ ++ v').length := by
      rw [List.length_append]
      omega
    have h2' : D₂.length ≤ D₂.length + i := by omega
    have e : v[D₂.length + i]? = v'[i]? := by
      rw [T.hv, List.getElem?_append_left h1', List.getElem?_append_right h2',
        Nat.add_sub_cancel_left]
    rw [← e, List.getElem?_eq_getElem hj, ← pw_eq_of_prefix hvb hj]
  obtain ⟨c, hc, hxc⟩ := hfr
  have hcv' : FracPower c v' := by
    obtain ⟨m, hm'⟩ := hxc
    have i1 : v' <:+: x ++ v' := ⟨x, [], by simp⟩
    exact ⟨m, i1.trans hm'⟩
  have hv'c₀ : (C.τ + 1) * (winv C.inv a).length ≤ v'.length := by
    rw [hc₀l]
    exact hv'
  have hlenc : c.length = (winv C.inv a).length :=
    hC.root_length_eq hc₀ hc hfv' hcv' hv'c₀
  obtain ⟨ρ, hρ⟩ := hxc.letters
  have hle : (winv C.inv a).length ≤ v'.length := by
    have h3 : (winv C.inv a).length ≤ (C.τ + 1) * (winv C.inv a).length :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hph := hC.phase hc₀ hlenc hvl hρ hle
  have hge : x.length ≤ x.length * (winv C.inv a).length := Nat.le_mul_of_pos_right _ hm
  have hGl : ((List.replicate x.length (winv C.inv a)).flatten ++ D₂).length =
      x.length * (winv C.inv a).length + D₂.length := by
    rw [List.length_append, length_flatten_replicate]
  refine suffix_of_getElem? ?_ ?_
  · rw [hGl]
    omega
  · intro i hi
    have hj : x.length * (winv C.inv a).length + D₂.length - x.length + i <
        x.length * (winv C.inv a).length + D₂.length := by omega
    rw [hGl, getElem?_pow_append_prefix x.length hD₂ hj, hph i hi,
      show D₂.length + (x.length * (winv C.inv a).length - x.length + i) =
        x.length * (winv C.inv a).length + D₂.length - x.length + i by omega]

theorem Axioms.inverse_turn_maxOcc (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hv : C.IsCompl a u v)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {P' x₁ w₁ S' c' ŵ : List α}
    (hL : L' ++ D₃ = P' ++ x₁) (hR : E₃ ++ R' = w₁ ++ S') (hfr : C.IsFrac (x₁ ++ v'))
    (hc' : c' ∈ C.Root) (hŵ : C.IsCompl c' (x₁ ++ v' ++ w₁) ŵ) :
    C.can (P' ++ ŵ ++ S') = L ++ u ++ R := by
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hm := (hC.root_primitive _ hc₀).length_pos
  have e1 : (C.τ + 1) * a.length = C.τ * a.length + a.length := by ring
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hfv' : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  obtain ⟨t, ht⟩ := hC.prolong_left ha hv T hv' hfr
  have hŵ' := hŵ
  obtain ⟨w₀, hw₀, -⟩ := hŵ'
  have hfc' : FracPower c' v' :=
    ⟨C.n, ⟨x₁, w₁ ++ w₀, by rw [← hw₀]; simp [List.append_assoc]⟩⟩
  have hl : c'.length = (winv C.inv a).length :=
    hC.root_length_eq hc₀ hc' hfv' hfc' (by rw [hc₀l]; exact hv')
  have hpre : t ++ (x₁ ++ v') <+:
      (List.replicate (x₁.length + C.n) (winv C.inv a)).flatten := by
    refine ⟨E₁ ++ winv C.inv u, ?_⟩
    have e : t ++ (x₁ ++ v') ++ (E₁ ++ winv C.inv u) =
        (t ++ x₁) ++ (v' ++ E₁ ++ winv C.inv u) := by
      simp [List.append_assoc]
    rw [e, ht, flatten_replicate_add, ← hv.append_winv, T.hv]
    simp [List.append_assoc]
  obtain ⟨r, hr⟩ := prefix_rotate hm hpre
  have hroot : c' = (winv C.inv a).rotate t.length :=
    prefix_root_eq (p := x₁ ++ v') (r := r) (r' := w₁ ++ w₀) hr
      (by rw [← hw₀]; simp [List.append_assoc])
      (by rw [List.length_rotate]; exact hl)
      (by rw [List.length_rotate, hc₀l, List.length_append]; omega)
  rw [hroot] at hŵ
  exact hC.inverse_turn ha hA hv T hL hR ht hŵ

end RankCtx

end BurnsideOdd
