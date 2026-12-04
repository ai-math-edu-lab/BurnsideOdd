import BurnsideOdd.TwoPowYB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace TwoPowY

open RankCtx

variable {α : Type*} {C : RankCtx α} {a L u R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem prolong_prefix (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {y : List α}
    (hy1 : y <+: E₃ ++ R') (hfr : C.IsFrac (v' ++ y)) :
    y <+: E₁ ++ winv C.inv u ++ (List.replicate y.length (winv C.inv a)).flatten := by
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hm := (hC.root_primitive _ hc₀).length_pos
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hfv' : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  have hv'c₀ : (C.τ + 1) * (winv C.inv a).length ≤ v'.length := by
    rw [hc₀l]
    exact hv'
  have hle : (winv C.inv a).length ≤ v'.length := by
    have h3 : (winv C.inv a).length ≤ (C.τ + 1) * (winv C.inv a).length :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨G, hG⟩ : ∃ G, G = E₁ ++ winv C.inv u ++
      (List.replicate y.length (winv C.inv a)).flatten := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = D₂ ++ v' := ⟨_, rfl⟩
  have hbig : (List.replicate (C.n + y.length) (winv C.inv a)).flatten = W ++ G := by
    rw [hW, hG, flatten_replicate_add, ← hv.append_winv, T.hv]
    simp [List.append_assoc]
  have hWl : W.length = D₂.length + v'.length := by rw [hW, List.length_append]
  have hGl : y.length ≤ G.length := by
    rw [hG, List.length_append, length_flatten_replicate]
    have h3 := Nat.le_mul_of_pos_right y.length hm
    omega
  have hGletters : ∀ j, j < G.length → G[j]? = pw (winv C.inv a) (W.length + j) := by
    intro j hj
    have hlt : W.length + j <
        (List.replicate (C.n + y.length) (winv C.inv a)).flatten.length := by
      rw [hbig, List.length_append]
      omega
    have hle' : W.length ≤ W.length + j := by omega
    have e := getElem?_flatten_replicate (C.n + y.length) _ (List.getElem?_eq_getElem hlt)
    rw [← List.getElem?_eq_getElem hlt, hbig, List.getElem?_append_right hle',
      Nat.add_sub_cancel_left] at e
    exact e.symm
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
  obtain ⟨c, hc, hyc⟩ := hfr
  have hcv' : FracPower c v' := by
    obtain ⟨m, hm'⟩ := hyc
    have i1 : v' <:+: v' ++ y := ⟨[], y, by simp⟩
    exact ⟨m, i1.trans hm'⟩
  have hlenc : c.length = (winv C.inv a).length :=
    hC.root_length_eq hc₀ hc hfv' hcv' hv'c₀
  obtain ⟨ρ, hρ⟩ := hyc.letters
  have hfg0 : ∀ i, i < v'.length → pw c (ρ + i) = pw (winv C.inv a) (D₂.length + i) := by
    intro i hi
    have h3 : i < (v' ++ y).length := by
      rw [List.length_append]
      omega
    have e := hρ i h3
    rw [List.getElem?_append_left hi, hvl i hi] at e
    exact e.symm
  have hpf : ∀ i, pw c (ρ + (i + (winv C.inv a).length)) = pw c (ρ + i) := by
    intro i
    rw [← Nat.add_assoc, ← hlenc, pw_add_length]
  have hpg : ∀ i, pw (winv C.inv a) (D₂.length + (i + (winv C.inv a).length)) =
      pw (winv C.inv a) (D₂.length + i) := by
    intro i
    rw [← Nat.add_assoc, pw_add_length]
  have hfg : ∀ i, pw c (ρ + i) = pw (winv C.inv a) (D₂.length + i) := by
    intro i
    have e1 : pw c (ρ + i) = pw c (ρ + i % (winv C.inv a).length) :=
      periodic_mod (x := fun j => pw c (ρ + j)) hpf i
    have e2 : pw (winv C.inv a) (D₂.length + i) =
        pw (winv C.inv a) (D₂.length + i % (winv C.inv a).length) :=
      periodic_mod (x := fun j => pw (winv C.inv a) (D₂.length + j)) hpg i
    have hlt : i % (winv C.inv a).length < v'.length := by
      have := Nat.mod_lt i hm
      omega
    rw [e1, e2]
    exact hfg0 _ hlt
  have hy2 : y <+: G := by
    refine prefix_of_getElem? hGl ?_
    intro j hj
    have h3 : v'.length ≤ v'.length + j := by omega
    have h4 : v'.length + j < (v' ++ y).length := by
      rw [List.length_append]
      omega
    have hjG : j < G.length := by omega
    have e := hρ (v'.length + j) h4
    rw [List.getElem?_append_right h3, Nat.add_sub_cancel_left, hfg] at e
    rw [e, hGletters j hjG, hWl, Nat.add_assoc]
  rw [hG] at hy2
  exact hy2

theorem hat_long_shape (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {y : List α}
    (hy1 : y <+: E₃ ++ R') (hfr : C.IsFrac (v' ++ y)) (hlong : E₃.length < y.length) :
    ∃ w'' t R'', y = E₃ ++ w'' ∧ E₁ = E₃ ++ w'' ++ t ∧ R' = w'' ++ R'' ∧ w'' ≠ [] ∧
      y.length < C.S * a.length ∧ C.cls (w'' ++ t ++ E₂) = 1 ∧
      u ++ winv C.inv t <+: (List.replicate C.n a).flatten := by
  have hy2 := prolong_prefix hC ha hA hmax hv h1 h2 T hv' hy1 hfr
  have hmaxlen := hC.lemma_4_35_right a ha L u R v hA hmax hv h1 h2 L' D₁ D₂ D₃ v' E₁ E₂ E₃ R'
    T y _ hy1 hy2
  have hcost := hC.cost_right ha hA hmax hv h1 h2 T hy1 hy2
  have hyE : y.length ≤ E₁.length := by
    rcases le_total E₁.length E₃.length with h | h
    · rw [max_eq_right h] at hmaxlen
      omega
    · rw [max_eq_left h] at hmaxlen
      exact hmaxlen
  have hE₁p : E₁ <+: E₁ ++ winv C.inv u ++ (List.replicate y.length (winv C.inv a)).flatten :=
    (List.prefix_append E₁ (winv C.inv u)).trans (List.prefix_append _ _)
  obtain ⟨t, ht⟩ := List.prefix_of_prefix_length_le hy2 hE₁p hyE
  obtain ⟨w'', hw⟩ := List.prefix_of_prefix_length_le (List.prefix_append E₃ R') hy1 hlong.le
  obtain ⟨K, hK⟩ := hy1
  have hR' : R' = w'' ++ K := by
    have h3 : E₃ ++ R' = E₃ ++ (w'' ++ K) := by
      rw [← hK, ← hw, List.append_assoc]
    exact List.append_cancel_left h3
  have hw'' : w'' ≠ [] := by
    intro e
    rw [e, List.append_nil] at hw
    rw [← hw] at hlong
    exact lt_irrefl _ hlong
  have hE₁ : E₁ = E₃ ++ w'' ++ t := by rw [← ht, ← hw]
  refine ⟨w'', t, K, hw.symm, hE₁, hR', hw'', hcost, ?_, ?_⟩
  · have h := hC.tri_cls _ _ _ T.triE
    rw [hE₁] at h
    simp only [hC.cls_append] at h ⊢
    have h' : C.cls E₃ * (C.cls w'' * C.cls t * C.cls E₂) = C.cls E₃ * 1 := by
      conv_rhs => rw [mul_one, ← h]
      simp only [mul_assoc]
    exact mul_left_cancel h'
  · obtain ⟨w₀, hw₀, hvw⟩ := hv
    have hv2 : v = (D₂ ++ v' ++ y) ++ t := by
      rw [T.hv, ← ht]
      simp [List.append_assoc]
    have hww : w₀ = winv C.inv t ++ winv C.inv (D₂ ++ v' ++ y) := by
      rw [← winv_winv hC.inv_inv w₀, ← hvw, hv2, winv_append]
    exact ⟨winv C.inv (D₂ ++ v' ++ y), by rw [List.append_assoc, ← hww, hw₀]⟩

end TwoPowY

end BurnsideOdd
