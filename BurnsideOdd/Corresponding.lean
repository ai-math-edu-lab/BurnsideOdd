import BurnsideOdd.Mirror

namespace BurnsideOdd

variable {α : Type*}

theorem getElem?_pow_append_prefix {c₀ D : List α} {M : ℕ} (N : ℕ)
    (hD : D <+: (List.replicate M c₀).flatten) {j : ℕ}
    (hj : j < N * c₀.length + D.length) :
    ((List.replicate N c₀).flatten ++ D)[j]? = pw c₀ j := by
  rcases Nat.lt_or_ge j (N * c₀.length) with h | h
  · have hlt : j < (List.replicate N c₀).flatten.length := by
      rw [length_flatten_replicate]
      exact h
    rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
    exact (getElem?_flatten_replicate N j (List.getElem?_eq_getElem hlt)).symm
  · have hge : (List.replicate N c₀).flatten.length ≤ j := by
      rw [length_flatten_replicate]
      exact h
    have h2 : j - N * c₀.length < D.length := by omega
    have e := periodic_add_mul (x := pw c₀) (pw_add_length c₀) (j - N * c₀.length) N
    rw [show j - N * c₀.length + N * c₀.length = j by omega] at e
    rw [List.getElem?_append_right hge, length_flatten_replicate,
      List.getElem?_eq_getElem h2, ← pw_eq_of_prefix hD h2, e]

theorem suffix_of_getElem? {x G : List α} (hlen : x.length ≤ G.length)
    (h : ∀ i, i < x.length → x[i]? = G[G.length - x.length + i]?) : x <:+ G := by
  have hpre : x <+: G.drop (G.length - x.length) := by
    refine prefix_of_getElem? ?_ ?_
    · rw [List.length_drop]
      omega
    · intro i hi
      rw [h i hi, List.getElem?_drop]
  have hl : x.length = (G.drop (G.length - x.length)).length := by
    rw [List.length_drop]
    omega
  have e := List.IsPrefix.eq_of_length hpre hl
  rw [e]
  exact List.drop_suffix _ _

namespace RankCtx

variable {C : RankCtx α} {a L u R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem Axioms.influence_b_left (hC : C.Axioms) {P z' X₀ X₁ q Y D a b : List α}
    (hmax : C.MaxOcc P (z' ++ X₀ ++ X₁) (q ++ Y)) (hq : q ≠ [])
    (hD : C.Side D) (hX₀ : X₀ <:+: D)
    (hb : b ∈ C.Root) (hz : FracPower b (z' ++ X₀ ++ X₁))
    (ha : a ∈ C.Root) (hu : FracPower a (X₁ ++ q)) :
    X₀.length + X₁.length < C.S * b.length + (C.τ + 1) * b.length := by
  have i1 : X₀ <:+: z' ++ X₀ ++ X₁ := ⟨z', X₁, rfl⟩
  obtain ⟨nz, hnz⟩ := hz
  have h1 := hC.runs hD hb (⟨nz, i1.trans hnz⟩ : FracPower b X₀) hX₀
  have h2 := (hC.overlap_lt hmax hq hb ⟨nz, hnz⟩ ha hu).2
  have h3 : (C.τ + 1) * min b.length a.length ≤ (C.τ + 1) * b.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  omega

theorem Axioms.no_left_extension (hC : C.Axioms) {P₀ x z' X S b : List α}
    (hmax : C.MaxOcc (P₀ ++ x) (z' ++ X) S) (hb : b ∈ C.Root)
    (hz : FracPower b (z' ++ X)) (hlen : (C.τ + 1) * b.length ≤ z'.length)
    (hfr : C.IsFrac (x ++ z')) : x = [] := by
  by_contra hx
  obtain ⟨c, hc, hxc⟩ := hfr
  have h := (hC.overlap_lt_left hmax hx hb hz hc hxc).2
  have h3 : (C.τ + 1) * min b.length c.length ≤ (C.τ + 1) * b.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  omega

theorem Axioms.phase (hC : C.Axioms) {c₀ c x v' : List α} {d ρ : ℕ}
    (hc₀ : c₀ ∈ C.Root) (hlenc : c.length = c₀.length)
    (hv : ∀ i, i < v'.length → v'[i]? = pw c₀ (d + i))
    (hxv : ∀ i, i < (x ++ v').length → (x ++ v')[i]? = pw c (ρ + i))
    (hlen : c₀.length ≤ v'.length) :
    ∀ i, i < x.length →
      x[i]? = pw c₀ (d + (x.length * c₀.length - x.length + i)) := by
  have hm := (hC.root_primitive c₀ hc₀).length_pos
  have hfg0 : ∀ i, i < v'.length → pw c (ρ + x.length + i) = pw c₀ (d + i) := by
    intro i hi
    have h1 : x.length ≤ x.length + i := by omega
    have h2 : x.length + i < (x ++ v').length := by
      rw [List.length_append]
      omega
    have e := hxv (x.length + i) h2
    rw [List.getElem?_append_right h1, Nat.add_sub_cancel_left, hv i hi] at e
    rw [Nat.add_assoc, ← e]
  have hpf : ∀ i, pw c (ρ + x.length + (i + c₀.length)) = pw c (ρ + x.length + i) := by
    intro i
    rw [← Nat.add_assoc, ← hlenc, pw_add_length]
  have hpg : ∀ i, pw c₀ (d + (i + c₀.length)) = pw c₀ (d + i) := by
    intro i
    rw [← Nat.add_assoc, pw_add_length]
  have hfg : ∀ i, pw c (ρ + x.length + i) = pw c₀ (d + i) := by
    intro i
    have e1 : pw c (ρ + x.length + i) = pw c (ρ + x.length + i % c₀.length) :=
      periodic_mod (x := fun j => pw c (ρ + x.length + j)) hpf i
    have e2 : pw c₀ (d + i) = pw c₀ (d + i % c₀.length) :=
      periodic_mod (x := fun j => pw c₀ (d + j)) hpg i
    have hlt : i % c₀.length < v'.length := by
      have := Nat.mod_lt i hm
      omega
    rw [e1, e2]
    exact hfg0 _ hlt
  intro i hi
  have hge : x.length ≤ x.length * c₀.length := Nat.le_mul_of_pos_right _ hm
  have h2 : i < (x ++ v').length := by
    rw [List.length_append]
    omega
  have e1 := hxv i h2
  rw [List.getElem?_append_left hi] at e1
  have e2 := periodic_add_mul (x := pw c) (pw_add_length c) (ρ + i) x.length
  have e3 := hfg (x.length * c₀.length - x.length + i)
  have e4 : ρ + x.length + (x.length * c₀.length - x.length + i) =
      ρ + i + x.length * c.length := by
    rw [hlenc]
    omega
  rw [e4, e2] at e3
  rw [e1, e3]

theorem Axioms.no_swallow (hC : C.Axioms) (ha : a ∈ C.Root) (hA : L ++ u ++ R ∈ C.Can)
    (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v) (h1 : C.τ * a.length ≤ u.length)
    (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {x : List α}
    (hx1 : x <:+ L' ++ D₃) (hfr : C.IsFrac (x ++ v')) :
    x.length < C.S * a.length := by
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
  have hx2 : x <:+ (List.replicate x.length (winv C.inv a)).flatten ++ D₂ := by
    refine suffix_of_getElem? ?_ ?_
    · rw [hGl]
      omega
    · intro i hi
      have hj : x.length * (winv C.inv a).length + D₂.length - x.length + i <
          x.length * (winv C.inv a).length + D₂.length := by omega
      rw [hGl, getElem?_pow_append_prefix x.length hD₂ hj, hph i hi,
        show D₂.length + (x.length * (winv C.inv a).length - x.length + i) =
          x.length * (winv C.inv a).length + D₂.length - x.length + i by omega]
  exact hC.cost_left ha hA hmax hv h1 h2 T hx1 hx2

theorem Axioms.influence_b_right (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {P z' Y S' b : List α}
    (hL' : L' = P ++ z') (hB : D₃ ++ v' ++ E₃ ++ R' = Y ++ S')
    (hM : C.MaxOcc P (z' ++ Y) S') (hb : b ∈ C.Root) (hMb : FracPower b (z' ++ Y))
    (hz' : C.S * b.length ≤ z'.length) :
    Y.length < C.S * b.length + (C.τ + 1) * b.length := by
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hfv' : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  have hv'c₀ : (C.τ + 1) * (winv C.inv a).length ≤ v'.length := by
    rw [hc₀l]
    exact hv'
  obtain ⟨nb, hnb⟩ := hMb
  have hswallow : ∀ cs, Y = D₃ ++ (v' ++ cs) → False := by
    intro cs hY
    have hinf : z' ++ D₃ ++ v' <:+: z' ++ Y := ⟨[], cs, by rw [hY]; simp⟩
    have i2 : v' <:+: z' ++ D₃ ++ v' := ⟨z' ++ D₃, [], by simp⟩
    have hfrb : FracPower b (z' ++ D₃ ++ v') := ⟨nb, hinf.trans hnb⟩
    have hv'b : FracPower b v' := ⟨nb, (i2.trans hinf).trans hnb⟩
    have hbl : b.length = (winv C.inv a).length :=
      hC.root_length_eq hc₀ hb hfv' hv'b hv'c₀
    have hx1 : z' ++ D₃ <:+ L' ++ D₃ := ⟨P, by rw [hL']; simp⟩
    have h3 := hC.no_swallow ha hA hmax hv h1 h2 T hv' hx1 ⟨b, hb, hfrb⟩
    rw [List.length_append] at h3
    rw [hbl, hc₀l] at hz'
    omega
  rw [List.append_assoc, List.append_assoc] at hB
  rcases List.append_eq_append_iff.mp hB with ⟨as, hY, hrest⟩ | ⟨bs, hD, -⟩
  · have hD₃M : D₃ <:+: z' ++ Y := ⟨z', as, by rw [hY]; simp⟩
    have hD₃len := hC.runs T.side_D₃ hb (⟨nb, hD₃M.trans hnb⟩ : FracPower b D₃)
      ⟨[], [], by simp⟩
    rcases List.append_eq_append_iff.mp hrest with ⟨cs, has, -⟩ | ⟨ds, hv'eq, hS'⟩
    · exact (hswallow cs (by rw [hY, has])).elim
    · by_cases hds : ds = []
      · exfalso
        apply hswallow []
        rw [hY, List.append_nil, hv'eq, hds, List.append_nil]
      · have hM' : C.MaxOcc P ((z' ++ D₃) ++ as) (ds ++ (E₃ ++ R')) := by
          rw [List.append_assoc, ← hY, ← hS']
          exact hM
        have hMb' : FracPower b ((z' ++ D₃) ++ as) := by
          rw [List.append_assoc, ← hY]
          exact ⟨nb, hnb⟩
        have hvo : FracPower (winv C.inv a) (as ++ ds) := by
          rw [← hv'eq]
          exact hfv'
        have h3 := (hC.overlap_lt hM' hds hb hMb' hc₀ hvo).2
        have h4 : (C.τ + 1) * min b.length (winv C.inv a).length ≤ (C.τ + 1) * b.length :=
          Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
        have hYl : Y.length = D₃.length + as.length := by rw [hY, List.length_append]
        omega
  · have hYD : Y <:+: D₃ := ⟨[], bs, by rw [hD]; simp⟩
    have hYM : Y <:+: z' ++ Y := ⟨z', [], by simp⟩
    have h3 := hC.runs T.side_D₃ hb (⟨nb, hYM.trans hnb⟩ : FracPower b Y) hYD
    omega

end RankCtx

end BurnsideOdd
