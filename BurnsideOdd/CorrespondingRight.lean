import BurnsideOdd.CloseTurns

namespace BurnsideOdd

variable {α : Type*}

namespace RankCtx

variable {C : RankCtx α} {a L u R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem Axioms.influence_b_left_mirror (hC : C.Axioms) {Y q X₁ X₀ z' S D a b : List α}
    (hmax : C.MaxOcc (Y ++ q) (X₁ ++ (X₀ ++ z')) S) (hq : q ≠ [])
    (hD : C.Side D) (hX₀ : X₀ <:+: D)
    (hb : b ∈ C.Root) (hz : FracPower b (X₁ ++ (X₀ ++ z')))
    (ha : a ∈ C.Root) (hu : FracPower a (q ++ X₁)) :
    X₁.length + X₀.length < C.S * b.length + (C.τ + 1) * b.length := by
  have i1 : X₀ <:+: X₁ ++ (X₀ ++ z') := ⟨X₁, z', by simp⟩
  obtain ⟨nz, hnz⟩ := hz
  have h1 := hC.runs hD hb (⟨nz, i1.trans hnz⟩ : FracPower b X₀) hX₀
  have h2 := (hC.overlap_lt_left hmax hq hb ⟨nz, hnz⟩ ha hu).2
  have h3 : (C.τ + 1) * min b.length a.length ≤ (C.τ + 1) * b.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  omega

theorem Axioms.no_right_extension (hC : C.Axioms) {P X z' y S₀ b : List α}
    (hmax : C.MaxOcc P (X ++ z') (y ++ S₀)) (hb : b ∈ C.Root)
    (hz : FracPower b (X ++ z')) (hlen : (C.τ + 1) * b.length ≤ z'.length)
    (hfr : C.IsFrac (z' ++ y)) : y = [] := by
  by_contra hy
  obtain ⟨c, hc, hyc⟩ := hfr
  have h := (hC.overlap_lt hmax hy hb hz hc hyc).2
  have h3 : (C.τ + 1) * min b.length c.length ≤ (C.τ + 1) * b.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  omega

theorem Axioms.no_swallow_right (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {y : List α}
    (hy1 : y <+: E₃ ++ R') (hfr : C.IsFrac (v' ++ y)) :
    y.length < C.S * a.length := by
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
  exact hC.cost_right ha hA hmax hv h1 h2 T hy1 hy2

theorem Axioms.influence_b_right_mirror (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {P' Y z' S b : List α}
    (hR' : R' = z' ++ S) (hB : L' ++ D₃ ++ v' ++ E₃ = P' ++ Y)
    (hM : C.MaxOcc P' (Y ++ z') S) (hb : b ∈ C.Root) (hMb : FracPower b (Y ++ z'))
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
  have hswallow : ∀ ds, Y = ds ++ v' ++ E₃ → False := by
    intro ds hY
    have hinf : v' ++ (E₃ ++ z') <:+: Y ++ z' :=
      ⟨ds, [], by rw [hY]; simp [List.append_assoc]⟩
    have i2 : v' <:+: v' ++ (E₃ ++ z') := ⟨[], E₃ ++ z', by simp⟩
    have hfrb : FracPower b (v' ++ (E₃ ++ z')) := ⟨nb, hinf.trans hnb⟩
    have hv'b : FracPower b v' := ⟨nb, (i2.trans hinf).trans hnb⟩
    have hbl : b.length = (winv C.inv a).length :=
      hC.root_length_eq hc₀ hb hfv' hv'b hv'c₀
    have hy1 : E₃ ++ z' <+: E₃ ++ R' := ⟨S, by rw [hR']; simp [List.append_assoc]⟩
    have h3 := hC.no_swallow_right ha hA hmax hv h1 h2 T hv' hy1 ⟨b, hb, hfrb⟩
    rw [List.length_append] at h3
    rw [hbl, hc₀l] at hz'
    omega
  rcases List.append_eq_append_iff.mp hB with ⟨as, -, hE⟩ | ⟨bs, hW, hY⟩
  · have hYE : Y <:+: E₃ := ⟨as, [], by simp [hE]⟩
    have hYM : Y <:+: Y ++ z' := ⟨[], z', by simp⟩
    have h3 := hC.runs T.side_E₃ hb (⟨nb, hYM.trans hnb⟩ : FracPower b Y) hYE
    omega
  · have hE₃M : E₃ <:+: Y ++ z' := ⟨bs, z', by rw [hY]⟩
    have hE₃len := hC.runs T.side_E₃ hb (⟨nb, hE₃M.trans hnb⟩ : FracPower b E₃)
      ⟨[], [], by simp⟩
    rcases List.append_eq_append_iff.mp hW with ⟨cs, hP', hv'eq⟩ | ⟨ds, -, hbs⟩
    · by_cases hcs : cs = []
      · exfalso
        apply hswallow []
        rw [hY, List.nil_append, hv'eq, hcs, List.nil_append]
      · have hM' : C.MaxOcc ((L' ++ D₃) ++ cs) (bs ++ (E₃ ++ z')) S := by
          rw [← hP', ← List.append_assoc, ← hY]
          exact hM
        have hMb' : FracPower b (bs ++ (E₃ ++ z')) := by
          rw [← List.append_assoc, ← hY]
          exact ⟨nb, hnb⟩
        have hvo : FracPower (winv C.inv a) (cs ++ bs) := by
          rw [← hv'eq]
          exact hfv'
        have h3 := (hC.overlap_lt_left hM' hcs hb hMb' hc₀ hvo).2
        have h4 : (C.τ + 1) * min b.length (winv C.inv a).length ≤ (C.τ + 1) * b.length :=
          Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
        have hYl : Y.length = bs.length + E₃.length := by rw [hY, List.length_append]
        omega
    · exact (hswallow ds (by rw [hY, hbs])).elim

end RankCtx

end BurnsideOdd
