import BurnsideOdd.Turns

namespace BurnsideOdd

variable {α : Type*}

theorem prefix_of_getElem? {p x : List α} (hlen : p.length ≤ x.length)
    (h : ∀ i, i < p.length → p[i]? = x[i]?) : p <+: x := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem?
  intro i
  rcases Nat.lt_or_ge i p.length with hi | hi
  · rw [getElem?_take_lt x hi hlen]
    exact h i hi
  · have h2 : (x.take p.length).length ≤ i := by rw [List.length_take]; omega
    rw [List.getElem?_eq_none hi, List.getElem?_eq_none h2]

theorem pw_rotate {a : List α} (ha : 0 < a.length) (r i : ℕ) :
    pw (a.rotate r) i = pw a (r + i) := by
  unfold pw
  rw [List.length_rotate, List.getElem?_rotate (Nat.mod_lt i ha), Nat.mod_add_mod,
    Nat.add_comm i r]

namespace RankCtx

variable {C : RankCtx α} {a L u R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem IsCompl.length (h : C.IsCompl a u v) : u.length + v.length = C.n * a.length := by
  obtain ⟨w, hw, rfl⟩ := h
  have := congrArg List.length hw
  rw [List.length_append, length_flatten_replicate] at this
  rw [winv_length]
  exact this

theorem IsCompl.append_winv (h : C.IsCompl a u v) :
    v ++ winv C.inv u = (List.replicate C.n (winv C.inv a)).flatten := by
  obtain ⟨w, hw, rfl⟩ := h
  rw [← winv_append, hw, winv_pow]

theorem Type2.length_v (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') :
    v.length = D₂.length + v'.length + E₁.length := by
  have := congrArg List.length T.hv
  simp only [List.length_append] at this
  exact this

theorem Type2.side_D₂ (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') : C.Side D₂ :=
  ⟨D₁, D₂, D₃, T.triD, Or.inr (Or.inl rfl)⟩

theorem Type2.side_D₃ (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') : C.Side D₃ :=
  ⟨D₁, D₂, D₃, T.triD, Or.inr (Or.inr rfl)⟩

theorem Type2.side_E₁ (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') : C.Side E₁ :=
  ⟨E₁, E₂, E₃, T.triE, Or.inl rfl⟩

theorem Type2.side_E₃ (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') : C.Side E₃ :=
  ⟨E₁, E₂, E₃, T.triE, Or.inr (Or.inr rfl)⟩

theorem Axioms.runs (hC : C.Axioms) {D x : List α} (hD : C.Side D) (ha : a ∈ C.Root)
    (hx : FracPower a x) (hxD : x <:+: D) : x.length < C.S * a.length := by
  by_contra hcon
  have hlen : C.S * a.length ≤ x.length := by omega
  have hal := (hC.root_primitive a ha).length_pos
  obtain ⟨r, hr⟩ := hx.letters
  have hl : (List.replicate C.S (a.rotate r)).flatten.length = C.S * a.length := by
    rw [length_flatten_replicate, List.length_rotate]
  have hpre : (List.replicate C.S (a.rotate r)).flatten <+: x := by
    refine prefix_of_getElem? ?_ ?_
    · rw [hl]
      exact hlen
    · intro i hi
      have hix : i < x.length := by
        rw [hl] at hi
        omega
      rw [List.getElem?_eq_getElem hi, hr i hix, ← pw_rotate hal]
      exact (getElem?_flatten_replicate _ i (List.getElem?_eq_getElem hi)).symm
  exact hC.side_runs D hD _ (hC.root_rotate a ha r) (hpre.isInfix.trans hxD)

theorem Axioms.cost_remainder (hC : C.Axioms) (ha : a ∈ C.Root) (hv : C.IsCompl a u v)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') :
    v.length < v'.length + 2 * (C.S * a.length) := by
  have hb := hC.root_inv a ha
  have hbl : (winv C.inv a).length = a.length := winv_length _ _
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have i1 : D₂ <:+: v := ⟨[], v' ++ E₁, by simp [T.hv]⟩
  have i2 : E₁ <:+: v := ⟨D₂ ++ v', [], by simp [T.hv]⟩
  have hD : FracPower (winv C.inv a) D₂ := ⟨C.n, i1.trans hvb.isInfix⟩
  have hE : FracPower (winv C.inv a) E₁ := ⟨C.n, i2.trans hvb.isInfix⟩
  have h1 := hC.runs T.side_D₂ hb hD ⟨[], [], by simp⟩
  have h2 := hC.runs T.side_E₁ hb hE ⟨[], [], by simp⟩
  rw [hbl] at h1 h2
  have := T.length_v
  omega

theorem Axioms.cost_sides (hC : C.Axioms) (ha : a ∈ C.Root) (hv : C.IsCompl a u v)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') :
    D₂.length < C.S * a.length ∧ E₁.length < C.S * a.length ∧
      v.length = D₂.length + v'.length + E₁.length := by
  have hb := hC.root_inv a ha
  have hbl : (winv C.inv a).length = a.length := winv_length _ _
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have i1 : D₂ <:+: v := ⟨[], v' ++ E₁, by simp [T.hv]⟩
  have i2 : E₁ <:+: v := ⟨D₂ ++ v', [], by simp [T.hv]⟩
  have hD : FracPower (winv C.inv a) D₂ := ⟨C.n, i1.trans hvb.isInfix⟩
  have hE : FracPower (winv C.inv a) E₁ := ⟨C.n, i2.trans hvb.isInfix⟩
  have h1 := hC.runs T.side_D₂ hb hD ⟨[], [], by simp⟩
  have h2 := hC.runs T.side_E₁ hb hE ⟨[], [], by simp⟩
  rw [hbl] at h1 h2
  exact ⟨h1, h2, T.length_v⟩

theorem Axioms.lemma_cost_a (hC : C.Axioms) (ha : a ∈ C.Root) (hA : L ++ u ++ R ∈ C.Can)
    (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v) (h1 : C.τ * a.length ≤ u.length)
    (h2 : u.length + 2 * (C.τ * a.length) ≤ C.n * a.length) :
    ∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' ∧
      C.n * a.length < u.length + v'.length + 2 * (C.S * a.length) := by
  obtain ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T⟩ := hC.lemma_4_25 a ha L u R v hA hmax hv h1 h2
  refine ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T, ?_⟩
  have h3 := hC.cost_remainder ha hv T
  have h4 := hv.length
  omega

theorem Axioms.cost_left (hC : C.Axioms) (ha : a ∈ C.Root) (hA : L ++ u ++ R ∈ C.Can)
    (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v) (h1 : C.τ * a.length ≤ u.length)
    (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') {x : List α} {N : ℕ}
    (hx1 : x <:+ L' ++ D₃)
    (hx2 : x <:+ (List.replicate N (winv C.inv a)).flatten ++ D₂) :
    x.length < C.S * a.length := by
  have hb := hC.root_inv a ha
  have hbl : (winv C.inv a).length = a.length := winv_length _ _
  have hmaxlen := hC.lemma_4_35_left a ha L u R v hA hmax hv h1 h2 L' D₁ D₂ D₃ v' E₁ E₂ E₃ R'
    T x N hx1 hx2
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have i1 : D₂ <:+: v := ⟨[], v' ++ E₁, by simp [T.hv]⟩
  have hD2 : FracPower (winv C.inv a) D₂ := ⟨C.n, i1.trans hvb.isInfix⟩
  have hD2len := hC.runs T.side_D₂ hb hD2 ⟨[], [], by simp⟩
  rw [hbl] at hD2len
  rcases Nat.lt_or_ge D₃.length x.length with hgt | hle
  · omega
  · have hsuf : x <:+ D₃ := List.suffix_of_suffix_length_le hx1 (List.suffix_append L' D₃) hle
    have hpow : (List.replicate N (winv C.inv a)).flatten ++ D₂ <+:
        (List.replicate (N + C.n) (winv C.inv a)).flatten := by
      refine ⟨v' ++ E₁ ++ winv C.inv u, ?_⟩
      rw [flatten_replicate_add, ← hv.append_winv, T.hv]
      simp
    have hxf : FracPower (winv C.inv a) x := ⟨N + C.n, hx2.isInfix.trans hpow.isInfix⟩
    have h3 := hC.runs T.side_D₃ hb hxf hsuf.isInfix
    rw [hbl] at h3
    exact h3

theorem Axioms.cost_right (hC : C.Axioms) (ha : a ∈ C.Root) (hA : L ++ u ++ R ∈ C.Can)
    (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v) (h1 : C.τ * a.length ≤ u.length)
    (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') {y : List α} {N : ℕ}
    (hy1 : y <+: E₃ ++ R')
    (hy2 : y <+: E₁ ++ winv C.inv u ++ (List.replicate N (winv C.inv a)).flatten) :
    y.length < C.S * a.length := by
  have hb := hC.root_inv a ha
  have hbl : (winv C.inv a).length = a.length := winv_length _ _
  have hmaxlen := hC.lemma_4_35_right a ha L u R v hA hmax hv h1 h2 L' D₁ D₂ D₃ v' E₁ E₂ E₃ R'
    T y N hy1 hy2
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have i2 : E₁ <:+: v := ⟨D₂ ++ v', [], by simp [T.hv]⟩
  have hE1 : FracPower (winv C.inv a) E₁ := ⟨C.n, i2.trans hvb.isInfix⟩
  have hE1len := hC.runs T.side_E₁ hb hE1 ⟨[], [], by simp⟩
  rw [hbl] at hE1len
  rcases Nat.lt_or_ge E₃.length y.length with hgt | hle
  · omega
  · have hpre : y <+: E₃ := List.prefix_of_prefix_length_le hy1 (List.prefix_append E₃ R') hle
    have hpow : E₁ ++ winv C.inv u ++ (List.replicate N (winv C.inv a)).flatten <:+
        (List.replicate (C.n + N) (winv C.inv a)).flatten := by
      refine ⟨D₂ ++ v', ?_⟩
      rw [flatten_replicate_add, ← hv.append_winv, T.hv]
      simp
    have hyf : FracPower (winv C.inv a) y := ⟨C.n + N, hy2.isInfix.trans hpow.isInfix⟩
    have h3 := hC.runs T.side_E₃ hb hyf hpre.isInfix
    rw [hbl] at h3
    exact h3

theorem Axioms.pw_ne (hC : C.Axioms) {x y : List α} (hx : x ∈ C.Root) (hy : y ∈ C.Root)
    (hne : x ≠ y) (hle : x.length ≤ y.length) : ¬ ∀ i, pw x i = pw y i := by
  intro h
  have px := hC.root_primitive x hx
  have py := hC.root_primitive y hy
  rcases Nat.lt_or_ge x.length y.length with hlt | hge
  · refine py.minimal_period x.length px.length_pos hlt (fun i => ?_)
    rw [← h, ← h, pw_add_length]
  · apply hne
    apply List.ext_getElem?
    intro i
    rcases Nat.lt_or_ge i x.length with hi | hi
    · have hiy : i < y.length := by omega
      rw [← pw_of_lt hi, ← pw_of_lt hiy]
      exact h i
    · have hiy : y.length ≤ i := by omega
      rw [List.getElem?_eq_none hi, List.getElem?_eq_none hiy]

theorem Axioms.common_prefix_roots (hC : C.Axioms) {x y c : List α} {N M : ℕ}
    (hx : x ∈ C.Root) (hy : y ∈ C.Root) (hne : x ≠ y) (hle : x.length ≤ y.length)
    (hcx : c <+: (List.replicate N x).flatten) (hcy : c <+: (List.replicate M y).flatten) :
    c.length < 2 * y.length ∧ c.length < (C.τ + 1) * x.length := by
  have hxl := (hC.root_primitive x hx).length_pos
  have hagree : ∀ i, i < c.length → pw x i = pw y i := by
    intro i hi
    rw [pw_eq_of_prefix hcx hi, pw_eq_of_prefix hcy hi]
  obtain ⟨h2, hτ⟩ := BurnsideOdd.lemma_4_10 (x := pw x) (y := pw y) (p := x.length)
    (q := y.length) (N := c.length) (v := C.τ) hxl hle (pw_add_length x) (pw_add_length y)
    (hC.pw_ne hx hy hne hle) hagree
  refine ⟨h2, ?_⟩
  by_contra hcon
  have e : (C.τ + 1) * x.length = C.τ * x.length + x.length := by ring
  have hlt := hτ (by omega)
  have hl : (List.replicate C.τ x).flatten.length = C.τ * x.length :=
    length_flatten_replicate _ _
  have hpre : (List.replicate C.τ x).flatten <+: y := by
    refine prefix_of_getElem? ?_ ?_
    · rw [hl]
      omega
    · intro i hi
      have hi' : i < C.τ * x.length := by
        rw [hl] at hi
        exact hi
      have hiy : i < y.length := by omega
      have hic : i < c.length := by omega
      rw [List.getElem?_eq_getElem hi, ← pw_of_lt hiy, ← hagree i hic]
      exact (getElem?_flatten_replicate _ i (List.getElem?_eq_getElem hi)).symm
  exact hC.cor_4_6 x hx y hy hpre.isInfix

end RankCtx

end BurnsideOdd
