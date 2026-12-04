import BurnsideOdd.HighTurnB
import BurnsideOdd.Lemma65

namespace BurnsideOdd

namespace S47i

open Classical S47 S47h RankCtx

variable {α : Type*} {C : RankCtx α}

theorem cls_inverse (hC : C.Axioms) {a u w L R Lhs Rhs D₂ w' E₁ P x y Q t ŵ : List α} {N : ℕ}
    (ha : a ∈ C.Root) (hv : C.IsCompl a u w) (hw : w = D₂ ++ w' ++ E₁)
    (hLhs : C.cls Lhs = C.cls L * C.cls D₂) (hRhs : C.cls Rhs = C.cls E₁ * C.cls R)
    (hPx : Lhs = P ++ x) (hyQ : Rhs = y ++ Q)
    (ht : t ++ x = (List.replicate N (winv C.inv a)).flatten ++ D₂)
    (hŵ : C.cls ŵ = (C.cls (List.replicate C.n ((winv C.inv a).rotate t.length)).flatten)⁻¹ *
      C.cls (x ++ w' ++ y)) :
    C.cls (P ++ ŵ ++ Q) = C.cls (L ++ u ++ R) := by
  have hc₀l := (hC.root_primitive _ (hC.root_inv a ha)).length_pos
  have hpow : (List.replicate N (winv C.inv a)).flatten ++ D₂ <+:
      (List.replicate (N + C.n) (winv C.inv a)).flatten := by
    refine ⟨w' ++ E₁ ++ winv C.inv u, ?_⟩
    rw [flatten_replicate_add, ← hv.append_winv, hw]
    simp
  have htx : t <+: (List.replicate N (winv C.inv a)).flatten ++ D₂ := ⟨x, ht⟩
  have htp : t <+: (List.replicate (N + C.n) (winv C.inv a)).flatten := htx.trans hpow
  have hword := append_rotate_pow hc₀l htp C.n
  have F1 := congrArg C.cls hPx
  have F2 := congrArg C.cls hyQ
  have F5 := congrArg C.cls hw
  have F5' := hC.cls_compl hv
  have F6 := congrArg C.cls ht
  have F7 := congrArg C.cls hword
  have F8 : C.cls (winv C.inv a) ^ C.n = (C.cls (List.replicate C.n a).flatten)⁻¹ := by
    rw [← hC.cls_pow, ← winv_pow, hC.cls_winv]
  simp only [hC.cls_append, hC.cls_pow] at F1 F2 F5 F6 F7 hŵ
  have hp : C.cls P = C.cls Lhs * (C.cls x)⁻¹ := by rw [F1]; group
  have hS : C.cls Q = (C.cls y)⁻¹ * C.cls Rhs := by rw [F2]; group
  have hX : C.cls x = (C.cls t)⁻¹ * (C.cls (winv C.inv a) ^ N * C.cls D₂) :=
    eq_inv_mul_of_mul_eq F6
  have hq : C.cls ((winv C.inv a).rotate t.length) ^ C.n =
      (C.cls t)⁻¹ * (C.cls (winv C.inv a) ^ C.n * C.cls t) := eq_inv_mul_of_mul_eq F7
  have hU : C.cls u =
      (C.cls (winv C.inv a) ^ C.n)⁻¹ * (C.cls D₂ * C.cls w' * C.cls E₁) := by
    rw [← F5, F5', F8]
    group
  simp only [hC.cls_append]
  rw [hŵ, hS, hp, hq, hX, hLhs, hRhs, hU]
  group

theorem cls_complG (hC : C.Axioms) {c w ŵ : List α} (h : C.IsCompl c w ŵ ∨ ComplHigh C c w ŵ) :
    C.cls ŵ = (C.cls (List.replicate C.n c).flatten)⁻¹ * C.cls w := by
  rcases h with h | h
  · exact hC.cls_compl h
  · rw [h.1, hC.cls_append]
    group

theorem cor_4_36 (hC : C.Axioms) (hS : C.S ≤ C.τ) {A B L u R a v : List α}
    (t : TurnG C A B L u R a v) (h1 : C.τ * a.length ≤ u.length)
    (h2 : u.length + (3 * C.τ + 1) * a.length ≤ C.n * a.length) :
    C.IsCompl a u v ∧
    ∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' ∧
      (C.τ + 1) * a.length < v'.length ∧
      ∃ P x y Q c w, L' ++ D₃ = P ++ x ∧ E₃ ++ R' = y ++ Q ∧
        B = P ++ (x ++ v' ++ y) ++ Q ∧ C.MaxOcc P (x ++ v' ++ y) Q ∧
        TurnG C B A P (x ++ v' ++ y) Q c w ∧ c.length = a.length ∧
        C.n * a.length < u.length + (x ++ v' ++ y).length + 2 * (C.S * a.length) ∧
        u.length + (x ++ v' ++ y).length < C.n * a.length + 2 * (C.S * a.length) := by
  have ha := t.root
  have hal := root_pos hC ha
  have hA : L ++ u ++ R ∈ C.Can := t.hA ▸ t.can
  have hτ := hC.tau_pos ha
  have e3 : (3 * C.τ + 1) * a.length = 3 * (C.τ * a.length) + a.length := by ring
  have hτa : a.length ≤ C.τ * a.length := Nat.le_mul_of_pos_left _ hτ
  have hSa : C.S * a.length ≤ C.τ * a.length := Nat.mul_le_mul_right _ hS
  have hv : C.IsCompl a u v := by
    rcases t.compl with h | h
    · exact h
    · have := h.length
      omega
  have hlen := hv.length
  obtain ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T⟩ :=
    hC.lemma_4_25 a ha L u R v hA t.max hv h1 (by omega)
  have hcost := hC.cost_remainder ha hv T
  have e1 : (C.τ + 1) * a.length = C.τ * a.length + a.length := by ring
  have hv'gt : (C.τ + 1) * a.length < v'.length := by omega
  have hv' : (C.τ + 1) * a.length ≤ v'.length := hv'gt.le
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hfv' : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  have hfr0 : C.IsFrac v' := ⟨winv C.inv a, hc₀, hfv'⟩
  obtain ⟨P, x, y, Q, hP, hQ, hM⟩ := C.exists_maxOcc hfr0 (L' ++ D₃) (E₃ ++ R')
  have hB : B = P ++ (x ++ v' ++ y) ++ Q := by
    rw [t.hB, T.hres]
    have e : L' ++ D₃ ++ v' ++ E₃ ++ R' = (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
      simp [List.append_assoc]
    rw [e, hP, hQ]
    simp [List.append_assoc]
  obtain ⟨bh, hbh, hfbh⟩ := hM.1
  have hfbv' : FracPower bh v' := frac_sub hfbh ⟨x, y, rfl⟩
  have hbhl : bh.length = a.length := by
    rw [hC.root_length_eq hc₀ hbh hfv' hfbv' (by rw [hc₀l]; exact hv'), hc₀l]
  obtain ⟨c, hc, hcl, ŵ, hŵ⟩ := exists_complG hC hbh hfbh
  have hfrx : C.IsFrac (x ++ v') := isFrac_infix hM.1 ⟨[], y, by simp⟩
  obtain ⟨t₀, ht₀⟩ := hC.prolong_left ha hv T hv' hfrx
  have hm := (hC.root_primitive _ hc₀).length_pos
  have hpre : t₀ ++ (x ++ v') <+:
      (List.replicate (x.length + C.n) (winv C.inv a)).flatten := by
    refine ⟨E₁ ++ winv C.inv u, ?_⟩
    have e : t₀ ++ (x ++ v') ++ (E₁ ++ winv C.inv u) =
        (t₀ ++ x) ++ (v' ++ E₁ ++ winv C.inv u) := by
      simp [List.append_assoc]
    rw [e, ht₀, flatten_replicate_add, ← hv.append_winv, T.hv]
    simp [List.append_assoc]
  obtain ⟨r, hr⟩ := prefix_rotate hm hpre
  obtain ⟨M, s, hs⟩ := compl_prefix hŵ
  have hroot : c = (winv C.inv a).rotate t₀.length :=
    prefix_root_eq (p := x ++ v') (r := r) (r' := y ++ s) hr
      (by rw [← hs]; simp [List.append_assoc])
      (by rw [List.length_rotate, hcl, hbhl, hc₀l])
      (by rw [List.length_rotate, hc₀l, List.length_append]; omega)
  have hcls := cls_complG hC hŵ
  rw [hroot] at hcls
  have hinv : C.cls (P ++ ŵ ++ Q) = C.cls (L ++ u ++ R) := by
    refine cls_inverse hC ha hv T.hv (Lhs := L' ++ D₃) (Rhs := E₃ ++ R') ?_ ?_ hP hQ ht₀ hcls
    · rw [hC.cls_append, T.hL, hC.cls_append, ← hC.tri_cls _ _ _ T.triD]
      group
    · rw [hC.cls_append, T.hR, hC.cls_append, ← hC.tri_cls _ _ _ T.triE]
      group
  have hA' : A = C.can (P ++ ŵ ++ Q) := by
    rw [hC.can_eq_of_cls _ _ hinv, hC.can_of_mem _ hA, t.hA]
  have hBc : B ∈ C.Can := by rw [t.hB]; exact hC.can_mem _
  have hx₁ : x.length < C.S * a.length :=
    hC.no_swallow ha hA t.max hv h1 (by omega) T hv' ⟨P, hP.symm⟩ hfrx
  have hy₁ : y.length < C.S * a.length :=
    hC.no_swallow_right ha hA t.max hv h1 (by omega) T hv' ⟨Q, hQ.symm⟩
      (isFrac_infix hM.1 ⟨x, [], by simp⟩)
  have hvl := T.length_v
  have hwl : (x ++ v' ++ y).length = x.length + v'.length + y.length := by
    simp only [List.length_append]
  refine ⟨hv, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T, hv'gt, P, x, y, Q, c, ŵ, hP, hQ, hB, hM,
    ⟨hB, hBc, hM, hc, hŵ, hA'⟩, by rw [hcl, hbhl], by omega, by omega⟩

def TurnGR (C : RankCtx α) (A B : List α) (q : ℚ) : Prop :=
  ∃ L u R a v, TurnG C A B L u R a v ∧ u ≠ [] ∧ q = (u.length : ℚ) / a.length

theorem TurnGR.of_data {A B L u R a v : List α} (t : TurnData C A B L u R a v) (hu : u ≠ [])
    {q : ℚ} (hq : q = (u.length : ℚ) / a.length) : TurnGR C A B q :=
  ⟨L, u, R, a, v, S47h.TurnData.toG t, hu, hq⟩

theorem inv_turnGR (hC : C.Axioms) (hS : C.S ≤ C.τ) {A B : List α} {q : ℚ}
    (ht : TurnGR C A B q) (hq1 : (C.τ : ℚ) ≤ q) (hq2 : q < (C.n : ℚ) - (3 * C.τ + 1)) :
    ∃ q', TurnGR C B A q' ∧ (C.n : ℚ) - q - 2 * C.τ < q' := by
  obtain ⟨L, u, R, a, v, t, -, rfl⟩ := ht
  have hal := root_pos hC t.root
  have hpos : (0 : ℚ) < a.length := by exact_mod_cast hal
  have h1q : (C.τ : ℚ) * a.length ≤ u.length := (le_div_iff₀ hpos).mp hq1
  have h2q : (u.length : ℚ) < ((C.n : ℚ) - (3 * C.τ + 1)) * a.length := (div_lt_iff₀ hpos).mp hq2
  have h1 : C.τ * a.length ≤ u.length := by exact_mod_cast h1q
  have h2 : u.length + (3 * C.τ + 1) * a.length ≤ C.n * a.length := by
    have : (u.length : ℚ) + (3 * C.τ + 1) * a.length < C.n * a.length := by linarith
    have : u.length + (3 * C.τ + 1) * a.length < C.n * a.length := by exact_mod_cast this
    omega
  obtain ⟨-, -, -, -, -, v', -, -, -, -, -, hv'gt, P, x, y, Q, c, w, -, -, -, -, t', hcl, hlo, -⟩ :=
    cor_4_36 hC hS t h1 h2
  have hτ := hC.tau_pos t.root
  have hne : x ++ v' ++ y ≠ [] := by
    intro h
    have h0 := congrArg List.length h
    simp only [List.length_append, List.length_nil] at h0
    have h3 : (C.τ + 1) * a.length ≥ a.length := Nat.le_mul_of_pos_left _ (by omega)
    omega
  refine ⟨((x ++ v' ++ y).length : ℚ) / c.length, ⟨_, _, _, _, _, t', hne, rfl⟩, ?_⟩
  rw [hcl, lt_div_iff₀ hpos]
  have hSa : C.S * a.length ≤ C.τ * a.length := Nat.mul_le_mul_right _ hS
  have hlo' : C.n * a.length < u.length + (x ++ v' ++ y).length + 2 * (C.τ * a.length) := by
    omega
  have hlo'' : (C.n : ℚ) * a.length < u.length + (x ++ v' ++ y).length + 2 * (C.τ * a.length) := by
    exact_mod_cast hlo'
  have e : ((C.n : ℚ) - (u.length : ℚ) / a.length - 2 * C.τ) * a.length =
      (C.n : ℚ) * a.length - u.length - 2 * (C.τ * a.length) := by
    field_simp
  rw [e]
  linarith

theorem shift_pow_n {a b x u' : List α} {n M : ℕ} (hab : a.length = b.length)
    (hpos : 0 < a.length) (hxu : x ++ u' <+: (List.replicate M b).flatten)
    (hu : u' <+: (List.replicate n a).flatten) (hl : a.length ≤ u'.length) :
    x ++ (List.replicate n a).flatten = (List.replicate n b).flatten ++ x := by
  have hK1 : x ++ u' <+: (List.replicate (n + M) b).flatten :=
    hxu.trans (TowerFull.pow_prefix_le (by omega))
  have hK2 : u' <+: (List.replicate (n + M) a).flatten :=
    hu.trans (TowerFull.pow_prefix_le (by omega))
  have h := S47d.shift_pow hab hpos hK1 hK2 hl
  have hx : x <+: (List.replicate M b).flatten := (List.prefix_append x u').trans hxu
  have p1 : x ++ (List.replicate n a).flatten <+: x ++ (List.replicate (n + M) a).flatten :=
    (List.prefix_append_right_inj x).mpr (TowerFull.pow_prefix_le (by omega))
  have p2 : (List.replicate n b).flatten ++ x <+: (List.replicate (n + M) b).flatten ++ x := by
    rw [flatten_replicate_add, List.append_assoc]
    exact (List.prefix_append_right_inj _).mpr (hx.trans (List.prefix_append _ _))
  rw [h] at p1
  have l1 : (x ++ (List.replicate n a).flatten).length =
      ((List.replicate n b).flatten ++ x).length := by
    simp only [List.length_append, length_flatten_replicate, hab]
    omega
  exact (List.prefix_of_prefix_length_le p1 p2 l1.le).eq_of_length l1

theorem suffix_pow_decomp {b : List α} (hb : 0 < b.length) :
    ∀ (K : ℕ) (u : List α), u <:+ (List.replicate K b).flatten →
      ∃ a₂ M, a₂ <:+ b ∧ a₂.length < b.length ∧ u = a₂ ++ (List.replicate M b).flatten := by
  intro K
  induction K with
  | zero =>
    intro u h
    have hu : u = [] := List.suffix_nil.mp (by simpa using h)
    exact ⟨[], 0, List.nil_suffix, hb, by simp [hu]⟩
  | succ K ih =>
    intro u h
    rw [List.replicate_succ, List.flatten_cons] at h
    by_cases hl : u.length ≤ (List.replicate K b).flatten.length
    · exact ih u (List.suffix_of_suffix_length_le h (List.suffix_append _ _) hl)
    · obtain ⟨s, hs⟩ := List.suffix_of_suffix_length_le (List.suffix_append b _) h (by omega)
      obtain ⟨p, hp⟩ := h
      rw [← hs, ← List.append_assoc] at hp
      have hps := List.append_cancel_right hp
      by_cases hsb : s.length < b.length
      · exact ⟨s, K, ⟨p, hps⟩, hsb, hs.symm⟩
      · have hsl : s.length = b.length := by
          have := congrArg List.length hps
          simp only [List.length_append] at this
          omega
        have hp0 : p = [] := by
          have := congrArg List.length hps
          simp only [List.length_append] at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        rw [hp0, List.nil_append] at hps
        refine ⟨[], K + 1, List.nil_suffix, hb, ?_⟩
        rw [← hs, hps, List.replicate_succ, List.flatten_cons, List.nil_append]

theorem prolong_left' (hC : C.Axioms) {a v D₂ v' E₁ : List α} (ha : a ∈ C.Root)
    (hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten) (hvD : v = D₂ ++ v' ++ E₁)
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {x : List α} (hfr : C.IsFrac (x ++ v')) :
    x <:+ (List.replicate x.length (winv C.inv a)).flatten ++ D₂ := by
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hm := (hC.root_primitive _ hc₀).length_pos
  have hD₂v : D₂ <+: v := ⟨v' ++ E₁, by rw [hvD, List.append_assoc]⟩
  have hD₂ : D₂ <+: (List.replicate C.n (winv C.inv a)).flatten := hD₂v.trans hvb
  have hv'v : v' <:+: v := ⟨D₂, E₁, hvD.symm⟩
  have hfv' : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  have hlv : v.length = D₂.length + v'.length + E₁.length := by
    rw [hvD]; simp only [List.length_append]
  have hvl : ∀ i, i < v'.length → v'[i]? = pw (winv C.inv a) (D₂.length + i) := by
    intro i hi
    have hj : D₂.length + i < v.length := by omega
    have h1' : D₂.length + i < (D₂ ++ v').length := by
      rw [List.length_append]
      omega
    have h2' : D₂.length ≤ D₂.length + i := by omega
    have e : v[D₂.length + i]? = v'[i]? := by
      rw [hvD, List.getElem?_append_left h1', List.getElem?_append_right h2',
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

theorem lemma_4_76_1G (hC : C.Axioms) {A B L u X a v D : List α}
    (t : TurnData C A B L u X a v)
    {Lt ut Rt x u' y : List α} (hZ : C.can (A ++ D) = Lt ++ ut ++ Rt)
    (hmax : C.MaxOcc Lt ut Rt) (hut : ut = x ++ u' ++ y) (hLx : L = Lt ++ x) (hu' : u' <+: u)
    (hl : (C.τ + 1) * a.length ≤ u'.length) :
    ∃ b w, TurnG C (C.can (A ++ D)) (C.can (B ++ D)) Lt ut Rt b w ∧ b.length = a.length := by
  obtain ⟨c, hc, hfc⟩ := hmax.1
  obtain ⟨b, hb, -, w, hw⟩ := exists_complG hC hc hfc
  have hal := root_pos hC t.root
  have hua : u <+: (List.replicate C.n a).flatten := by
    obtain ⟨w₀, hw₀, -⟩ := t.compl; exact ⟨w₀, hw₀⟩
  obtain ⟨M, hutb⟩ := compl_prefix hw
  have hu'a : u' <+: (List.replicate C.n a).flatten := hu'.trans hua
  have hxu : x ++ u' <+: (List.replicate M b).flatten :=
    (show x ++ u' <+: ut by rw [hut]; exact List.prefix_append _ _).trans hutb
  have hfa : FracPower a u' := ⟨C.n, hu'a.isInfix⟩
  have hfb : FracPower b u' := ⟨M, (List.infix_append x u' []).trans
    (by simpa using hxu.isInfix)⟩
  have hab : b.length = a.length := hC.root_length_eq t.root hb hfa hfb hl
  have e1 : (C.τ + 1) * a.length = C.τ * a.length + a.length := by ring
  refine ⟨b, w, ⟨hZ, hC.can_mem _, hmax, hb, hw, ?_⟩, hab⟩
  apply hC.can_eq_of_cls
  have hsh := shift_pow_n (a := a) (b := b) (x := x) (u' := u') (n := C.n) hab.symm hal hxu hu'a
    (by omega)
  have key : C.cls x * C.cls (List.replicate C.n a).flatten =
      C.cls (List.replicate C.n b).flatten * C.cls x := by
    rw [← hC.cls_append, ← hC.cls_append, hsh]
  have key' : (C.cls (List.replicate C.n b).flatten)⁻¹ * C.cls x =
      C.cls x * (C.cls (List.replicate C.n a).flatten)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← key, mul_assoc, mul_inv_cancel, mul_one]
  have hAD : C.cls Lt * C.cls ut * C.cls Rt =
      C.cls Lt * C.cls x * C.cls u * C.cls X * C.cls D := by
    rw [← hC.cls_append, ← hC.cls_append, ← hZ, hC.can_cls, t.hA, hLx]
    simp only [hC.cls_append]
  rw [t.hB, hC.cls_append, hC.cls_turn t.compl, hC.cls_append, hC.cls_append, cls_complG hC hw,
    hLx, hC.cls_append]
  have e2 : C.cls ut * C.cls Rt =
      (C.cls Lt)⁻¹ * (C.cls Lt * C.cls x * C.cls u * C.cls X * C.cls D) := by
    rw [← hAD]; group
  calc C.cls Lt * C.cls x * (C.cls (List.replicate C.n a).flatten)⁻¹ * C.cls u * C.cls X * C.cls D
      = C.cls Lt * (C.cls x * (C.cls (List.replicate C.n a).flatten)⁻¹) * C.cls u * C.cls X *
          C.cls D := by group
    _ = C.cls Lt * ((C.cls (List.replicate C.n b).flatten)⁻¹ * C.cls x) * C.cls u * C.cls X *
          C.cls D := by rw [key']
    _ = C.cls Lt * (C.cls (List.replicate C.n b).flatten)⁻¹ *
          ((C.cls Lt)⁻¹ * (C.cls Lt * C.cls x * C.cls u * C.cls X * C.cls D)) := by group
    _ = C.cls Lt * ((C.cls (List.replicate C.n b).flatten)⁻¹ * C.cls ut) * C.cls Rt := by
          rw [← e2]; group

def IH10I (C : RankCtx α) : Prop :=
  ∀ A D, A ∈ C.Can → D ∈ C.Can → ∃ x A' F₁ F₂ F₃ D', C.Tri F₁ F₂ F₃ ∧ A = A' ++ F₁ ++ x ∧
    D = winv C.inv x ++ F₂ ++ D' ∧ C.can (A ++ D) = A' ++ F₃ ++ D'

theorem lemma_4_76_1_full (hC : C.Axioms) {A B L u X a v D : List α}
    (t : TurnData C A B L u X a v) {x A' F₁ F₃ D' : List α}
    (hA' : A = A' ++ F₁ ++ x) (hcan : C.can (A ++ D) = A' ++ F₃ ++ D')
    (hlong : L.length + (C.τ + 1) * a.length ≤ A'.length)
    (hu : (C.τ + 1) * a.length ≤ u.length) :
    ∃ Lt ut Rt b w, TurnG C (C.can (A ++ D)) (C.can (B ++ D)) Lt ut Rt b w ∧
      b.length = a.length ∧ (C.τ + 1) * a.length ≤ ut.length := by
  set u₁ := u.take ((C.τ + 1) * a.length) with hu₁
  have hu₁l : u₁.length = (C.τ + 1) * a.length := by
    rw [hu₁, List.length_take]; omega
  have hu₁p : u₁ <+: u := List.take_prefix _ _
  have hp1 : L ++ u₁ <+: A := by
    rw [t.hA, List.append_assoc]
    exact (List.prefix_append_right_inj L).mpr (hu₁p.trans (List.prefix_append _ _))
  have hp2 : A' <+: A := by rw [hA', List.append_assoc]; exact List.prefix_append _ _
  have hp3 : L ++ u₁ <+: A' :=
    List.prefix_of_prefix_length_le hp1 hp2 (by rw [List.length_append]; omega)
  obtain ⟨m, hm⟩ := hp3
  have hZ0 : C.can (A ++ D) = L ++ u₁ ++ (m ++ F₃ ++ D') := by
    rw [hcan, ← hm]; simp [List.append_assoc]
  have hfa : FracPower a u₁ := frac_sub (IsCompl.fracPower t.compl) hu₁p.isInfix
  have hfr : C.IsFrac u₁ := ⟨a, t.root, hfa⟩
  obtain ⟨Lt, x', y', Rt, hL, hR, hM⟩ := C.exists_maxOcc hfr L (m ++ F₃ ++ D')
  have hZ : C.can (A ++ D) = Lt ++ (x' ++ u₁ ++ y') ++ Rt := by
    rw [hZ0, hL, hR]; simp [List.append_assoc]
  obtain ⟨b, w, tG, hb⟩ := lemma_4_76_1G hC t hZ hM rfl hL hu₁p (by omega)
  refine ⟨Lt, x' ++ u₁ ++ y', Rt, b, w, tG, hb, ?_⟩
  simp only [List.length_append]
  omega

def Lem424M (C : RankCtx α) : Prop :=
  ∀ b ∈ C.Root, ∀ (a₂ a₃ Q₀ L R Z Z₂ : List α) (M K : ℕ),
    a₂ <:+ b → a₂.length < b.length → a₃ <:+ b → a₃.length < b.length →
    L ++ (a₂ ++ (List.replicate M b).flatten) ++ Z ∈ C.Can →
    C.MaxOcc L (a₂ ++ (List.replicate M b).flatten) Z →
    Z₂ ++ winv C.inv (a₃ ++ (List.replicate K b).flatten) ++ R ∈ C.Can →
    a₃ ++ (List.replicate K b).flatten = Q₀ ++ (a₂ ++ (List.replicate M b).flatten) →
    2 * (C.τ * b.length) ≤ a₂.length + M * b.length → C.τ * b.length ≤ Q₀.length →
    ∃ L' D₁ D₂ D₃ w₀, C.Tri D₁ D₂ D₃ ∧ L = L' ++ D₁ ∧ D₂ ++ w₀ = winv C.inv Q₀ ∧
      C.can (L ++ (a₂ ++ (List.replicate M b).flatten) ++
        winv C.inv (a₃ ++ (List.replicate K b).flatten) ++ R) = L' ++ D₃ ++ w₀ ++ R

theorem cancel_split (hC : C.Axioms) {L u X a A' F₁ F₂ F₃ x D' D : List α}
    (ha : a ∈ C.Root) (hfu : FracPower a u) (tri : C.Tri F₁ F₂ F₃)
    (hA : L ++ u ++ X = A' ++ F₁ ++ x) (hDx : D = winv C.inv x ++ F₂ ++ D')
    (hshort : A'.length < L.length + (C.τ + 1) * a.length)
    (hu : (C.τ + 1 + C.S) * a.length ≤ u.length) :
    ∃ u₀ c R, u = u₀ ++ c ∧ D = winv C.inv X ++ winv C.inv c ++ R ∧
      u₀.length < (C.τ + 1 + C.S) * a.length := by
  have e1 : (C.τ + 1 + C.S) * a.length = (C.τ + 1) * a.length + C.S * a.length := by ring
  have hp : A'.length + F₁.length < L.length + (C.τ + 1 + C.S) * a.length := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hi⟩ : ∃ i, i = L.length + (C.τ + 1) * a.length := ⟨_, rfl⟩
    have hAl : (L ++ u ++ X).length = L.length + u.length + X.length := by
      simp only [List.length_append]
    have hyF : sub (L ++ u ++ X) i (C.S * a.length) <:+: F₁ :=
      S47d.sub_infix_block hA (by omega) (by omega)
    have hyu : sub (L ++ u ++ X) i (C.S * a.length) <:+: u :=
      S47d.sub_infix_block rfl (by omega) (by omega)
    have hyl : (sub (L ++ u ++ X) i (C.S * a.length)).length = C.S * a.length :=
      S47d.sub_length' (by omega)
    have := hC.runs ⟨F₁, F₂, F₃, tri, Or.inl rfl⟩ ha (frac_sub hfu hyu) hyF
    omega
  rcases List.append_eq_append_iff.mp (show (A' ++ F₁) ++ x = L ++ (u ++ X) by
      rw [← hA, List.append_assoc]) with ⟨a', hL, hx⟩ | ⟨c', hAF, hux⟩
  ·
    refine ⟨[], u, winv C.inv a' ++ F₂ ++ D', by simp, ?_, ?_⟩
    · rw [hDx, hx, winv_append, winv_append]
      simp [List.append_assoc]
    · simp only [List.length_nil]
      have : 0 < (C.τ + 1 + C.S) * a.length :=
        Nat.mul_pos (by omega) (root_pos hC ha)
      omega
  · have hc'l : A'.length + F₁.length = L.length + c'.length := by
      have := congrArg List.length hAF
      simp only [List.length_append] at this
      omega
    rcases List.append_eq_append_iff.mp hux with ⟨a'', hc', -⟩ | ⟨c'', hu', hx⟩
    · have := congrArg List.length hc'
      simp only [List.length_append] at this
      omega
    · refine ⟨c', c'', F₂ ++ D', hu', ?_, by omega⟩
      rw [hDx, hx, winv_append]
      simp [List.append_assoc]

theorem lemma_4_76_2 (hC : C.Axioms) (h424 : Lem424M C)
    {A B L u X a v D : List α} (t : TurnData C A B L u X a v) (hD : D ∈ C.Can)
    {x A' F₁ F₂ F₃ D' : List α} (tri : C.Tri F₁ F₂ F₃) (hA' : A = A' ++ F₁ ++ x)
    (hDx : D = winv C.inv x ++ F₂ ++ D')
    (hshort : A'.length < L.length + (C.τ + 1) * a.length)
    (hu : (2 * C.τ + 2 + C.S) * a.length ≤ u.length)
    (hn : 2 * C.τ + 2 + 2 * C.S ≤ C.n) :
    ∃ P ŵ Q c w, TurnG C (C.can (B ++ D)) (C.can (A ++ D)) P ŵ Q c w ∧ c.length = a.length ∧
      C.n * a.length < ŵ.length + (C.τ + 1 + 2 * C.S) * a.length := by
  have ha := t.root
  have hal := root_pos hC ha
  have hv : C.IsCompl a u v := t.compl
  have hfu : FracPower a u := IsCompl.fracPower hv
  have hlen := hv.length
  have hAc : L ++ u ++ X ∈ C.Can := t.hA ▸ t.can
  have eu : (2 * C.τ + 2 + C.S) * a.length =
      (C.τ + 1 + C.S) * a.length + (C.τ + 1) * a.length := by ring
  have e1 : (C.τ + 1) * a.length = C.τ * a.length + a.length := by ring
  obtain ⟨u₀, c, R, huc, hDR, hu₀⟩ :=
    cancel_split hC ha hfu tri (t.hA.symm.trans hA') hDx hshort (by omega)
  have hcl : c.length + u₀.length = u.length := by
    rw [huc, List.length_append]; omega
  obtain ⟨w₁, hw₁, hvw⟩ := hv
  have hw : C.IsCompl a u₀ (v ++ winv C.inv c) :=
    ⟨c ++ w₁, by rw [← List.append_assoc, ← huc, hw₁], by rw [hvw, winv_append]⟩
  have hwl := hw.length
  have hw₁l : u.length + w₁.length = C.n * a.length := by
    have := congrArg List.length hw₁
    rw [List.length_append, length_flatten_replicate] at this
    exact this
  set b := a.rotate u.length with hbdef
  have hb : b ∈ C.Root := hC.root_rotate a ha _
  have hbl : b.length = a.length := List.length_rotate _ _
  have hu0 : u <+: (List.replicate C.n a).flatten := ⟨w₁, hw₁⟩
  have hu_pre : u <+: (List.replicate (2 * C.n) a).flatten :=
    hu0.trans (TowerFull.pow_prefix_le (by omega))
  have hY := append_rotate_pow hal hu_pre (2 * C.n)
  have hsuf1 : c ++ w₁ ++ u <:+ u ++ (List.replicate (2 * C.n) b).flatten := by
    rw [hbdef, hY, two_mul, flatten_replicate_add]
    refine ⟨(List.replicate C.n a).flatten ++ u₀, ?_⟩
    rw [← hw₁, huc]
    simp [List.append_assoc]
  have hsuf2 : c ++ w₁ ++ u <:+ (List.replicate (2 * C.n) b).flatten := by
    refine List.suffix_of_suffix_length_le hsuf1 (List.suffix_append _ _) ?_
    simp only [List.length_append, length_flatten_replicate, hbl]
    have : u.length ≤ C.n * a.length := by omega
    have e2 : 2 * C.n * a.length = C.n * a.length + C.n * a.length := by ring
    omega
  obtain ⟨a₃, K, ha₃, ha₃l, hK⟩ := suffix_pow_decomp (by omega) _ _ hsuf2
  obtain ⟨a₂, M, ha₂, ha₂l, hM⟩ :=
    suffix_pow_decomp (by omega) _ _ ((List.suffix_append (c ++ w₁) u).trans hsuf2)
  set e := winv C.inv b with hedef
  have he : e ∈ C.Root := hC.root_inv b hb
  have hel : e.length = a.length := by rw [hedef, winv_length, hbl]
  have hwinvK : winv C.inv (a₃ ++ (List.replicate K b).flatten) =
      (List.replicate K e).flatten ++ winv C.inv a₃ := by
    rw [winv_append, winv_pow]
  have hKl : a₃.length + K * a.length = c.length + w₁.length + u.length := by
    have := congrArg List.length hK
    simp only [List.length_append, length_flatten_replicate, hbl] at this
    omega
  have hτK : C.τ ≤ K := by
    have h1 : C.τ * a.length < K * a.length := by rw [hbl] at ha₃l; omega
    exact (Nat.lt_of_mul_lt_mul_right h1).le
  have hcsuf : winv C.inv c <:+ (List.replicate K e).flatten ++ winv C.inv a₃ := by
    rw [← hwinvK, ← hK, List.append_assoc, winv_append]
    exact List.suffix_append _ _
  have htg : (List.replicate C.τ e).flatten ++ winv C.inv a₃ <:+
      (List.replicate K e).flatten ++ winv C.inv a₃ := by
    refine ⟨(List.replicate (K - C.τ) e).flatten, ?_⟩
    rw [← List.append_assoc, ← flatten_replicate_add, Nat.sub_add_cancel hτK]
  have htg' : (List.replicate C.τ e).flatten ++ winv C.inv a₃ <:+ winv C.inv c := by
    refine List.suffix_of_suffix_length_le htg hcsuf ?_
    simp only [List.length_append, length_flatten_replicate, winv_length, hel]
    rw [hbl] at ha₃l
    omega
  obtain ⟨c'', hc''⟩ := htg'
  have hD2 : (winv C.inv X ++ c'') ++ (List.replicate C.τ e).flatten ++
      (winv C.inv a₃ ++ R) ∈ C.Can := by
    rw [hDR, ← hc''] at hD
    simpa [List.append_assoc] using hD
  have hD3 := hC.ih_11 e he _ _ _ _ K hτK hD2 hD2
  have hZ2 : (winv C.inv X ++ c'') ++ winv C.inv (a₃ ++ (List.replicate K b).flatten) ++ R ∈
      C.Can := by
    rw [hwinvK]
    simpa [List.append_assoc] using hD3
  have e5 : (2 * C.τ + 2 + C.S) * a.length = 2 * (C.τ * a.length) + 2 * a.length +
      C.S * a.length := by ring
  have hMl : a₂.length + M * a.length = u.length := by
    have := congrArg List.length hM
    simp only [List.length_append, length_flatten_replicate, hbl] at this
    omega
  obtain ⟨L', D₁, D₂, D₃, w₀, triD, hLL, hD₂w, hcanM⟩ :=
    h424 b hb a₂ a₃ (c ++ w₁) L R X (winv C.inv X ++ c'') M K ha₂ ha₂l ha₃ ha₃l
      (by rw [← hM]; exact hAc) (by rw [← hM]; exact t.max) hZ2
      (by rw [← hM, hK])
      (by rw [hbl]; omega)
      (by rw [hbl, List.length_append]; omega)
  have hD₂w' : D₂ ++ w₀ = v ++ winv C.inv c := by rw [hD₂w, winv_append, hvw]
  have hBD : C.can (B ++ D) = L' ++ D₃ ++ w₀ ++ R := by
    rw [← hcanM]
    apply hC.can_eq_of_cls
    rw [t.hB, hDR, ← hM, ← hK, hvw]
    simp only [hC.cls_append, hC.can_cls, winv_append, hC.cls_winv]
    group
  have hwb : v ++ winv C.inv c <+: (List.replicate C.n (winv C.inv a)).flatten :=
    ⟨winv C.inv u₀, hw.append_winv⟩
  have hwD : v ++ winv C.inv c = D₂ ++ w₀ ++ [] := by rw [List.append_nil, hD₂w']
  have hD₂v : D₂ <+: v ++ winv C.inv c := ⟨w₀, hD₂w'⟩
  have hD₂p : D₂ <+: (List.replicate C.n (winv C.inv a)).flatten := hD₂v.trans hwb
  have hD₂l : D₂.length < C.S * a.length := by
    have := hC.runs ⟨D₁, D₂, D₃, triD, Or.inr (Or.inl rfl)⟩ (hC.root_inv a ha)
      ⟨C.n, hD₂p.isInfix⟩ (List.infix_refl _)
    rwa [winv_length] at this
  have hw₀l : D₂.length + w₀.length + u₀.length = C.n * a.length := by
    have := congrArg List.length hD₂w'
    simp only [List.length_append] at this hwl
    omega
  have hn' : (2 * C.τ + 2 + 2 * C.S) * a.length ≤ C.n * a.length := Nat.mul_le_mul_right _ hn
  have e3 : (2 * C.τ + 2 + 2 * C.S) * a.length =
      (C.τ + 1 + C.S) * a.length + C.S * a.length + (C.τ + 1) * a.length := by ring
  have hw₀ : (C.τ + 1) * a.length ≤ w₀.length := by omega
  have hfw₀ : FracPower (winv C.inv a) w₀ :=
    ⟨C.n, (show w₀ <:+: v ++ winv C.inv c from ⟨D₂, [], by rw [List.append_nil, hD₂w']⟩).trans
      hwb.isInfix⟩
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  obtain ⟨P, x', y', Q, hP, hQ, hMx⟩ := C.exists_maxOcc ⟨_, hc₀, hfw₀⟩ (L' ++ D₃) R
  have hBD' : C.can (B ++ D) = P ++ (x' ++ w₀ ++ y') ++ Q := by
    rw [hBD, hP, hQ]; simp [List.append_assoc]
  obtain ⟨bh, hbh, hfbh⟩ := hMx.1
  have hbhl : bh.length = a.length := by
    rw [hC.root_length_eq hc₀ hbh hfw₀ (frac_sub hfbh ⟨x', y', rfl⟩) (by rw [hc₀l]; exact hw₀),
      hc₀l]
  obtain ⟨c₁, hc₁, hc₁l, ŵ, hŵ⟩ := exists_complG hC hbh hfbh
  have hfrx : C.IsFrac (x' ++ w₀) := isFrac_infix hMx.1 ⟨[], y', by simp⟩
  obtain ⟨t₀, ht₀⟩ := prolong_left' hC ha hwb hwD hw₀ hfrx
  have hm := (hC.root_primitive _ hc₀).length_pos
  have hpre : t₀ ++ (x' ++ w₀) <+:
      (List.replicate (x'.length + C.n) (winv C.inv a)).flatten := by
    refine ⟨winv C.inv u₀, ?_⟩
    have e : t₀ ++ (x' ++ w₀) ++ winv C.inv u₀ = (t₀ ++ x') ++ (w₀ ++ winv C.inv u₀) := by
      simp [List.append_assoc]
    rw [e, ht₀, flatten_replicate_add, ← hw.append_winv, ← hD₂w']
    simp [List.append_assoc]
  obtain ⟨r, hr⟩ := prefix_rotate hm hpre
  obtain ⟨M', s, hs⟩ := compl_prefix hŵ
  have hroot : c₁ = (winv C.inv a).rotate t₀.length :=
    prefix_root_eq (p := x' ++ w₀) (r := r) (r' := y' ++ s) hr
      (by rw [← hs]; simp [List.append_assoc])
      (by rw [List.length_rotate, hc₁l, hbhl, hc₀l])
      (by rw [List.length_rotate, hc₀l, List.length_append]; omega)
  have hcls := cls_complG hC hŵ
  rw [hroot] at hcls
  have hinv : C.cls (P ++ ŵ ++ Q) = C.cls (L ++ u₀ ++ R) := by
    refine cls_inverse hC ha hw hwD (Lhs := L' ++ D₃) (Rhs := R) ?_ ?_ hP hQ ht₀ hcls
    · rw [hC.cls_append, hLL, hC.cls_append, ← hC.tri_cls _ _ _ triD]
      group
    · rw [hC.cls_nil, one_mul]
  have hAD : C.cls (L ++ u₀ ++ R) = C.cls (A ++ D) := by
    rw [t.hA, huc, hDR]
    simp only [hC.cls_append, hC.cls_winv]
    group
  refine ⟨P, x' ++ w₀ ++ y', Q, c₁, ŵ, ⟨hBD', hC.can_mem _, hMx, hc₁, hŵ,
    (hC.can_eq_of_cls _ _ (hinv.trans hAD)).symm⟩, by rw [hc₁l, hbhl], ?_⟩
  have e4 : (C.τ + 1 + 2 * C.S) * a.length = (C.τ + 1 + C.S) * a.length + C.S * a.length := by
    ring
  simp only [List.length_append]
  omega

theorem lemma_4_76 (hC : C.Axioms) (hMid : IH10I C) (h424 : Lem424M C)
    {A B L u X a v D : List α} (t : TurnData C A B L u X a v) (hD : D ∈ C.Can)
    (hu : (2 * C.τ + 2 + C.S) * a.length ≤ u.length) (hn : 2 * C.τ + 2 + 2 * C.S ≤ C.n) :
    (∃ Lt ut Rt b w, TurnG C (C.can (A ++ D)) (C.can (B ++ D)) Lt ut Rt b w ∧
      b.length = a.length ∧ (C.τ + 1) * a.length ≤ ut.length) ∨
    (∃ P ŵ Q c w, TurnG C (C.can (B ++ D)) (C.can (A ++ D)) P ŵ Q c w ∧ c.length = a.length ∧
      C.n * a.length < ŵ.length + (C.τ + 1 + 2 * C.S) * a.length) := by
  obtain ⟨x, A', F₁, F₂, F₃, D', tri, hA', hDx, hcan⟩ := hMid A D t.can hD
  by_cases hlong : L.length + (C.τ + 1) * a.length ≤ A'.length
  · left
    have e : (2 * C.τ + 2 + C.S) * a.length =
        (C.τ + 1) * a.length + (C.τ + 1 + C.S) * a.length := by ring
    exact lemma_4_76_1_full hC t hA' hcan hlong (by omega)
  · right
    exact lemma_4_76_2 hC h424 t hD tri hA' hDx (by omega) hu hn

theorem lem476G (hC : C.Axioms) (hS : C.S ≤ C.τ) (hMid : IH10I C) (h424 : Lem424M C)
    (hn : 12 * C.τ + 6 ≤ C.n) {A B D : List α} {q : ℚ}
    (ht : ∃ L u R a v, TurnData C A B L u R a v ∧ u ≠ [] ∧ q = (u.length : ℚ) / a.length)
    (hq : (C.n : ℚ) / 2 - 3 * C.τ - 1 ≤ q) (hD : D ∈ C.Can) :
    (∃ q', (C.τ : ℚ) + 1 ≤ q' ∧ TurnGR C (C.can (A ++ D)) (C.can (B ++ D)) q') ∨
    (∃ q', (C.n : ℚ) - (3 * C.τ + 1) < q' ∧ TurnGR C (C.can (B ++ D)) (C.can (A ++ D)) q') := by
  obtain ⟨L, u, R, a, v, t, -, rfl⟩ := ht
  have hal := root_pos hC t.root
  have hpos : (0 : ℚ) < a.length := by exact_mod_cast hal
  have hq' : ((C.n : ℚ) / 2 - 3 * C.τ - 1) * a.length ≤ u.length := (le_div_iff₀ hpos).mp hq
  have hnq : (12 * (C.τ : ℚ) + 6) ≤ C.n := by exact_mod_cast hn
  have hSq : (C.S : ℚ) ≤ C.τ := by exact_mod_cast hS
  have hu : (2 * C.τ + 2 + C.S) * a.length ≤ u.length := by
    have h1 : ((2 * C.τ + 2 + C.S : ℕ) : ℚ) ≤ (C.n : ℚ) / 2 - 3 * C.τ - 1 := by
      push_cast; linarith
    have h2 : (((2 * C.τ + 2 + C.S) * a.length : ℕ) : ℚ) ≤ u.length := by
      push_cast
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      push_cast at this
      linarith
    exact_mod_cast h2
  rcases lemma_4_76 hC hMid h424 t hD hu (by omega) with
    ⟨Lt, ut, Rt, b, w, tG, hb, hl⟩ | ⟨P, ŵ, Q, c, w, tG, hc, hl⟩
  · left
    refine ⟨(ut.length : ℚ) / b.length, ?_, ⟨Lt, ut, Rt, b, w, tG, ?_, rfl⟩⟩
    · rw [hb, le_div_iff₀ hpos]
      exact_mod_cast hl
    · intro h
      rw [h, List.length_nil] at hl
      have : 0 < (C.τ + 1) * a.length := Nat.mul_pos (by omega) hal
      omega
  · right
    refine ⟨(ŵ.length : ℚ) / c.length, ?_, ⟨P, ŵ, Q, c, w, tG, ?_, rfl⟩⟩
    · rw [hc, lt_div_iff₀ hpos]
      have hSa : C.S * a.length ≤ C.τ * a.length := Nat.mul_le_mul_right _ hS
      have e : (C.τ + 1 + 2 * C.S) * a.length = C.τ * a.length + a.length +
          2 * (C.S * a.length) := by ring
      have h1 : C.n * a.length < ŵ.length + 3 * (C.τ * a.length) + a.length := by omega
      have h2 : ((C.n * a.length : ℕ) : ℚ) < ((ŵ.length + 3 * (C.τ * a.length) + a.length : ℕ) : ℚ) := by
        exact_mod_cast h1
      push_cast at h2
      nlinarith
    · intro h
      rw [h, List.length_nil] at hl
      have : (C.τ + 1 + 2 * C.S) * a.length ≤ C.n * a.length := Nat.mul_le_mul_right _ (by omega)
      omega

end S47i

namespace TowerFull

open S47 S47h S47i

variable {m n τ δ : ℕ} {R : ℕ∞}

theorem ih10I (T : TowerFull m n τ δ R) (r S : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) : IH10I (T.toTower.ctxS r S) := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  have hi : (i : ℕ∞) ≤ R := by simpa using hR
  intro A D hA hD
  obtain ⟨x, A', D₁, D₂, D₃, B', tri, h1, h2, h3⟩ :=
    T.toTower.ih10_ge hi (P := A) (W := []) (Q := D)
      (by rw [List.append_nil]; exact hA) (by exact hD)
  refine ⟨x, A', D₁, D₂, D₃, B', tri, h1, ?_, ?_⟩
  · rw [show winv (T.toTower.ctxS (i + 1) S).inv x = FreeGroup.invRev x from
      TowerGlue.winv_linv x]
    exact h2
  · show T.can i (A ++ D) = _
    simpa using h3

theorem lem424M_zero (T : TowerFull m n τ 0 R) (r S : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (h3 : T.toTower.IH3At r) :
    Lem424M (T.toTower.ctxS r S) := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  have hi : (i : ℕ∞) ≤ R := by simpa using hR
  have hS : T.toTower.SideFree i := T.toTower.sideFree_zero i h3
  have hw : ∀ X : Wd m, winv (T.toTower.ctxS (i + 1) S).inv X = FreeGroup.invRev X :=
    fun X => TowerGlue.winv_linv X
  intro b hb a₂ a₃ Q₀ L Rr Z Z₂ M K ha₂ ha₂l ha₃ ha₃l hA hmax hD heq h2τ hQ
  simp only [hw] at hD ⊢
  have hb' : (List.replicate n b).flatten ∈ T.Rel (i + 1) := hb
  have hD' : Z₂ ++ FreeGroup.invRev (a₃ ++ (List.replicate K b).flatten) ++ Rr ∈ T.Can i := hD
  have hW₁c := T.invRev_mem_can hi hD'
  have hW₁ : FreeGroup.invRev Rr ++ a₃ ++ (List.replicate K b).flatten <+:
      FreeGroup.invRev (Z₂ ++ FreeGroup.invRev (a₃ ++ (List.replicate K b).flatten) ++ Rr) := by
    rw [FreeGroup.invRev_append, FreeGroup.invRev_append, FreeGroup.invRev_invRev]
    exact ⟨FreeGroup.invRev Z₂, by simp [List.append_assoc]⟩
  have hW₂ : FreeGroup.invRev (FreeGroup.invRev L) ++ (a₂ ++ (List.replicate M b).flatten) ++ Z ∈
      T.Can i := by
    rw [FreeGroup.invRev_invRev]; exact hA
  have hmax' : (T.toTower.ctx (i + 1)).MaxOcc (FreeGroup.invRev (FreeGroup.invRev L))
      (a₂ ++ (List.replicate M b).flatten) Z := by
    rw [FreeGroup.invRev_invRev]; exact hmax
  have hlen := congrArg List.length heq
  simp only [List.length_append, length_flatten_replicate] at hlen
  have hQ' : τ * b.length ≤ Q₀.length := hQ
  have h2τ' : 2 * (τ * b.length) ≤ a₂.length + M * b.length := h2τ
  obtain ⟨P₀, L₁, D₁, D₂, D₃, R', w₀, tri, hP₀, hL₁, hR', hcan, hL₁w, -, -⟩ :=
    T.lemma_4_24 hi h3 hS (a := b) (a₂ := a₃) (a₃ := a₂) (L := FreeGroup.invRev Rr)
      (Z := Z) (M := K) (K := M) hb' ha₃ ha₂ ha₃l ha₂l hW₁ hW₁c hW₂
      hmax' (by omega) (by omega)
  have hPQ : P₀ = Q₀ := by
    rw [heq, List.append_assoc] at hP₀
    exact List.append_cancel_right hP₀
  have hPw : P₀ = w₀ ++ D₁ := by
    rw [hL₁w, List.append_assoc] at hL₁
    exact (List.append_cancel_left hL₁).symm
  have tri' := T.toTower.tri_invRev (by simpa using hi) tri
  refine ⟨FreeGroup.invRev R', FreeGroup.invRev D₂, FreeGroup.invRev D₁, FreeGroup.invRev D₃,
    FreeGroup.invRev w₀, tri', ?_, ?_, ?_⟩
  · rw [← FreeGroup.invRev_append, ← hR', FreeGroup.invRev_invRev]
  · rw [← FreeGroup.invRev_append, ← hPw, hPQ]
  · have h7 := T.ih7 i hi (FreeGroup.invRev (L ++ (a₂ ++ (List.replicate M b).flatten) ++
      FreeGroup.invRev (a₃ ++ (List.replicate K b).flatten) ++ Rr))
    rw [FreeGroup.invRev_invRev] at h7
    show T.can i _ = _
    rw [h7]
    have e : FreeGroup.invRev (L ++ (a₂ ++ (List.replicate M b).flatten) ++
        FreeGroup.invRev (a₃ ++ (List.replicate K b).flatten) ++ Rr) =
        FreeGroup.invRev Rr ++ a₃ ++ (List.replicate K b).flatten ++
          FreeGroup.invRev (a₂ ++ (List.replicate M b).flatten) ++ FreeGroup.invRev L := by
      simp only [FreeGroup.invRev_append, FreeGroup.invRev_invRev, List.append_assoc]
    rw [e, hcan, hL₁w]
    simp only [FreeGroup.invRev_append, FreeGroup.invRev_invRev, List.append_assoc]

end TowerFull

namespace S47i

open Classical S47 S47h RankCtx

variable {α : Type*} {C : RankCtx α}

theorem lem476GR (hC : C.Axioms) (hS : C.S ≤ C.τ) (hMid : IH10I C) (h424 : Lem424M C)
    (hn : 12 * C.τ + 6 ≤ C.n) {A B D : List α} {q : ℚ} (ht : TurnGR C A B q)
    (hqn : q < C.n) (hq : (C.n : ℚ) / 2 - 3 * C.τ - 1 ≤ q) (hD : D ∈ C.Can) :
    (∃ q', (C.τ : ℚ) + 1 ≤ q' ∧ TurnGR C (C.can (A ++ D)) (C.can (B ++ D)) q') ∨
    (∃ q', (C.n : ℚ) - (3 * C.τ + 1) < q' ∧ TurnGR C (C.can (B ++ D)) (C.can (A ++ D)) q') := by
  obtain ⟨L, u, R, a, v, t, hu, rfl⟩ := ht
  have hal := root_pos hC t.root
  have hpos : (0 : ℚ) < a.length := by exact_mod_cast hal
  have hv : C.IsCompl a u v := by
    rcases t.compl with h | h
    · exact h
    · exfalso
      have h1 : (u.length : ℚ) < C.n * a.length := (div_lt_iff₀ hpos).mp hqn
      have h2 : u.length < C.n * a.length := by exact_mod_cast h1
      have := h.length
      omega
  exact lem476G hC hS hMid h424 hn ⟨L, u, R, a, v, ⟨t.hA, t.can, t.max, t.root, hv, t.hB⟩, hu, rfl⟩
    hq hD

end S47i

end BurnsideOdd
