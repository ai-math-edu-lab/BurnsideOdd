import BurnsideOdd.Section71i

namespace BurnsideOdd

namespace Blk

open RankCtx

variable {α : Type*}

def RootSep (C : RankCtx α) : Prop :=
  ∀ b ∈ C.Root, ∀ c ∈ C.Root, ∀ w, FracPower c w → (List.replicate C.τ b).flatten <:+: w →
    (∃ k, b = c.rotate k) ∨ (c.length < C.τ * b.length ∧ C.τ * b.length < 2 * c.length)

theorem frac_prefix_rotate {c x : List α} (hc : 0 < c.length) (hx : FracPower c x) :
    ∃ ρ, x <+: (List.replicate x.length (c.rotate ρ)).flatten := by
  obtain ⟨ρ, hρ⟩ := hx.letters
  refine ⟨ρ, prefix_pow_of_letters (by rw [List.length_rotate]; exact hc) (fun i hi => ?_)⟩
  rw [hρ i hi, BurnsideOdd.pw_rotate hc]

theorem rootSep_of {C : RankCtx α} (hτ : 2 ≤ C.τ)
    (hpos : ∀ a ∈ C.Root, 0 < a.length)
    (hrot : ∀ a ∈ C.Root, ∀ k, a.rotate k ∈ C.Root)
    (h46 : ∀ x ∈ C.Root, ∀ y ∈ C.Root, ¬ ((List.replicate C.τ x).flatten <:+: y))
    (hcp : ∀ x ∈ C.Root, ∀ y ∈ C.Root, x ≠ y → x.length ≤ y.length → ∀ (c : List α) (N M : ℕ),
      c <+: (List.replicate N x).flatten → c <+: (List.replicate M y).flatten →
      c.length < 2 * y.length ∧ c.length < (C.τ + 1) * x.length) :
    RootSep C := by
  intro b hb c hc w hw hbw
  have hbl := hpos b hb
  have hcl := hpos c hc
  obtain ⟨x, hx⟩ : ∃ x, x = (List.replicate C.τ b).flatten := ⟨_, rfl⟩
  rw [← hx] at hbw
  have hxl : x.length = C.τ * b.length := by rw [hx]; exact length_flatten_replicate _ _
  have h2b : 2 * b.length ≤ C.τ * b.length := Nat.mul_le_mul_right _ hτ
  have hfx : FracPower c x := by
    obtain ⟨N, hN⟩ := hw
    exact ⟨N, hbw.trans hN⟩
  obtain ⟨ρ, hρ⟩ := frac_prefix_rotate hcl hfx
  have hc' : c.rotate ρ ∈ C.Root := hrot c hc ρ
  have hc'l : (c.rotate ρ).length = c.length := List.length_rotate _ _
  have hxb : x <+: (List.replicate C.τ b).flatten := by rw [hx]
  by_cases hbc : b = c.rotate ρ
  · exact Or.inl ⟨ρ, hbc⟩
  · right
    rcases Nat.lt_or_ge c.length b.length with hlt | hge
    ·
      exfalso
      have h := hcp (c.rotate ρ) hc' b hb (Ne.symm hbc) (by rw [hc'l]; omega) x _ _ hρ hxb
      have : 2 * b.length ≤ C.τ * b.length := Nat.mul_le_mul_right _ hτ
      have := h.1
      omega
    · have h := hcp b hb (c.rotate ρ) hc' hbc (by rw [hc'l]; exact hge) x _ _ hxb hρ
      rw [hc'l] at h
      refine ⟨?_, by omega⟩
      by_contra hle
      have hle' : x.length ≤ (c.rotate ρ).length := by omega
      have hpre : x <+: c.rotate ρ := by
        have h1 : c.rotate ρ <+: (List.replicate x.length (c.rotate ρ)).flatten := by
          rcases Nat.eq_zero_or_pos x.length with h0 | h0
          · rw [h0] at hle'
            omega
          · obtain ⟨e, he⟩ : ∃ e, x.length = 1 + e := ⟨x.length - 1, by omega⟩
            rw [he, flatten_replicate_add]
            simp
        exact List.prefix_of_prefix_length_le hρ h1 hle'
      rw [hx] at hpre
      exact h46 b hb (c.rotate ρ) hc' hpre.isInfix

theorem rootSep_of_axioms {C : RankCtx α} (hC : C.Axioms) (hτ : 2 ≤ C.τ) : RootSep C :=
  rootSep_of hτ (fun a ha => (hC.root_primitive a ha).length_pos) hC.root_rotate hC.cor_4_6
    (fun _ hx _ hy hne hle _ _ _ hcx hcy => hC.common_prefix_roots hx hy hne hle hcx hcy)

section Prolong

variable {C : RankCtx α} {a L u R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem pow_not_in_side (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {D d : List α} (hD : C.Side D)
    (hd : d ∈ C.Root) (h : (List.replicate C.τ d).flatten <:+: D) : False := by
  have hp : (List.replicate C.S d).flatten <+: (List.replicate C.τ d).flatten := by
    obtain ⟨e, he⟩ : ∃ e, C.τ = C.S + e := ⟨C.τ - C.S, by omega⟩
    rw [he, flatten_replicate_add]
    exact List.prefix_append _ _
  exact hC.side_runs D hD d hd (hp.isInfix.trans h)

theorem side_of_left (hC : C.Axioms) (ha : a ∈ C.Root) (hA : L ++ u ++ R ∈ C.Can)
    (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v) (h1 : C.τ * a.length ≤ u.length)
    (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') {x : List α} {N : ℕ}
    (hx1 : x <:+ L' ++ D₃)
    (hx2 : x <:+ (List.replicate N (winv C.inv a)).flatten ++ D₂) :
    ∃ D, C.Side D ∧ x <:+: D := by
  have hmaxlen := hC.lemma_4_35_left a ha L u R v hA hmax hv h1 h2 L' D₁ D₂ D₃ v' E₁ E₂ E₃ R'
    T x N hx1 hx2
  rcases Nat.lt_or_ge D₃.length x.length with hgt | hle
  · have hle2 : x.length ≤ D₂.length := by
      rcases le_total D₂.length D₃.length with h | h
      · rw [max_eq_right h] at hmaxlen
        omega
      · rw [max_eq_left h] at hmaxlen
        exact hmaxlen
    exact ⟨D₂, T.side_D₂,
      (List.suffix_of_suffix_length_le hx2 (List.suffix_append _ D₂) hle2).isInfix⟩
  · exact ⟨D₃, T.side_D₃,
      (List.suffix_of_suffix_length_le hx1 (List.suffix_append L' D₃) hle).isInfix⟩

theorem side_of_right (hC : C.Axioms) (ha : a ∈ C.Root) (hA : L ++ u ++ R ∈ C.Can)
    (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v) (h1 : C.τ * a.length ≤ u.length)
    (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') {y : List α} {N : ℕ}
    (hy1 : y <+: E₃ ++ R')
    (hy2 : y <+: E₁ ++ winv C.inv u ++ (List.replicate N (winv C.inv a)).flatten) :
    ∃ D, C.Side D ∧ y <:+: D := by
  have hmaxlen := hC.lemma_4_35_right a ha L u R v hA hmax hv h1 h2 L' D₁ D₂ D₃ v' E₁ E₂ E₃ R'
    T y N hy1 hy2
  rcases Nat.lt_or_ge E₃.length y.length with hgt | hle
  · have hle2 : y.length ≤ E₁.length := by
      rcases le_total E₁.length E₃.length with h | h
      · rw [max_eq_right h] at hmaxlen
        omega
      · rw [max_eq_left h] at hmaxlen
        exact hmaxlen
    have hE : E₁ <+: E₁ ++ winv C.inv u ++ (List.replicate N (winv C.inv a)).flatten :=
      ⟨winv C.inv u ++ (List.replicate N (winv C.inv a)).flatten, by simp [List.append_assoc]⟩
    exact ⟨E₁, T.side_E₁, (List.prefix_of_prefix_length_le hy2 hE hle2).isInfix⟩
  · exact ⟨E₃, T.side_E₃,
      (List.prefix_of_prefix_length_le hy1 (List.prefix_append E₃ R') hle).isInfix⟩

theorem prolong_left_side (hC : C.Axioms) (ha : a ∈ C.Root) (hA : L ++ u ++ R ∈ C.Can)
    (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v) (h1 : C.τ * a.length ≤ u.length)
    (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {x : List α}
    (hx1 : x <:+ L' ++ D₃) (hfr : C.IsFrac (x ++ v')) :
    ∃ D, C.Side D ∧ x <:+: D := by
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
  exact side_of_left hC ha hA hmax hv h1 h2 T hx1 hx2

theorem prolong_right_side (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {y : List α}
    (hy1 : y <+: E₃ ++ R') (hfr : C.IsFrac (v' ++ y)) :
    ∃ D, C.Side D ∧ y <:+: D := by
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
  exact side_of_right hC ha hA hmax hv h1 h2 T hy1 hy2

end Prolong

section HatTau

variable {C : RankCtx α}

theorem hat_local_right_tau (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {d Z₁ Z₂ M₀ N u L b : List α}
    (hd : d ∈ C.Root) (hsep : C.Sep N)
    (hA : L ++ u ++ ((N ++ M₀) ++ (List.replicate C.τ d).flatten ++ Z₁) ∈ C.Can)
    (hmax : C.MaxOcc L u ((N ++ M₀) ++ (List.replicate C.τ d).flatten ++ Z₁))
    (hb : b ∈ C.Root) (hfb : FracPower b u) (h1 : (C.τ + 1) * b.length ≤ u.length)
    (h2 : u.length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    {P₁ w₁ S₁ P₂ w₂ S₂ : List α}
    (H₁ : C.HatOcc L u ((N ++ M₀) ++ (List.replicate C.τ d).flatten ++ Z₁) P₁ w₁ S₁)
    (H₂ : C.HatOcc L u ((N ++ M₀) ++ (List.replicate C.τ d).flatten ++ Z₂) P₂ w₂ S₂) :
    w₂ = w₁ := by
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, y₁, ha, hv, T, hLh, hRh, hweq, hMw⟩ :=
    H₁
  obtain ⟨aq, vq, Lq, G₁, G₂, G₃, vq', K₁, K₂, K₃, Rq', xq, yq, haq, hvq, Tq, hLq, hRq, hwqeq,
    hMq⟩ := H₂
  have hbl := (hC.root_primitive b hb).length_pos
  have hτ1 := hC.tau_pos hb
  have e1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  have e3 : (2 * C.S + C.τ + 1) * b.length =
      2 * (C.S * b.length) + C.τ * b.length + b.length := by ring
  have e5 : (C.S + (C.τ + 1)) * b.length = C.S * b.length + (C.τ + 1) * b.length := by ring
  have hTm : b.length ≤ C.τ * b.length := Nat.le_mul_of_pos_left _ hτ1
  have hal : a.length = b.length := hC.root_length_eq hb ha hfb (IsCompl.fracPower hv) h1
  have haql : aq.length = b.length := hC.root_length_eq hb haq hfb (IsCompl.fracPower hvq) h1
  have haq_eq : aq = a := by
    obtain ⟨w₀, hw₀, -⟩ := hv
    obtain ⟨wq₀, hwq₀, -⟩ := hvq
    exact prefix_root_eq (p := u) (r := w₀) (r' := wq₀) hw₀ hwq₀ (by rw [haql, hal])
      (by rw [hal]; omega)
  rw [haq_eq] at hvq
  have hvv : vq = v := by
    obtain ⟨w₀, hw₀, hv₀⟩ := hv
    obtain ⟨wq₀, hwq₀, hvq₀⟩ := hvq
    have e : wq₀ = w₀ := List.append_cancel_left (hwq₀.trans hw₀.symm)
    rw [hvq₀, hv₀, e]
  rw [hvv] at Tq
  have hlen := hv.length
  have hcost := hC.cost_remainder ha hv T
  obtain ⟨hcsD, hcsE, hcsL⟩ := hC.cost_sides ha hv T
  have hcostq := hC.cost_remainder ha hv Tq
  obtain ⟨hcsDq, hcsEq, hcsLq⟩ := hC.cost_sides ha hv Tq
  have hvl := T.length_v
  have hvlq := Tq.length_v
  rw [hal] at hlen hcost hcostq hcsD hcsE hcsDq hcsEq
  have hv'len : (C.τ + 1) * a.length ≤ v'.length := by
    rw [hal]
    omega
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hc₀pos : 0 < (winv C.inv a).length := by
    rw [hc₀l, hal]
    exact hbl
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have iD₂ : D₂ <:+: v := ⟨[], v' ++ E₁, by simp [T.hv]⟩
  have hD₂ : D₂.length < C.S * (winv C.inv a).length :=
    hC.runs T.side_D₂ hc₀ ⟨C.n, iD₂.trans hvb.isInfix⟩ ⟨[], [], by simp⟩
  obtain ⟨δ, ρ, hkhs, hδ⟩ := pow_split (m₁ := C.S) (m₂ := C.τ + 1) hc₀pos
    (show D₂ ++ v' ++ (E₁ ++ winv C.inv u) = (List.replicate C.n (winv C.inv a)).flatten by
      rw [← hv.append_winv, T.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hD₂) (by rw [hc₀l, hal]; omega)
  have iG₂ : G₂ <:+: v := ⟨[], vq' ++ K₁, by simp [Tq.hv]⟩
  have hG₂ : G₂.length < C.S * (winv C.inv a).length :=
    hC.runs Tq.side_D₂ hc₀ ⟨C.n, iG₂.trans hvb.isInfix⟩ ⟨[], [], by simp⟩
  obtain ⟨δq, ρq, hvqs, hδq⟩ := pow_split (m₁ := C.S) (m₂ := C.τ + 1) hc₀pos
    (show G₂ ++ vq' ++ (K₁ ++ winv C.inv u) = (List.replicate C.n (winv C.inv a)).flatten by
      rw [← hv.append_winv, Tq.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hG₂) (by rw [hc₀l, hal]; omega)
  have eR : ∀ Z : List α, (N ++ M₀) ++ (List.replicate C.τ d).flatten ++ Z =
      N ++ (M₀ ++ (List.replicate C.τ d).flatten ++ Z) := by
    intro Z
    simp [List.append_assoc]
  obtain ⟨ws, bw, hbw, hws, hwN, hwl⟩ := hsep
  have T' := T
  rw [eR] at T'
  obtain ⟨N₁, -, -, hR'⟩ := hC.isolated_right T' hbw hws hwN hwl
  have Tq' := Tq
  rw [eR] at Tq'
  obtain ⟨N₂, -, -, hRq'⟩ := hC.isolated_right Tq' hbw hws hwN hwl
  have hres₁ : C.can (L ++ v ++ ((N ++ M₀) ++ (List.replicate C.τ d).flatten ++ Z₁)) =
      (L' ++ D₃ ++ v' ++ E₃ ++ N₁ ++ M₀) ++ (List.replicate C.τ d).flatten ++ Z₁ := by
    rw [T.hres, hR']
    simp [List.append_assoc]
  have hres₂ : C.can (L ++ v ++ ((N ++ M₀) ++ (List.replicate C.τ d).flatten ++ Z₂)) =
      (Lq ++ G₃ ++ vq' ++ K₃ ++ N₂ ++ M₀) ++ (List.replicate C.τ d).flatten ++ Z₂ := by
    rw [Tq.hres, hRq']
    simp [List.append_assoc]
  have hW := hC.turn_local_right hd hres₁ hres₂
  have hyS : y₁ ++ S₁ =
      ((E₃ ++ N₁ ++ M₀) ++ (List.replicate C.τ d).flatten) ++ Z₁ := by
    rw [← hRh, hR']
    simp [List.append_assoc]
  have hfr : C.IsFrac (v' ++ y₁) := isFrac_infix hMw.1 ⟨x₁, [], by rw [hweq]; simp⟩
  obtain ⟨Dy, hDy, hyD⟩ := prolong_right_side hC ha hA hmax hv (by rw [hal]; omega)
    (by rw [hal]; omega) T hv'len ⟨S₁, hRh.symm⟩ hfr
  have hclaim : ∀ e, y₁ = ((E₃ ++ N₁ ++ M₀) ++ (List.replicate C.τ d).flatten) ++ e →
      False := by
    intro e he
    have i1 : (List.replicate C.τ d).flatten <:+: y₁ := ⟨E₃ ++ N₁ ++ M₀, e, by rw [he]⟩
    exact pow_not_in_side hC hSτ hDy hd (i1.trans hyD)
  obtain ⟨Bf, hBf, hS₁⟩ : ∃ Bf, Bf ≠ [] ∧ S₁ = Bf ++ Z₁ := by
    rcases List.append_eq_append_iff.mp hyS with ⟨a', hQ, hS⟩ | ⟨c', hy, -⟩
    · by_cases ha' : a' = []
      · rw [ha', List.append_nil] at hQ
        exact (hclaim [] (by rw [List.append_nil]; exact hQ.symm)).elim
      · exact ⟨a', ha', hS⟩
    · exact (hclaim c' hy).elim
  rw [hweq, hS₁] at hMw
  have hMA : C.MaxOcc P₁ (x₁ ++ v' ++ y₁) (Bf ++ Z₂) := hMw.change_right hBf
  have h6 : L' ++ D₃ ++ v' ++ E₃ ++ R' = P₁ ++ x₁ ++ v' ++ (y₁ ++ (Bf ++ Z₁)) := by
    have e : L' ++ D₃ ++ v' ++ E₃ ++ R' = (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
      simp [List.append_assoc]
    rw [e, hLh, hRh, hS₁]
  have h7 : ((L' ++ D₃ ++ v' ++ E₃ ++ N₁ ++ M₀) ++ (List.replicate C.τ d).flatten) ++ Z₁ =
      (P₁ ++ x₁ ++ v' ++ y₁ ++ Bf) ++ Z₁ := by
    have h := (hres₁.symm.trans T.hres).trans h6
    simpa [List.append_assoc] using h
  have h8 := List.append_cancel_right h7
  have hcomm : P₁ ++ (x₁ ++ v' ++ y₁) ++ (Bf ++ Z₂) =
      C.can (L ++ v ++ ((N ++ M₀) ++ (List.replicate C.τ d).flatten ++ Z₂)) := by
    rw [hres₂, ← hW]
    have hBase : ((L' ++ D₃ ++ v' ++ E₃ ++ N₁ ++ M₀) ++ (List.replicate C.τ d).flatten) ++
        Z₂ = (P₁ ++ x₁ ++ v' ++ y₁ ++ Bf) ++ Z₂ := by
      rw [h8]
    simpa [List.append_assoc] using hBase.symm
  have hMB : C.MaxOcc P₂ (xq ++ vq' ++ yq) S₂ := by
    rw [← hwqeq]
    exact hMq
  have hid := hC.hat_ident hc₀ T Tq hLh hkhs hδ hMA hLq hRq hvqs hδq hMB hcomm
  rw [hwqeq, hweq, hid]

theorem hat_local_left_tau (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {d Z₁ Z₂ M₀ N u R b : List α}
    (hd : d ∈ C.Root) (hsep : C.Sep N)
    (hA : (Z₁ ++ (List.replicate C.τ d).flatten ++ (M₀ ++ N)) ++ u ++ R ∈ C.Can)
    (hmax : C.MaxOcc (Z₁ ++ (List.replicate C.τ d).flatten ++ (M₀ ++ N)) u R)
    (hb : b ∈ C.Root) (hfb : FracPower b u) (h1 : (C.τ + 1) * b.length ≤ u.length)
    (h2 : u.length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    {P₁ w₁ S₁ P₂ w₂ S₂ : List α}
    (H₁ : C.HatOcc (Z₁ ++ (List.replicate C.τ d).flatten ++ (M₀ ++ N)) u R P₁ w₁ S₁)
    (H₂ : C.HatOcc (Z₂ ++ (List.replicate C.τ d).flatten ++ (M₀ ++ N)) u R P₂ w₂ S₂) :
    w₂ = w₁ := by
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, y₁, ha, hv, T, hLh, hRh, hweq, hMw⟩ :=
    H₁
  obtain ⟨aq, vq, Lq, G₁, G₂, G₃, vq', K₁, K₂, K₃, Rq', xq, yq, haq, hvq, Tq, hLq, hRq, hwqeq,
    hMq⟩ := H₂
  have hbl := (hC.root_primitive b hb).length_pos
  have hτ1 := hC.tau_pos hb
  have e1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  have e3 : (2 * C.S + C.τ + 1) * b.length =
      2 * (C.S * b.length) + C.τ * b.length + b.length := by ring
  have e5 : (C.S + (C.τ + 1)) * b.length = C.S * b.length + (C.τ + 1) * b.length := by ring
  have hTm : b.length ≤ C.τ * b.length := Nat.le_mul_of_pos_left _ hτ1
  have hal : a.length = b.length := hC.root_length_eq hb ha hfb (IsCompl.fracPower hv) h1
  have haql : aq.length = b.length := hC.root_length_eq hb haq hfb (IsCompl.fracPower hvq) h1
  have halpos : 0 < a.length := by
    rw [hal]
    exact hbl
  have haq_eq : aq = a := by
    obtain ⟨w₀, hw₀, -⟩ := hv
    obtain ⟨wq₀, hwq₀, -⟩ := hvq
    exact prefix_root_eq (p := u) (r := w₀) (r' := wq₀) hw₀ hwq₀ (by rw [haql, hal])
      (by rw [hal]; omega)
  rw [haq_eq] at hvq
  have hvv : vq = v := by
    obtain ⟨w₀, hw₀, hv₀⟩ := hv
    obtain ⟨wq₀, hwq₀, hvq₀⟩ := hvq
    have e : wq₀ = w₀ := List.append_cancel_left (hwq₀.trans hw₀.symm)
    rw [hvq₀, hv₀, e]
  rw [hvv] at Tq
  have hlen := hv.length
  have hcost := hC.cost_remainder ha hv T
  obtain ⟨hcsD, hcsE, hcsL⟩ := hC.cost_sides ha hv T
  have hcostq := hC.cost_remainder ha hv Tq
  obtain ⟨hcsDq, hcsEq, hcsLq⟩ := hC.cost_sides ha hv Tq
  have hvl := T.length_v
  have hvlq := Tq.length_v
  rw [hal] at hlen hcost hcostq hcsD hcsE hcsDq hcsEq
  have hv'len : (C.τ + 1) * a.length ≤ v'.length := by
    rw [hal]
    omega
  obtain ⟨w₀, hw₀, hrp⟩ := hv.rotate_pow halpos
  obtain ⟨c, hcdef⟩ : ∃ c, c = winv C.inv (a.rotate u.length) := ⟨_, rfl⟩
  rw [← hcdef] at hrp
  have hc : c ∈ C.Root := by
    rw [hcdef]
    exact hC.root_inv _ (hC.root_rotate a ha _)
  have hcl : c.length = b.length := by
    rw [hcdef, winv_length, List.length_rotate, hal]
  have hcpos : 0 < c.length := by
    rw [hcl]
    exact hbl
  have iE₁ : E₁ <:+: (List.replicate C.n c).flatten := by
    rw [← hrp]
    exact ⟨winv C.inv u ++ D₂ ++ v', [], by simp [T.hv, List.append_assoc]⟩
  have hE₁ : E₁.length < C.S * c.length :=
    hC.runs T.side_E₁ hc ⟨C.n, iE₁⟩ ⟨[], [], by simp⟩
  obtain ⟨ρ, δ, hkhs, hδ⟩ := pow_split_right (m₁ := C.S) (m₂ := C.τ + 1) hcpos
    (show (winv C.inv u ++ D₂) ++ v' ++ E₁ = (List.replicate C.n c).flatten by
      rw [← hrp, T.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hE₁) (by rw [hcl]; omega)
  have iK₁ : K₁ <:+: (List.replicate C.n c).flatten := by
    rw [← hrp]
    exact ⟨winv C.inv u ++ G₂ ++ vq', [], by simp [Tq.hv, List.append_assoc]⟩
  have hK₁ : K₁.length < C.S * c.length :=
    hC.runs Tq.side_E₁ hc ⟨C.n, iK₁⟩ ⟨[], [], by simp⟩
  obtain ⟨ρq, δq, hvqs, hδq⟩ := pow_split_right (m₁ := C.S) (m₂ := C.τ + 1) hcpos
    (show (winv C.inv u ++ G₂) ++ vq' ++ K₁ = (List.replicate C.n c).flatten by
      rw [← hrp, Tq.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hK₁) (by rw [hcl]; omega)
  have eL : ∀ Z : List α, Z ++ (List.replicate C.τ d).flatten ++ (M₀ ++ N) =
      (Z ++ (List.replicate C.τ d).flatten ++ M₀) ++ N := by
    intro Z
    simp [List.append_assoc]
  obtain ⟨ws, bw, hbw, hws, hwN, hwl⟩ := hsep
  have T' := T
  rw [eL] at T'
  obtain ⟨N₁, -, -, hL'⟩ := hC.isolated_left T' hbw hws hwN hwl
  have Tq' := Tq
  rw [eL] at Tq'
  obtain ⟨N₂, -, -, hLq'⟩ := hC.isolated_left Tq' hbw hws hwN hwl
  have hres₁ : C.can ((Z₁ ++ (List.replicate C.τ d).flatten ++ (M₀ ++ N)) ++ v ++ R) =
      Z₁ ++ (List.replicate C.τ d).flatten ++ (M₀ ++ N₁ ++ D₃ ++ v' ++ E₃ ++ R') := by
    rw [T.hres, hL']
    simp [List.append_assoc]
  have hres₂ : C.can ((Z₂ ++ (List.replicate C.τ d).flatten ++ (M₀ ++ N)) ++ v ++ R) =
      Z₂ ++ (List.replicate C.τ d).flatten ++ (M₀ ++ N₂ ++ G₃ ++ vq' ++ K₃ ++ Rq') := by
    rw [Tq.hres, hLq']
    simp [List.append_assoc]
  have hW := hC.turn_local_left hd hres₁ hres₂
  have hPx : P₁ ++ x₁ =
      Z₁ ++ ((List.replicate C.τ d).flatten ++ (M₀ ++ N₁ ++ D₃)) := by
    rw [← hLh, hL']
    simp [List.append_assoc]
  have hfr : C.IsFrac (x₁ ++ v') := isFrac_infix hMw.1 ⟨[], y₁, by rw [hweq]; simp⟩
  obtain ⟨Dx, hDx, hxD⟩ := prolong_left_side hC ha hA hmax hv (by rw [hal]; omega)
    (by rw [hal]; omega) T hv'len ⟨P₁, hLh.symm⟩ hfr
  have hclaim : ∀ e, x₁ = e ++ ((List.replicate C.τ d).flatten ++ (M₀ ++ N₁ ++ D₃)) →
      False := by
    intro e he
    have i1 : (List.replicate C.τ d).flatten <:+: x₁ :=
      ⟨e, M₀ ++ N₁ ++ D₃, by rw [he, List.append_assoc]⟩
    exact pow_not_in_side hC hSτ hDx hd (i1.trans hxD)
  obtain ⟨Bf, hBf, hP₁⟩ : ∃ Bf, Bf ≠ [] ∧ P₁ = Z₁ ++ Bf := by
    rcases List.append_eq_append_iff.mp hPx with ⟨a', -, hx⟩ | ⟨c', hP, hQ⟩
    · exact (hclaim a' hx).elim
    · by_cases hc' : c' = []
      · rw [hc', List.nil_append] at hQ
        exact (hclaim [] (by rw [List.nil_append]; exact hQ.symm)).elim
      · exact ⟨c', hc', hP⟩
  rw [hweq, hP₁] at hMw
  have hMA : C.MaxOcc (Z₂ ++ Bf) (x₁ ++ v' ++ y₁) S₁ := hMw.change_left hBf
  have h6 : L' ++ D₃ ++ v' ++ E₃ ++ R' = (Z₁ ++ Bf) ++ x₁ ++ v' ++ (y₁ ++ S₁) := by
    have e : L' ++ D₃ ++ v' ++ E₃ ++ R' = (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
      simp [List.append_assoc]
    rw [e, hLh, hRh, hP₁]
  have h7 : Z₁ ++ ((List.replicate C.τ d).flatten ++
      (M₀ ++ N₁ ++ D₃ ++ v' ++ E₃ ++ R')) = Z₁ ++ (Bf ++ x₁ ++ v' ++ (y₁ ++ S₁)) := by
    have h := (hres₁.symm.trans T.hres).trans h6
    simpa [List.append_assoc] using h
  have h8 := List.append_cancel_left h7
  have hcomm : (Z₂ ++ Bf) ++ (x₁ ++ v' ++ y₁) ++ S₁ =
      C.can ((Z₂ ++ (List.replicate C.τ d).flatten ++ (M₀ ++ N)) ++ v ++ R) := by
    rw [hres₂, ← hW]
    have hBase : Z₂ ++ ((List.replicate C.τ d).flatten ++
        (M₀ ++ N₁ ++ D₃ ++ v' ++ E₃ ++ R')) = Z₂ ++ (Bf ++ x₁ ++ v' ++ (y₁ ++ S₁)) := by
      rw [h8]
    simpa [List.append_assoc] using hBase.symm
  have hMB : C.MaxOcc P₂ (xq ++ vq' ++ yq) S₂ := by
    rw [← hwqeq]
    exact hMq
  have hid := hC.hat_ident_right hc T Tq hRh hkhs hδ hMA hLq hRq hvqs hδq hMB hcomm
  rw [hwqeq, hweq, hid]

end HatTau

end Blk

end BurnsideOdd
