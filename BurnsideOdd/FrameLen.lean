import BurnsideOdd.Frame

namespace BurnsideOdd

variable {α ι : Type*}

theorem frac_tail_getElem? {a A M B : List α} (h : FracPower a (A ++ M ++ B))
    (ha : 0 < a.length) (hM : a.length ≤ M.length) {j : ℕ} (hj : j < B.length) :
    B[j]? = M[(M.length + j) % a.length]? := by
  obtain ⟨r, hr⟩ := h.letters
  have hlen : (A ++ M ++ B).length = A.length + M.length + B.length := by
    simp only [List.length_append]
  have hm : (M.length + j) % a.length < a.length := Nat.mod_lt _ ha
  have e1 := hr (A.length + M.length + j) (by omega)
  have e2 := hr (A.length + (M.length + j) % a.length) (by omega)
  have l1 : (A ++ M ++ B)[A.length + M.length + j]? = B[j]? := by
    have hle : (A ++ M).length ≤ A.length + M.length + j := by
      simp only [List.length_append]
      omega
    rw [List.getElem?_append_right hle]
    congr 1
    simp only [List.length_append]
    omega
  have l2 : (A ++ M ++ B)[A.length + (M.length + j) % a.length]? =
      M[(M.length + j) % a.length]? := by
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  rw [← l1, ← l2, e1, e2]
  unfold pw
  congr 1
  have q1 : r + (A.length + M.length + j) = (r + A.length) + (M.length + j) := by omega
  have q2 : r + (A.length + (M.length + j) % a.length) =
      (r + A.length) + (M.length + j) % a.length := by omega
  rw [q1, q2, Nat.add_mod (r + A.length) (M.length + j),
    Nat.add_mod (r + A.length) ((M.length + j) % a.length), Nat.mod_mod]

theorem frac_tail_eq {a a' A A' M B B' : List α} (h : FracPower a (A ++ M ++ B))
    (h' : FracPower a' (A' ++ M ++ B')) (ha : 0 < a.length) (hl : a'.length = a.length)
    (hM : a.length ≤ M.length) (hB : B.length = B'.length) : B = B' := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < B.length
  · rw [frac_tail_getElem? h ha hM hj,
      frac_tail_getElem? h' (by omega) (by omega) (by omega), hl]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem FracPower.reverse {a u : List α} (h : FracPower a u) :
    FracPower a.reverse u.reverse := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have e : ((List.replicate n a).flatten).reverse = (List.replicate n a.reverse).flatten := by
    rw [List.reverse_flatten]
    simp
  rw [← e]
  exact List.reverse_infix.mpr hn

theorem frac_head_eq {a a' A A' M B B' : List α} (h : FracPower a (A ++ M ++ B))
    (h' : FracPower a' (A' ++ M ++ B')) (ha : 0 < a.length) (hl : a'.length = a.length)
    (hM : a.length ≤ M.length) (hA : A.length = A'.length) : A = A' := by
  have r1 : FracPower a.reverse (B.reverse ++ M.reverse ++ A.reverse) := by
    have := h.reverse
    simpa [List.reverse_append, List.append_assoc] using this
  have r2 : FracPower a'.reverse (B'.reverse ++ M.reverse ++ A'.reverse) := by
    have := h'.reverse
    simpa [List.reverse_append, List.append_assoc] using this
  have e := frac_tail_eq r1 r2 (by simpa using ha) (by simpa using hl) (by simpa using hM)
    (by simpa using hA)
  exact List.reverse_injective e

namespace RankCtx

variable {C : RankCtx α}

theorem Axioms.frac_anchor_eq (hC : C.Axioms) {c A B A' B' : List α} (hc : c ∈ C.Root)
    (h : C.IsFrac (A ++ (List.replicate (C.τ + 1) c).flatten ++ B))
    (h' : C.IsFrac (A' ++ (List.replicate (C.τ + 1) c).flatten ++ B'))
    (hA : A.length = A'.length)
    (hlen : (A ++ (List.replicate (C.τ + 1) c).flatten ++ B).length =
      (A' ++ (List.replicate (C.τ + 1) c).flatten ++ B').length) :
    A ++ (List.replicate (C.τ + 1) c).flatten ++ B =
      A' ++ (List.replicate (C.τ + 1) c).flatten ++ B' := by
  obtain ⟨r, hr, hfr⟩ := h
  obtain ⟨r', hr', hfr'⟩ := h'
  have hcl := (hC.root_primitive c hc).length_pos
  have hMc : FracPower c (List.replicate (C.τ + 1) c).flatten := ⟨C.τ + 1, List.infix_refl _⟩
  have hML : (List.replicate (C.τ + 1) c).flatten.length = (C.τ + 1) * c.length :=
    length_flatten_replicate _ _
  have hle : (C.τ + 1) * c.length ≤ (List.replicate (C.τ + 1) c).flatten.length := by
    rw [hML]
  have e1 : r.length = c.length := hC.root_length_eq hc hr hMc (fracPower_core hfr) hle
  have e2 : r'.length = c.length := hC.root_length_eq hc hr' hMc (fracPower_core hfr') hle
  have hrpos : 0 < r.length := by omega
  have hrM : r.length ≤ (List.replicate (C.τ + 1) c).flatten.length := by
    rw [hML, e1]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have eA : A = A' := frac_head_eq hfr hfr' hrpos (by omega) hrM hA
  have hB : B.length = B'.length := by
    simp only [List.length_append] at hlen
    omega
  have eB : B = B' := frac_tail_eq hfr hfr' hrpos (by omega) hrM hB
  rw [eA, eB]

end RankCtx

theorem TState.hat_pair_succ_word [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {i j : ι} (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup)
    (hij : succOf i s.labels = some j)
    {P x k y S b : List α} (h : s.Occ C i P x k y S b)
    (hμ : (x ++ k ++ y).length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    {a v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' P' x₁ w₁ S' : List α} (ha : a ∈ C.Root)
    (hv : C.IsCompl a (x ++ k ++ y) v) (T : C.Type2 P S v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hLh : L' ++ D₃ = P' ++ x₁) (hMw : C.MaxOcc P' (x₁ ++ v' ++ w₁) S')
    {Pq xq yq Sq bq : List α} (hq : (s.step C j).Occ C i Pq xq k yq Sq bq)
    (hμq : (xq ++ k ++ yq).length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    {aq vq Lq G₁ G₂ G₃ vq' K₁ K₂ K₃ Rq' Pq' xq₁ wq₁ Sq' : List α} (haq : aq ∈ C.Root)
    (hvq : C.IsCompl aq (xq ++ k ++ yq) vq)
    (Tq : C.Type2 Pq Sq vq Lq G₁ G₂ G₃ vq' K₁ K₂ K₃ Rq')
    (hLq : Lq ++ G₃ = Pq' ++ xq₁) (hMq : C.MaxOcc Pq' (xq₁ ++ vq' ++ wq₁) Sq') :
    (x₁ ++ v' ++ w₁).length = (xq₁ ++ vq' ++ wq₁).length →
      x₁ ++ v' ++ w₁ = xq₁ ++ vq' ++ wq₁ := by
  have hne : i ≠ j := succOf_ne s.labels hnd hij
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ h
  have hτ1 := hC.tau_pos hb
  have hbl := (hC.root_primitive b hb).length_pos
  have e1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ b.length
  have e4 : 2 * C.τ * b.length = 2 * (C.τ * b.length) := Nat.mul_assoc _ _ _
  have hTm : b.length ≤ C.τ * b.length := Nat.le_mul_of_pos_left _ hτ1
  have hu : (x ++ k ++ y).length = x.length + k.length + y.length := by
    simp only [List.length_append]
  have hal : a.length = b.length :=
    hC.root_length_eq hb ha hfb (RankCtx.IsCompl.fracPower hv) (by omega)
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hc₀pos : 0 < (winv C.inv a).length := by
    rw [hc₀l, hal]
    exact hbl
  obtain ⟨Pr, xr, yr, Sr, br, hor, -, -, -, hxr, -⟩ := TState.occ_step hC hS1 hSle hτS hne s hs h
  obtain ⟨-, hxq, -, -, -, -⟩ := TState.occ_unique hC hq hor
  obtain ⟨-, hPxq⟩ := occAux_step_pred s.tail [] s.head hnd hij h hq
  have hxl : xq.length = x.length := by
    rw [hxq]
    exact hxr (fun hp => predOf_succOf_ne s.labels none hnd (fun c hc => by simp at hc) hp hij)
  obtain ⟨hPq', hxq'⟩ := List.append_inj' hPxq hxl
  rw [hxq'] at hvq hμq
  rw [hPq'] at Tq
  have huq : (x ++ k ++ yq).length = x.length + k.length + yq.length := by
    simp only [List.length_append]
  have haql : aq.length = b.length :=
    hC.root_length_eq hb haq (RankCtx.fracPower_core hfb)
      (RankCtx.fracPower_core (RankCtx.IsCompl.fracPower hvq)) hkb
  have haq_eq : aq = a := by
    obtain ⟨w₀, hw₀, -⟩ := hv
    obtain ⟨wq₀, hwq₀, -⟩ := hvq
    exact prefix_root_eq (p := x ++ k) (r := y ++ w₀) (r' := yq ++ wq₀)
      (by rw [← hw₀]; simp [List.append_assoc]) (by rw [← hwq₀]; simp [List.append_assoc])
      (by rw [haql, hal]) (by rw [hal, List.length_append]; omega)
  rw [haq_eq] at hvq
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have iD₂ : D₂ <:+: v := ⟨[], v' ++ E₁, by simp [T.hv]⟩
  have hD₂ : D₂.length < C.S * (winv C.inv a).length :=
    hC.runs T.side_D₂ hc₀ ⟨C.n, iD₂.trans hvb.isInfix⟩ ⟨[], [], by simp⟩
  have hcost := hC.cost_remainder ha hv T
  obtain ⟨hcsD, hcsE, hcsL⟩ := hC.cost_sides ha hv T
  have hlen := hv.length
  have hvl := T.length_v
  rw [hal] at hcost hlen hcsD hcsE
  obtain ⟨δ, ρ, hv's, hδ⟩ := pow_split (m₁ := C.S) (m₂ := C.τ + 1) hc₀pos
    (show D₂ ++ v' ++ (E₁ ++ winv C.inv (x ++ k ++ y)) =
        (List.replicate C.n (winv C.inv a)).flatten by
      rw [← hv.append_winv, T.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hD₂) (by rw [hc₀l, hal]; omega)
  have hvqb : vq <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hvq.append_winv⟩
  have iG₂ : G₂ <:+: vq := ⟨[], vq' ++ K₁, by simp [Tq.hv]⟩
  have hG₂ : G₂.length < C.S * (winv C.inv a).length :=
    hC.runs Tq.side_D₂ hc₀ ⟨C.n, iG₂.trans hvqb.isInfix⟩ ⟨[], [], by simp⟩
  have hcostq := hC.cost_remainder ha hvq Tq
  obtain ⟨hcsDq, hcsEq, hcsLq⟩ := hC.cost_sides ha hvq Tq
  have hlenq := hvq.length
  have hvlq := Tq.length_v
  rw [hal] at hcostq hlenq hcsDq hcsEq
  obtain ⟨δq, ρq, hvqs, hδq⟩ := pow_split (m₁ := C.S) (m₂ := C.τ + 1) hc₀pos
    (show G₂ ++ vq' ++ (K₁ ++ winv C.inv (x ++ k ++ yq)) =
        (List.replicate C.n (winv C.inv a)).flatten by
      rw [← hvq.append_winv, Tq.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hG₂) (by rw [hc₀l, hal]; omega)
  obtain ⟨-, hl⟩ := hC.hat_anchor_left hc₀ T Tq hLh hv's hδ hMw hLq hvqs hδq hMq
  intro hlen
  have l1 := congrArg List.length hδ
  have l2 := congrArg List.length hδq
  simp only [List.length_append] at l1 l2
  have f1 : x₁ ++ v' ++ w₁ =
      (x₁ ++ δ) ++ (List.replicate (C.τ + 1) (winv C.inv a)).flatten ++ (ρ ++ w₁) := by
    rw [hv's]
    simp [List.append_assoc]
  have f2 : xq₁ ++ vq' ++ wq₁ =
      (xq₁ ++ δq) ++ (List.replicate (C.τ + 1) (winv C.inv a)).flatten ++ (ρq ++ wq₁) := by
    rw [hvqs]
    simp [List.append_assoc]
  have i1 := hMw.1
  have i2 := hMq.1
  rw [f1] at hlen i1 ⊢
  rw [f2] at hlen i2 ⊢
  exact hC.frac_anchor_eq hc₀ i1 i2 (by simp only [List.length_append]; omega) hlen

theorem TState.hat_pair_pred_word [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {i j : ι} (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup)
    (hji : succOf j s.labels = some i)
    {P x k y S b : List α} (h : s.Occ C i P x k y S b)
    (hμ : (x ++ k ++ y).length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    {a v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' P' x₁ w₁ S' : List α} (ha : a ∈ C.Root)
    (hv : C.IsCompl a (x ++ k ++ y) v) (T : C.Type2 P S v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hRh : E₃ ++ R' = w₁ ++ S') (hMw : C.MaxOcc P' (x₁ ++ v' ++ w₁) S')
    {Pq xq yq Sq bq : List α} (hq : (s.step C j).Occ C i Pq xq k yq Sq bq)
    (hμq : (xq ++ k ++ yq).length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    {aq vq Lq G₁ G₂ G₃ vq' K₁ K₂ K₃ Rq' Pq' xq₁ wq₁ Sq' : List α} (haq : aq ∈ C.Root)
    (hvq : C.IsCompl aq (xq ++ k ++ yq) vq)
    (Tq : C.Type2 Pq Sq vq Lq G₁ G₂ G₃ vq' K₁ K₂ K₃ Rq')
    (hRq : K₃ ++ Rq' = wq₁ ++ Sq') (hMq : C.MaxOcc Pq' (xq₁ ++ vq' ++ wq₁) Sq') :
    (x₁ ++ v' ++ w₁).length = (xq₁ ++ vq' ++ wq₁).length →
      x₁ ++ v' ++ w₁ = xq₁ ++ vq' ++ wq₁ := by
  have hne : j ≠ i := succOf_ne s.labels hnd hji
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ h
  have hτ1 := hC.tau_pos hb
  have hbl := (hC.root_primitive b hb).length_pos
  have e1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ b.length
  have e4 : 2 * C.τ * b.length = 2 * (C.τ * b.length) := Nat.mul_assoc _ _ _
  have hTm : b.length ≤ C.τ * b.length := Nat.le_mul_of_pos_left _ hτ1
  have hu : (x ++ k ++ y).length = x.length + k.length + y.length := by
    simp only [List.length_append]
  have hal : a.length = b.length :=
    hC.root_length_eq hb ha hfb (RankCtx.IsCompl.fracPower hv) (by omega)
  have halpos : 0 < a.length := by
    rw [hal]
    exact hbl
  obtain ⟨Pr, xr, yr, Sr, br, hor, -, -, -, -, hyr⟩ :=
    TState.occ_step hC hS1 hSle hτS (Ne.symm hne) s hs h
  obtain ⟨-, -, -, hyq, -, -⟩ := TState.occ_unique hC hq hor
  obtain ⟨-, hySq⟩ := occAux_step_succ s.tail [] s.head hnd hji h hq
  have hyl : yq.length = y.length := by
    rw [hyq]
    exact hyr (succOf_asymm s.labels hnd hji)
  obtain ⟨hyq', hSq'⟩ := List.append_inj hySq hyl
  rw [hyq'] at hvq hμq
  rw [hSq'] at Tq
  have huq : (xq ++ k ++ y).length = xq.length + k.length + y.length := by
    simp only [List.length_append]
  have haql : aq.length = b.length :=
    hC.root_length_eq hb haq (RankCtx.fracPower_core hfb)
      (RankCtx.fracPower_core (RankCtx.IsCompl.fracPower hvq)) hkb
  have haqpos : 0 < aq.length := by
    rw [haql]
    exact hbl
  obtain ⟨w₀, hw₀, hrp⟩ := hv.rotate_pow halpos
  obtain ⟨wq₀, hwq₀, hrpq⟩ := hvq.rotate_pow haqpos
  have hqq : aq.rotate (xq ++ k ++ y).length = a.rotate (x ++ k ++ y).length :=
    suffix_root_eq (p := k ++ y) (r := w₀ ++ x) (r' := wq₀ ++ xq)
      (by rw [hw₀]; simp [List.append_assoc]) (by rw [hwq₀]; simp [List.append_assoc])
      (by rw [List.length_rotate, List.length_rotate, haql, hal])
      (by rw [List.length_rotate, hal, List.length_append]; omega)
  rw [hqq] at hrpq
  obtain ⟨c, hcdef⟩ : ∃ c, c = winv C.inv (a.rotate (x ++ k ++ y).length) := ⟨_, rfl⟩
  rw [← hcdef] at hrp hrpq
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
    exact ⟨winv C.inv (x ++ k ++ y) ++ D₂ ++ v', [], by simp [T.hv, List.append_assoc]⟩
  have hE₁ : E₁.length < C.S * c.length :=
    hC.runs T.side_E₁ hc ⟨C.n, iE₁⟩ ⟨[], [], by simp⟩
  have hcost := hC.cost_remainder ha hv T
  obtain ⟨hcsD, hcsE, hcsL⟩ := hC.cost_sides ha hv T
  have hlen := hv.length
  have hvl := T.length_v
  rw [hal] at hcost hlen hcsD hcsE
  obtain ⟨ρ, δ, hv's, hδ⟩ := pow_split_right (m₁ := C.S) (m₂ := C.τ + 1) hcpos
    (show (winv C.inv (x ++ k ++ y) ++ D₂) ++ v' ++ E₁ = (List.replicate C.n c).flatten by
      rw [← hrp, T.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hE₁) (by rw [hcl]; omega)
  have iK₁ : K₁ <:+: (List.replicate C.n c).flatten := by
    rw [← hrpq]
    exact ⟨winv C.inv (xq ++ k ++ y) ++ G₂ ++ vq', [], by simp [Tq.hv, List.append_assoc]⟩
  have hK₁ : K₁.length < C.S * c.length :=
    hC.runs Tq.side_E₁ hc ⟨C.n, iK₁⟩ ⟨[], [], by simp⟩
  have hcostq := hC.cost_remainder haq hvq Tq
  obtain ⟨hcsDq, hcsEq, hcsLq⟩ := hC.cost_sides haq hvq Tq
  have hlenq := hvq.length
  have hvlq := Tq.length_v
  rw [haql] at hcostq hlenq hcsDq hcsEq
  obtain ⟨ρq, δq, hvqs, hδq⟩ := pow_split_right (m₁ := C.S) (m₂ := C.τ + 1) hcpos
    (show (winv C.inv (xq ++ k ++ y) ++ G₂) ++ vq' ++ K₁ = (List.replicate C.n c).flatten by
      rw [← hrpq, Tq.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hK₁) (by rw [hcl]; omega)
  obtain ⟨-, hl⟩ := hC.hat_anchor_right hc T Tq hRh hv's hδ hMw hRq hvqs hδq hMq
  intro hlen
  have l1 := congrArg List.length hδ
  have l2 := congrArg List.length hδq
  simp only [List.length_append] at l1 l2
  have f1 : x₁ ++ v' ++ w₁ =
      (x₁ ++ ρ) ++ (List.replicate (C.τ + 1) c).flatten ++ (δ ++ w₁) := by
    rw [hv's]
    simp [List.append_assoc]
  have f2 : xq₁ ++ vq' ++ wq₁ =
      (xq₁ ++ ρq) ++ (List.replicate (C.τ + 1) c).flatten ++ (δq ++ wq₁) := by
    rw [hvqs]
    simp [List.append_assoc]
  have i1 := hMw.1
  have i2 := hMq.1
  rw [f1] at hlen i1 ⊢
  rw [f2] at hlen i2 ⊢
  simp only [List.length_append] at hlen
  exact hC.frac_anchor_eq hc i1 i2 (by simp only [List.length_append]; omega)
    (by simp only [List.length_append]; omega)

theorem TState.side_eq_of_len [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) (hBd : s.Bounded C) {t u : ι}
    (ht : t ∈ s.labels) (hut : u ≠ t) {ρ ρ' : List ι} (hρ : ρ.Nodup) (hρ' : ρ'.Nodup)
    (lρ : ∀ c ∈ ρ, c ∈ s.labels) (lρ' : ∀ c ∈ ρ', c ∈ s.labels)
    (hag : ∀ c, c ≠ u → (c ∈ ρ ↔ c ∈ ρ')) (huρ : u ∉ ρ) (huρ' : u ∈ ρ')
    {z z' : List α} {B B' : ℕ} (h : s.Side C ρ t z B) (h' : s.Side C ρ' t z' B')
    (hl : z.length = z'.length) : z = z' := by
  obtain ⟨P, x, k, y, S, b, ho⟩ := TState.occ_exists hs ht
  have hμ := hBd t ht P x k y S b ho
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ b.length
  have hN := TState.nbBound_of_bounded hBd t
  have htu : t ≠ u := Ne.symm hut
  have hLiff : succOf u s.labels ≠ some t →
      ((∃ m ∈ ρ, succOf m s.labels = some t) ↔ (∃ m ∈ ρ', succOf m s.labels = some t)) := by
    intro hnot
    constructor
    · rintro ⟨m, hm, e⟩
      exact ⟨m, (hag m (fun hmu => hnot (hmu ▸ e))).mp hm, e⟩
    · rintro ⟨m, hm, e⟩
      exact ⟨m, (hag m (fun hmu => hnot (hmu ▸ e))).mpr hm, e⟩
  have hRiff : succOf t s.labels ≠ some u →
      ((∃ m ∈ ρ, succOf t s.labels = some m) ↔ (∃ m ∈ ρ', succOf t s.labels = some m)) := by
    intro hnot
    constructor
    · rintro ⟨m, hm, e⟩
      exact ⟨m, (hag m (fun hmu => hnot (hmu ▸ e))).mp hm, e⟩
    · rintro ⟨m, hm, e⟩
      exact ⟨m, (hag m (fun hmu => hnot (hmu ▸ e))).mpr hm, e⟩
  by_cases htρ : t ∈ ρ
  ·
    have htρ' : t ∈ ρ' := (hag t htu).mp htρ
    obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, P₁', S₁', ho₁, hw₁, -⟩ := (TState.side_of_mem htρ).mp h
    obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, P₂', S₂', ho₂, hw₂, -⟩ := (TState.side_of_mem htρ').mp h'
    have hat₁ : s.HatAt C t (ρ.erase t) z := ⟨P₁, x₁, k₁, y₁, S₁, b₁, P₁', S₁', ho₁, hw₁⟩
    have hat₂ : s.HatAt C t (ρ'.erase t) z' := ⟨P₂, x₂, k₂, y₂, S₂, b₂, P₂', S₂', ho₂, hw₂⟩
    have hσ₀ : (ρ.erase t).Nodup := hρ.erase t
    have htσ₀ : t ∉ ρ.erase t := not_mem_erase_self hρ t
    have huσ₀ : u ∉ ρ.erase t := fun hm => huρ (List.mem_of_mem_erase hm)
    have lσ₀ : ∀ c ∈ ρ.erase t, c ∈ s.labels := fun c hc => lρ c (List.mem_of_mem_erase hc)
    have hnd₁ : (ρ.erase t ++ [u]).Nodup :=
      (List.perm_append_singleton u (ρ.erase t)).nodup_iff.mpr
        (List.nodup_cons.mpr ⟨huσ₀, hσ₀⟩)
    have hperm : (ρ'.erase t).Perm (ρ.erase t ++ [u]) := by
      refine (List.perm_ext_iff_of_nodup (hρ'.erase t) hnd₁).mpr (fun c => ?_)
      rw [hρ'.mem_erase_iff, List.mem_append, hρ.mem_erase_iff, List.mem_singleton]
      by_cases hcu : c = u
      · subst hcu
        exact ⟨fun _ => Or.inr rfl, fun _ => ⟨hut, huρ'⟩⟩
      · rw [← hag c hcu]
        tauto
    have hat₂' : s.HatAt C t (ρ.erase t ++ [u]) z' := TState.hatAt_perm hC hS1 hSle hτS hs hperm
      (hρ'.erase t) hat₂
    by_cases hR : succOf t s.labels = some u
    ·
      obtain ⟨Pa, xa, ka, ya, Sa, ba, Pa', Sa', hoa, hwa⟩ := hat₁
      obtain ⟨Pc, xc, kc, yc, Sc, bc, Pc', Sc', hoc, hwc⟩ := hat₂'
      have hoc' := hoc
      rw [TState.run_append_singleton] at hoc
      have hs₀ := TState.invG_run hC hS1 hSle hτS (ρ.erase t) s hs
      have hnd₀ := TState.labels_run_nodup C (ρ.erase t) s hnd
      have hsucc₀ : succOf t (s.run C (ρ.erase t)).labels = some u :=
        TState.succOf_run C (ρ.erase t) s htσ₀ huσ₀ hR
      obtain ⟨Pr, xr, yr, Sr, br, hor, -⟩ := TState.occ_step hC hS1 hSle hτS htu (s.run C (ρ.erase t)) hs₀ hoa
      obtain ⟨-, -, hk, -, -, -⟩ := TState.occ_unique hC hoc hor
      rw [hk] at hoc hwc hoc'
      obtain ⟨hbl, hlen, -, -⟩ := TState.occ_run_len hC hS1 hSle hτS hs hnd hσ₀ htσ₀ ho hoa
      obtain ⟨hbl₂, hlen₂, -, -⟩ := TState.occ_run_len hC hS1 hSle hτS hs hnd hnd₁
        (fun hm => by
          rcases List.mem_append.mp hm with hm | hm
          · exact htσ₀ hm
          · exact htu (List.mem_singleton.mp hm)) ho hoc'
      have hτ1 := hC.tau_pos (occAux_root _ _ _ ho)
      have hμa : (xa ++ ka ++ ya).length + (2 * C.S + C.τ + 1) * ba.length ≤ C.n * ba.length := by
        rw [hbl]
        omega
      have hμc : (xc ++ ka ++ yc).length + (2 * C.S + C.τ + 1) * ba.length ≤ C.n * ba.length := by
        rw [hbl]
        omega
      obtain ⟨a₁, v₁, L₁, D₁₁, D₂₁, D₃₁, v₁', E₁₁, E₂₁, E₃₁, R₁, X₁, W₁, ha₁, hv₁, T₁, hL₁,
        -, hz₁, hM₁⟩ := hwa
      obtain ⟨a₂, v₂, L₂, D₁₂, D₂₂, D₃₂, v₂', E₁₂, E₂₂, E₃₂, R₂, X₂, W₂, ha₂, hv₂, T₂, hL₂,
        -, hz₂, hM₂⟩ := hwc
      rw [hz₁] at hM₁ hl ⊢
      rw [hz₂] at hM₂ hl ⊢
      exact TState.hat_pair_succ_word hC hS1 hSle hτS (s.run C (ρ.erase t)) hs₀ hnd₀ hsucc₀ hoa hμa ha₁ hv₁
        T₁ hL₁ hM₁ hoc hμc ha₂ hv₂ T₂ hL₂ hM₂ hl
    by_cases hL : succOf u s.labels = some t
    ·
      obtain ⟨Pa, xa, ka, ya, Sa, ba, Pa', Sa', hoa, hwa⟩ := hat₁
      obtain ⟨Pc, xc, kc, yc, Sc, bc, Pc', Sc', hoc, hwc⟩ := hat₂'
      have hoc' := hoc
      rw [TState.run_append_singleton] at hoc
      have hs₀ := TState.invG_run hC hS1 hSle hτS (ρ.erase t) s hs
      have hnd₀ := TState.labels_run_nodup C (ρ.erase t) s hnd
      have hpred₀ : succOf u (s.run C (ρ.erase t)).labels = some t :=
        TState.succOf_run C (ρ.erase t) s huσ₀ htσ₀ hL
      obtain ⟨Pr, xr, yr, Sr, br, hor, -⟩ := TState.occ_step hC hS1 hSle hτS htu (s.run C (ρ.erase t)) hs₀ hoa
      obtain ⟨-, -, hk, -, -, -⟩ := TState.occ_unique hC hoc hor
      rw [hk] at hoc hwc hoc'
      obtain ⟨hbl, hlen, -, -⟩ := TState.occ_run_len hC hS1 hSle hτS hs hnd hσ₀ htσ₀ ho hoa
      obtain ⟨hbl₂, hlen₂, -, -⟩ := TState.occ_run_len hC hS1 hSle hτS hs hnd hnd₁
        (fun hm => by
          rcases List.mem_append.mp hm with hm | hm
          · exact htσ₀ hm
          · exact htu (List.mem_singleton.mp hm)) ho hoc'
      have hτ1 := hC.tau_pos (occAux_root _ _ _ ho)
      have hμa : (xa ++ ka ++ ya).length + (2 * C.S + C.τ + 1) * ba.length ≤ C.n * ba.length := by
        rw [hbl]
        omega
      have hμc : (xc ++ ka ++ yc).length + (2 * C.S + C.τ + 1) * ba.length ≤ C.n * ba.length := by
        rw [hbl]
        omega
      obtain ⟨a₁, v₁, L₁, D₁₁, D₂₁, D₃₁, v₁', E₁₁, E₂₁, E₃₁, R₁, X₁, W₁, ha₁, hv₁, T₁, -,
        hR₁, hz₁, hM₁⟩ := hwa
      obtain ⟨a₂, v₂, L₂, D₁₂, D₂₂, D₃₂, v₂', E₁₂, E₂₂, E₃₂, R₂, X₂, W₂, ha₂, hv₂, T₂, -,
        hR₂, hz₂, hM₂⟩ := hwc
      rw [hz₁] at hM₁ hl ⊢
      rw [hz₂] at hM₂ hl ⊢
      exact TState.hat_pair_pred_word hC hS1 hSle hτS (s.run C (ρ.erase t)) hs₀ hnd₀ hpred₀ hoa hμa ha₁ hv₁
        T₁ hR₁ hM₁ hoc hμc ha₂ hv₂ T₂ hR₂ hM₂ hl
    ·
      have hL' : (∃ m ∈ ρ.erase t, succOf m s.labels = some t) ↔
          (∃ m ∈ ρ'.erase t, succOf m s.labels = some t) :=
        (exists_erase_pred hnd).trans ((hLiff hL).trans (exists_erase_pred hnd).symm)
      have hR' : (∃ m ∈ ρ.erase t, succOf t s.labels = some m) ↔
          (∃ m ∈ ρ'.erase t, succOf t s.labels = some m) :=
        (exists_erase_succ hnd).trans ((hRiff hR).trans (exists_erase_succ hnd).symm)
      exact (TState.hatAt_congr hC hS1 hSle hτS hs hnd hσ₀ htσ₀ lσ₀ (hρ'.erase t)
        (not_mem_erase_self hρ' t) (fun c hc => lρ' c (List.mem_of_mem_erase hc)) hL' hR'
        ho hμ hN hat₁ hat₂).symm
  ·
    have htρ' : t ∉ ρ' := fun hm => htρ ((hag t htu).mpr hm)
    obtain ⟨P₁, x₁, y₁, S₁, b₁, ho₁, hz₁, -⟩ := TState.side_occ_data hC hS1 hSle hτS hs hρ htρ ho h
    obtain ⟨P₂, x₂, y₂, S₂, b₂, ho₂, hz₂, -⟩ := TState.side_occ_data hC hS1 hSle hτS hs hρ' htρ' ho h'
    have ends := TState.occ_run_ends hC hS1 hSle hτS hs hnd hρ hρ' htρ htρ' ho ho₁ ho₂
    rw [hz₁, hz₂] at hl
    simp only [List.length_append] at hl
    have hxy : x₁.length = x₂.length ∧ y₁.length = y₂.length := by
      by_cases hL : succOf u s.labels = some t
      · have hR : succOf t s.labels ≠ some u := succOf_asymm s.labels hnd hL
        have hy := ends.2 (hRiff hR)
        exact ⟨by omega, hy⟩
      · have hx := ends.1 (hLiff hL)
        exact ⟨hx, by omega⟩
    obtain ⟨-, hb₁, hf₁, hk₁⟩ := occAux_data _ _ _ ho₁
    obtain ⟨-, hb₂, hf₂, -⟩ := occAux_data _ _ _ ho₂
    have hbl : b₂.length = b₁.length :=
      hC.root_length_eq hb₁ hb₂ (RankCtx.fracPower_core hf₁) (RankCtx.fracPower_core hf₂) hk₁
    have hpos := (hC.root_primitive b₁ hb₁).length_pos
    have hbk : b₁.length ≤ k.length := by
      have : b₁.length ≤ (C.τ + 1) * b₁.length := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have ex := frac_head_eq hf₁ hf₂ hpos hbl hbk hxy.1
    have ey := frac_tail_eq hf₁ hf₂ hpos hbl hbk hxy.2
    rw [hz₁, hz₂, ex, ey]

theorem TState.sys_lenDetect [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) (hBd : s.Bounded C) :
    (s.sys C).LenDetect := by
  intro t u ht hut ρ ρ' hρ hρ' hag hu z z' B B' h h' hl
  by_cases huρ' : u ∈ ρ'
  · have huρ : u ∉ ρ := fun hm => hu ⟨fun _ => huρ', fun _ => hm⟩
    exact TState.side_eq_of_len hC hS1 hSle hτS hs hnd hBd ht hut hρ.1 hρ'.1 hρ.2 hρ'.2 hag huρ huρ' h h' hl
  · have huρ : u ∈ ρ := by
      by_contra hc
      exact hu ⟨fun hm => absurd hm hc, fun hm => absurd hm huρ'⟩
    exact (TState.side_eq_of_len hC hS1 hSle hτS hs hnd hBd ht hut hρ'.1 hρ.1 hρ'.2 hρ.2
      (fun c hc => (hag c hc).symm) huρ' huρ h' h hl.symm).symm

end BurnsideOdd
