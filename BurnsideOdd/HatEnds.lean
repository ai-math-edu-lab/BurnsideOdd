import BurnsideOdd.HatCount

namespace BurnsideOdd

variable {α ι : Type*}

namespace RankCtx

variable {C : RankCtx α}

theorem Axioms.maxOcc_left_unique_aux (hC : C.Axioms)
    {P₁ A₁ B₁ S₁ P₂ A₂ B₂ S₂ M b bs : List α}
    (h₁ : C.MaxOcc P₁ (A₁ ++ M ++ B₁) S₁) (h₂ : C.MaxOcc P₂ (A₂ ++ M ++ B₂) S₂)
    (hPb : P₁ = P₂ ++ bs) (hxb : A₂ = bs ++ A₁)
    (hb : b ∈ C.Root) (hy : FracPower b M) (hlen : (C.τ + 1) * b.length ≤ M.length) :
    bs = [] := by
  by_contra hbs
  obtain ⟨a₁, ha₁, hf₁⟩ := h₁.1
  obtain ⟨a₂, ha₂, hf₂⟩ := h₂.1
  have h₁' : C.MaxOcc (P₂ ++ bs) ((A₁ ++ M) ++ B₁) S₁ := by
    rw [← hPb]
    exact h₁
  have hza : FracPower a₁ ((A₁ ++ M) ++ B₁) := hf₁
  have i1 : bs ++ (A₁ ++ M) <:+: A₂ ++ M ++ B₂ :=
    ⟨[], B₂, by rw [hxb]; simp [List.append_assoc]⟩
  have hub : FracPower a₂ (bs ++ (A₁ ++ M)) := by
    obtain ⟨n₂, hn₂⟩ := hf₂
    exact ⟨n₂, i1.trans hn₂⟩
  have h3 := (hC.overlap_lt_left h₁' hbs ha₁ hza ha₂ hub).2
  have i2 : M <:+: A₁ ++ M ++ B₁ := ⟨A₁, B₁, rfl⟩
  have hya₁ : FracPower a₁ M := by
    obtain ⟨n₁, hn₁⟩ := hf₁
    exact ⟨n₁, i2.trans hn₁⟩
  have hla : a₁.length = b.length := hC.root_length_eq hb ha₁ hy hya₁ hlen
  have h4 : (C.τ + 1) * min a₁.length a₂.length ≤ (C.τ + 1) * a₁.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  rw [hla] at h3 h4
  have hcl : (A₁ ++ M).length = A₁.length + M.length := by
    simp only [List.length_append]
  omega

theorem Axioms.maxOcc_left_unique (hC : C.Axioms) {P₁ A₁ B₁ S₁ P₂ A₂ B₂ S₂ M b : List α}
    (h₁ : C.MaxOcc P₁ (A₁ ++ M ++ B₁) S₁) (h₂ : C.MaxOcc P₂ (A₂ ++ M ++ B₂) S₂)
    (hP : P₁ ++ A₁ = P₂ ++ A₂)
    (hb : b ∈ C.Root) (hy : FracPower b M) (hlen : (C.τ + 1) * b.length ≤ M.length) :
    A₁ = A₂ := by
  rcases List.append_eq_append_iff.mp hP with ⟨as, hP₂, hx₁⟩ | ⟨bs, hP₁, hx₂⟩
  · have h0 := hC.maxOcc_left_unique_aux h₂ h₁ hP₂ hx₁ hb hy hlen
    simp [hx₁, h0]
  · have h0 := hC.maxOcc_left_unique_aux h₁ h₂ hP₁ hx₂ hb hy hlen
    simp [hx₂, h0]

theorem Axioms.maxOcc_right_unique_aux (hC : C.Axioms)
    {P₁ A₁ B₁ S₁ P₂ A₂ B₂ S₂ M b cs : List α}
    (h₁ : C.MaxOcc P₁ (A₁ ++ M ++ B₁) S₁) (h₂ : C.MaxOcc P₂ (A₂ ++ M ++ B₂) S₂)
    (hw : B₂ = B₁ ++ cs) (hS₁ : S₁ = cs ++ S₂)
    (hb : b ∈ C.Root) (hy : FracPower b M) (hlen : (C.τ + 1) * b.length ≤ M.length) :
    cs = [] := by
  by_contra hcs
  obtain ⟨a₁, ha₁, hf₁⟩ := h₁.1
  obtain ⟨a₂, ha₂, hf₂⟩ := h₂.1
  have h₁' : C.MaxOcc P₁ (A₁ ++ (M ++ B₁)) (cs ++ S₂) := by
    rw [← hS₁, ← List.append_assoc]
    exact h₁
  have hza : FracPower a₁ (A₁ ++ (M ++ B₁)) := by
    rw [← List.append_assoc]
    exact hf₁
  have i1 : (M ++ B₁) ++ cs <:+: A₂ ++ M ++ B₂ :=
    ⟨A₂, [], by rw [hw]; simp [List.append_assoc]⟩
  have hub : FracPower a₂ ((M ++ B₁) ++ cs) := by
    obtain ⟨n₂, hn₂⟩ := hf₂
    exact ⟨n₂, i1.trans hn₂⟩
  have h3 := (hC.overlap_lt h₁' hcs ha₁ hza ha₂ hub).2
  have i2 : M <:+: A₁ ++ M ++ B₁ := ⟨A₁, B₁, rfl⟩
  have hya₁ : FracPower a₁ M := by
    obtain ⟨n₁, hn₁⟩ := hf₁
    exact ⟨n₁, i2.trans hn₁⟩
  have hla : a₁.length = b.length := hC.root_length_eq hb ha₁ hy hya₁ hlen
  have h4 : (C.τ + 1) * min a₁.length a₂.length ≤ (C.τ + 1) * a₁.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  rw [hla] at h3 h4
  have hcl : (M ++ B₁).length = M.length + B₁.length := by
    simp only [List.length_append]
  omega

theorem Axioms.maxOcc_right_unique (hC : C.Axioms) {P₁ A₁ B₁ S₁ P₂ A₂ B₂ S₂ M b : List α}
    (h₁ : C.MaxOcc P₁ (A₁ ++ M ++ B₁) S₁) (h₂ : C.MaxOcc P₂ (A₂ ++ M ++ B₂) S₂)
    (hS : B₁ ++ S₁ = B₂ ++ S₂)
    (hb : b ∈ C.Root) (hy : FracPower b M) (hlen : (C.τ + 1) * b.length ≤ M.length) :
    B₁ = B₂ := by
  rcases List.append_eq_append_iff.mp hS with ⟨cs, hw, hS₁⟩ | ⟨ds, hw, hS₂⟩
  · have h0 := hC.maxOcc_right_unique_aux h₁ h₂ hw hS₁ hb hy hlen
    simp [hw, h0]
  · have h0 := hC.maxOcc_right_unique_aux h₂ h₁ hw hS₂ hb hy hlen
    simp [hw, h0]

theorem Axioms.hat_anchor_left (hC : C.Axioms) {c : List α} (hc : c ∈ C.Root)
    {L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' Rq vq Lq F₁ F₂ F₃ vq' G₁ G₂ G₃ Rq' : List α}
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (Tq : C.Type2 L Rq vq Lq F₁ F₂ F₃ vq' G₁ G₂ G₃ Rq')
    {P' x₁ w₁ S' δ ρ Pq xq wq Sq δq ρq : List α}
    (hLh : L' ++ D₃ = P' ++ x₁)
    (hv' : v' = δ ++ (List.replicate (C.τ + 1) c).flatten ++ ρ)
    (hδ : D₂ ++ δ = (List.replicate C.S c).flatten)
    (hMA : C.MaxOcc P' (x₁ ++ v' ++ w₁) S')
    (hLq : Lq ++ F₃ = Pq ++ xq)
    (hvq : vq' = δq ++ (List.replicate (C.τ + 1) c).flatten ++ ρq)
    (hδq : F₂ ++ δq = (List.replicate C.S c).flatten)
    (hMB : C.MaxOcc Pq (xq ++ vq' ++ wq) Sq) :
    P' = Pq ∧ x₁.length + F₂.length = xq.length + D₂.length := by
  have hpow : (List.replicate (C.τ + 1) c).flatten = (List.replicate C.τ c).flatten ++ c :=
    flatten_replicate_succ' _ _
  have hWA : C.can (L ++ v ++ R) =
      (L' ++ D₃ ++ δ) ++ (List.replicate C.τ c).flatten ++ (c ++ ρ ++ E₃ ++ R') := by
    rw [T.hres, hv', hpow]
    simp [List.append_assoc]
  have hWB : C.can (L ++ vq ++ Rq) =
      (Lq ++ F₃ ++ δq) ++ (List.replicate C.τ c).flatten ++ (c ++ ρq ++ G₃ ++ Rq') := by
    rw [Tq.hres, hvq, hpow]
    simp [List.append_assoc]
  have mA : (L' ++ D₃ ++ δ) ++ (List.replicate C.τ c).flatten ++ (c ++ ρ ++ E₃ ++ R') ∈
      C.Can := by
    rw [← hWA]
    exact hC.can_mem _
  have mB : (Lq ++ F₃ ++ δq) ++ (List.replicate C.τ c).flatten ++ (c ++ ρq ++ G₃ ++ Rq') ∈
      C.Can := by
    rw [← hWB]
    exact hC.can_mem _
  have c1 : C.cls (L' ++ D₃ ++ δ) = C.cls L * C.cls (List.replicate C.S c).flatten := by
    rw [← hδ, T.hL]
    simp only [hC.cls_append]
    rw [← hC.tri_cls D₁ D₂ D₃ T.triD]
    simp only [mul_assoc]
  have c2 : C.cls (Lq ++ F₃ ++ δq) = C.cls L * C.cls (List.replicate C.S c).flatten := by
    rw [← hδq, Tq.hL]
    simp only [hC.cls_append]
    rw [← hC.tri_cls F₁ F₂ F₃ Tq.triD]
    simp only [mul_assoc]
  have hWc : L' ++ D₃ ++ δ = Lq ++ F₃ ++ δq := hC.left_determined hc mA mB (c1.trans c2.symm)
  have h₁ : C.MaxOcc P' ((x₁ ++ δ) ++ (List.replicate (C.τ + 1) c).flatten ++ (ρ ++ w₁)) S' := by
    have e : (x₁ ++ δ) ++ (List.replicate (C.τ + 1) c).flatten ++ (ρ ++ w₁) = x₁ ++ v' ++ w₁ := by
      rw [hv']
      simp [List.append_assoc]
    rw [e]
    exact hMA
  have h₂ : C.MaxOcc Pq ((xq ++ δq) ++ (List.replicate (C.τ + 1) c).flatten ++ (ρq ++ wq))
      Sq := by
    have e : (xq ++ δq) ++ (List.replicate (C.τ + 1) c).flatten ++ (ρq ++ wq) =
        xq ++ vq' ++ wq := by
      rw [hvq]
      simp [List.append_assoc]
    rw [e]
    exact hMB
  have hP : P' ++ (x₁ ++ δ) = Pq ++ (xq ++ δq) := by
    calc P' ++ (x₁ ++ δ) = (L' ++ D₃) ++ δ := by rw [hLh, List.append_assoc]
      _ = (Lq ++ F₃) ++ δq := hWc
      _ = Pq ++ (xq ++ δq) := by rw [hLq, List.append_assoc]
  have hlen : (C.τ + 1) * c.length ≤ (List.replicate (C.τ + 1) c).flatten.length := by
    rw [length_flatten_replicate]
  have hx := hC.maxOcc_left_unique h₁ h₂ hP hc ⟨C.τ + 1, List.infix_refl _⟩ hlen
  have hPP : P' = Pq := by
    rw [hx] at hP
    exact List.append_cancel_right hP
  have l1 := congrArg List.length hx
  have l2 := congrArg List.length hδ
  have l3 := congrArg List.length hδq
  simp only [List.length_append] at l1 l2 l3
  exact ⟨hPP, by omega⟩

theorem Axioms.hat_anchor_right (hC : C.Axioms) {c : List α} (hc : c ∈ C.Root)
    {L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' Lq vq Lq' F₁ F₂ F₃ vq' G₁ G₂ G₃ Rq' : List α}
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (Tq : C.Type2 Lq R vq Lq' F₁ F₂ F₃ vq' G₁ G₂ G₃ Rq')
    {P' x₁ w₁ S' δ ρ Pq xq wq Sq δq ρq : List α}
    (hRh : E₃ ++ R' = w₁ ++ S')
    (hv' : v' = ρ ++ (List.replicate (C.τ + 1) c).flatten ++ δ)
    (hδ : δ ++ E₁ = (List.replicate C.S c).flatten)
    (hMA : C.MaxOcc P' (x₁ ++ v' ++ w₁) S')
    (hRq : G₃ ++ Rq' = wq ++ Sq)
    (hvq : vq' = ρq ++ (List.replicate (C.τ + 1) c).flatten ++ δq)
    (hδq : δq ++ G₁ = (List.replicate C.S c).flatten)
    (hMB : C.MaxOcc Pq (xq ++ vq' ++ wq) Sq) :
    S' = Sq ∧ w₁.length + G₁.length = wq.length + E₁.length := by
  have hpow : (List.replicate (C.τ + 1) c).flatten = c ++ (List.replicate C.τ c).flatten := by
    rw [List.replicate_succ, List.flatten_cons]
  have hWA : C.can (L ++ v ++ R) =
      (L' ++ D₃ ++ ρ ++ c) ++ (List.replicate C.τ c).flatten ++ (δ ++ E₃ ++ R') := by
    rw [T.hres, hv', hpow]
    simp [List.append_assoc]
  have hWB : C.can (Lq ++ vq ++ R) =
      (Lq' ++ F₃ ++ ρq ++ c) ++ (List.replicate C.τ c).flatten ++ (δq ++ G₃ ++ Rq') := by
    rw [Tq.hres, hvq, hpow]
    simp [List.append_assoc]
  have mA : (L' ++ D₃ ++ ρ ++ c) ++ (List.replicate C.τ c).flatten ++ (δ ++ E₃ ++ R') ∈
      C.Can := by
    rw [← hWA]
    exact hC.can_mem _
  have mB : (Lq' ++ F₃ ++ ρq ++ c) ++ (List.replicate C.τ c).flatten ++ (δq ++ G₃ ++ Rq') ∈
      C.Can := by
    rw [← hWB]
    exact hC.can_mem _
  have c1 : C.cls (δ ++ E₃ ++ R') = C.cls (List.replicate C.S c).flatten * C.cls R := by
    rw [← hδ, T.hR]
    simp only [hC.cls_append]
    rw [← hC.tri_cls E₁ E₂ E₃ T.triE]
    simp only [mul_assoc]
  have c2 : C.cls (δq ++ G₃ ++ Rq') = C.cls (List.replicate C.S c).flatten * C.cls R := by
    rw [← hδq, Tq.hR]
    simp only [hC.cls_append]
    rw [← hC.tri_cls G₁ G₂ G₃ Tq.triE]
    simp only [mul_assoc]
  have hZ : δ ++ E₃ ++ R' = δq ++ G₃ ++ Rq' := hC.right_determined hc mA mB (c1.trans c2.symm)
  have h₁ : C.MaxOcc P' ((x₁ ++ ρ) ++ (List.replicate (C.τ + 1) c).flatten ++ (δ ++ w₁)) S' := by
    have e : (x₁ ++ ρ) ++ (List.replicate (C.τ + 1) c).flatten ++ (δ ++ w₁) = x₁ ++ v' ++ w₁ := by
      rw [hv']
      simp [List.append_assoc]
    rw [e]
    exact hMA
  have h₂ : C.MaxOcc Pq ((xq ++ ρq) ++ (List.replicate (C.τ + 1) c).flatten ++ (δq ++ wq))
      Sq := by
    have e : (xq ++ ρq) ++ (List.replicate (C.τ + 1) c).flatten ++ (δq ++ wq) =
        xq ++ vq' ++ wq := by
      rw [hvq]
      simp [List.append_assoc]
    rw [e]
    exact hMB
  have hS : (δ ++ w₁) ++ S' = (δq ++ wq) ++ Sq := by
    calc (δ ++ w₁) ++ S' = δ ++ E₃ ++ R' := by
          rw [List.append_assoc δ w₁ S', ← hRh, List.append_assoc δ E₃ R']
      _ = δq ++ G₃ ++ Rq' := hZ
      _ = (δq ++ wq) ++ Sq := by
          rw [List.append_assoc δq wq Sq, ← hRq, List.append_assoc δq G₃ Rq']
  have hlen : (C.τ + 1) * c.length ≤ (List.replicate (C.τ + 1) c).flatten.length := by
    rw [length_flatten_replicate]
  have hw := hC.maxOcc_right_unique h₁ h₂ hS hc ⟨C.τ + 1, List.infix_refl _⟩ hlen
  have hSS : S' = Sq := by
    rw [hw] at hS
    exact List.append_cancel_left hS
  have l1 := congrArg List.length hw
  have l2 := congrArg List.length hδ
  have l3 := congrArg List.length hδq
  simp only [List.length_append] at l1 l2 l3
  exact ⟨hSS, by omega⟩

end RankCtx

theorem TState.hat_pair_succ [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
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
    Pq' = P' ∧ xq = x ∧ xq₁.length + D₂.length = x₁.length + G₂.length := by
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
  obtain ⟨hPP, hl⟩ := hC.hat_anchor_left hc₀ T Tq hLh hv's hδ hMw hLq hvqs hδq hMq
  exact ⟨hPP.symm, hxq', by omega⟩

theorem TState.hat_pair_pred [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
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
    Sq' = S' ∧ yq = y ∧ wq₁.length + E₁.length = w₁.length + K₁.length := by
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
  obtain ⟨hSS, hl⟩ := hC.hat_anchor_right hc T Tq hRh hv's hδ hMw hRq hvqs hδq hMq
  exact ⟨hSS.symm, hyq', by omega⟩

theorem TState.hatAt_additive [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {i p q : ι} {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    (hpi : succOf p s.labels = some i) (hiq : succOf i s.labels = some q)
    {P₀ x₀ k₀ y₀ S₀ b₀ : List α} (h₀ : s.Occ C i P₀ x₀ k₀ y₀ S₀ b₀)
    (hμ : (x₀ ++ k₀ ++ y₀).length + (4 * C.S + 3 * C.τ + 3) * b₀.length ≤ C.n * b₀.length)
    {w00 wMid w01 w11 : List α} (h00 : s.HatAt C i [] w00) (hMid : s.HatAt C i [p] wMid)
    (h01 : s.HatAt C i [q] w01) (h11 : s.HatAt C i [p, q] w11) :
    w00.length + w11.length = wMid.length + w01.length := by
  have hpne : p ≠ i := succOf_ne s.labels hnd hpi
  have hine : i ≠ q := succOf_ne s.labels hnd hiq
  have hpq : p ≠ q := by
    intro e
    rw [e] at hpi
    exact succOf_asymm s.labels hnd hpi hiq
  obtain ⟨hM₀, hb₀, hfb₀, hkb₀⟩ := occAux_data _ _ _ h₀
  have hτ1 := hC.tau_pos hb₀
  have e1 : (C.τ + 1) * b₀.length = C.τ * b₀.length + b₀.length := by ring
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ b₀.length
  have hTm : b₀.length ≤ C.τ * b₀.length := Nat.le_mul_of_pos_left _ hτ1
  have hu0 : (x₀ ++ k₀ ++ y₀).length = x₀.length + k₀.length + y₀.length := by
    simp only [List.length_append]
  have hs₁ := TState.invG_step hC hS1 hSle hτS p s hs
  have hs₂ := TState.invG_step hC hS1 hSle hτS q s hs
  have hnd₁ : (s.step C p).labels.Nodup := by
    rw [TState.labels_step]
    exact hnd.erase p
  have hnd₂ : (s.step C q).labels.Nodup := by
    rw [TState.labels_step]
    exact hnd.erase q
  have hiq₁ : succOf i (s.step C p).labels = some q :=
    TState.succOf_run C [p] s (by simp [Ne.symm hpne]) (by simp [Ne.symm hpq]) hiq
  have hpi₂ : succOf p (s.step C q).labels = some i :=
    TState.succOf_run C [q] s (by simp [hpq]) (by simp [hine]) hpi
  have hrun : (s.step C p).step C q = (s.step C q).step C p :=
    TState.run_perm_of_invG hC hS1 hSle hτS (List.Perm.swap q p []) (by simp [hpq]) s hs
  obtain ⟨Pa, xa, ka, ya, Sa, ba, P0', S0', hoa, hh0⟩ := h00
  have hoa' : s.Occ C i Pa xa ka ya Sa ba := hoa
  obtain ⟨g1, g2, g3, g4, g5, -⟩ := TState.occ_unique hC h₀ hoa'
  rw [← g1, ← g2, ← g3, ← g4, ← g5] at hh0
  obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, P1', S1', ho1, hh1⟩ := hMid
  have ho1' : (s.step C p).Occ C i P₁ x₁ k₁ y₁ S₁ b₁ := ho1
  obtain ⟨Pr, xr, yr, Sr, br, hor, hbr, ⟨-, nx1⟩, -, -, hyr⟩ :=
    TState.occ_step hC hS1 hSle hτS (Ne.symm hpne) s hs h₀
  obtain ⟨-, f2, f3, f4, -, f6⟩ := TState.occ_unique hC hor ho1'
  rw [← f3] at ho1' hh1
  have hb1 : b₁.length = b₀.length := f6.trans hbr
  have hx1 : x₁.length < x₀.length + (C.S * b₀.length + (C.τ + 1) * b₀.length) := by
    rw [← f2]
    exact nx1
  have hy1 : y₁.length = y₀.length := by
    rw [← f4]
    exact hyr (fun e => hpq (Option.some.inj (hiq.symm.trans e)).symm)
  obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, P2', S2', ho2, hh2⟩ := h01
  have ho2' : (s.step C q).Occ C i P₂ x₂ k₂ y₂ S₂ b₂ := ho2
  obtain ⟨Pt, xt, yt, St, bt, hot, hbt, -, ⟨-, ny2⟩, hxt, -⟩ :=
    TState.occ_step hC hS1 hSle hτS hine s hs h₀
  obtain ⟨-, t2, t3, t4, -, t6⟩ := TState.occ_unique hC hot ho2'
  rw [← t3] at ho2' hh2
  have hb2 : b₂.length = b₀.length := t6.trans hbt
  have hx2 : x₂.length = x₀.length := by
    rw [← t2]
    exact hxt (fun hp => predOf_succOf_ne s.labels none hnd (fun c hc => by simp at hc) hp hiq)
  have hy2 : y₂.length < y₀.length + (C.S * b₀.length + (C.τ + 1) * b₀.length) := by
    rw [← t4]
    exact ny2
  obtain ⟨P₃, x₃, k₃, y₃, S₃, b₃, P3', S3', ho3, hh3⟩ := h11
  have ho3' : ((s.step C p).step C q).Occ C i P₃ x₃ k₃ y₃ S₃ b₃ := ho3
  obtain ⟨Pv, xv, yv, Sv, bv, hov, hbv, -, ⟨-, ny3⟩, hxv, -⟩ :=
    TState.occ_step hC hS1 hSle hτS hine (s.step C p) hs₁ ho1'
  obtain ⟨-, v2, v3, v4, -, v6⟩ := TState.occ_unique hC hov ho3'
  rw [← v3] at ho3' hh3
  have hb3 : b₃.length = b₀.length := (v6.trans hbv).trans hb1
  have hx3 : x₃.length = x₁.length := by
    rw [← v2]
    exact hxv (fun hp =>
      predOf_succOf_ne (s.step C p).labels none hnd₁ (fun c hc => by simp at hc) hp hiq₁)
  have hy3 : y₃.length < y₁.length + (C.S * b₀.length + (C.τ + 1) * b₀.length) := by
    rw [← v4, ← hb1]
    exact ny3
  have ho3'' : ((s.step C q).step C p).Occ C i P₃ x₃ k₀ y₃ S₃ b₃ := by
    rw [← hrun]
    exact ho3'
  have hu1 : (x₁ ++ k₀ ++ y₁).length = x₁.length + k₀.length + y₁.length := by
    simp only [List.length_append]
  have hu2 : (x₂ ++ k₀ ++ y₂).length = x₂.length + k₀.length + y₂.length := by
    simp only [List.length_append]
  have hu3 : (x₃ ++ k₀ ++ y₃).length = x₃.length + k₀.length + y₃.length := by
    simp only [List.length_append]
  obtain ⟨a0, v0, L0, DMid, DBroader, D30, v0', EMid, EBroader, E30, R0, xh0, wh0, ha0, hv0, T0, hL0, hR0,
    hw0, hM0⟩ := hh0
  obtain ⟨a1, v1, L1, D11, D21, D31, v1', E11, E21, E31, R1, xh1, wh1, ha1, hv1, T1, hL1, hR1,
    hw1, hM1⟩ := hh1
  obtain ⟨a2, v2', L2, D12, D22, D32, v2'', E12, E22, E32, R2, xh2, wh2, ha2, hv2, T2, hL2, hR2,
    hw2, hM2⟩ := hh2
  obtain ⟨a3, v3', L3, DUpper, D23, D33, v3'', EUpper, E23, E33, R3, xh3, wh3, ha3, hv3, T3, hL3, hR3,
    hw3, hM3⟩ := hh3
  rw [hw0] at hM0
  rw [hw1] at hM1
  rw [hw2] at hM2
  rw [hw3] at hM3
  have hal0 : a0.length = b₀.length :=
    hC.root_length_eq hb₀ ha0 (RankCtx.fracPower_core hfb₀)
      (RankCtx.fracPower_core (RankCtx.IsCompl.fracPower hv0)) hkb₀
  have hal1 : a1.length = b₀.length :=
    hC.root_length_eq hb₀ ha1 (RankCtx.fracPower_core hfb₀)
      (RankCtx.fracPower_core (RankCtx.IsCompl.fracPower hv1)) hkb₀
  have hal2 : a2.length = b₀.length :=
    hC.root_length_eq hb₀ ha2 (RankCtx.fracPower_core hfb₀)
      (RankCtx.fracPower_core (RankCtx.IsCompl.fracPower hv2)) hkb₀
  have hal3 : a3.length = b₀.length :=
    hC.root_length_eq hb₀ ha3 (RankCtx.fracPower_core hfb₀)
      (RankCtx.fracPower_core (RankCtx.IsCompl.fracPower hv3)) hkb₀
  have m0 : (x₀ ++ k₀ ++ y₀).length + (2 * C.S + C.τ + 1) * b₀.length ≤ C.n * b₀.length := by omega
  have m1 : (x₁ ++ k₀ ++ y₁).length + (2 * C.S + C.τ + 1) * b₀.length ≤ C.n * b₀.length := by omega
  have m2 : (x₂ ++ k₀ ++ y₂).length + (2 * C.S + C.τ + 1) * b₀.length ≤ C.n * b₀.length := by omega
  have m3 : (x₃ ++ k₀ ++ y₃).length + (2 * C.S + C.τ + 1) * b₀.length ≤ C.n * b₀.length := by omega
  have m1' : (x₁ ++ k₀ ++ y₁).length + (2 * C.S + C.τ + 1) * b₁.length ≤ C.n * b₁.length := by
    rw [hb1]
    exact m1
  have m3' : (x₃ ++ k₀ ++ y₃).length + (2 * C.S + C.τ + 1) * b₁.length ≤ C.n * b₁.length := by
    rw [hb1]
    exact m3
  have m2' : (x₂ ++ k₀ ++ y₂).length + (2 * C.S + C.τ + 1) * b₂.length ≤ C.n * b₂.length := by
    rw [hb2]
    exact m2
  have m3'' : (x₃ ++ k₀ ++ y₃).length + (2 * C.S + C.τ + 1) * b₂.length ≤ C.n * b₂.length := by
    rw [hb2]
    exact m3
  obtain ⟨-, -, A⟩ := TState.hat_pair_succ hC hS1 hSle hτS s hs hnd hiq h₀ m0 ha0 hv0 T0 hL0 hM0
    ho2' m2 ha2 hv2 T2 hL2 hM2
  obtain ⟨-, -, B⟩ := TState.hat_pair_succ hC hS1 hSle hτS (s.step C p) hs₁ hnd₁ hiq₁ ho1' m1' ha1 hv1 T1
    hL1 hM1 ho3' m3' ha3 hv3 T3 hL3 hM3
  obtain ⟨-, -, Cc⟩ := TState.hat_pair_pred hC hS1 hSle hτS s hs hnd hpi h₀ m0 ha0 hv0 T0 hR0 hM0
    ho1' m1 ha1 hv1 T1 hR1 hM1
  obtain ⟨-, hy32, Dd⟩ := TState.hat_pair_pred hC hS1 hSle hτS (s.step C q) hs₂ hnd₂ hpi₂ ho2' m2' ha2 hv2
    T2 hR2 hM2 ho3'' m3'' ha3 hv3 T3 hR3 hM3
  have hy3' : y₃.length = y₂.length := by rw [hy32]
  have q0 := hv0.length
  have q1 := hv1.length
  have q2 := hv2.length
  have q3 := hv3.length
  rw [hal0] at q0
  rw [hal1] at q1
  rw [hal2] at q2
  rw [hal3] at q3
  have r0 := T0.length_v
  have r1 := T1.length_v
  have r2 := T2.length_v
  have r3 := T3.length_v
  have s0 : w00.length = xh0.length + v0'.length + wh0.length := by
    rw [hw0]
    simp only [List.length_append]
  have s1 : wMid.length = xh1.length + v1'.length + wh1.length := by
    rw [hw1]
    simp only [List.length_append]
  have s2 : w01.length = xh2.length + v2''.length + wh2.length := by
    rw [hw2]
    simp only [List.length_append]
  have s3 : w11.length = xh3.length + v3''.length + wh3.length := by
    rw [hw3]
    simp only [List.length_append]
  omega

end BurnsideOdd
