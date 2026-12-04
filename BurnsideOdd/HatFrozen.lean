import BurnsideOdd.HatLocal

namespace BurnsideOdd

variable {α ι : Type*}

theorem TState.remainder_block_right [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {p i : ι} (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup)
    (hpi : succOf p s.labels = some i)
    {Pp xp kp yp Sp bp : List α} (hop : s.Occ C p Pp xp kp yp Sp bp)
    (hμp : (xp ++ kp ++ yp).length + (3 * C.S + 2 * C.τ + 2) * bp.length ≤ C.n * bp.length)
    {P x k y S b : List α} (h₁ : (s.step C p).Occ C i P x k y S b) :
    ∃ r w₀ X N, r ∈ C.Root ∧ r.length = bp.length ∧
      (List.replicate C.n r).flatten = w₀ ++ (xp ++ kp ++ yp) ∧ C.Sep N ∧
      P = X ++ (List.replicate C.τ (winv C.inv r)).flatten ++ (winv C.inv r ++ [] ++ N) ∧
      C.cls (winv C.inv r ++ (N ++ ((x ++ k ++ y) ++ S))) =
        C.cls (winv C.inv r) *
          (C.cls (List.replicate (2 * C.S + C.τ + 1) (winv C.inv r)).flatten * C.cls Sp) := by
  have hi : i ∈ s.labels := succOf_mem _ hpi
  obtain ⟨hMp, hbp, hfbp, hkbp⟩ := occAux_data _ _ _ hop
  have hτ1 := hC.tau_pos hbp
  have hbl := (hC.root_primitive bp hbp).length_pos
  have e1 : (C.τ + 1) * bp.length = C.τ * bp.length + bp.length := by ring
  have e4 : (2 * C.S + C.τ + 1 + (C.τ + 1)) * bp.length =
      2 * (C.S * bp.length) + 2 * (C.τ * bp.length) + 2 * bp.length := by ring
  have e6 : (3 * C.S + 2 * C.τ + 2) * bp.length =
      3 * (C.S * bp.length) + 2 * (C.τ * bp.length) + 2 * bp.length := by ring
  have e5 : (2 * C.S + C.τ + 1) * bp.length =
      2 * (C.S * bp.length) + C.τ * bp.length + bp.length := by ring
  have hTm : bp.length ≤ C.τ * bp.length := Nat.le_mul_of_pos_left _ hτ1
  have hu : (xp ++ kp ++ yp).length = xp.length + kp.length + yp.length := by
    simp only [List.length_append]
  obtain ⟨Pi, xi, ki, yi, Si, bi, hoi⟩ := TState.occ_exists hs hi
  obtain ⟨hMi, hbi, hfbi, hkbi⟩ := occAux_data _ _ _ hoi
  have hs' := hs
  obtain ⟨-, ypp, cl, hinv⟩ := hs'
  obtain ⟨N₁, N₂, hsN₁, -, hS, hPx, -, -⟩ :=
    occAux_adj hC s.tail [] s.head ypp cl hinv hnd hpi hop hoi
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ha, hv, h1, h2, T, hv'⟩ :=
    TState.turn_data hC hτS hs hop
  have hal : a.length = bp.length :=
    hC.root_length_eq hbp ha hfbp (RankCtx.IsCompl.fracPower hv) (by omega)
  have halpos : 0 < a.length := by
    rw [hal]
    exact hbl
  have hA : Pp ++ (xp ++ kp ++ yp) ++ Sp ∈ C.Can := by
    rw [← TState.occ_word hop]
    exact hs.1
  obtain ⟨Mr, -, -, hR', P'', x', A, qj, cj, hB, hMn, -, hvq, hcj, hcjl⟩ :=
    hC.after_right ha hA hMp hv h1 h2 T hv' hS hsN₁ hMi hPx hbi hfbi hkbi hSle
  rw [winv_length, hal] at hcjl
  have hword₁ : (s.step C p).word = P'' ++ (x' ++ ki ++ yi) ++ Si := by
    rw [TState.step_word_of_occ hC hS1 hSle hτS s hs hop ha hv, T.hres, hR']
    have e : L' ++ D₃ ++ v' ++ E₃ ++ (Mr ++ (ki ++ yi ++ Si)) =
        ((L' ++ D₃ ++ v' ++ E₃) ++ Mr) ++ (ki ++ yi ++ Si) := by
      simp [List.append_assoc]
    rw [e, hB]
    simp [List.append_assoc]
  obtain ⟨hk, hyS⟩ := occAux_step_succ s.tail [] s.head hnd hpi hoi h₁
  rw [hk] at h₁
  obtain ⟨hM₁, hb₁, hfb₁, hkb₁⟩ := occAux_data _ _ _ h₁
  have hPx₁ : P ++ x = P'' ++ x' := by
    have h4 : P ++ (x ++ ki ++ y) ++ S = P'' ++ (x' ++ ki ++ yi) ++ Si :=
      (TState.occ_word h₁).symm.trans hword₁
    have h5 : (P ++ x) ++ (ki ++ (y ++ S)) = (P'' ++ x') ++ (ki ++ (yi ++ Si)) := by
      simpa [List.append_assoc] using h4
    rw [hyS] at h5
    exact List.append_cancel_right h5
  obtain ⟨hxx, hyy⟩ :=
    hC.maxOcc_unique hM₁ hMn hPx₁ hyS hb₁ (RankCtx.fracPower_core hfb₁) hkb₁
  have hPP : P = P'' := by
    rw [hxx] at hPx₁
    exact List.append_cancel_right hPx₁
  have hSS : S = Si := by
    rw [hyy] at hyS
    exact List.append_cancel_left hyS
  obtain ⟨w₀, hw₀, hrp⟩ := hv.rotate_pow halpos
  obtain ⟨c, hcdef⟩ : ∃ c, c = winv C.inv (a.rotate (xp ++ kp ++ yp).length) := ⟨_, rfl⟩
  rw [← hcdef] at hrp
  have hr : a.rotate (xp ++ kp ++ yp).length ∈ C.Root := hC.root_rotate a ha _
  have hc : c ∈ C.Root := by
    rw [hcdef]
    exact hC.root_inv _ hr
  have hcl : c.length = bp.length := by
    rw [hcdef, winv_length, List.length_rotate, hal]
  have hcpos : 0 < c.length := by
    rw [hcl]
    exact hbl
  have hlen := hv.length
  have hcost := hC.cost_remainder ha hv T
  obtain ⟨hcsD, hcsE, hcsL⟩ := hC.cost_sides ha hv T
  rw [hal] at hlen hcost hcsD hcsE
  have iE₁ : E₁ <:+: (List.replicate C.n c).flatten := by
    rw [← hrp]
    exact ⟨winv C.inv (xp ++ kp ++ yp) ++ D₂ ++ v', [], by simp [T.hv, List.append_assoc]⟩
  have hE₁ : E₁.length < C.S * c.length :=
    hC.runs T.side_E₁ hc ⟨C.n, iE₁⟩ ⟨[], [], by simp⟩
  have hE₁' : E₁.length < C.S * bp.length := by
    rw [hcl] at hE₁
    exact hE₁
  obtain ⟨ρ, δ, hv's, hδ⟩ := pow_split_right (m₁ := 2 * C.S + C.τ + 1) (m₂ := C.τ + 1) hcpos
    (show (winv C.inv (xp ++ kp ++ yp) ++ D₂) ++ v' ++ E₁ = (List.replicate C.n c).flatten by
      rw [← hrp, T.hv]
      simp [List.append_assoc])
    (by rw [hcl, e5]; omega) (by rw [hcl, e4]; omega)
  have hδl : δ.length + E₁.length = (2 * C.S + C.τ + 1) * bp.length := by
    have h := congrArg List.length hδ
    rw [List.length_append, length_flatten_replicate, hcl] at h
    exact h
  have hsuf : cj <:+ δ :=
    List.suffix_of_suffix_length_le ⟨qj, hvq.symm⟩
      ⟨ρ ++ (List.replicate (C.τ + 1) c).flatten, hv's.symm⟩ (by omega)
  obtain ⟨δ₀, hδ₀⟩ := hsuf
  have hδ₀l : C.S * c.length ≤ δ₀.length := by
    have h := congrArg List.length hδ₀
    rw [List.length_append] at h
    rw [hcl]
    omega
  have hfδ₀ : FracPower c δ₀ := by
    refine ⟨C.n, ?_⟩
    rw [← hrp]
    exact ⟨winv C.inv (xp ++ kp ++ yp) ++ D₂ ++ ρ ++ (List.replicate (C.τ + 1) c).flatten,
      cj ++ E₁, by rw [T.hv, hv's, ← hδ₀]; simp [List.append_assoc]⟩
  have hP'' : P'' =
      (L' ++ D₃ ++ ρ) ++ (List.replicate C.τ c).flatten ++ (c ++ [] ++ (δ₀ ++ A)) := by
    have h3 : ((L' ++ D₃ ++ ρ) ++ (List.replicate C.τ c).flatten ++ (c ++ [] ++ (δ₀ ++ A))) ++
        x' = P'' ++ x' := by
      rw [← hB, hv's, ← hδ₀, flatten_replicate_succ']
      have h4 : A ++ x' = cj ++ E₃ ++ Mr := hcj.symm
      simp only [List.append_assoc, List.nil_append]
      rw [h4]
      simp [List.append_assoc]
    exact (List.append_cancel_right h3).symm
  have hY : δ ++ E₃ ++ R' = (δ₀ ++ A) ++ ((x' ++ ki ++ yi) ++ Si) := by
    rw [hR', ← hδ₀]
    have e : δ₀ ++ cj ++ E₃ ++ (Mr ++ (ki ++ yi ++ Si)) =
        δ₀ ++ (cj ++ E₃ ++ Mr) ++ (ki ++ yi ++ Si) := by
      simp [List.append_assoc]
    rw [e, hcj]
    simp [List.append_assoc]
  have c1 : C.cls (δ ++ E₃ ++ R') =
      C.cls (List.replicate (2 * C.S + C.τ + 1) c).flatten * C.cls Sp := by
    rw [← hδ, T.hR]
    simp only [hC.cls_append]
    rw [← hC.tri_cls E₁ E₂ E₃ T.triE]
    simp only [mul_assoc]
  refine ⟨a.rotate (xp ++ kp ++ yp).length, w₀, L' ++ D₃ ++ ρ, δ₀ ++ A, hr,
    by rw [List.length_rotate, hal], hw₀, ⟨δ₀, c, hc, hfδ₀, ⟨[], A, by simp⟩, hδ₀l⟩, ?_, ?_⟩
  · rw [hPP, hP'', hcdef]
  · rw [hk, hxx, hyy, hSS, ← hcdef, hC.cls_append, ← hY, c1]

theorem TState.remainder_block_left [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {i p : ι} (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup)
    (hip : succOf i s.labels = some p)
    {Pp xp kp yp Sp bp : List α} (hop : s.Occ C p Pp xp kp yp Sp bp)
    (hμp : (xp ++ kp ++ yp).length + (3 * C.S + 2 * C.τ + 2) * bp.length ≤ C.n * bp.length)
    {P x k y S b : List α} (h₁ : (s.step C p).Occ C i P x k y S b) :
    ∃ a w₀ X N, a ∈ C.Root ∧ a.length = bp.length ∧
      (xp ++ kp ++ yp) ++ w₀ = (List.replicate C.n a).flatten ∧ C.Sep N ∧
      S = (N ++ [] ++ winv C.inv a) ++ (List.replicate C.τ (winv C.inv a)).flatten ++ X ∧
      C.cls ((P ++ (x ++ k ++ y)) ++ N ++ winv C.inv a) =
        C.cls Pp * C.cls (List.replicate (2 * C.S + C.τ + 1) (winv C.inv a)).flatten *
          C.cls (winv C.inv a) := by
  have hi : i ∈ s.labels := succOf_mem_self _ hip
  obtain ⟨hMp, hbp, hfbp, hkbp⟩ := occAux_data _ _ _ hop
  have hτ1 := hC.tau_pos hbp
  have hbl := (hC.root_primitive bp hbp).length_pos
  have e1 : (C.τ + 1) * bp.length = C.τ * bp.length + bp.length := by ring
  have e4 : (2 * C.S + C.τ + 1 + (C.τ + 1)) * bp.length =
      2 * (C.S * bp.length) + 2 * (C.τ * bp.length) + 2 * bp.length := by ring
  have e6 : (3 * C.S + 2 * C.τ + 2) * bp.length =
      3 * (C.S * bp.length) + 2 * (C.τ * bp.length) + 2 * bp.length := by ring
  have e5 : (2 * C.S + C.τ + 1) * bp.length =
      2 * (C.S * bp.length) + C.τ * bp.length + bp.length := by ring
  have hTm : bp.length ≤ C.τ * bp.length := Nat.le_mul_of_pos_left _ hτ1
  have hu : (xp ++ kp ++ yp).length = xp.length + kp.length + yp.length := by
    simp only [List.length_append]
  obtain ⟨Pi, xi, ki, yi, Si, bi, hoi⟩ := TState.occ_exists hs hi
  obtain ⟨hMi, hbi, hfbi, hkbi⟩ := occAux_data _ _ _ hoi
  have hs' := hs
  obtain ⟨-, ypp, cl, hinv⟩ := hs'
  obtain ⟨N₁, N₂, -, hsN₂, -, -, hPe, hyS⟩ :=
    occAux_adj hC s.tail [] s.head ypp cl hinv hnd hip hoi hop
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ha, hv, h1, h2, T, hv'⟩ :=
    TState.turn_data hC hτS hs hop
  have hal : a.length = bp.length :=
    hC.root_length_eq hbp ha hfbp (RankCtx.IsCompl.fracPower hv) (by omega)
  have hA : Pp ++ (xp ++ kp ++ yp) ++ Sp ∈ C.Can := by
    rw [← TState.occ_word hop]
    exact hs.1
  obtain ⟨Ml, -, -, hL', y', S', A, ch, qh, hB, hMn, -, hvq, hch, hchl⟩ :=
    hC.after_left ha hA hMp hv h1 h2 T hv' hPe hsN₂ hMi hyS hbi hfbi hkbi hSle
  rw [winv_length, hal] at hchl
  have hword₁ : (s.step C p).word = Pi ++ (xi ++ ki ++ y') ++ S' := by
    rw [TState.step_word_of_occ hC hS1 hSle hτS s hs hop ha hv, T.hres, hL']
    have e : (Pi ++ xi ++ ki) ++ Ml ++ D₃ ++ v' ++ E₃ ++ R' =
        (Pi ++ xi ++ ki) ++ (Ml ++ (D₃ ++ v' ++ E₃ ++ R')) := by
      simp [List.append_assoc]
    rw [e, hB]
    simp [List.append_assoc]
  obtain ⟨hk, hPx⟩ := occAux_step_pred s.tail [] s.head hnd hip hoi h₁
  rw [hk] at h₁
  obtain ⟨hM₁, hb₁, hfb₁, hkb₁⟩ := occAux_data _ _ _ h₁
  have hyS₁ : y ++ S = y' ++ S' := by
    have h4 : P ++ (x ++ ki ++ y) ++ S = Pi ++ (xi ++ ki ++ y') ++ S' :=
      (TState.occ_word h₁).symm.trans hword₁
    have h5 : ((P ++ x) ++ ki) ++ (y ++ S) = ((Pi ++ xi) ++ ki) ++ (y' ++ S') := by
      simpa [List.append_assoc] using h4
    rw [hPx] at h5
    exact List.append_cancel_left h5
  obtain ⟨hxx, hyy⟩ :=
    hC.maxOcc_unique hM₁ hMn hPx hyS₁ hb₁ (RankCtx.fracPower_core hfb₁) hkb₁
  have hPP : P = Pi := by
    rw [hxx] at hPx
    exact List.append_cancel_right hPx
  have hSS : S = S' := by
    rw [hyy] at hyS₁
    exact List.append_cancel_left hyS₁
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hc₀pos : 0 < (winv C.inv a).length := by
    rw [hc₀l, hal]
    exact hbl
  have hlen := hv.length
  have hcost := hC.cost_remainder ha hv T
  obtain ⟨hcsD, hcsE, hcsL⟩ := hC.cost_sides ha hv T
  rw [hal] at hlen hcost hcsD hcsE
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have iD₂ : D₂ <:+: v := ⟨[], v' ++ E₁, by simp [T.hv]⟩
  have hD₂ : D₂.length < C.S * (winv C.inv a).length :=
    hC.runs T.side_D₂ hc₀ ⟨C.n, iD₂.trans hvb.isInfix⟩ ⟨[], [], by simp⟩
  have hD₂' : D₂.length < C.S * bp.length := by
    rw [hc₀l, hal] at hD₂
    exact hD₂
  obtain ⟨δ, ρ, hv's, hδ⟩ := pow_split (m₁ := 2 * C.S + C.τ + 1) (m₂ := C.τ + 1) hc₀pos
    (show D₂ ++ v' ++ (E₁ ++ winv C.inv (xp ++ kp ++ yp)) =
        (List.replicate C.n (winv C.inv a)).flatten by
      rw [← hv.append_winv, T.hv]
      simp [List.append_assoc])
    (by rw [hc₀l, hal, e5]; omega) (by rw [hc₀l, hal, e4]; omega)
  have hδl : D₂.length + δ.length = (2 * C.S + C.τ + 1) * bp.length := by
    have h := congrArg List.length hδ
    rw [List.length_append, length_flatten_replicate, hc₀l, hal] at h
    exact h
  have hδv : δ <+: v' :=
    ⟨(List.replicate (C.τ + 1) (winv C.inv a)).flatten ++ ρ, by
      rw [hv's]
      simp [List.append_assoc]⟩
  have hpre : ch <+: δ := List.prefix_of_prefix_length_le ⟨qh, hvq.symm⟩ hδv (by omega)
  obtain ⟨δ₀, hδ₀⟩ := hpre
  have hδ₀l : C.S * (winv C.inv a).length ≤ δ₀.length := by
    have h := congrArg List.length hδ₀
    rw [List.length_append] at h
    rw [hc₀l, hal]
    omega
  have hfδ₀ : FracPower (winv C.inv a) δ₀ := by
    refine ⟨C.n, ?_⟩
    rw [← hv.append_winv]
    exact ⟨D₂ ++ ch, (List.replicate (C.τ + 1) (winv C.inv a)).flatten ++ ρ ++ E₁ ++
      winv C.inv (xp ++ kp ++ yp), by rw [T.hv, hv's, ← hδ₀]; simp [List.append_assoc]⟩
  have hS' : S' = ((A ++ δ₀) ++ [] ++ winv C.inv a) ++
      (List.replicate C.τ (winv C.inv a)).flatten ++ (ρ ++ E₃ ++ R') := by
    have h3 : y' ++ S' = y' ++ (((A ++ δ₀) ++ [] ++ winv C.inv a) ++
        (List.replicate C.τ (winv C.inv a)).flatten ++ (ρ ++ E₃ ++ R')) := by
      rw [← hB, hv's, ← hδ₀, List.replicate_succ, List.flatten_cons]
      have e : y' ++ (((A ++ δ₀) ++ [] ++ winv C.inv a) ++
          (List.replicate C.τ (winv C.inv a)).flatten ++ (ρ ++ E₃ ++ R')) =
          (y' ++ A) ++ (δ₀ ++ winv C.inv a ++ (List.replicate C.τ (winv C.inv a)).flatten ++
            (ρ ++ E₃ ++ R')) := by
        simp [List.append_assoc]
      rw [e, ← hch]
      simp [List.append_assoc]
    exact List.append_cancel_left h3
  have hW : (Pi ++ (xi ++ ki ++ y')) ++ (A ++ δ₀) = L' ++ D₃ ++ δ := by
    rw [hL', ← hδ₀]
    have e : (Pi ++ xi ++ ki) ++ Ml ++ D₃ ++ (ch ++ δ₀) =
        (Pi ++ xi ++ ki) ++ (Ml ++ D₃ ++ ch) ++ δ₀ := by
      simp [List.append_assoc]
    rw [e, hch]
    simp [List.append_assoc]
  have c1 : C.cls (L' ++ D₃ ++ δ) =
      C.cls Pp * C.cls (List.replicate (2 * C.S + C.τ + 1) (winv C.inv a)).flatten := by
    rw [← hδ, T.hL]
    simp only [hC.cls_append]
    rw [← hC.tri_cls D₁ D₂ D₃ T.triD]
    simp only [mul_assoc]
  have hv2 := hv
  obtain ⟨w₀, hw₀, -⟩ := hv2
  refine ⟨a, w₀, ρ ++ E₃ ++ R', A ++ δ₀, ha, hal, hw₀,
    ⟨δ₀, winv C.inv a, hc₀, hfδ₀, ⟨A, [], by simp⟩, hδ₀l⟩, ?_, ?_⟩
  · rw [hSS, hS']
  · rw [hPP, hxx, hk, hyy, hC.cls_append, hW, c1]

theorem TState.compl_frozen_left [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {q p i : ι} (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup)
    (hqp : succOf q s.labels = some p) (hpi : succOf p s.labels = some i)
    {Pp xp kp yp Sp bp : List α} (hop : s.Occ C p Pp xp kp yp Sp bp)
    (hμp : (xp ++ kp ++ yp).length + (3 * C.S + 2 * C.τ + 2) * bp.length ≤ C.n * bp.length)
    {Pp' xp' kp' yp' Sp' bp' : List α} (hop' : (s.step C q).Occ C p Pp' xp' kp' yp' Sp' bp')
    (hμp' : (xp' ++ kp' ++ yp').length + (3 * C.S + 2 * C.τ + 2) * bp'.length ≤ C.n * bp'.length)
    {P x k y S b : List α} (h₁ : (s.step C p).Occ C i P x k y S b)
    (hμ : (x ++ k ++ y).length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    {P' w S' : List α} (hhat : C.HatOcc P (x ++ k ++ y) S P' w S')
    {Pq xq kq yq Sq bq : List α} (h₂ : ((s.step C p).step C q).Occ C i Pq xq kq yq Sq bq)
    {Pq' wq Sq' : List α} (hhatq : C.HatOcc Pq (xq ++ kq ++ yq) Sq Pq' wq Sq') :
    wq = w := by
  have hqp' : q ≠ p := succOf_ne s.labels hnd hqp
  have hqi' : q ≠ i := by
    intro e
    rw [e] at hqp
    exact succOf_asymm s.labels hnd hpi hqp
  obtain ⟨-, hbp, -, hkbp⟩ := occAux_data _ _ _ hop
  have hτ1 := hC.tau_pos hbp
  have e1 : (C.τ + 1) * bp.length = C.τ * bp.length + bp.length := by ring
  have hTm : bp.length ≤ C.τ * bp.length := Nat.le_mul_of_pos_left _ hτ1
  have hs₁ := TState.invG_step hC hS1 hSle hτS p s hs
  have hnd₁ : (s.step C p).labels.Nodup := by
    rw [TState.labels_step]
    exact hnd.erase p
  have hs' := TState.invG_step hC hS1 hSle hτS q s hs
  have hnd' : (s.step C q).labels.Nodup := by
    rw [TState.labels_step]
    exact hnd.erase q
  have hcomm : (s.step C p).step C q = (s.step C q).step C p :=
    TState.step_comm_of_invG hC hS1 hSle hτS hs (Ne.symm hqp')
  obtain ⟨hkp, hySp⟩ :=
    occAux_step_after s.tail [] s.head hnd (before_of_succOf _ hqp) hop hop'
  obtain ⟨Pr, xr, yr, Sr, br, hor, hbr, -, -, -, hyr⟩ :=
    TState.occ_step hC hS1 hSle hτS (Ne.symm hqp') s hs hop
  obtain ⟨-, -, -, hyp, -, hbl'⟩ := TState.occ_unique hC hop' hor
  have hypl : yp'.length = yp.length := by
    rw [hyp]
    refine hyr (fun e => ?_)
    rw [hpi] at e
    exact hqi' (Option.some.inj e).symm
  obtain ⟨hyp', hSp'⟩ := List.append_inj hySp hypl
  have hbb : bp'.length = bp.length := by rw [← hbl', hbr]
  have hpi₂ : succOf p (s.step C q).labels = some i := by
    rw [TState.labels_step,
      succOf_erase hqp' _ (by rw [hpi]; exact fun e => hqi' (Option.some.inj e).symm), hpi]
  have hqi₁ : succOf q (s.step C p).labels = some i := by
    rw [TState.labels_step, succOf_erase_succ s.labels hnd hqp, hpi]
  have hxx : xq = x := TState.frozen_left_two hC hS1 hSle hτS hs hnd hqp hpi h₁ h₂
  obtain ⟨hkk, hySq⟩ := occAux_step_after (s.step C p).tail [] (s.step C p).head hnd₁
    (before_of_succOf _ hqi₁) h₁ h₂
  obtain ⟨Pr₁, xr₁, yr₁, Sr₁, br₁, hor₁, -, -, -, -, hyr₁⟩ :=
    TState.occ_step hC hS1 hSle hτS (Ne.symm hqi') (s.step C p) hs₁ h₁
  obtain ⟨-, -, -, hyq, -, -⟩ := TState.occ_unique hC h₂ hor₁
  have hyl : yq.length = y.length := by
    rw [hyq]
    exact hyr₁ (succOf_asymm _ hnd₁ hqi₁)
  obtain ⟨hyy, hSS⟩ := List.append_inj hySq hyl
  obtain ⟨r, w₀, X, N, hr, hrl, hw₀, hsN, hP, hcls⟩ :=
    TState.remainder_block_right hC hS1 hSle hτS s hs hnd hpi hop hμp h₁
  rw [hcomm] at h₂
  obtain ⟨r₂, w₂, X₂, N₂, hr₂, hrl₂, hw₂, -, hPq, hcls₂⟩ :=
    TState.remainder_block_right hC hS1 hSle hτS (s.step C q) hs' hnd' hpi₂ hop' hμp' h₂
  rw [hkp, hyp'] at hw₂
  have hrr : r₂ = r :=
    suffix_root_eq (p := kp ++ yp) (r := w₀ ++ xp) (r' := w₂ ++ xp')
      (by rw [hw₀]; simp [List.append_assoc]) (by rw [hw₂]; simp [List.append_assoc])
      (by rw [hrl₂, hrl, hbb]) (by rw [hrl, List.length_append]; omega)
  rw [hrr, hSp'] at hcls₂
  rw [hrr] at hPq
  obtain ⟨c, hcdef⟩ : ∃ c, c = winv C.inv r := ⟨_, rfl⟩
  rw [← hcdef] at hP hPq hcls hcls₂
  have hc : c ∈ C.Root := by
    rw [hcdef]
    exact hC.root_inv _ hr
  have hA : P ++ (x ++ k ++ y) ++ S ∈ C.Can := by
    rw [← TState.occ_word h₁]
    exact hs₁.1
  have hs₂ := TState.invG_step hC hS1 hSle hτS p (s.step C q) hs'
  have hAq : Pq ++ (xq ++ kq ++ yq) ++ Sq ∈ C.Can := by
    rw [← TState.occ_word h₂]
    exact hs₂.1
  rw [hxx, hkk, hyy, hSS] at hAq hcls₂ hhatq
  have m₁ : X ++ (List.replicate C.τ c).flatten ++ (c ++ (N ++ ((x ++ k ++ y) ++ S))) ∈
      C.Can := by
    have e : X ++ (List.replicate C.τ c).flatten ++ (c ++ (N ++ ((x ++ k ++ y) ++ S))) =
        P ++ (x ++ k ++ y) ++ S := by
      rw [hP]
      simp [List.append_assoc]
    rw [e]
    exact hA
  have m₂ : X₂ ++ (List.replicate C.τ c).flatten ++ (c ++ (N₂ ++ ((x ++ k ++ y) ++ S))) ∈
      C.Can := by
    have e : X₂ ++ (List.replicate C.τ c).flatten ++ (c ++ (N₂ ++ ((x ++ k ++ y) ++ S))) =
        Pq ++ (x ++ k ++ y) ++ S := by
      rw [hPq]
      simp [List.append_assoc]
    rw [e]
    exact hAq
  have hZ := hC.right_determined hc m₁ m₂ (hcls.trans hcls₂.symm)
  have hNN : N₂ = N := by
    have h3 := List.append_cancel_left hZ
    exact (List.append_cancel_right h3).symm
  rw [hNN] at hPq
  rw [hPq] at hhatq
  obtain ⟨hM₁, hb₁, hfb₁, hkb₁⟩ := occAux_data _ _ _ h₁
  rw [hP] at hhat hA hM₁
  exact hC.hat_local_left hSle hc hsN hA hM₁ hb₁ hfb₁ (by simp only [List.length_append]; omega) hμ
    hhat hhatq

theorem TState.compl_frozen_right [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {i p q : ι} (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup)
    (hip : succOf i s.labels = some p) (hpq : succOf p s.labels = some q)
    {Pp xp kp yp Sp bp : List α} (hop : s.Occ C p Pp xp kp yp Sp bp)
    (hμp : (xp ++ kp ++ yp).length + (3 * C.S + 2 * C.τ + 2) * bp.length ≤ C.n * bp.length)
    {Pp' xp' kp' yp' Sp' bp' : List α} (hop' : (s.step C q).Occ C p Pp' xp' kp' yp' Sp' bp')
    (hμp' : (xp' ++ kp' ++ yp').length + (3 * C.S + 2 * C.τ + 2) * bp'.length ≤ C.n * bp'.length)
    {P x k y S b : List α} (h₁ : (s.step C p).Occ C i P x k y S b)
    (hμ : (x ++ k ++ y).length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    {P' w S' : List α} (hhat : C.HatOcc P (x ++ k ++ y) S P' w S')
    {Pq xq kq yq Sq bq : List α} (h₂ : ((s.step C p).step C q).Occ C i Pq xq kq yq Sq bq)
    {Pq' wq Sq' : List α} (hhatq : C.HatOcc Pq (xq ++ kq ++ yq) Sq Pq' wq Sq') :
    wq = w := by
  have hpq' : p ≠ q := succOf_ne s.labels hnd hpq
  have hiq' : i ≠ q := by
    intro e
    rw [← e] at hpq
    exact succOf_asymm s.labels hnd hip hpq
  obtain ⟨-, hbp, -, hkbp⟩ := occAux_data _ _ _ hop
  have hτ1 := hC.tau_pos hbp
  have e1 : (C.τ + 1) * bp.length = C.τ * bp.length + bp.length := by ring
  have hTm : bp.length ≤ C.τ * bp.length := Nat.le_mul_of_pos_left _ hτ1
  have hs₁ := TState.invG_step hC hS1 hSle hτS p s hs
  have hnd₁ : (s.step C p).labels.Nodup := by
    rw [TState.labels_step]
    exact hnd.erase p
  have hs' := TState.invG_step hC hS1 hSle hτS q s hs
  have hnd' : (s.step C q).labels.Nodup := by
    rw [TState.labels_step]
    exact hnd.erase q
  have hcomm : (s.step C p).step C q = (s.step C q).step C p :=
    TState.step_comm_of_invG hC hS1 hSle hτS hs hpq'
  obtain ⟨hkp, hPxp⟩ :=
    occAux_step_before s.tail [] s.head hnd (before_of_succOf _ hpq) hop hop'
  obtain ⟨Pr, xr, yr, Sr, br, hor, hbr, -, -, hxr, -⟩ := TState.occ_step hC hS1 hSle hτS hpq' s hs hop
  obtain ⟨-, hxp, -, -, -, hbl'⟩ := TState.occ_unique hC hop' hor
  have hxpl : xp'.length = xp.length := by
    rw [hxp]
    refine hxr (fun e => ?_)
    exact succOf_asymm _ hnd hpq (succOf_of_predOf hnd e)
  obtain ⟨hPp', hxp'⟩ := List.append_inj' hPxp hxpl
  have hbb : bp'.length = bp.length := by rw [← hbl', hbr]
  have hip₂ : succOf i (s.step C q).labels = some p := by
    rw [TState.labels_step,
      succOf_erase (Ne.symm hiq') _ (by rw [hip]; exact fun e => hpq' (Option.some.inj e)), hip]
  have hiq₁ : succOf i (s.step C p).labels = some q := by
    rw [TState.labels_step, succOf_erase_succ s.labels hnd hip, hpq]
  have hyy : yq = y := TState.frozen_right_two hC hS1 hSle hτS hs hnd hip hpq h₁ h₂
  obtain ⟨hkk, hPxq⟩ := occAux_step_before (s.step C p).tail [] (s.step C p).head hnd₁
    (before_of_succOf _ hiq₁) h₁ h₂
  obtain ⟨Pr₁, xr₁, yr₁, Sr₁, br₁, hor₁, -, -, -, hxr₁, -⟩ :=
    TState.occ_step hC hS1 hSle hτS hiq' (s.step C p) hs₁ h₁
  obtain ⟨-, hxq, -, -, -, -⟩ := TState.occ_unique hC h₂ hor₁
  have hxl : xq.length = x.length := by
    rw [hxq]
    refine hxr₁ (fun e => ?_)
    exact succOf_asymm _ hnd₁ hiq₁ (succOf_of_predOf hnd₁ e)
  obtain ⟨hPP, hxx⟩ := List.append_inj' hPxq hxl
  obtain ⟨a, w₀, X, N, ha, hal, hw₀, hsN, hS, hcls⟩ :=
    TState.remainder_block_left hC hS1 hSle hτS s hs hnd hip hop hμp h₁
  rw [hcomm] at h₂
  obtain ⟨a₂, w₂, X₂, N₂, ha₂, hal₂, hw₂, -, hSq, hcls₂⟩ :=
    TState.remainder_block_left hC hS1 hSle hτS (s.step C q) hs' hnd' hip₂ hop' hμp' h₂
  rw [hxp', hkp] at hw₂
  have haa : a₂ = a :=
    prefix_root_eq (p := xp ++ kp) (r := yp ++ w₀) (r' := yp' ++ w₂)
      (by rw [← hw₀]; simp [List.append_assoc]) (by rw [← hw₂]; simp [List.append_assoc])
      (by rw [hal₂, hal, hbb]) (by rw [hal, List.length_append]; omega)
  rw [haa, hPp'] at hcls₂
  rw [haa] at hSq
  obtain ⟨c, hcdef⟩ : ∃ c, c = winv C.inv a := ⟨_, rfl⟩
  rw [← hcdef] at hS hSq hcls hcls₂
  have hc : c ∈ C.Root := by
    rw [hcdef]
    exact hC.root_inv _ ha
  have hA : P ++ (x ++ k ++ y) ++ S ∈ C.Can := by
    rw [← TState.occ_word h₁]
    exact hs₁.1
  have hs₂ := TState.invG_step hC hS1 hSle hτS p (s.step C q) hs'
  have hAq : Pq ++ (xq ++ kq ++ yq) ++ Sq ∈ C.Can := by
    rw [← TState.occ_word h₂]
    exact hs₂.1
  rw [hPP, hxx, hkk, hyy] at hAq hcls₂ hhatq
  have m₁ : ((P ++ (x ++ k ++ y)) ++ N ++ c) ++ (List.replicate C.τ c).flatten ++ X ∈
      C.Can := by
    have e : ((P ++ (x ++ k ++ y)) ++ N ++ c) ++ (List.replicate C.τ c).flatten ++ X =
        P ++ (x ++ k ++ y) ++ S := by
      rw [hS]
      simp [List.append_assoc]
    rw [e]
    exact hA
  have m₂ : ((P ++ (x ++ k ++ y)) ++ N₂ ++ c) ++ (List.replicate C.τ c).flatten ++ X₂ ∈
      C.Can := by
    have e : ((P ++ (x ++ k ++ y)) ++ N₂ ++ c) ++ (List.replicate C.τ c).flatten ++ X₂ =
        P ++ (x ++ k ++ y) ++ Sq := by
      rw [hSq]
      simp [List.append_assoc]
    rw [e]
    exact hAq
  have hW := hC.left_determined hc m₁ m₂ (hcls.trans hcls₂.symm)
  have hNN : N₂ = N := by
    have h3 := List.append_cancel_right hW
    exact (List.append_cancel_left h3).symm
  rw [hNN] at hSq
  rw [hSq] at hhatq
  obtain ⟨hM₁, hb₁, hfb₁, hkb₁⟩ := occAux_data _ _ _ h₁
  rw [hS] at hhat hA hM₁
  exact hC.hat_local_right hSle hc hsN hA hM₁ hb₁ hfb₁ (by simp only [List.length_append]; omega) hμ
    hhat hhatq

end BurnsideOdd
