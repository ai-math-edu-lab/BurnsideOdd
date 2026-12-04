import BurnsideOdd.LemF12C1

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace BurnsideOdd

variable {α ι : Type*}

theorem TState.occ_step_succ_hf12 [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2)
    (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup) {i j : ι}
    (hij : succOf i s.labels = some j)
    {P x k y S b : List α} (h : s.Occ C i P x k y S b)
    {P₂ x₂ k₂ y₂ S₂ b₂ : List α} (h₂ : s.Occ C j P₂ x₂ k₂ y₂ S₂ b₂)
    (hbb : b₂.length = b.length)
    (HY : ∀ c ∈ C.Root, FracPower c (x₂ ++ k₂ ++ y₂) → ∀ w, FracPower b w →
      FracPower (winv C.inv c) w → 2 * w.length < b.length)
    {Q x' k' y' S' b' : List α} (h' : (s.step C j).Occ C i Q x' k' y' S' b') :
    k' = k ∧ x' = x ∧ 2 * y'.length < 2 * y.length + (2 * (C.S * b.length) + b.length) := by
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ h
  obtain ⟨hM₂, hb₂, hfb₂, hkb₂⟩ := occAux_data _ _ _ h₂
  obtain ⟨hM', -, -, -⟩ := occAux_data _ _ _ h'
  have hs' := hs
  obtain ⟨-, yp, cl, hi⟩ := hs'
  obtain ⟨N₁, N₂, -, hsN₂, -, -, hP₂, hyS⟩ :=
    occAux_adj hC s.tail [] s.head yp cl hi hnd hij h h₂
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ha, hv, h1, h2, T, hv'⟩ :=
    TState.turn_data hC hτS hs h₂
  have hu₂ : (x₂ ++ k₂ ++ y₂).length = x₂.length + k₂.length + y₂.length := by
    simp only [List.length_append]
  have hal : a.length = b₂.length :=
    hC.root_length_eq hb₂ ha hfb₂ (RankCtx.IsCompl.fracPower hv) (by omega)
  have hA : P₂ ++ (x₂ ++ k₂ ++ y₂) ++ S₂ ∈ C.Can := by
    rw [← TState.occ_word h₂]
    exact hs.1
  obtain ⟨Ml, -, -, hL', y'', S'', hB, hMn, hup, -⟩ :=
    hC.update_left_hf12 ha hA hM₂ hv h1 h2 T hv' hP₂ hsN₂ hM hyS hb hfb hkb hSle (hal.trans hbb)
  obtain ⟨hk', hQx⟩ := occAux_step_pred s.tail [] s.head hnd hij h h'
  subst hk'
  have hw : (s.step C j).word = P ++ (x ++ k' ++ y'') ++ S'' := by
    rw [TState.step_word_of_occ hC hS1 hSle hτS s hs h₂ ha hv, T.hres, hL']
    have e : (P ++ x ++ k') ++ Ml ++ D₃ ++ v' ++ E₃ ++ R' =
        (P ++ x ++ k') ++ (Ml ++ (D₃ ++ v' ++ E₃ ++ R')) := by simp [List.append_assoc]
    rw [e, hB]
    simp [List.append_assoc]
  have hw' := TState.occ_word h'
  have hS : y' ++ S' = y'' ++ S'' := by
    have e1 : (Q ++ x' ++ k') ++ (y' ++ S') = (P ++ x ++ k') ++ (y'' ++ S'') := by
      have := hw'.symm.trans hw
      simpa [List.append_assoc] using this
    rw [hQx] at e1
    exact List.append_cancel_left e1
  have hfb' : FracPower b k' := RankCtx.fracPower_core hfb
  obtain ⟨hxx, hyy⟩ := hC.maxOcc_unique hM' hMn hQx hS hb hfb' hkb
  refine ⟨rfl, ?_, ?_⟩
  ·
    have := congrArg List.length hQx
    exact hxx
  · rw [hyy]; exact hup (HY a ha (RankCtx.IsCompl.fracPower hv))

theorem TState.occ_step_pred_hf12 [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2)
    (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup) {p a : ι}
    (hpa : succOf p s.labels = some a)
    {P x k y S b : List α} (h : s.Occ C a P x k y S b)
    {P₂ x₂ k₂ y₂ S₂ b₂ : List α} (h₂ : s.Occ C p P₂ x₂ k₂ y₂ S₂ b₂)
    (hbb : b₂.length = b.length)
    (HY : ∀ c ∈ C.Root, FracPower c (x₂ ++ k₂ ++ y₂) → ∀ w, FracPower b w →
      FracPower (winv C.inv c) w → 2 * w.length < b.length)
    {Q x' k' y' S' b' : List α} (h' : (s.step C p).Occ C a Q x' k' y' S' b') :
    k' = k ∧ y' = y ∧ 2 * x'.length < 2 * x.length + (2 * (C.S * b.length) + b.length) := by
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ h
  obtain ⟨hM₂, hb₂, hfb₂, hkb₂⟩ := occAux_data _ _ _ h₂
  obtain ⟨hM', -, -, -⟩ := occAux_data _ _ _ h'
  have hs' := hs
  obtain ⟨-, yp, cl, hi⟩ := hs'
  obtain ⟨N₁, N₂, hsN₁, -, hS₂, hPx, -, -⟩ :=
    occAux_adj hC s.tail [] s.head yp cl hi hnd hpa h₂ h
  obtain ⟨c, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', hc, hv, h1, h2, T, hv'⟩ :=
    TState.turn_data hC hτS hs h₂
  have hu₂ : (x₂ ++ k₂ ++ y₂).length = x₂.length + k₂.length + y₂.length := by
    simp only [List.length_append]
  have hcl : c.length = b₂.length :=
    hC.root_length_eq hb₂ hc hfb₂ (RankCtx.IsCompl.fracPower hv) (by omega)
  have hA : P₂ ++ (x₂ ++ k₂ ++ y₂) ++ S₂ ∈ C.Can := by
    rw [← TState.occ_word h₂]
    exact hs.1
  obtain ⟨Mr, -, -, hR', P'', x'', hB, hMn, hup, -⟩ :=
    hC.update_right_hf12 hc hA hM₂ hv h1 h2 T hv' hS₂ hsN₁ hM hPx hb hfb hkb hSle (hcl.trans hbb)
  obtain ⟨hk', hyS⟩ := occAux_step_succ s.tail [] s.head hnd hpa h h'
  subst hk'
  have hw : (s.step C p).word = P'' ++ (x'' ++ k' ++ y) ++ S := by
    rw [TState.step_word_of_occ hC hS1 hSle hτS s hs h₂ hc hv, T.hres, hR']
    have e : L' ++ D₃ ++ v' ++ E₃ ++ (Mr ++ (k' ++ y ++ S)) =
        ((L' ++ D₃ ++ v' ++ E₃) ++ Mr) ++ (k' ++ y ++ S) := by simp [List.append_assoc]
    rw [e, hB]
    simp [List.append_assoc]
  have hw' := TState.occ_word h'
  have hP : P'' ++ x'' = Q ++ x' := by
    have e1 : (P'' ++ x'') ++ (k' ++ (y ++ S)) = (Q ++ x') ++ (k' ++ (y' ++ S')) := by
      have := hw.symm.trans hw'
      simpa [List.append_assoc] using this
    rw [hyS] at e1
    exact List.append_cancel_right e1
  have hfb' : FracPower b k' := RankCtx.fracPower_core hfb
  obtain ⟨hxx, hyy⟩ := hC.maxOcc_unique hMn hM' hP hyS.symm hb hfb' hkb
  refine ⟨rfl, hyy.symm, ?_⟩
  rw [← hxx]; exact hup (HY c hc (RankCtx.IsCompl.fracPower hv))

theorem TState.side_step_succ_u_hf12 [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2)
    (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup) {i j : ι}
    (hij : succOf i s.labels = some j) {P x k y S b : List α} (ho : s.Occ C i P x k y S b)
    {P₂ x₂ k₂ y₂ S₂ b₂ : List α} (h₂ : s.Occ C j P₂ x₂ k₂ y₂ S₂ b₂)
    (hbb : b₂.length = b.length)
    (HY : ∀ c ∈ C.Root, FracPower c (x₂ ++ k₂ ++ y₂) → ∀ w, FracPower b w →
      FracPower (winv C.inv c) w → 2 * w.length < b.length)
    {z z' : List α} {B B' : ℕ} (h : s.Side C [] i z B) (h' : s.Side C [j] i z' B') :
    B = b.length ∧ B' = b.length ∧
      2 * z'.length < 2 * z.length + (2 * (C.S * b.length) + b.length) := by
  have hne : i ≠ j := succOf_ne s.labels hnd hij
  have m₁ : i ∉ ([] : List ι) := by simp
  have m₂ : i ∉ [j] := by simp [hne]
  rw [TState.side_of_not_mem m₁] at h
  rw [TState.side_of_not_mem m₂] at h'
  obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, ho₁, rfl, rfl⟩ := h
  obtain ⟨P₃, x₃, k₃, y₃, S₃, b₃, ho₃, rfl, rfl⟩ := h'
  have ho₁' : s.Occ C i P₁ x₁ k₁ y₁ S₁ b₁ := ho₁
  have ho₃' : (s.step C j).Occ C i P₃ x₃ k₃ y₃ S₃ b₃ := ho₃
  obtain ⟨-, hx, hk, hy, -, hbl⟩ := TState.occ_unique hC ho ho₁'
  obtain ⟨hk₃, hx₃, hn1⟩ :=
    TState.occ_step_succ_hf12 hC hS1 hSle hτS s hs hnd hij ho h₂ hbb HY ho₃'
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ ho
  obtain ⟨-, hb₃, hfb₃, -⟩ := occAux_data _ _ _ ho₃'
  have hbl₃ : b₃.length = b.length := by
    rw [hk₃] at hfb₃
    exact hC.root_length_eq hb hb₃ (RankCtx.fracPower_core hfb) (RankCtx.fracPower_core hfb₃) hkb
  refine ⟨hbl, hbl₃, ?_⟩
  rw [← hx, ← hk, ← hy, hk₃, hx₃]
  simp only [List.length_append]
  omega

theorem TState.side_step_pred_u_hf12 [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2)
    (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup) {i j : ι}
    (hji : succOf j s.labels = some i) {P x k y S b : List α} (ho : s.Occ C i P x k y S b)
    {P₂ x₂ k₂ y₂ S₂ b₂ : List α} (h₂ : s.Occ C j P₂ x₂ k₂ y₂ S₂ b₂)
    (hbb : b₂.length = b.length)
    (HY : ∀ c ∈ C.Root, FracPower c (x₂ ++ k₂ ++ y₂) → ∀ w, FracPower b w →
      FracPower (winv C.inv c) w → 2 * w.length < b.length)
    {z z' : List α} {B B' : ℕ} (h : s.Side C [] i z B) (h' : s.Side C [j] i z' B') :
    B = b.length ∧ B' = b.length ∧
      2 * z'.length < 2 * z.length + (2 * (C.S * b.length) + b.length) := by
  have hne : i ≠ j := fun e => succOf_ne s.labels hnd hji e.symm
  have m₁ : i ∉ ([] : List ι) := by simp
  have m₂ : i ∉ [j] := by simp [hne]
  rw [TState.side_of_not_mem m₁] at h
  rw [TState.side_of_not_mem m₂] at h'
  obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, ho₁, rfl, rfl⟩ := h
  obtain ⟨P₃, x₃, k₃, y₃, S₃, b₃, ho₃, rfl, rfl⟩ := h'
  have ho₁' : s.Occ C i P₁ x₁ k₁ y₁ S₁ b₁ := ho₁
  have ho₃' : (s.step C j).Occ C i P₃ x₃ k₃ y₃ S₃ b₃ := ho₃
  obtain ⟨-, hx, hk, hy, -, hbl⟩ := TState.occ_unique hC ho ho₁'
  obtain ⟨hk₃, hx₃, hn1⟩ :=
    TState.occ_step_pred_hf12 hC hS1 hSle hτS s hs hnd hji ho h₂ hbb HY ho₃'
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ ho
  obtain ⟨-, hb₃, hfb₃, -⟩ := occAux_data _ _ _ ho₃'
  have hbl₃ : b₃.length = b.length := by
    rw [hk₃] at hfb₃
    exact hC.root_length_eq hb hb₃ (RankCtx.fracPower_core hfb) (RankCtx.fracPower_core hfb₃) hkb
  refine ⟨hbl, hbl₃, ?_⟩
  rw [← hx, ← hk, ← hy, hk₃, hx₃]
  simp only [List.length_append]
  omega

theorem TState.compl_step_succ_hf12 [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S)
    (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2)
    {i j : ι} (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup)
    (hij : succOf i s.labels = some j)
    {P x k y S b : List α} (h : s.Occ C i P x k y S b)
    (hμ : (x ++ k ++ y).length + (3 * C.S + 2 * C.τ + 2) * b.length ≤ C.n * b.length)
    (hbb : ∀ P₂ x₂ k₂ y₂ S₂ b₂, s.Occ C j P₂ x₂ k₂ y₂ S₂ b₂ → b₂.length = b.length)
    (HX : ∀ c ∈ C.Root, FracPower c (x ++ k ++ y) → ∀ d ∈ C.Root,
      ∀ P₂ x₂ k₂ y₂ S₂ b₂, s.Occ C j P₂ x₂ k₂ y₂ S₂ b₂ → FracPower d k₂ → ∀ w,
      FracPower (winv C.inv c) w → FracPower d w → 2 * w.length < c.length)
    {P' w S' : List α} (hhat : C.HatOcc P (x ++ k ++ y) S P' w S')
    {Pq xq yq Sq bq : List α} (hq : (s.step C j).Occ C i Pq xq k yq Sq bq)
    {Pq' wq Sq' : List α} (hhatq : C.HatOcc Pq (xq ++ k ++ yq) Sq Pq' wq Sq') :
    2 * w.length < 2 * wq.length + (2 * (C.S * b.length) + b.length) := by
  have hj : j ∈ s.labels := succOf_mem _ hij
  have hne : i ≠ j := succOf_ne s.labels hnd hij
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ h
  have hbl := (hC.root_primitive b hb).length_pos
  have e1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  have e3 : (C.τ + 3) * b.length = C.τ * b.length + 3 * b.length := by ring
  have e4 : (3 * C.S + 2 * C.τ + 2) * b.length =
      3 * (C.S * b.length) + 2 * (C.τ * b.length) + 2 * b.length := by ring
  have e4' : (3 * C.S + C.τ + 1) * b.length =
      3 * (C.S * b.length) + C.τ * b.length + b.length := by ring
  have e5 : (C.S + (C.τ + 1)) * b.length = C.S * b.length + (C.τ + 1) * b.length := by ring
  have hu : (x ++ k ++ y).length = x.length + k.length + y.length := by
    simp only [List.length_append]
  obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, h₂⟩ := TState.occ_exists hs hj
  have hb₂b := hbb _ _ _ _ _ _ h₂
  obtain ⟨hM₂, hb₂, hfb₂, hkb₂⟩ := occAux_data _ _ _ h₂
  have hs' := hs
  obtain ⟨-, yp, cl, hi⟩ := hs'
  obtain ⟨N₁, N₂, hsN₁, -, hS, hPx₂, -, -⟩ :=
    occAux_adj hC s.tail [] s.head yp cl hi hnd hij h h₂
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, ha, hv, T, hLh, hRh, hweq, hMw⟩ :=
    hhat
  have hal : a.length = b.length :=
    hC.root_length_eq hb ha hfb (RankCtx.IsCompl.fracPower hv) (by omega)
  have hA : P ++ (x ++ k ++ y) ++ S ∈ C.Can := by
    rw [← TState.occ_word h]
    exact hs.1
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hc₀pos : 0 < (winv C.inv a).length := by
    rw [hc₀l, hal]
    exact hbl
  obtain ⟨P'', x', kh, sh, N₂', hW₁, hMn, hkh, ⟨hshl, hkhl⟩, hP'', hsN₂', hyS'⟩ :=
    hC.hat_core_right ha hA hM hv (by rw [hal]; omega) (by rw [hal]; omega) T hS hsN₁ hM₂ hPx₂
      hb₂ hfb₂ hkb₂ hSle hLh hRh
  rw [hal] at hkhl hshl
  obtain ⟨-, hE₁s, hvls⟩ := hC.cost_sides ha hv T
  have hlenv := hv.length
  rw [hal] at hE₁s hlenv
  have hv'sh : v'.length = kh.length + sh.length := by rw [hkh, List.length_append]
  have hs₁ := TState.invG_step hC hS1 hSle hτS i s hs
  have hword₁ : (s.step C i).word = P'' ++ (x' ++ k₂ ++ y₂) ++ S₂ := by
    rw [TState.step_word_of_occ hC hS1 hSle hτS s hs h ha hv, hW₁]
  have hj₁ : j ∈ (s.step C i).labels := by
    rw [TState.labels_step]
    exact (List.mem_erase_of_ne (Ne.symm hne)).mpr hj
  obtain ⟨Pj, xj, kj, yj, Sj, bj, hoj⟩ := TState.occ_exists hs₁ hj₁
  obtain ⟨hkj, hySj⟩ := occAux_step_succ s.tail [] s.head hnd hij h₂ hoj
  rw [hkj] at hoj
  obtain ⟨hMj, hbj, hfbj, hkbj⟩ := occAux_data _ _ _ hoj
  have hbjl : bj.length = b₂.length :=
    hC.root_length_eq hb₂ hbj (RankCtx.fracPower_core hfb₂) (RankCtx.fracPower_core hfbj) hkb₂
  have hPj : Pj ++ xj = P'' ++ x' := by
    have h4 : Pj ++ (xj ++ k₂ ++ yj) ++ Sj = P'' ++ (x' ++ k₂ ++ y₂) ++ S₂ :=
      (TState.occ_word hoj).symm.trans hword₁
    have h5 : (Pj ++ xj) ++ (k₂ ++ (yj ++ Sj)) = (P'' ++ x') ++ (k₂ ++ (y₂ ++ S₂)) := by
      simpa [List.append_assoc] using h4
    rw [hySj] at h5
    exact List.append_cancel_right h5
  obtain ⟨hxj, hyj⟩ :=
    hC.maxOcc_unique hMj hMn hPj hySj hbj (RankCtx.fracPower_core hfbj) hkbj
  have hPj' : Pj = P'' := by
    rw [hxj] at hPj
    exact List.append_cancel_right hPj
  have hSj' : Sj = S₂ := by
    rw [hyj] at hySj
    exact List.append_cancel_left hySj
  rw [hPj', hxj, hyj, hSj'] at hoj
  obtain ⟨-, -, hfbj', -⟩ := occAux_data _ _ _ hoj
  obtain ⟨a₂, v₂, L₂, F₁, F₂, F₃, v₂', H₁, H₂, H₃, R₂, ha₂, hv₂, h1₂, h2₂, T₂, hv₂'⟩ :=
    TState.turn_data hC hτS hs₁ hoj
  have ha₂l : a₂.length = bj.length :=
    hC.root_length_eq hbj ha₂ hfbj' (RankCtx.IsCompl.fracPower hv₂)
      (by simp only [List.length_append]; omega)
  have hA₁ : P'' ++ (x' ++ k₂ ++ y₂) ++ S₂ ∈ C.Can := by
    rw [← hword₁]
    exact hs₁.1
  obtain ⟨bh, hbh, hfbh⟩ := hMw.1
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have ikh : kh <:+: v := ⟨D₂, sh ++ E₁, by rw [T.hv, hkh]; simp [List.append_assoc]⟩
  have hfkh : FracPower (winv C.inv a) kh := ⟨C.n, ikh.trans hvb.isInfix⟩
  have ew : x₁ ++ kh ++ (sh ++ w₁) = w := by
    rw [hweq, hkh]
    simp [List.append_assoc]
  have ikw : kh <:+: w := ⟨x₁, sh ++ w₁, ew⟩
  have hfkh' : FracPower bh kh := by
    obtain ⟨nb, hnb⟩ := hfbh
    exact ⟨nb, ikw.trans hnb⟩
  have hbhl : bh.length = b.length := by
    have h3 := hC.root_length_eq hc₀ hbh hfkh hfkh' (by rw [hc₀l, hal]; omega)
    rw [h3, hc₀l, hal]
  have hMw' : C.MaxOcc P' (x₁ ++ kh ++ (sh ++ w₁)) S' := by
    rw [ew]
    exact hMw
  have hfw' : FracPower bh (x₁ ++ kh ++ (sh ++ w₁)) := by
    rw [ew]
    exact hfbh
  have hab : a₂.length = bh.length := by rw [ha₂l, hbjl, hb₂b, hbhl]
  have hrotbh : bh ~r winv C.inv a := FinWide.rot_of_same (by rw [hbhl]; exact hbl)
    (by rw [hbhl, hc₀l, hal]) hfkh' hfkh (by rw [hbhl]; omega)
  have HXbh : ∀ w, FracPower bh w → FracPower a₂ w → 2 * w.length < bh.length := by
    intro w' hw1 hw2
    rw [hbhl, ← hal]
    exact HX a ha (RankCtx.IsCompl.fracPower hv) a₂ ha₂ _ _ _ _ _ _ h₂
      (S47.frac_sub (RankCtx.IsCompl.fracPower hv₂) ⟨x', y₂, rfl⟩) w'
      (FinWide.frac_of_rot hrotbh hw1) hw2
  obtain ⟨Ml, -, -, hL₂, y', S'', hB, hMn₂, -, hlow⟩ :=
    hC.update_left_hf12 ha₂ hA₁ hMn hv₂ h1₂ h2₂ T₂ hv₂' hP'' hsN₂' hMw' hyS' hbh hfw'
      (by rw [hbhl]; omega) hSle hab
  have hfin : C.can (P'' ++ v₂ ++ S₂) = P' ++ (x₁ ++ kh ++ y') ++ S'' := by
    rw [T₂.hres, hL₂]
    have e : (P' ++ x₁ ++ kh) ++ Ml ++ F₃ ++ v₂' ++ H₃ ++ R₂ =
        (P' ++ x₁ ++ kh) ++ (Ml ++ (F₃ ++ v₂' ++ H₃ ++ R₂)) := by
      simp [List.append_assoc]
    rw [e, hB]
    simp [List.append_assoc]
  have hs₂ := TState.invG_step hC hS1 hSle hτS j s hs
  obtain ⟨Pr, xr, yr, Sr, br, hor, -, -, ⟨-, hy2⟩, hxr, -⟩ :=
    TState.occ_step hC hS1 hSle hτS hne s hs h
  obtain ⟨-, hxq, -, hyq, -, -⟩ := TState.occ_unique hC hq hor
  obtain ⟨-, hPxq⟩ := occAux_step_pred s.tail [] s.head hnd hij h hq
  have hxl : xq.length = x.length := by
    rw [hxq]
    exact hxr (fun hp => predOf_succOf_ne s.labels none hnd (fun a ha => by simp at ha) hp hij)
  obtain ⟨hPq', hxq'⟩ := List.append_inj' hPxq hxl
  rw [← hyq] at hy2
  rw [hPq', hxq'] at hhatq hq
  obtain ⟨aq, vq, Lq, G₁, G₂, G₃, vq', K₁, K₂, K₃, Rq', xq₁, wq₁, haq, hvq, Tq, hLq, hRq,
    hwqeq, hMq⟩ := hhatq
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
  have iD₂ : D₂ <:+: v := ⟨[], v' ++ E₁, by simp [T.hv]⟩
  have hD₂ : D₂.length < C.S * (winv C.inv a).length :=
    hC.runs T.side_D₂ hc₀ ⟨C.n, iD₂.trans hvb.isInfix⟩ ⟨[], [], by simp⟩
  obtain ⟨δ, ρ, hkhs, hδ⟩ := pow_split (m₁ := C.S) (m₂ := C.τ + 1) hc₀pos
    (show D₂ ++ kh ++ (sh ++ E₁ ++ winv C.inv (x ++ k ++ y)) =
        (List.replicate C.n (winv C.inv a)).flatten by
      rw [← hv.append_winv, T.hv, hkh]
      simp [List.append_assoc])
    (Nat.le_of_lt hD₂) (by rw [hc₀l, hal]; omega)
  have hvqb : vq <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hvq.append_winv⟩
  have iG₂ : G₂ <:+: vq := ⟨[], vq' ++ K₁, by simp [Tq.hv]⟩
  have hG₂ : G₂.length < C.S * (winv C.inv a).length :=
    hC.runs Tq.side_D₂ hc₀ ⟨C.n, iG₂.trans hvqb.isInfix⟩ ⟨[], [], by simp⟩
  have hcostq := hC.cost_remainder ha hvq Tq
  have hlenq := hvq.length
  obtain ⟨-, hK₁s, hvlqs⟩ := hC.cost_sides ha hvq Tq
  have huq : (x ++ k ++ yq).length = x.length + k.length + yq.length := by
    simp only [List.length_append]
  rw [hal] at hcostq hlenq hK₁s
  obtain ⟨δq, ρq, hvqs, hδq⟩ := pow_split (m₁ := C.S) (m₂ := C.τ + 1) hc₀pos
    (show G₂ ++ vq' ++ (K₁ ++ winv C.inv (x ++ k ++ yq)) =
        (List.replicate C.n (winv C.inv a)).flatten by
      rw [← hvq.append_winv, Tq.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hG₂) (by rw [hc₀l, hal]; omega)
  have hrun : (s.step C i).step C j = (s.step C j).step C i :=
    TState.run_perm_of_invG hC hS1 hSle hτS (List.Perm.swap j i []) (by simp [hne]) s hs
  have hcomm : P' ++ (x₁ ++ kh ++ y') ++ S'' = C.can (P ++ vq ++ Sq) := by
    rw [← hfin, ← TState.step_word_of_occ hC hS1 hSle hτS _ hs₁ hoj ha₂ hv₂, hrun,
      TState.step_word_of_occ hC hS1 hSle hτS _ hs₂ hq ha hvq]
  have hMq' : C.MaxOcc Pq' (xq₁ ++ vq' ++ wq₁) Sq' := by
    rw [← hwqeq]
    exact hMq
  have hid := hC.hat_ident hc₀ T Tq hLh hkhs hδ hMn₂ hLq hRq hvqs hδq hMq' hcomm
  have hwl : w.length = x₁.length + kh.length + (sh ++ w₁).length := by
    rw [← ew]
    simp only [List.length_append]
  have hwql : wq.length = x₁.length + kh.length + y'.length := by
    rw [hwqeq, ← hid]
    simp only [List.length_append]
  have hl2 := hlow HXbh
  rw [hbhl] at hl2
  omega

theorem TState.side_step_succ_v_hf12 [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2)
    (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup) {i j : ι}
    (hij : succOf i s.labels = some j) {P x k y S b : List α} (ho : s.Occ C i P x k y S b)
    (hμ : (x ++ k ++ y).length + (3 * C.S + 2 * C.τ + 2) * b.length ≤ C.n * b.length)
    (hbb : ∀ P₂ x₂ k₂ y₂ S₂ b₂, s.Occ C j P₂ x₂ k₂ y₂ S₂ b₂ → b₂.length = b.length)
    (HX : ∀ c ∈ C.Root, FracPower c (x ++ k ++ y) → ∀ d ∈ C.Root,
      ∀ P₂ x₂ k₂ y₂ S₂ b₂, s.Occ C j P₂ x₂ k₂ y₂ S₂ b₂ → FracPower d k₂ → ∀ w,
      FracPower (winv C.inv c) w → FracPower d w → 2 * w.length < c.length)
    {z z' : List α} {B B' : ℕ} (h : s.Side C [i] i z B) (h' : s.Side C [j, i] i z' B') :
    B = b.length ∧ B' = b.length ∧
      2 * z.length < 2 * z'.length + (2 * (C.S * b.length) + b.length) := by
  have hne : i ≠ j := succOf_ne s.labels hnd hij
  have m₁ : i ∈ [i] := by simp
  have m₂ : i ∈ [j, i] := by simp
  rw [TState.side_of_mem m₁] at h
  rw [TState.side_of_mem m₂] at h'
  obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, P₁', S₁', ho₁, hhat₁, rfl⟩ := h
  obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, P₂', S₂', ho₂, hhat₂, rfl⟩ := h'
  have e₁ : [i].erase i = [] := by simp
  have e₂ : [j, i].erase i = [j] := by simp [Ne.symm hne]
  rw [e₁] at ho₁
  rw [e₂] at ho₂
  have ho₁' : s.Occ C i P₁ x₁ k₁ y₁ S₁ b₁ := ho₁
  have ho₂' : (s.step C j).Occ C i P₂ x₂ k₂ y₂ S₂ b₂ := ho₂
  obtain ⟨hP, hx, hk, hy, hS, hbl⟩ := TState.occ_unique hC ho ho₁'
  rw [← hP, ← hx, ← hk, ← hy, ← hS] at hhat₁
  obtain ⟨hk₂, -⟩ := occAux_step_pred s.tail [] s.head hnd hij ho ho₂'
  rw [hk₂] at ho₂' hhat₂
  have hnear := TState.compl_step_succ_hf12 hC hS1 hSle hτS s hs hnd hij ho hμ hbb HX hhat₁ ho₂' hhat₂
  obtain ⟨-, hbr, hfb, hkb⟩ := occAux_data _ _ _ ho
  obtain ⟨-, hbr₂, hfb₂, -⟩ := occAux_data _ _ _ ho₂'
  have hbl₂ : b₂.length = b.length :=
    hC.root_length_eq hbr hbr₂ (RankCtx.fracPower_core hfb) (RankCtx.fracPower_core hfb₂) hkb
  exact ⟨hbl, hbl₂, hnear⟩

theorem TState.compl_step_pred_hf12 [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {i j : ι} (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup)
    (hji : succOf j s.labels = some i)
    {P x k y S b : List α} (h : s.Occ C i P x k y S b)
    (hμ : (x ++ k ++ y).length + (3 * C.S + 2 * C.τ + 2) * b.length ≤ C.n * b.length)
    (hbb : ∀ P₂ x₂ k₂ y₂ S₂ b₂, s.Occ C j P₂ x₂ k₂ y₂ S₂ b₂ → b₂.length = b.length)
    (HX : ∀ c ∈ C.Root, FracPower c (x ++ k ++ y) → ∀ d ∈ C.Root,
      ∀ P₂ x₂ k₂ y₂ S₂ b₂, s.Occ C j P₂ x₂ k₂ y₂ S₂ b₂ → FracPower d k₂ → ∀ w,
      FracPower (winv C.inv c) w → FracPower d w → 2 * w.length < c.length)
    {P' w S' : List α} (hhat : C.HatOcc P (x ++ k ++ y) S P' w S')
    {Pq xq yq Sq bq : List α} (hq : (s.step C j).Occ C i Pq xq k yq Sq bq)
    {Pq' wq Sq' : List α} (hhatq : C.HatOcc Pq (xq ++ k ++ yq) Sq Pq' wq Sq') :
    2 * w.length < 2 * wq.length + (2 * (C.S * b.length) + b.length) := by
  have hj : j ∈ s.labels := succOf_mem_self _ hji
  have hne : j ≠ i := succOf_ne s.labels hnd hji
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ h
  have hbl := (hC.root_primitive b hb).length_pos
  have e1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  have e3 : (C.τ + 3) * b.length = C.τ * b.length + 3 * b.length := by ring
  have e4 : (3 * C.S + 2 * C.τ + 2) * b.length =
      3 * (C.S * b.length) + 2 * (C.τ * b.length) + 2 * b.length := by ring
  have e4' : (3 * C.S + C.τ + 1) * b.length =
      3 * (C.S * b.length) + C.τ * b.length + b.length := by ring
  have e5 : (C.S + (C.τ + 1)) * b.length = C.S * b.length + (C.τ + 1) * b.length := by ring
  have hu : (x ++ k ++ y).length = x.length + k.length + y.length := by
    simp only [List.length_append]
  obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, h₂⟩ := TState.occ_exists hs hj
  obtain ⟨hM₂, hb₂, hfb₂, hkb₂⟩ := occAux_data _ _ _ h₂
  have hb₂b := hbb _ _ _ _ _ _ h₂
  have hs' := hs
  obtain ⟨-, yp, cl, hi⟩ := hs'
  obtain ⟨N₁, N₂, -, hsN₂, -, -, hPe, hyS⟩ :=
    occAux_adj hC s.tail [] s.head yp cl hi hnd hji h₂ h
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, ha, hv, T, hLh, hRh, hweq, hMw⟩ :=
    hhat
  have hal : a.length = b.length :=
    hC.root_length_eq hb ha hfb (RankCtx.IsCompl.fracPower hv) (by omega)
  have halpos : 0 < a.length := by
    rw [hal]
    exact hbl
  have hA : P ++ (x ++ k ++ y) ++ S ∈ C.Can := by
    rw [← TState.occ_word h]
    exact hs.1
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  obtain ⟨y', S'', sh, kh, N₁', hW₁, hMn, hkh, ⟨hshl, hkhl⟩, hS'', hsN₁', hPx'⟩ :=
    hC.hat_core_left ha hA hM hv (by rw [hal]; omega) (by rw [hal]; omega) T hPe hsN₂ hM₂ hyS
      hb₂ hfb₂ hkb₂ hSle hLh hRh
  rw [hal] at hkhl hshl
  obtain ⟨hD₂s, -, hvls⟩ := hC.cost_sides ha hv T
  have hlenv := hv.length
  rw [hal] at hD₂s hlenv
  have hv'sh : v'.length = sh.length + kh.length := by rw [hkh, List.length_append]
  have hs₁ := TState.invG_step hC hS1 hSle hτS i s hs
  have hword₁ : (s.step C i).word = P₂ ++ (x₂ ++ k₂ ++ y') ++ S'' := by
    rw [TState.step_word_of_occ hC hS1 hSle hτS s hs h ha hv, hW₁]
  have hj₁ : j ∈ (s.step C i).labels := by
    rw [TState.labels_step]
    exact (List.mem_erase_of_ne hne).mpr hj
  obtain ⟨Pj, xj, kj, yj, Sj, bj, hoj⟩ := TState.occ_exists hs₁ hj₁
  obtain ⟨hkj, hPxj⟩ := occAux_step_pred s.tail [] s.head hnd hji h₂ hoj
  rw [hkj] at hoj
  obtain ⟨hMj, hbj, hfbj, hkbj⟩ := occAux_data _ _ _ hoj
  have hbjl : bj.length = b₂.length :=
    hC.root_length_eq hb₂ hbj (RankCtx.fracPower_core hfb₂) (RankCtx.fracPower_core hfbj) hkb₂
  have hySj : yj ++ Sj = y' ++ S'' := by
    have h4 : Pj ++ (xj ++ k₂ ++ yj) ++ Sj = P₂ ++ (x₂ ++ k₂ ++ y') ++ S'' :=
      (TState.occ_word hoj).symm.trans hword₁
    have h5 : ((Pj ++ xj) ++ k₂) ++ (yj ++ Sj) = ((P₂ ++ x₂) ++ k₂) ++ (y' ++ S'') := by
      simpa [List.append_assoc] using h4
    rw [hPxj] at h5
    exact List.append_cancel_left h5
  obtain ⟨hxj, hyj⟩ :=
    hC.maxOcc_unique hMj hMn hPxj hySj hbj (RankCtx.fracPower_core hfbj) hkbj
  have hPj' : Pj = P₂ := by
    rw [hxj] at hPxj
    exact List.append_cancel_right hPxj
  have hSj' : Sj = S'' := by
    rw [hyj] at hySj
    exact List.append_cancel_left hySj
  rw [hPj', hxj, hyj, hSj'] at hoj
  obtain ⟨-, -, hfbj', -⟩ := occAux_data _ _ _ hoj
  obtain ⟨a₂, v₂, L₂, F₁, F₂, F₃, v₂', H₁, H₂, H₃, R₂, ha₂, hv₂, h1₂, h2₂, T₂, hv₂'⟩ :=
    TState.turn_data hC hτS hs₁ hoj
  have ha₂l : a₂.length = bj.length :=
    hC.root_length_eq hbj ha₂ hfbj' (RankCtx.IsCompl.fracPower hv₂)
      (by simp only [List.length_append]; omega)
  have hA₁ : P₂ ++ (x₂ ++ k₂ ++ y') ++ S'' ∈ C.Can := by
    rw [← hword₁]
    exact hs₁.1
  obtain ⟨bh, hbh, hfbh⟩ := hMw.1
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have ikh : kh <:+: v := ⟨D₂ ++ sh, E₁, by rw [T.hv, hkh]; simp [List.append_assoc]⟩
  have hfkh : FracPower (winv C.inv a) kh := ⟨C.n, ikh.trans hvb.isInfix⟩
  have ew : (x₁ ++ sh) ++ kh ++ w₁ = w := by
    rw [hweq, hkh]
    simp [List.append_assoc]
  have ikw : kh <:+: w := ⟨x₁ ++ sh, w₁, ew⟩
  have hfkh' : FracPower bh kh := by
    obtain ⟨nb, hnb⟩ := hfbh
    exact ⟨nb, ikw.trans hnb⟩
  have hbhl : bh.length = b.length := by
    have h3 := hC.root_length_eq hc₀ hbh hfkh hfkh' (by rw [hc₀l, hal]; omega)
    rw [h3, hc₀l, hal]
  have hMw' : C.MaxOcc P' ((x₁ ++ sh) ++ kh ++ w₁) S' := by
    rw [ew]
    exact hMw
  have hfw' : FracPower bh ((x₁ ++ sh) ++ kh ++ w₁) := by
    rw [ew]
    exact hfbh
  have hab : a₂.length = bh.length := by rw [ha₂l, hbjl, hb₂b, hbhl]
  have hrotbh : bh ~r winv C.inv a := FinWide.rot_of_same (by rw [hbhl]; exact hbl)
    (by rw [hbhl, hc₀l, hal]) hfkh' hfkh (by rw [hbhl]; omega)
  have HXbh : ∀ w, FracPower bh w → FracPower a₂ w → 2 * w.length < bh.length := by
    intro w' hw1 hw2
    rw [hbhl, ← hal]
    exact HX a ha (RankCtx.IsCompl.fracPower hv) a₂ ha₂ _ _ _ _ _ _ h₂
      (S47.frac_sub (RankCtx.IsCompl.fracPower hv₂) ⟨x₂, y', rfl⟩) w'
      (FinWide.frac_of_rot hrotbh hw1) hw2
  obtain ⟨Mr, -, -, hR₂, Pn, xn, hBn, hMn₂, -, hlow⟩ :=
    hC.update_right_hf12 ha₂ hA₁ hMn hv₂ h1₂ h2₂ T₂ hv₂' hS'' hsN₁' hMw' hPx' hbh hfw'
      (by rw [hbhl]; omega) hSle hab
  have hfin : C.can (P₂ ++ v₂ ++ S'') = Pn ++ (xn ++ kh ++ w₁) ++ S' := by
    rw [T₂.hres, hR₂]
    have e : L₂ ++ F₃ ++ v₂' ++ H₃ ++ (Mr ++ (kh ++ w₁ ++ S')) =
        ((L₂ ++ F₃ ++ v₂' ++ H₃) ++ Mr) ++ (kh ++ w₁ ++ S') := by
      simp [List.append_assoc]
    rw [e, hBn]
    simp [List.append_assoc]
  have hs₂ := TState.invG_step hC hS1 hSle hτS j s hs
  obtain ⟨Pr, xr, yr, Sr, br, hor, -, ⟨-, hx2⟩, -, -, hyr⟩ :=
    TState.occ_step hC hS1 hSle hτS (Ne.symm hne) s hs h
  obtain ⟨-, hxq, -, hyq, -, -⟩ := TState.occ_unique hC hq hor
  obtain ⟨-, hySq⟩ := occAux_step_succ s.tail [] s.head hnd hji h hq
  have hyl : yq.length = y.length := by
    rw [hyq]
    exact hyr (succOf_asymm s.labels hnd hji)
  obtain ⟨hyq', hSq'⟩ := List.append_inj hySq hyl
  rw [← hxq] at hx2
  rw [hyq', hSq'] at hhatq hq
  obtain ⟨aq, vq, Lq, G₁, G₂, G₃, vq', K₁, K₂, K₃, Rq', xq₁, wq₁, haq, hvq, Tq, hLq, hRq,
    hwqeq, hMq⟩ := hhatq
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
  obtain ⟨ρ, δ, hkhs, hδ⟩ := pow_split_right (m₁ := C.S) (m₂ := C.τ + 1) hcpos
    (show (winv C.inv (x ++ k ++ y) ++ D₂ ++ sh) ++ kh ++ E₁ = (List.replicate C.n c).flatten by
      rw [← hrp, T.hv, hkh]
      simp [List.append_assoc])
    (Nat.le_of_lt hE₁) (by rw [hcl]; omega)
  have iK₁ : K₁ <:+: (List.replicate C.n c).flatten := by
    rw [← hrpq]
    exact ⟨winv C.inv (xq ++ k ++ y) ++ G₂ ++ vq', [], by simp [Tq.hv, List.append_assoc]⟩
  have hK₁ : K₁.length < C.S * c.length :=
    hC.runs Tq.side_E₁ hc ⟨C.n, iK₁⟩ ⟨[], [], by simp⟩
  have hcostq := hC.cost_remainder haq hvq Tq
  have hlenq := hvq.length
  obtain ⟨hG₂s, -, hvlqs⟩ := hC.cost_sides haq hvq Tq
  have huq : (xq ++ k ++ y).length = xq.length + k.length + y.length := by
    simp only [List.length_append]
  rw [haql] at hcostq hlenq hG₂s
  obtain ⟨ρq, δq, hvqs, hδq⟩ := pow_split_right (m₁ := C.S) (m₂ := C.τ + 1) hcpos
    (show (winv C.inv (xq ++ k ++ y) ++ G₂) ++ vq' ++ K₁ = (List.replicate C.n c).flatten by
      rw [← hrpq, Tq.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hK₁) (by rw [hcl]; omega)
  have hrun : (s.step C i).step C j = (s.step C j).step C i :=
    TState.run_perm_of_invG hC hS1 hSle hτS (List.Perm.swap j i []) (by simp [Ne.symm hne]) s hs
  have hcomm : Pn ++ (xn ++ kh ++ w₁) ++ S' = C.can (Pq ++ vq ++ S) := by
    rw [← hfin, ← TState.step_word_of_occ hC hS1 hSle hτS _ hs₁ hoj ha₂ hv₂, hrun,
      TState.step_word_of_occ hC hS1 hSle hτS _ hs₂ hq haq hvq]
  have hMq' : C.MaxOcc Pq' (xq₁ ++ vq' ++ wq₁) Sq' := by
    rw [← hwqeq]
    exact hMq
  have hid := hC.hat_ident_right hc T Tq hRh hkhs hδ hMn₂ hLq hRq hvqs hδq hMq' hcomm
  have hwl : w.length = (x₁ ++ sh).length + kh.length + w₁.length := by
    rw [← ew]
    simp only [List.length_append]
  have hwql : wq.length = xn.length + kh.length + w₁.length := by
    rw [hwqeq, ← hid]
    simp only [List.length_append]
  have hl2 := hlow HXbh
  rw [hbhl] at hl2
  omega

theorem TState.side_step_pred_v_hf12 [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2)
    (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup) {i j : ι}
    (hji : succOf j s.labels = some i) {P x k y S b : List α} (ho : s.Occ C i P x k y S b)
    (hμ : (x ++ k ++ y).length + (3 * C.S + 2 * C.τ + 2) * b.length ≤ C.n * b.length)
    (hbb : ∀ P₂ x₂ k₂ y₂ S₂ b₂, s.Occ C j P₂ x₂ k₂ y₂ S₂ b₂ → b₂.length = b.length)
    (HX : ∀ c ∈ C.Root, FracPower c (x ++ k ++ y) → ∀ d ∈ C.Root,
      ∀ P₂ x₂ k₂ y₂ S₂ b₂, s.Occ C j P₂ x₂ k₂ y₂ S₂ b₂ → FracPower d k₂ → ∀ w,
      FracPower (winv C.inv c) w → FracPower d w → 2 * w.length < c.length)
    {z z' : List α} {B B' : ℕ} (h : s.Side C [i] i z B) (h' : s.Side C [j, i] i z' B') :
    B = b.length ∧ B' = b.length ∧
      2 * z.length < 2 * z'.length + (2 * (C.S * b.length) + b.length) := by
  have hne : i ≠ j := fun e => succOf_ne s.labels hnd hji e.symm
  have m₁ : i ∈ [i] := by simp
  have m₂ : i ∈ [j, i] := by simp
  rw [TState.side_of_mem m₁] at h
  rw [TState.side_of_mem m₂] at h'
  obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, P₁', S₁', ho₁, hhat₁, rfl⟩ := h
  obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, P₂', S₂', ho₂, hhat₂, rfl⟩ := h'
  have e₁ : [i].erase i = [] := by simp
  have e₂ : [j, i].erase i = [j] := by simp [Ne.symm hne]
  rw [e₁] at ho₁
  rw [e₂] at ho₂
  have ho₁' : s.Occ C i P₁ x₁ k₁ y₁ S₁ b₁ := ho₁
  have ho₂' : (s.step C j).Occ C i P₂ x₂ k₂ y₂ S₂ b₂ := ho₂
  obtain ⟨hP, hx, hk, hy, hS, hbl⟩ := TState.occ_unique hC ho ho₁'
  rw [← hP, ← hx, ← hk, ← hy, ← hS] at hhat₁
  obtain ⟨hk₂, -⟩ := occAux_step_succ s.tail [] s.head hnd hji ho ho₂'
  rw [hk₂] at ho₂' hhat₂
  have hnear := TState.compl_step_pred_hf12 hC hS1 hSle hτS s hs hnd hji ho hμ hbb HX hhat₁ ho₂' hhat₂
  obtain ⟨-, hbr, hfb, hkb⟩ := occAux_data _ _ _ ho
  obtain ⟨-, hbr₂, hfb₂, -⟩ := occAux_data _ _ _ ho₂'
  have hbl₂ : b₂.length = b.length :=
    hC.root_length_eq hbr hbr₂ (RankCtx.fracPower_core hfb) (RankCtx.fracPower_core hfb₂) hkb
  exact ⟨hbl, hbl₂, hnear⟩

end BurnsideOdd
