import BurnsideOdd.ComplWord
import BurnsideOdd.Interval

namespace BurnsideOdd

variable {α ι : Type*}

theorem succOf_mem [DecidableEq ι] {m j : ι} :
    ∀ l : List ι, succOf m l = some j → j ∈ l := by
  intro l
  induction l with
  | nil =>
    intro h
    simp [succOf] at h
  | cons c l ih =>
    intro h
    by_cases hc : c = m
    · simp only [succOf, hc, ↓reduceIte] at h
      cases l with
      | nil => simp at h
      | cons d l =>
        have hd : d = j := by simpa using h
        simp [hd]
    · simp only [succOf, hc, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem succOf_ne [DecidableEq ι] {m j : ι} :
    ∀ l : List ι, l.Nodup → succOf m l = some j → m ≠ j := by
  intro l
  induction l with
  | nil =>
    intro _ h
    simp [succOf] at h
  | cons c l ih =>
    intro hnd h
    obtain ⟨hc, hl⟩ := List.nodup_cons.mp hnd
    by_cases hcm : c = m
    · simp only [succOf, hcm, ↓reduceIte] at h
      have hj : j ∈ l := by
        cases l with
        | nil => simp at h
        | cons d l =>
          have hd : d = j := by simpa using h
          simp [hd]
      intro e
      apply hc
      rw [hcm, e]
      exact hj
    · simp only [succOf, hcm, ↓reduceIte] at h
      exact ih hl h

theorem TState.turn_data [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hτS : C.τ ≤ 2 * C.S + 2) {s : TState ι α}
    (hs : s.InvG C) {m : ι} {P x k y S b : List α} (h : s.Occ C m P x k y S b) :
    ∃ a v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', a ∈ C.Root ∧ C.IsCompl a (x ++ k ++ y) v ∧
      C.τ * a.length ≤ (x ++ k ++ y).length ∧ (x ++ k ++ y).length < C.n * a.length ∧
      C.Type2 P S v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' ∧ (C.τ + 1) * a.length ≤ v'.length := by
  obtain ⟨hw, yp, cl, hi⟩ := hs
  obtain ⟨c, hcore⟩ := occAux_coreG hC s.tail [] s.head yp cl hi h
  have hA : (P ++ x) ++ k ++ (y ++ S) ∈ C.Can := by
    have e : (P ++ x) ++ k ++ (y ++ S) = s.word := by
      rw [TState.occ_word h]
      simp [List.append_assoc]
    rw [e]
    exact hw
  obtain ⟨P₁, S₁, a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', hP, hS, -, -, ha, hv, h1, h2, T,
    -, -, -, -, hv'⟩ := hC.turnG hτS hA hcore
  have hP₁ : P₁ = P := (List.append_cancel_right hP).symm
  have hS₁ : S₁ = S := (List.append_cancel_left hS).symm
  rw [hP₁, hS₁] at T
  exact ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ha, hv, h1, h2, T, hv'⟩

theorem occAux_adj [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) {i j : ι}
    {P x k y S b P₂ x₂ k₂ y₂ S₂ b₂ : List α} :
    ∀ (t : List (ι × List α × List α)) (pre g yp : List α) (cl : Bool),
      InvG C pre g yp cl t → (t.map (fun p => p.1)).Nodup →
      succOf i (t.map (fun p => p.1)) = some j →
      OccAux C i P x k y S b pre g t → OccAux C j P₂ x₂ k₂ y₂ S₂ b₂ pre g t →
      ∃ N₁ N₂, C.Sep N₁ ∧ C.Sep N₂ ∧ S = N₁ ++ (k₂ ++ y₂ ++ S₂) ∧
        P₂ ++ x₂ = (P ++ (x ++ k ++ y)) ++ N₁ ∧ P₂ = (P ++ x ++ k) ++ N₂ ∧
        y ++ S = N₂ ++ ((x₂ ++ k₂ ++ y₂) ++ S₂) := by
  intro t
  induction t with
  | nil =>
    intro pre g yp cl _ _ _ h
    simp only [OccAux] at h
  | cons p t ih =>
    obtain ⟨ℓ, k', G⟩ := p
    intro pre g yp cl hinv hnd hsucc hocc hocc₂
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hℓt, hndt⟩ := hnd
    simp only [InvG] at hinv
    obtain ⟨xc, yc, cr, hcore, -, -, hN₁, -, hi⟩ := hinv
    by_cases hℓ : ℓ = i
    · subst hℓ
      simp only [List.map_cons, succOf, ↓reduceIte] at hsucc
      cases t with
      | nil => simp at hsucc
      | cons p₁ t₁ =>
        obtain ⟨ℓ₁, k₁, G₁⟩ := p₁
        have hℓ₁ : ℓ₁ = j := by simpa using hsucc
        subst hℓ₁
        have hne : ℓ ≠ ℓ₁ := by
          intro e
          apply hℓt
          simp [e]
        rw [occAux_head] at hocc
        obtain ⟨hP, hk', hS, hM, hb, hf, hk⟩ := hocc
        subst hk'
        obtain ⟨hx, hy⟩ := hC.coreG_occ_eq hcore hP hS hM hb hf hk
        rw [occAux_tail C hne, occAux_head] at hocc₂
        obtain ⟨hP₂, hk₂', hS₂, hM₂, hb₂, hf₂, hk₂⟩ := hocc₂
        subst hk₂'
        obtain ⟨N₁, hG, hsN₁⟩ := hN₁ (by simp)
        simp only [InvG] at hi
        obtain ⟨xc₂, yc₂, cr₂, hcore₂, hN₂, -, -, -, -⟩ := hi
        obtain ⟨hx₂, hy₂⟩ := hC.coreG_occ_eq hcore₂ hP₂ hS₂ hM₂ hb₂ hf₂ hk₂
        obtain ⟨N₂, hG₂, hsN₂⟩ := hN₂ (by simp [hC.coreG_ne_nil hcore])
        refine ⟨N₁, N₂, hsN₁, hsN₂, ?_, ?_, ?_, ?_⟩
        · have h3 : y ++ S = y ++ (N₁ ++ (k₁ ++ y₂ ++ S₂)) := by
            rw [← hS, hG, ← hy]
            simp only [flat, List.append_assoc]
            rw [hS₂]
          exact List.append_cancel_left h3
        · rw [← hP₂, hG, ← hy, hP]
          simp [List.append_assoc]
        · have h3 : ((P ++ x ++ k') ++ N₂) ++ x₂ = P₂ ++ x₂ := by
            rw [← hP₂, hG₂, hx₂, hP]
            simp [List.append_assoc]
          exact (List.append_cancel_right h3).symm
        · rw [← hS, hG₂, hx₂]
          simp only [flat, List.append_assoc]
          rw [hS₂]
    · simp only [List.map_cons, succOf, hℓ, ↓reduceIte] at hsucc
      have hj : j ∈ t.map (fun p => p.1) := succOf_mem _ hsucc
      have hℓj : ℓ ≠ j := fun e => hℓt (by rw [e]; exact hj)
      rw [occAux_tail C hℓ] at hocc
      rw [occAux_tail C hℓj] at hocc₂
      exact ih _ _ _ _ hi hndt hsucc hocc hocc₂

theorem occAux_step_succ [DecidableEq ι] {C : RankCtx α} {i j : ι}
    {P₂ x₂ k₂ y₂ S₂ b₂ Q x' k' y' S' b' : List α} :
    ∀ (t : List (ι × List α × List α)) (pre g : List α), (t.map (fun p => p.1)).Nodup →
      succOf i (t.map (fun p => p.1)) = some j →
      OccAux C j P₂ x₂ k₂ y₂ S₂ b₂ pre g t →
      OccAux C j Q x' k' y' S' b' pre (stepAux C i pre g t).1 (stepAux C i pre g t).2 →
      k' = k₂ ∧ y' ++ S' = y₂ ++ S₂ := by
  intro t
  induction t with
  | nil =>
    intro pre g _ _ h
    simp only [OccAux] at h
  | cons p t ih =>
    obtain ⟨ℓ, k₀, G⟩ := p
    intro pre g hnd hsucc hocc hocc'
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hℓt, hndt⟩ := hnd
    by_cases hℓ : ℓ = i
    · subst hℓ
      simp only [List.map_cons, succOf, ↓reduceIte] at hsucc
      cases t with
      | nil => simp at hsucc
      | cons p₁ t₁ =>
        obtain ⟨ℓ₁, k₁, G₁⟩ := p₁
        have hℓ₁ : ℓ₁ = j := by simpa using hsucc
        subst hℓ₁
        have hne : ℓ ≠ ℓ₁ := by
          intro e
          apply hℓt
          simp [e]
        rw [occAux_tail C hne, occAux_head] at hocc
        rw [stepAux_head] at hocc'
        dsimp only at hocc'
        rw [occAux_head] at hocc'
        obtain ⟨-, hk, hS, -⟩ := hocc
        obtain ⟨-, hk', hS', -⟩ := hocc'
        exact ⟨hk'.symm.trans hk, hS'.symm.trans hS⟩
    · simp only [List.map_cons, succOf, hℓ, ↓reduceIte] at hsucc
      have hj : j ∈ t.map (fun p => p.1) := succOf_mem _ hsucc
      have hℓj : ℓ ≠ j := fun e => hℓt (by rw [e]; exact hj)
      rw [occAux_tail C hℓj] at hocc
      rw [stepAux_tail C hℓ] at hocc'
      dsimp only at hocc'
      rw [occAux_tail C hℓj] at hocc'
      exact ih _ _ hndt hsucc hocc hocc'

theorem occAux_step_pred [DecidableEq ι] {C : RankCtx α} {i j : ι}
    {P x k y S b Q x' k' y' S' b' : List α} :
    ∀ (t : List (ι × List α × List α)) (pre g : List α), (t.map (fun p => p.1)).Nodup →
      succOf i (t.map (fun p => p.1)) = some j →
      OccAux C i P x k y S b pre g t →
      OccAux C i Q x' k' y' S' b' pre (stepAux C j pre g t).1 (stepAux C j pre g t).2 →
      k' = k ∧ Q ++ x' = P ++ x := by
  intro t
  induction t with
  | nil =>
    intro pre g _ _ h
    simp only [OccAux] at h
  | cons p t ih =>
    obtain ⟨ℓ, k₀, G⟩ := p
    intro pre g hnd hsucc hocc hocc'
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hℓt, hndt⟩ := hnd
    by_cases hℓ : ℓ = i
    · subst hℓ
      simp only [List.map_cons, succOf, ↓reduceIte] at hsucc
      cases t with
      | nil => simp at hsucc
      | cons p₁ t₁ =>
        obtain ⟨ℓ₁, k₁, G₁⟩ := p₁
        have hℓ₁ : ℓ₁ = j := by simpa using hsucc
        subst hℓ₁
        have hne : ℓ ≠ ℓ₁ := by
          intro e
          apply hℓt
          simp [e]
        rw [occAux_head] at hocc
        rw [stepAux_tail C hne] at hocc'
        dsimp only at hocc'
        rw [occAux_head] at hocc'
        obtain ⟨hP, hk, -⟩ := hocc
        obtain ⟨hP', hk', -⟩ := hocc'
        exact ⟨hk'.symm.trans hk, hP'.symm.trans hP⟩
    · simp only [List.map_cons, succOf, hℓ, ↓reduceIte] at hsucc
      have hj : j ∈ t.map (fun p => p.1) := succOf_mem _ hsucc
      have hℓj : ℓ ≠ j := fun e => hℓt (by rw [e]; exact hj)
      rw [occAux_tail C hℓ] at hocc
      rw [stepAux_tail C hℓj] at hocc'
      dsimp only at hocc'
      rw [occAux_tail C hℓ] at hocc'
      exact ih _ _ hndt hsucc hocc hocc'

theorem TState.compl_step_succ [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {i j : ι} (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup)
    (hij : succOf i s.labels = some j)
    {P x k y S b : List α} (h : s.Occ C i P x k y S b)
    (hμ : (x ++ k ++ y).length + (3 * C.S + 2 * C.τ + 2) * b.length ≤ C.n * b.length)
    {P' w S' : List α} (hhat : C.HatOcc P (x ++ k ++ y) S P' w S')
    {Pq xq yq Sq bq : List α} (hq : (s.step C j).Occ C i Pq xq k yq Sq bq)
    {Pq' wq Sq' : List α} (hhatq : C.HatOcc Pq (xq ++ k ++ yq) Sq Pq' wq Sq') :
    Near C b w.length wq.length := by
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
  obtain ⟨a₂, v₂, L₂, F₁, F₂, F₃, v₂', H₁, H₂, H₃, R₂, ha₂, hv₂, h1₂, h2₂, T₂, hv₂'⟩ :=
    TState.turn_data hC hτS hs₁ hoj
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
  obtain ⟨Ml, -, -, hL₂, y', S'', hB, hMn₂, hup, hlow, -⟩ :=
    hC.update_left ha₂ hA₁ hMn hv₂ h1₂ h2₂ T₂ hv₂' hP'' hsN₂' hMw' hyS' hbh hfw'
      (by rw [hbhl]; omega) hSle
  have hfin : C.can (P'' ++ v₂ ++ S₂) = P' ++ (x₁ ++ kh ++ y') ++ S'' := by
    rw [T₂.hres, hL₂]
    have e : (P' ++ x₁ ++ kh) ++ Ml ++ F₃ ++ v₂' ++ H₃ ++ R₂ =
        (P' ++ x₁ ++ kh) ++ (Ml ++ (F₃ ++ v₂' ++ H₃ ++ R₂)) := by
      simp [List.append_assoc]
    rw [e, hB]
    simp [List.append_assoc]
  have hs₂ := TState.invG_step hC hS1 hSle hτS j s hs
  obtain ⟨Pr, xr, yr, Sr, br, hor, -, -, ⟨-, hy2⟩, hxr, -⟩ := TState.occ_step hC hS1 hSle hτS hne s hs h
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
  rw [hbhl] at hup hlow
  exact ⟨by omega, by omega⟩

end BurnsideOdd
