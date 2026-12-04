import BurnsideOdd.ToggleB

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

variable {α ι : Type*}

theorem TState.compl_step_succ_eq [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S)
    (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2)
    {i j : ι} (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup)
    (hij : succOf i s.labels = some j)
    {P x k y S b : List α} (h : s.Occ C i P x k y S b)
    (hμ : (x ++ k ++ y).length + (3 * C.S + 2 * C.τ + 2) * b.length ≤ C.n * b.length)
    (hbb : ∀ P₂ x₂ k₂ y₂ S₂ b₂, s.Occ C j P₂ x₂ k₂ y₂ S₂ b₂ → b₂.length = b.length)
    {P' w S' : List α} (hhat : C.HatOcc P (x ++ k ++ y) S P' w S')
    {Pq xq yq Sq bq : List α} (hq : (s.step C j).Occ C i Pq xq k yq Sq bq)
    {Pq' wq Sq' : List α} (hhatq : C.HatOcc Pq (xq ++ k ++ yq) Sq Pq' wq Sq') :
    w.length < wq.length + (C.S * b.length + b.length) ∧
      wq.length < w.length + (C.S * b.length + b.length) := by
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
  obtain ⟨Ml, -, -, hL₂, y', S'', hB, hMn₂, hup, hlow⟩ :=
    hC.update_left_eq ha₂ hA₁ hMn hv₂ h1₂ h2₂ T₂ hv₂' hP'' hsN₂' hMw' hyS' hbh hfw'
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
  rw [hbhl] at hup hlow
  exact ⟨by omega, by omega⟩

theorem TState.side_step_succ_v_eq [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2)
    (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup) {i j : ι}
    (hij : succOf i s.labels = some j) {P x k y S b : List α} (ho : s.Occ C i P x k y S b)
    (hμ : (x ++ k ++ y).length + (3 * C.S + 2 * C.τ + 2) * b.length ≤ C.n * b.length)
    (hbb : ∀ P₂ x₂ k₂ y₂ S₂ b₂, s.Occ C j P₂ x₂ k₂ y₂ S₂ b₂ → b₂.length = b.length)
    {z z' : List α} {B B' : ℕ} (h : s.Side C [i] i z B) (h' : s.Side C [j, i] i z' B') :
    B = b.length ∧ B' = b.length ∧
      z.length < z'.length + (C.S * b.length + b.length) ∧
      z'.length < z.length + (C.S * b.length + b.length) := by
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
  have hnear := TState.compl_step_succ_eq hC hS1 hSle hτS s hs hnd hij ho hμ hbb hhat₁ ho₂' hhat₂
  obtain ⟨-, hbr, hfb, hkb⟩ := occAux_data _ _ _ ho
  obtain ⟨-, hbr₂, hfb₂, -⟩ := occAux_data _ _ _ ho₂'
  have hbl₂ : b₂.length = b.length :=
    hC.root_length_eq hbr hbr₂ (RankCtx.fracPower_core hfb) (RankCtx.fracPower_core hfb₂) hkb
  exact ⟨hbl, hbl₂, hnear.1, hnear.2⟩

theorem TState.side_canon_eq [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S)
    (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2)
    (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup) {i j : ι}
    (hij : succOf i s.labels = some j) {P x k y S b : List α} (ho : s.Occ C i P x k y S b)
    (hμ : (x ++ k ++ y).length + (4 * C.S + 3 * C.τ + 3) * b.length ≤ C.n * b.length)
    (hbb : ∀ P₂ x₂ k₂ y₂ S₂ b₂, s.Occ C j P₂ x₂ k₂ y₂ S₂ b₂ → b₂.length = b.length)
    {σ₀ : List ι} (hσ₀ : σ₀.Nodup) (hi₀ : i ∉ σ₀) (hj₀ : j ∉ σ₀) {ρ : List ι}
    (hρ : ρ = [] ∨ ρ = [i]) {z₁ z₂ : List α} {B₁ B₂ : ℕ}
    (h₁ : s.Side C (σ₀ ++ ρ) i z₁ B₁) (h₂ : s.Side C (σ₀ ++ j :: ρ) i z₂ B₂) :
    B₁ = b.length ∧ B₂ = b.length ∧
      z₁.length < z₂.length + (C.S * b.length + b.length) ∧
      z₂.length < z₁.length + (C.S * b.length + b.length) := by
  obtain ⟨P₀, x₀, y₀, S₀, b₀, ho₀, hb₀, ⟨-, hx2⟩, -, -, hy₀⟩ :=
    TState.occ_run hC hS1 hSle hτS hσ₀ hi₀ s hs ho
  have hyl : y₀.length = y.length :=
    hy₀ (fun ℓ hℓ => by
      rw [hij]
      intro e
      exact hj₀ (by rw [Option.some.inj e]; exact hℓ))
  have hs₀ := TState.invG_run hC hS1 hSle hτS σ₀ s hs
  have hnd₀ := TState.labels_run_nodup C σ₀ s hnd
  have hij₀ := TState.succOf_run C σ₀ s hi₀ hj₀ hij
  have hjl : j ∈ s.labels := succOf_mem _ hij
  obtain ⟨Pj, xj, kj, yj, Sj, bj, hoj⟩ := TState.occ_exists hs hjl
  obtain ⟨Pj₀, xj₀, yj₀, Sj₀, bj₀, hoj₀, hbj₀, -⟩ :=
    TState.occ_run hC hS1 hSle hτS hσ₀ hj₀ s hs hoj
  have hbb₀ : ∀ P₂ x₂ k₂ y₂ S₂ b₂, (s.run C σ₀).Occ C j P₂ x₂ k₂ y₂ S₂ b₂ →
      b₂.length = b₀.length := by
    intro P₂ x₂ k₂ y₂ S₂ b₂ h2
    obtain ⟨-, -, -, -, -, e⟩ := TState.occ_unique hC hoj₀ h2
    rw [e, hbj₀, hbb _ _ _ _ _ _ hoj, hb₀]
  rw [TState.side_append hi₀] at h₁ h₂
  rcases hρ with rfl | rfl
  · obtain ⟨hB₁, hB₂, hn1, hn2⟩ :=
      TState.side_step_succ_u_eq hC hS1 hSle hτS _ hs₀ hnd₀ hij₀ ho₀ hoj₀
        (hbb₀ _ _ _ _ _ _ hoj₀) h₁ h₂
    rw [hb₀] at hB₁ hB₂ hn1 hn2
    exact ⟨hB₁, hB₂, hn1, hn2⟩
  · have hμ₀ : (x₀ ++ k ++ y₀).length + (3 * C.S + 2 * C.τ + 2) * b₀.length ≤
        C.n * b₀.length := by
      rw [hb₀]
      simp only [List.length_append] at hμ ⊢
      have e5 : (4 * C.S + 3 * C.τ + 3) * b.length = (3 * C.S + 2 * C.τ + 2) * b.length +
          (C.S * b.length + (C.τ + 1) * b.length) := by ring
      omega
    obtain ⟨hB₁, hB₂, hn1, hn2⟩ :=
      TState.side_step_succ_v_eq hC hS1 hSle hτS _ hs₀ hnd₀ hij₀ ho₀ hμ₀ hbb₀ h₁ h₂
    rw [hb₀] at hB₁ hB₂ hn1 hn2
    exact ⟨hB₁, hB₂, hn1, hn2⟩

theorem TState.side_toggle_succ_eq [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2)
    (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup) {i j : ι}
    (hij : succOf i s.labels = some j) {σ : List ι} (hσ : σ.Nodup)
    {P x k y S b : List α} (ho : s.Occ C i P x k y S b)
    (hμ : (x ++ k ++ y).length + (4 * C.S + 3 * C.τ + 3) * b.length ≤ C.n * b.length)
    (hbb : ∀ P₂ x₂ k₂ y₂ S₂ b₂, s.Occ C j P₂ x₂ k₂ y₂ S₂ b₂ → b₂.length = b.length)
    {z z' : List α} {B B' : ℕ} (h : s.Side C σ i z B) (h' : s.Side C (toggle j σ) i z' B') :
    B = b.length ∧ B' = b.length ∧
      z.length < z'.length + (C.S * b.length + b.length) ∧
      z'.length < z.length + (C.S * b.length + b.length) := by
  have hne : i ≠ j := succOf_ne s.labels hnd hij
  by_cases hi : i ∈ σ
  · by_cases hj : j ∈ σ
    · have hj' : j ∈ σ.erase i := (List.mem_erase_of_ne (Ne.symm hne)).mpr hj
      have hi' : i ∈ σ.erase j := (List.mem_erase_of_ne hne).mpr hi
      have p₁ : σ.Perm ((σ.erase i).erase j ++ [j, i]) := by
        have q := (perm_erase_append hi).trans ((perm_erase_append hj').append_right [i])
        simpa [List.append_assoc] using q
      have p₂ : (σ.erase j).Perm ((σ.erase i).erase j ++ [i]) := by
        have q := perm_erase_append hi'
        rw [List.erase_comm j i] at q
        exact q
      have ht : toggle j σ = σ.erase j := by simp [toggle, hj]
      rw [ht] at h'
      have h₁ := (TState.side_perm hC hS1 hSle hτS hs p₁ hσ).mp h
      have h₂ := (TState.side_perm hC hS1 hSle hτS hs p₂ (hσ.erase j)).mp h'
      obtain ⟨hB', hB, hn1, hn2⟩ := TState.side_canon_eq hC hS1 hSle hτS s hs hnd hij ho hμ hbb
        ((hσ.erase i).erase j) (fun hm => not_mem_erase_self hσ i (List.mem_of_mem_erase hm))
        (not_mem_erase_self (hσ.erase i) j) (Or.inr rfl) h₂ h₁
      exact ⟨hB, hB', hn2, hn1⟩
    · have p₁ : σ.Perm (σ.erase i ++ [i]) := perm_erase_append hi
      have ht : toggle j σ = j :: σ := by simp [toggle, hj]
      have p₂ : (j :: σ).Perm (σ.erase i ++ j :: [i]) :=
        (List.Perm.cons j p₁).trans List.perm_middle.symm
      rw [ht] at h'
      have h₁ := (TState.side_perm hC hS1 hSle hτS hs p₁ hσ).mp h
      have h₂ := (TState.side_perm hC hS1 hSle hτS hs p₂ (List.nodup_cons.mpr ⟨hj, hσ⟩)).mp h'
      exact TState.side_canon_eq hC hS1 hSle hτS s hs hnd hij ho hμ hbb (hσ.erase i)
        (not_mem_erase_self hσ i) (fun hm => hj (List.mem_of_mem_erase hm)) (Or.inr rfl) h₁ h₂
  · by_cases hj : j ∈ σ
    · have p₁ : σ.Perm (σ.erase j ++ [j]) := perm_erase_append hj
      have ht : toggle j σ = σ.erase j := by simp [toggle, hj]
      have h₁ : s.Side C (σ.erase j ++ j :: []) i z B :=
        (TState.side_perm hC hS1 hSle hτS hs p₁ hσ).mp h
      have h₂ : s.Side C (σ.erase j ++ []) i z' B' := by
        rw [List.append_nil, ← ht]
        exact h'
      obtain ⟨hB', hB, hn1, hn2⟩ := TState.side_canon_eq hC hS1 hSle hτS s hs hnd hij ho hμ hbb
        (hσ.erase j) (fun hm => hi (List.mem_of_mem_erase hm)) (not_mem_erase_self hσ j)
        (Or.inl rfl) h₂ h₁
      exact ⟨hB, hB', hn2, hn1⟩
    · have ht : toggle j σ = j :: σ := by simp [toggle, hj]
      have p₂ : (j :: σ).Perm (σ ++ j :: []) := (List.perm_append_singleton j σ).symm
      have h₁ : s.Side C (σ ++ []) i z B := by
        rw [List.append_nil]
        exact h
      rw [ht] at h'
      have h₂ := (TState.side_perm hC hS1 hSle hτS hs p₂ (List.nodup_cons.mpr ⟨hj, hσ⟩)).mp h'
      exact TState.side_canon_eq hC hS1 hSle hτS s hs hnd hij ho hμ hbb hσ hi hj (Or.inl rfl) h₁ h₂

end BurnsideOdd
