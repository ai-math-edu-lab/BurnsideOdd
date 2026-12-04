import BurnsideOdd.ToggleC
import BurnsideOdd.ComplLeft
import BurnsideOdd.Cor711S

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

variable {α ι : Type*}

theorem TState.compl_step_pred_eq [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {i j : ι} (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup)
    (hji : succOf j s.labels = some i)
    {P x k y S b : List α} (h : s.Occ C i P x k y S b)
    (hμ : (x ++ k ++ y).length + (3 * C.S + 2 * C.τ + 2) * b.length ≤ C.n * b.length)
    (hbb : ∀ P₂ x₂ k₂ y₂ S₂ b₂, s.Occ C j P₂ x₂ k₂ y₂ S₂ b₂ → b₂.length = b.length)
    {P' w S' : List α} (hhat : C.HatOcc P (x ++ k ++ y) S P' w S')
    {Pq xq yq Sq bq : List α} (hq : (s.step C j).Occ C i Pq xq k yq Sq bq)
    {Pq' wq Sq' : List α} (hhatq : C.HatOcc Pq (xq ++ k ++ yq) Sq Pq' wq Sq') :
    w.length < wq.length + (C.S * b.length + b.length) ∧
      wq.length < w.length + (C.S * b.length + b.length) := by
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
  obtain ⟨Mr, -, -, hR₂, Pn, xn, hBn, hMn₂, hup, hlow⟩ :=
    hC.update_right_eq ha₂ hA₁ hMn hv₂ h1₂ h2₂ T₂ hv₂' hS'' hsN₁' hMw' hPx' hbh hfw'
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
  rw [hbhl] at hup hlow
  exact ⟨by omega, by omega⟩
theorem TState.hatAt_step_pred_eq [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S)
    (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2)
    {i m : ι} {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {ρ : List ι}
    (hρ : ρ.Nodup) (hiρ : i ∉ ρ) (hmρ : m ∉ ρ)
    (hm : succOf m s.labels = some i)
    {P₀ x₀ k₀ y₀ S₀ b₀ : List α} (h₀ : s.Occ C i P₀ x₀ k₀ y₀ S₀ b₀)
    (hμ : (x₀ ++ k₀ ++ y₀).length + (4 * C.S + 3 * C.τ + 3) * b₀.length ≤ C.n * b₀.length)
    (hbb : ∀ P₂ x₂ k₂ y₂ S₂ b₂, s.Occ C m P₂ x₂ k₂ y₂ S₂ b₂ → b₂.length = b₀.length)
    {w w' : List α} (h : s.HatAt C i ρ w) (h' : s.HatAt C i (ρ ++ [m]) w') :
    w.length < w'.length + (C.S * b₀.length + b₀.length) ∧
      w'.length < w.length + (C.S * b₀.length + b₀.length) := by
  obtain ⟨P, x, k, y, S, b, P', S', ho, hw⟩ := h
  obtain ⟨Q, x₂, k₂, y₂, S₂, b₂, Q', T', ho₂, hw₂⟩ := h'
  rw [TState.run_append_singleton] at ho₂
  have hbr := occAux_root _ _ _ h₀
  have hτ1 := hC.tau_pos hbr
  have e1 : (C.τ + 1) * b₀.length = C.τ * b₀.length + b₀.length := by ring
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ b₀.length
  have hTm : b₀.length ≤ C.τ * b₀.length := Nat.le_mul_of_pos_left _ hτ1
  have hst := TState.invG_run hC hS1 hSle hτS ρ s hs
  have hndt := TState.labels_run_nodup C ρ s hnd
  obtain ⟨hbl, -, hR, hL⟩ := TState.occ_run_len hC hS1 hSle hτS hs hnd hρ hiρ h₀ ho
  have hmi : m ≠ i := succOf_ne s.labels hnd hm
  have hlen := hL (fun ℓ hℓ e => hmρ (by rw [← succOf_inj _ hnd e hm]; exact hℓ))
  obtain ⟨Pr, xr, yr, Sr, br, hor, -⟩ :=
    TState.occ_step hC hS1 hSle hτS (Ne.symm hmi) (s.run C ρ) hst ho
  obtain ⟨-, -, hk, -, -, -⟩ := TState.occ_unique hC ho₂ hor
  rw [hk] at ho₂ hw₂
  have hsucc : succOf m (s.run C ρ).labels = some i := TState.succOf_run C ρ s hmρ hiρ hm
  have hml : m ∈ s.labels := succOf_mem_self _ hm
  obtain ⟨Pm, xm, km, ym, Sm, bm, hom⟩ := TState.occ_exists hs hml
  obtain ⟨Pm₀, xm₀, ym₀, Sm₀, bm₀, hom₀, hbm₀, -⟩ :=
    TState.occ_run hC hS1 hSle hτS hρ hmρ s hs hom
  have hbbρ : ∀ P₂ x₂ k₂ y₂ S₂ b₂, (s.run C ρ).Occ C m P₂ x₂ k₂ y₂ S₂ b₂ →
      b₂.length = b.length := by
    intro P₂ x₂ k₂ y₂ S₂ b₂ h2
    obtain ⟨-, -, -, -, -, e⟩ := TState.occ_unique hC hom₀ h2
    rw [e, hbm₀, hbb _ _ _ _ _ _ hom, hbl]
  obtain ⟨n1, n2⟩ := TState.compl_step_pred_eq hC hS1 hSle hτS (s.run C ρ) hst hndt hsucc ho
    (by rw [hbl]; omega) hbbρ hw ho₂ hw₂
  rw [hbl] at n1 n2
  exact ⟨n1, n2⟩

theorem TState.hatAt_near_L_eq [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {i : ι} {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) {ρ₁ ρ₂ : List ι}
    (hρ₁ : ρ₁.Nodup) (hi₁ : i ∉ ρ₁) (hsub₁ : ∀ m ∈ ρ₁, m ∈ s.labels)
    (hρ₂ : ρ₂.Nodup) (hi₂ : i ∉ ρ₂) (hsub₂ : ∀ m ∈ ρ₂, m ∈ s.labels)
    (hL₁ : ∃ m ∈ ρ₁, succOf m s.labels = some i)
    (hL₂ : ¬ ∃ m ∈ ρ₂, succOf m s.labels = some i)
    (hR : (∃ m ∈ ρ₁, succOf i s.labels = some m) ↔ (∃ m ∈ ρ₂, succOf i s.labels = some m))
    {P₀ x₀ k₀ y₀ S₀ b₀ : List α} (h₀ : s.Occ C i P₀ x₀ k₀ y₀ S₀ b₀)
    (hμ : (x₀ ++ k₀ ++ y₀).length + (4 * C.S + 3 * C.τ + 3) * b₀.length ≤ C.n * b₀.length)
    (hN : s.NbBound C i)
    (hbb : ∀ m, succOf m s.labels = some i → ∀ P₂ x₂ k₂ y₂ S₂ b₂, s.Occ C m P₂ x₂ k₂ y₂ S₂ b₂ →
      b₂.length = b₀.length) {w₁ w₂ : List α} (h₁ : s.HatAt C i ρ₁ w₁)
    (h₂ : s.HatAt C i ρ₂ w₂) :
    w₁.length < w₂.length + (C.S * b₀.length + b₀.length) ∧
      w₂.length < w₁.length + (C.S * b₀.length + b₀.length) := by
  obtain ⟨m, hm₁, hm⟩ := hL₁
  have hmρ₂ : m ∉ ρ₂ := fun h => hL₂ ⟨m, h, hm⟩
  have hmi : m ≠ i := succOf_ne s.labels hnd hm
  have hml : m ∈ s.labels := succOf_mem_self _ hm
  have hρ' : (ρ₂ ++ [m]).Nodup :=
    (List.perm_append_singleton m ρ₂).nodup_iff.mpr (List.nodup_cons.mpr ⟨hmρ₂, hρ₂⟩)
  have hi' : i ∉ ρ₂ ++ [m] := by
    intro h
    rcases List.mem_append.mp h with h | h
    · exact hi₂ h
    · exact hmi (List.mem_singleton.mp h).symm
  have hsub' : ∀ a ∈ ρ₂ ++ [m], a ∈ s.labels := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hsub₂ a h
    · rw [List.mem_singleton.mp h]
      exact hml
  obtain ⟨w', hw'⟩ := TState.hatAt_exists hC hS1 hSle hτS hs hnd hρ' hi' h₀ hμ
  have hR' : (∃ a ∈ ρ₁, succOf i s.labels = some a) ↔
      (∃ a ∈ ρ₂ ++ [m], succOf i s.labels = some a) := by
    constructor
    · intro h
      obtain ⟨a, ha, e⟩ := hR.mp h
      exact ⟨a, List.mem_append_left _ ha, e⟩
    · intro h
      obtain ⟨a, ha, e⟩ := h
      rcases List.mem_append.mp ha with h' | h'
      · exact hR.mpr ⟨a, h', e⟩
      · exfalso
        rw [List.mem_singleton.mp h'] at e
        exact succOf_asymm _ hnd hm e
  have e : w' = w₁ := TState.hatAt_congr hC hS1 hSle hτS hs hnd hρ₁ hi₁ hsub₁ hρ' hi' hsub'
    ⟨fun _ => ⟨m, by simp, hm⟩, fun _ => ⟨m, hm₁, hm⟩⟩ hR' h₀ hμ hN h₁ hw'
  have hn := TState.hatAt_step_pred_eq hC hS1 hSle hτS hs hnd hρ₂ hi₂ hmρ₂ hm h₀ hμ (hbb m hm) h₂ hw'
  rw [e] at hn
  exact ⟨hn.2, hn.1⟩

theorem TState.hatAt_near_of_R_eq [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {i : ι} {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    {ρ₁ ρ₂ : List ι} (hρ₁ : ρ₁.Nodup) (hi₁ : i ∉ ρ₁) (hsub₁ : ∀ m ∈ ρ₁, m ∈ s.labels)
    (hρ₂ : ρ₂.Nodup) (hi₂ : i ∉ ρ₂) (hsub₂ : ∀ m ∈ ρ₂, m ∈ s.labels)
    (hR : (∃ m ∈ ρ₁, succOf i s.labels = some m) ↔ (∃ m ∈ ρ₂, succOf i s.labels = some m))
    {P₀ x₀ k₀ y₀ S₀ b₀ : List α} (h₀ : s.Occ C i P₀ x₀ k₀ y₀ S₀ b₀)
    (hμ : (x₀ ++ k₀ ++ y₀).length + (4 * C.S + 3 * C.τ + 3) * b₀.length ≤ C.n * b₀.length)
    (hN : s.NbBound C i)
    (hbb : ∀ m, succOf m s.labels = some i → ∀ P₂ x₂ k₂ y₂ S₂ b₂, s.Occ C m P₂ x₂ k₂ y₂ S₂ b₂ →
      b₂.length = b₀.length) {w₁ w₂ : List α} (h₁ : s.HatAt C i ρ₁ w₁)
    (h₂ : s.HatAt C i ρ₂ w₂) :
    w₁.length < w₂.length + (C.S * b₀.length + b₀.length) ∧
      w₂.length < w₁.length + (C.S * b₀.length + b₀.length) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ b₀.length
  have hbr := occAux_root _ _ _ h₀
  have hτ1 := hC.tau_pos hbr
  have hbpos := (hC.root_primitive b₀ hbr).length_pos
  have hTm : b₀.length ≤ C.τ * b₀.length := Nat.le_mul_of_pos_left _ hτ1
  by_cases hL₁ : ∃ m ∈ ρ₁, succOf m s.labels = some i
  · by_cases hL₂ : ∃ m ∈ ρ₂, succOf m s.labels = some i
    · have e := TState.hatAt_congr hC hS1 hSle hτS hs hnd hρ₁ hi₁ hsub₁ hρ₂ hi₂ hsub₂
        ⟨fun _ => hL₂, fun _ => hL₁⟩ hR h₀ hμ hN h₁ h₂
      rw [e]
      exact ⟨by omega, by omega⟩
    · exact TState.hatAt_near_L_eq hC hS1 hSle hτS hs hnd hρ₁ hi₁ hsub₁ hρ₂ hi₂ hsub₂ hL₁ hL₂ hR h₀ hμ hN
        hbb h₁ h₂
  · by_cases hL₂ : ∃ m ∈ ρ₂, succOf m s.labels = some i
    · have h3 := TState.hatAt_near_L_eq hC hS1 hSle hτS hs hnd hρ₂ hi₂ hsub₂ hρ₁ hi₁ hsub₁ hL₂ hL₁ hR.symm
        h₀ hμ hN hbb h₂ h₁
      exact ⟨h3.2, h3.1⟩
    · have e := TState.hatAt_congr hC hS1 hSle hτS hs hnd hρ₁ hi₁ hsub₁ hρ₂ hi₂ hsub₂
        ⟨fun h => (hL₁ h).elim, fun h => (hL₂ h).elim⟩ hR h₀ hμ hN h₁ h₂
      rw [e]
      exact ⟨by omega, by omega⟩

namespace S71c

open S71 S71b

section Pred

variable {C : RankCtx α} {θ : ℕ} {A : List α}

theorem side_toggle_pred_eq (hC : C.Axioms) (H : C.WordHyp θ A) {p a q : ℕ}
    (hpa : succOf p (TState.ofWord C θ A).labels = some a)
    (haq : succOf a (TState.ofWord C θ A).labels = some q)
    {σ : List ℕ} (hσ : σ.Nodup) (hσl : ∀ c ∈ σ, c ∈ (TState.ofWord C θ A).labels)
    {P x k y S b : List α} (ho : (TState.ofWord C θ A).Occ C a P x k y S b)
    {z z' : List α} {B B' : ℕ} (h : (TState.ofWord C θ A).Side C σ a z B)
    (h' : (TState.ofWord C θ A).Side C (toggle p σ) a z' B')
    (hbb : ∀ P₂ x₂ k₂ y₂ S₂ b₂, (TState.ofWord C θ A).Occ C p P₂ x₂ k₂ y₂ S₂ b₂ →
      b₂.length = b.length) :
    z'.length < z.length + (C.S * b.length + b.length) ∧
      z.length < z'.length + (C.S * b.length + b.length) := by
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hBd := TState.ofWord_bounded hC H
  have hpa_ne : p ≠ a := succOf_ne _ hnd hpa
  have haq_ne : a ≠ q := succOf_ne _ hnd haq
  have hpq : p ≠ q := by
    intro e
    rw [← e] at haq
    exact succOf_asymm _ hnd hpa haq
  have hal : a ∈ (TState.ofWord C θ A).labels := succOf_mem _ hpa
  have hpl : p ∈ (TState.ofWord C θ A).labels := succOf_mem_self _ hpa
  have hμ := hBd a hal P x k y S b ho
  have hN := TState.nbBound_of_bounded hBd a
  have hσt : (toggle p σ).Nodup := toggle_nodup hσ
  have hσtl : ∀ c ∈ toggle p σ, c ∈ (TState.ofWord C θ A).labels := by
    intro c hc
    by_cases e : c = p
    · rw [e]; exact hpl
    · exact hσl c ((mem_toggle_of_ne e).mp hc)
  by_cases ha : a ∈ σ
  ·
    have ha' : a ∈ toggle p σ := (mem_toggle_of_ne (Ne.symm hpa_ne)).mpr ha
    rw [TState.side_of_mem ha] at h
    rw [TState.side_of_mem ha'] at h'
    obtain ⟨P1, x1, k1, y1, S1, b1, P1', S1', ho1, hh1, -⟩ := h
    obtain ⟨P2, x2, k2, y2, S2, b2, P2', S2', ho2, hh2, -⟩ := h'
    have hw1 : (TState.ofWord C θ A).HatAt C a (σ.erase a) z := ⟨P1, x1, k1, y1, S1, b1, P1', S1', ho1, hh1⟩
    have hw2 : (TState.ofWord C θ A).HatAt C a ((toggle p σ).erase a) z' :=
      ⟨P2, x2, k2, y2, S2, b2, P2', S2', ho2, hh2⟩
    have hR : (∃ m ∈ σ.erase a, succOf a (TState.ofWord C θ A).labels = some m) ↔
        (∃ m ∈ (toggle p σ).erase a, succOf a (TState.ofWord C θ A).labels = some m) := by
      rw [exists_succ_iff haq, exists_succ_iff haq, List.mem_erase_of_ne (Ne.symm haq_ne),
        List.mem_erase_of_ne (Ne.symm haq_ne), mem_toggle_of_ne (Ne.symm hpq)]
    have := TState.hatAt_near_of_R_eq hC H.S_pos H.S_le H.τ_le hs hnd (hσ.erase a)
      (not_mem_erase_self hσ a) (fun c hc => hσl c (List.mem_of_mem_erase hc)) (hσt.erase a)
      (not_mem_erase_self hσt a) (fun c hc => hσtl c (List.mem_of_mem_erase hc)) hR ho hμ hN
      (fun m hm => by rw [succOf_inj _ hnd hm hpa]; exact hbb) hw1 hw2
    exact ⟨this.2, this.1⟩
  ·
    have ha' : a ∉ toggle p σ := fun hm => ha ((mem_toggle_of_ne (Ne.symm hpa_ne)).mp hm)
    have h0 : (TState.ofWord C θ A).Side C [] a (x ++ k ++ y) b.length := by
      rw [TState.side_of_not_mem (by simp)]
      exact ⟨P, x, k, y, S, b, ho, rfl, rfl⟩
    obtain ⟨P', x', y', S', b', ho', hb', -⟩ :=
      TState.occ_step_total hC H.S_pos H.S_le H.τ_le (Ne.symm hpa_ne) _ hs hnd ho
    obtain ⟨Pp, xp, kp, yp, Sp, bp, hop⟩ := TState.occ_exists hs hpl
    obtain ⟨-, hyy, n1', n2'⟩ :=
      TState.occ_step_pred_eq hC H.S_pos H.S_le H.τ_le _ hs hnd hpa ho hop (hbb _ _ _ _ _ _ hop) ho'
    have hyl : y'.length = y.length := by rw [hyy]
    have h1 : (TState.ofWord C θ A).Side C [p] a (x' ++ k ++ y') b'.length := by
      rw [TState.side_of_not_mem (by simp [Ne.symm hpa_ne])]
      exact ⟨P', x', k, y', S', b', ho', rfl, rfl⟩
    have nn : ([] : List ℕ).Nodup := List.nodup_nil
    have n1 : [p].Nodup := List.nodup_singleton p
    have ln : ∀ c ∈ ([] : List ℕ), c ∈ (TState.ofWord C θ A).labels := fun c hc => by simp at hc
    have l1 : ∀ c ∈ [p], c ∈ (TState.ofWord C θ A).labels := fun c hc => by
      rw [List.mem_singleton.mp hc]; exact hpl
    have hnp : p ∉ ([] : List ℕ) := by simp
    have hp1 : p ∈ [p] := by simp
    have hq0 : q ∉ ([] : List ℕ) := by simp
    have hq1 : q ∉ [p] := by simp [Ne.symm hpq]
    have ha0 : a ∉ ([] : List ℕ) := by simp
    have ha1 : a ∉ [p] := by simp [Ne.symm hpa_ne]
    have htq : q ∈ σ ↔ q ∈ toggle p σ := (mem_toggle_of_ne (Ne.symm hpq)).symm
    have htp : p ∈ toggle p σ ↔ p ∉ σ := mem_toggle_self hσ
    by_cases hp : p ∈ σ
    · have hadd := TState.side_additive hC H.S_pos H.S_le H.τ_le hs hnd hBd hpa haq hσ hσt n1 nn
        hσl hσtl l1 ln (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) htq (by tauto)
        h h' h1 h0
      have e1 : (x ++ k ++ y).length = x.length + k.length + y.length := by simp only [List.length_append]
      have e2 : (x' ++ k ++ y').length = x'.length + k.length + y'.length := by simp only [List.length_append]
      rw [e1, e2] at hadd
      constructor <;> omega
    · have hadd := TState.side_additive hC H.S_pos H.S_le H.τ_le hs hnd hBd hpa haq hσ hσt nn n1
        hσl hσtl ln l1 (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) htq (by tauto)
        h h' h0 h1
      have e1 : (x ++ k ++ y).length = x.length + k.length + y.length := by simp only [List.length_append]
      have e2 : (x' ++ k ++ y').length = x'.length + k.length + y'.length := by simp only [List.length_append]
      rw [e1, e2] at hadd
      constructor <;> omega

end Pred

end S71c

end BurnsideOdd
