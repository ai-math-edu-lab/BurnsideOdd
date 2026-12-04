import BurnsideOdd.Compl
import BurnsideOdd.Cert

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace TwoPowY

open RankCtx

variable {α ι : Type*}

theorem compl_step_succ_exact [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S)
    (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2)
    {i j : ι} (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup)
    (hij : succOf i s.labels = some j)
    {P x k y S b : List α} (h : s.Occ C i P x k y S b)
    (hμ : (x ++ k ++ y).length + (3 * C.S + 2 * C.τ + 2) * b.length ≤ C.n * b.length)
    {P' w S' : List α} (hhat : C.HatOcc P (x ++ k ++ y) S P' w S')
    (hgap : ∀ Pj xj kj yj Sj bj, (s.step C i).Occ C j Pj xj kj yj Sj bj →
      ∃ M₀ G, M₀ ≠ [] ∧ C.Sep G ∧ Pj = P' ++ w ++ M₀ ++ G)
    {Pq xq yq Sq bq : List α} (hq : (s.step C j).Occ C i Pq xq k yq Sq bq)
    {Pq' wq Sq' : List α} (hhatq : C.HatOcc Pq (xq ++ k ++ yq) Sq Pq' wq Sq') :
    wq = w := by
  have hj : j ∈ s.labels := succOf_mem _ hij
  have hne : i ≠ j := succOf_ne s.labels hnd hij
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ h
  have hbl := (hC.root_primitive b hb).length_pos
  have e1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  have e4 : (3 * C.S + 2 * C.τ + 2) * b.length =
      3 * (C.S * b.length) + 2 * (C.τ * b.length) + 2 * b.length := by ring
  have hu : (x ++ k ++ y).length = x.length + k.length + y.length := by
    simp only [List.length_append]
  have e5 : (C.S + (C.τ + 1)) * b.length = C.S * b.length + (C.τ + 1) * b.length := by ring
  have hhat₀ := hhat
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, ha, hv, T, hLh, hRh, hweq, hMw⟩ :=
    hhat
  have hal : a.length = b.length :=
    hC.root_length_eq hb ha hfb (RankCtx.IsCompl.fracPower hv) (by omega)
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hc₀pos : 0 < (winv C.inv a).length := by
    rw [hc₀l, hal]
    exact hbl
  obtain ⟨-, hE₁s, hvls⟩ := hC.cost_sides ha hv T
  have hcost := hC.cost_remainder ha hv T
  have hlenv := hv.length
  rw [hal] at hE₁s hlenv hcost
  have hs₁ := TState.invG_step hC hS1 hSle hτS i s hs
  have hword₁ : (s.step C i).word = P' ++ w ++ S' := by
    rw [TState.step_word_of_occ hC hS1 hSle hτS s hs h ha hv]
    obtain ⟨a', v'', ha', hv'', hw⟩ := HatOcc.word hhat₀
    rw [T.hres]
    have e : L' ++ D₃ ++ v' ++ E₃ ++ R' = (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
      simp [List.append_assoc]
    rw [e, hLh, hRh, hweq]
    simp [List.append_assoc]
  have hj₁ : j ∈ (s.step C i).labels := by
    rw [TState.labels_step]
    exact (List.mem_erase_of_ne (Ne.symm hne)).mpr hj
  obtain ⟨Pj, xj, kj, yj, Sj, bj, hoj⟩ := TState.occ_exists hs₁ hj₁
  obtain ⟨M₀, G, hM₀, hsepG, hPj⟩ := hgap _ _ _ _ _ _ hoj
  obtain ⟨a₂, v₂, L₂, F₁, F₂, F₃, v₂', H₁, H₂, H₃, R₂, ha₂, hv₂, h1₂, h2₂, T₂, hv₂'⟩ :=
    TState.turn_data hC hτS hs₁ hoj
  have T₂' : C.Type2 ((P' ++ w ++ M₀) ++ G) Sj v₂ L₂ F₁ F₂ F₃ v₂' H₁ H₂ H₃ R₂ := by
    rw [← hPj]
    exact T₂
  obtain ⟨ws, bs, hbs, hws, hwsG, hwsl⟩ := hsepG
  obtain ⟨M', hM'ne, hGM, hL₂⟩ := hC.isolated_left T₂' hbs hws hwsG hwsl
  have hS'M : S' = M₀ ++ (G ++ (xj ++ kj ++ yj) ++ Sj) := by
    have h4 : P' ++ w ++ S' = P' ++ w ++ (M₀ ++ (G ++ (xj ++ kj ++ yj) ++ Sj)) := by
      rw [← hword₁, TState.occ_word hoj, hPj]
      simp [List.append_assoc]
    exact List.append_cancel_left h4
  have hfin : C.can (Pj ++ v₂ ++ Sj) =
      P' ++ (x₁ ++ v' ++ w₁) ++ (M₀ ++ (M' ++ F₃ ++ v₂' ++ H₃ ++ R₂)) := by
    rw [T₂.hres, hL₂, ← hweq]
    simp [List.append_assoc]
  have hMA : C.MaxOcc P' (x₁ ++ v' ++ w₁) (M₀ ++ (M' ++ F₃ ++ v₂' ++ H₃ ++ R₂)) := by
    have h5 : C.MaxOcc P' w (M₀ ++ (G ++ (xj ++ kj ++ yj) ++ Sj)) := by
      rw [← hS'M]
      exact hMw
    rw [← hweq]
    exact h5.change_right hM₀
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
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have iD₂ : D₂ <:+: v := ⟨[], v' ++ E₁, by simp [T.hv]⟩
  have hD₂ : D₂.length < C.S * (winv C.inv a).length :=
    hC.runs T.side_D₂ hc₀ ⟨C.n, iD₂.trans hvb.isInfix⟩ ⟨[], [], by simp⟩
  obtain ⟨δ, ρ, hkhs, hδ⟩ := pow_split (m₁ := C.S) (m₂ := C.τ + 1) hc₀pos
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
  have hcomm : P' ++ (x₁ ++ v' ++ w₁) ++ (M₀ ++ (M' ++ F₃ ++ v₂' ++ H₃ ++ R₂)) =
      C.can (P ++ vq ++ Sq) := by
    rw [← hfin, ← TState.step_word_of_occ hC hS1 hSle hτS _ hs₁ hoj ha₂ hv₂, hrun,
      TState.step_word_of_occ hC hS1 hSle hτS _ hs₂ hq ha hvq]
  have hMq' : C.MaxOcc Pq' (xq₁ ++ vq' ++ wq₁) Sq' := by
    rw [← hwqeq]
    exact hMq
  have hid := hC.hat_ident hc₀ T Tq hLh hkhs hδ hMA hLq hRq hvqs hδq hMq' hcomm
  rw [hwqeq, ← hid, hweq]

def HatSep [DecidableEq ι] (C : RankCtx α) (s : TState ι α) (i j : ι) : Prop :=
  ∀ P x k y S b P' w S', s.Occ C i P x k y S b → C.HatOcc P (x ++ k ++ y) S P' w S' →
    ∀ Pj xj kj yj Sj bj, (s.step C i).Occ C j Pj xj kj yj Sj bj →
      ∃ M₀ G, M₀ ≠ [] ∧ C.Sep G ∧ Pj = P' ++ w ++ M₀ ++ G

theorem side_step_succ_v_exact [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S)
    (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2)
    (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup) {i j : ι}
    (hij : succOf i s.labels = some j) {P x k y S b : List α} (ho : s.Occ C i P x k y S b)
    (hμ : (x ++ k ++ y).length + (3 * C.S + 2 * C.τ + 2) * b.length ≤ C.n * b.length)
    (hsep : HatSep C s i j)
    {z z' : List α} {B B' : ℕ} (h : s.Side C [i] i z B) (h' : s.Side C [j, i] i z' B') :
    z' = z ∧ B' = B := by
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
  have hgap := hsep P x k y S b P₁' z S₁' ho hhat₁
  have hzz := compl_step_succ_exact hC hS1 hSle hτS s hs hnd hij ho hμ hhat₁ hgap ho₂' hhat₂
  obtain ⟨-, hbr, hfb, hkb⟩ := occAux_data _ _ _ ho
  obtain ⟨-, hbr₂, hfb₂, -⟩ := occAux_data _ _ _ ho₂'
  have hbl₂ : b₂.length = b.length :=
    hC.root_length_eq hbr hbr₂ (RankCtx.fracPower_core hfb) (RankCtx.fracPower_core hfb₂) hkb
  exact ⟨hzz, by rw [hbl₂, hbl]⟩

theorem side_canon_exact [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S)
    (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2)
    (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup) {i j : ι}
    (hij : succOf i s.labels = some j) {P x k y S b : List α} (ho : s.Occ C i P x k y S b)
    (hμ : (x ++ k ++ y).length + (4 * C.S + 3 * C.τ + 3) * b.length ≤ C.n * b.length)
    {σ₀ : List ι} (hσ₀ : σ₀.Nodup) (hi₀ : i ∉ σ₀) (hj₀ : j ∉ σ₀)
    (hsep : HatSep C (s.run C σ₀) i j)
    {z₁ z₂ : List α} {B₁ B₂ : ℕ}
    (h₁ : s.Side C (σ₀ ++ [i]) i z₁ B₁) (h₂ : s.Side C (σ₀ ++ [j, i]) i z₂ B₂) :
    z₂ = z₁ ∧ B₂ = B₁ := by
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
  rw [TState.side_append hi₀] at h₁ h₂
  have e5 : (4 * C.S + 3 * C.τ + 3) * b.length = (3 * C.S + 2 * C.τ + 2) * b.length +
      (C.S * b.length + (C.τ + 1) * b.length) := by ring
  have hμ₀ : (x₀ ++ k ++ y₀).length + (3 * C.S + 2 * C.τ + 2) * b₀.length ≤
      C.n * b₀.length := by
    rw [hb₀]
    simp only [List.length_append] at hμ ⊢
    omega
  exact side_step_succ_v_exact hC hS1 hSle hτS _ hs₀ hnd₀ hij₀ ho₀ hμ₀ hsep h₁ h₂

theorem side_succ_eq [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S)
    (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2)
    (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup) {i j : ι}
    (hij : succOf i s.labels = some j) {σ : List ι} (hσ : σ.Nodup) (hi : i ∈ σ) (hj : j ∉ σ)
    {P x k y S b : List α} (ho : s.Occ C i P x k y S b)
    (hμ : (x ++ k ++ y).length + (4 * C.S + 3 * C.τ + 3) * b.length ≤ C.n * b.length)
    (hsep : HatSep C (s.run C (σ.erase i)) i j)
    {z z' : List α} {B B' : ℕ} (h : s.Side C σ i z B) (h' : s.Side C (j :: σ) i z' B') :
    z' = z ∧ B' = B := by
  have p₁ : σ.Perm (σ.erase i ++ [i]) := perm_erase_append hi
  have p₂ : (j :: σ).Perm (σ.erase i ++ j :: [i]) :=
    (List.Perm.cons j p₁).trans List.perm_middle.symm
  have h₁ := (TState.side_perm hC hS1 hSle hτS hs p₁ hσ).mp h
  have h₂ := (TState.side_perm hC hS1 hSle hτS hs p₂ (List.nodup_cons.mpr ⟨hj, hσ⟩)).mp h'
  exact side_canon_exact hC hS1 hSle hτS s hs hnd hij ho hμ (hσ.erase i)
    (not_mem_erase_self hσ i) (fun hm => hj (List.mem_of_mem_erase hm)) hsep h₁ h₂

end TwoPowY

end BurnsideOdd
