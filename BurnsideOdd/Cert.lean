import BurnsideOdd.Compl

namespace BurnsideOdd

variable {α ι : Type*}

def toggle [DecidableEq ι] (j : ι) (σ : List ι) : List ι :=
  if j ∈ σ then σ.erase j else j :: σ

def RightOf (l : List ι) (a ℓ : ι) : Prop :=
  ∃ l₁ l₂ l₃, l = l₁ ++ a :: l₂ ++ ℓ :: l₃

theorem toggle_nodup [DecidableEq ι] {j : ι} {σ : List ι} (h : σ.Nodup) :
    (toggle j σ).Nodup := by
  by_cases hj : j ∈ σ
  · have e : toggle j σ = σ.erase j := by simp [toggle, hj]
    rw [e]
    exact h.erase j
  · have e : toggle j σ = j :: σ := by simp [toggle, hj]
    rw [e]
    exact List.nodup_cons.mpr ⟨hj, h⟩

theorem mem_toggle_of_ne [DecidableEq ι] {a j : ι} {σ : List ι} (hne : a ≠ j) :
    a ∈ toggle j σ ↔ a ∈ σ := by
  by_cases hj : j ∈ σ
  · have e : toggle j σ = σ.erase j := by simp [toggle, hj]
    rw [e]
    exact List.mem_erase_of_ne hne
  · have e : toggle j σ = j :: σ := by simp [toggle, hj]
    rw [e]
    simp [hne]

theorem perm_erase_append [DecidableEq ι] {l : List ι} {a : ι} (h : a ∈ l) :
    l.Perm (l.erase a ++ [a]) :=
  (List.perm_cons_erase h).trans (List.perm_append_singleton a _).symm

theorem not_mem_erase_self [DecidableEq ι] {l : List ι} (h : l.Nodup) (a : ι) :
    a ∉ l.erase a :=
  fun hm => (h.mem_erase_iff.mp hm).1 rfl

theorem succOf_of_getElem? [DecidableEq ι] {a a' : ι} :
    ∀ (l : List ι) (q : ℕ), l.Nodup → l[q]? = some a → l[q + 1]? = some a' →
      succOf a l = some a' := by
  intro l
  induction l with
  | nil =>
    intro q _ h
    simp at h
  | cons c l ih =>
    intro q hnd h h'
    obtain ⟨hc, hl⟩ := List.nodup_cons.mp hnd
    cases q with
    | zero =>
      have hca : c = a := by simpa using h
      cases l with
      | nil => simp at h'
      | cons d l =>
        have hd : d = a' := by simpa using h'
        simp [succOf, hca, hd]
    | succ q =>
      have h1 : l[q]? = some a := by simpa using h
      have h2 : l[q + 1]? = some a' := by simpa using h'
      have hca : c ≠ a := by
        intro e
        apply hc
        rw [e]
        exact List.mem_of_getElem? h1
      simp only [succOf, hca, ↓reduceIte]
      exact ih q hl h1 h2

theorem getElem?_of_infix {seq l : List ι} (h : seq <:+: l) :
    ∃ d : ℕ, ∀ (p : ℕ) (a : ι), seq[p]? = some a → l[d + p]? = some a := by
  obtain ⟨l₁, l₂, rfl⟩ := h
  refine ⟨l₁.length, fun p a hp => ?_⟩
  have hlt : p < seq.length := by
    by_contra hcon
    have hnone : seq[p]? = none := List.getElem?_eq_none (by omega)
    rw [hnone] at hp
    exact absurd hp (by simp)
  have hle : l₁.length ≤ l₁.length + p := Nat.le_add_right _ _
  rw [List.append_assoc, List.getElem?_append_right hle, Nat.add_sub_cancel_left,
    List.getElem?_append_left hlt]
  exact hp

theorem RankCtx.Axioms.hatOcc_unique {C : RankCtx α} (hC : C.Axioms)
    {P u S P₁ w₁ S₁ P₂ w₂ S₂ b : List α} (hb : b ∈ C.Root) (hfb : FracPower b u)
    (h1 : (C.τ + 1) * b.length ≤ u.length)
    (h2 : u.length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    (hw₁ : C.HatOcc P u S P₁ w₁ S₁) (hw₂ : C.HatOcc P u S P₂ w₂ S₂) : w₁ = w₂ := by
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, y₁, ha, hv, T, hL, hR, hweq, hM⟩ := hw₁
  obtain ⟨aq, vq, Lq, F₁, F₂, F₃, vq', G₁, G₂, G₃, Rq', xq, yq, haq, hvq, Tq, hLq, hRq, hwqeq,
    hMq⟩ := hw₂
  have hbl := (hC.root_primitive b hb).length_pos
  have e1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  have e3 : (2 * C.S + C.τ + 1) * b.length =
      2 * (C.S * b.length) + C.τ * b.length + b.length := by ring
  have e5 : (C.S + (C.τ + 1)) * b.length = C.S * b.length + (C.τ + 1) * b.length := by ring
  have hal : a.length = b.length :=
    hC.root_length_eq hb ha hfb (RankCtx.IsCompl.fracPower hv) h1
  have haql : aq.length = b.length :=
    hC.root_length_eq hb haq hfb (RankCtx.IsCompl.fracPower hvq) h1
  have hvv : aq = a ∧ vq = v := by
    obtain ⟨w₀, hw₀, hv₀⟩ := hv
    obtain ⟨wq₀, hwq₀, hvq₀⟩ := hvq
    have haa : aq = a :=
      prefix_root_eq hw₀ hwq₀ (by rw [haql, hal]) (by rw [hal]; omega)
    refine ⟨haa, ?_⟩
    rw [haa, ← hw₀] at hwq₀
    rw [hvq₀, hv₀, List.append_cancel_left hwq₀]
  obtain ⟨haa, hvveq⟩ := hvv
  rw [haa] at hvq
  rw [hvveq] at Tq hvq
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hc₀pos : 0 < (winv C.inv a).length := by
    rw [hc₀l, hal]
    exact hbl
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hlen := hv.length
  have hcost := hC.cost_remainder ha hv T
  have hcostq := hC.cost_remainder ha hv Tq
  obtain ⟨-, hE₁s, hvls⟩ := hC.cost_sides ha hv T
  obtain ⟨-, hG₁s, hvlqs⟩ := hC.cost_sides ha hv Tq
  rw [hal] at hlen hcost hcostq hE₁s hG₁s
  have iD₂ : D₂ <:+: v := ⟨[], v' ++ E₁, by simp [T.hv]⟩
  have hD₂ : D₂.length < C.S * (winv C.inv a).length :=
    hC.runs T.side_D₂ hc₀ ⟨C.n, iD₂.trans hvb.isInfix⟩ ⟨[], [], by simp⟩
  have iF₂ : F₂ <:+: v := ⟨[], vq' ++ G₁, by simp [Tq.hv]⟩
  have hF₂ : F₂.length < C.S * (winv C.inv a).length :=
    hC.runs Tq.side_D₂ hc₀ ⟨C.n, iF₂.trans hvb.isInfix⟩ ⟨[], [], by simp⟩
  obtain ⟨δ, ρ, hv's, hδ⟩ := pow_split (m₁ := C.S) (m₂ := C.τ + 1) hc₀pos
    (show D₂ ++ v' ++ (E₁ ++ winv C.inv u) = (List.replicate C.n (winv C.inv a)).flatten by
      rw [← hv.append_winv, T.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hD₂) (by rw [hc₀l, hal]; omega)
  obtain ⟨δq, ρq, hvq's, hδq⟩ := pow_split (m₁ := C.S) (m₂ := C.τ + 1) hc₀pos
    (show F₂ ++ vq' ++ (G₁ ++ winv C.inv u) = (List.replicate C.n (winv C.inv a)).flatten by
      rw [← hv.append_winv, Tq.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hF₂) (by rw [hc₀l, hal]; omega)
  have hM' : C.MaxOcc P₁ (x₁ ++ v' ++ y₁) S₁ := by
    rw [← hweq]
    exact hM
  have hMq' : C.MaxOcc P₂ (xq ++ vq' ++ yq) S₂ := by
    rw [← hwqeq]
    exact hMq
  have hcomm : P₁ ++ (x₁ ++ v' ++ y₁) ++ S₁ = C.can (P ++ v ++ S) := by
    rw [T.hres]
    have e : L' ++ D₃ ++ v' ++ E₃ ++ R' = (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
      simp [List.append_assoc]
    rw [e, hL, hR]
    simp [List.append_assoc]
  have hid := hC.hat_ident hc₀ T Tq hL hv's hδ hM' hLq hRq hvq's hδq hMq' hcomm
  rw [hweq, hwqeq, hid]

def TState.Side [DecidableEq ι] (C : RankCtx α) (s : TState ι α) (σ : List ι) (i : ι)
    (z : List α) (B : ℕ) : Prop :=
  if i ∈ σ then
    ∃ P x k y S b P' S', (s.run C (σ.erase i)).Occ C i P x k y S b ∧
      C.HatOcc P (x ++ k ++ y) S P' z S' ∧ B = b.length
  else ∃ P x k y S b, (s.run C σ).Occ C i P x k y S b ∧ z = x ++ k ++ y ∧ B = b.length

theorem TState.side_of_mem [DecidableEq ι] {C : RankCtx α} {s : TState ι α} {σ : List ι}
    {i : ι} (h : i ∈ σ) {z : List α} {B : ℕ} :
    s.Side C σ i z B ↔ ∃ P x k y S b P' S', (s.run C (σ.erase i)).Occ C i P x k y S b ∧
      C.HatOcc P (x ++ k ++ y) S P' z S' ∧ B = b.length := by
  simp only [TState.Side, h, ↓reduceIte]

theorem TState.side_of_not_mem [DecidableEq ι] {C : RankCtx α} {s : TState ι α} {σ : List ι}
    {i : ι} (h : i ∉ σ) {z : List α} {B : ℕ} :
    s.Side C σ i z B ↔
      ∃ P x k y S b, (s.run C σ).Occ C i P x k y S b ∧ z = x ++ k ++ y ∧ B = b.length := by
  simp only [TState.Side, h, ↓reduceIte]

theorem TState.side_perm [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) {σ σ' : List ι} (hp : σ.Perm σ') (hnd : σ.Nodup) {i : ι}
    {z : List α} {B : ℕ} : s.Side C σ i z B ↔ s.Side C σ' i z B := by
  by_cases hi : i ∈ σ
  · have hi' : i ∈ σ' := hp.mem_iff.mp hi
    rw [TState.side_of_mem hi, TState.side_of_mem hi',
      TState.run_perm_of_invG hC hS1 hSle hτS (hp.erase i) (hnd.erase i) s hs]
  · have hi' : i ∉ σ' := fun h => hi (hp.mem_iff.mpr h)
    rw [TState.side_of_not_mem hi, TState.side_of_not_mem hi',
      TState.run_perm_of_invG hC hS1 hSle hτS hp hnd s hs]

theorem TState.side_append [DecidableEq ι] {C : RankCtx α} {s : TState ι α} {σ₀ ρ : List ι}
    {i : ι} (hi : i ∉ σ₀) {z : List α} {B : ℕ} :
    s.Side C (σ₀ ++ ρ) i z B ↔ (s.run C σ₀).Side C ρ i z B := by
  have hrun : ∀ ρ', s.run C (σ₀ ++ ρ') = (s.run C σ₀).run C ρ' := by
    intro ρ'
    simp [TState.run, List.foldl_append]
  by_cases hρ : i ∈ ρ
  · have h1 : i ∈ σ₀ ++ ρ := List.mem_append_right _ hρ
    rw [TState.side_of_mem h1, TState.side_of_mem hρ, List.erase_append_right _ hi, hrun]
  · have h1 : i ∉ σ₀ ++ ρ := by simp [hi, hρ]
    rw [TState.side_of_not_mem h1, TState.side_of_not_mem hρ, hrun]

theorem TState.labels_run_nodup [DecidableEq ι] (C : RankCtx α) :
    ∀ (σ : List ι) (s : TState ι α), s.labels.Nodup → (s.run C σ).labels.Nodup := by
  intro σ
  induction σ with
  | nil =>
    intro s h
    exact h
  | cons a σ ih =>
    intro s h
    exact ih (s.step C a) (by rw [TState.labels_step]; exact h.erase a)

theorem TState.succOf_run [DecidableEq ι] (C : RankCtx α) {i j : ι} :
    ∀ (σ : List ι) (s : TState ι α), i ∉ σ → j ∉ σ → succOf i s.labels = some j →
      succOf i (s.run C σ).labels = some j := by
  intro σ
  induction σ with
  | nil =>
    intro s _ _ h
    exact h
  | cons a σ ih =>
    intro s hi hj h
    have hai : a ≠ i := fun e => hi (by simp [e])
    have haj : a ≠ j := fun e => hj (by simp [e])
    show succOf i ((s.step C a).run C σ).labels = some j
    apply ih (s.step C a) (fun h' => hi (List.mem_cons_of_mem _ h'))
      (fun h' => hj (List.mem_cons_of_mem _ h'))
    rw [TState.labels_step,
      succOf_erase hai _ (by rw [h]; intro e; exact haj (Option.some.inj e).symm), h]

theorem TState.side_step_succ_u [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup) {i j : ι}
    (hij : succOf i s.labels = some j) {P x k y S b : List α} (ho : s.Occ C i P x k y S b)
    {z z' : List α} {B B' : ℕ} (h : s.Side C [] i z B) (h' : s.Side C [j] i z' B') :
    B = b.length ∧ B' = b.length ∧
      z.length < z'.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
      z'.length < z.length + (C.S * b.length + (C.τ + 1) * b.length) := by
  have hne : i ≠ j := succOf_ne s.labels hnd hij
  have m₁ : i ∉ ([] : List ι) := by simp
  have m₂ : i ∉ [j] := by simp [hne]
  rw [TState.side_of_not_mem m₁] at h
  rw [TState.side_of_not_mem m₂] at h'
  obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, ho₁, rfl, rfl⟩ := h
  obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, ho₂, rfl, rfl⟩ := h'
  have ho₁' : s.Occ C i P₁ x₁ k₁ y₁ S₁ b₁ := ho₁
  have ho₂' : (s.step C j).Occ C i P₂ x₂ k₂ y₂ S₂ b₂ := ho₂
  obtain ⟨-, hx, hk, hy, -, hbl⟩ := TState.occ_unique hC ho ho₁'
  obtain ⟨P₃, x₃, y₃, S₃, b₃, ho₃, hb₃, hn1, hn2⟩ :=
    TState.occ_step_total hC hS1 hSle hτS hne s hs hnd ho
  obtain ⟨-, hx', hk', hy', -, hbl'⟩ := TState.occ_unique hC ho₃ ho₂'
  refine ⟨hbl, by rw [hbl', hb₃], ?_, ?_⟩
  · rw [← hx, ← hk, ← hy, ← hx', ← hk', ← hy']
    exact hn1
  · rw [← hx, ← hk, ← hy, ← hx', ← hk', ← hy']
    exact hn2

theorem TState.side_step_succ_v [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup) {i j : ι}
    (hij : succOf i s.labels = some j) {P x k y S b : List α} (ho : s.Occ C i P x k y S b)
    (hμ : (x ++ k ++ y).length + (3 * C.S + 2 * C.τ + 2) * b.length ≤ C.n * b.length)
    {z z' : List α} {B B' : ℕ} (h : s.Side C [i] i z B) (h' : s.Side C [j, i] i z' B') :
    B = b.length ∧ B' = b.length ∧
      z.length < z'.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
      z'.length < z.length + (C.S * b.length + (C.τ + 1) * b.length) := by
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
  have hnear := TState.compl_step_succ hC hS1 hSle hτS s hs hnd hij ho hμ hhat₁ ho₂' hhat₂
  obtain ⟨-, hbr, hfb, hkb⟩ := occAux_data _ _ _ ho
  obtain ⟨-, hbr₂, hfb₂, -⟩ := occAux_data _ _ _ ho₂'
  have hbl₂ : b₂.length = b.length :=
    hC.root_length_eq hbr hbr₂ (RankCtx.fracPower_core hfb) (RankCtx.fracPower_core hfb₂) hkb
  exact ⟨hbl, hbl₂, hnear.1, hnear.2⟩

theorem TState.side_canon [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup) {i j : ι}
    (hij : succOf i s.labels = some j) {P x k y S b : List α} (ho : s.Occ C i P x k y S b)
    (hμ : (x ++ k ++ y).length + (4 * C.S + 3 * C.τ + 3) * b.length ≤ C.n * b.length)
    {σ₀ : List ι} (hσ₀ : σ₀.Nodup) (hi₀ : i ∉ σ₀) (hj₀ : j ∉ σ₀) {ρ : List ι}
    (hρ : ρ = [] ∨ ρ = [i]) {z₁ z₂ : List α} {B₁ B₂ : ℕ}
    (h₁ : s.Side C (σ₀ ++ ρ) i z₁ B₁) (h₂ : s.Side C (σ₀ ++ j :: ρ) i z₂ B₂) :
    B₁ = b.length ∧ B₂ = b.length ∧
      z₁.length < z₂.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
      z₂.length < z₁.length + (C.S * b.length + (C.τ + 1) * b.length) := by
  have e5 : (4 * C.S + 3 * C.τ + 3) * b.length = (3 * C.S + 2 * C.τ + 2) * b.length +
      (C.S * b.length + (C.τ + 1) * b.length) := by ring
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
  rcases hρ with rfl | rfl
  · obtain ⟨hB₁, hB₂, hn1, hn2⟩ :=
      TState.side_step_succ_u hC hS1 hSle hτS _ hs₀ hnd₀ hij₀ ho₀ h₁ h₂
    rw [hb₀] at hB₁ hB₂ hn1 hn2
    exact ⟨hB₁, hB₂, hn1, hn2⟩
  · have hμ₀ : (x₀ ++ k ++ y₀).length + (3 * C.S + 2 * C.τ + 2) * b₀.length ≤
        C.n * b₀.length := by
      rw [hb₀]
      simp only [List.length_append] at hμ ⊢
      omega
    obtain ⟨hB₁, hB₂, hn1, hn2⟩ :=
      TState.side_step_succ_v hC hS1 hSle hτS _ hs₀ hnd₀ hij₀ ho₀ hμ₀ h₁ h₂
    rw [hb₀] at hB₁ hB₂ hn1 hn2
    exact ⟨hB₁, hB₂, hn1, hn2⟩

theorem TState.side_toggle_succ [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup) {i j : ι}
    (hij : succOf i s.labels = some j) {σ : List ι} (hσ : σ.Nodup)
    {P x k y S b : List α} (ho : s.Occ C i P x k y S b)
    (hμ : (x ++ k ++ y).length + (4 * C.S + 3 * C.τ + 3) * b.length ≤ C.n * b.length)
    {z z' : List α} {B B' : ℕ} (h : s.Side C σ i z B) (h' : s.Side C (toggle j σ) i z' B') :
    B = b.length ∧ B' = b.length ∧
      z.length < z'.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
      z'.length < z.length + (C.S * b.length + (C.τ + 1) * b.length) := by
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
      obtain ⟨hB', hB, hn1, hn2⟩ := TState.side_canon hC hS1 hSle hτS s hs hnd hij ho hμ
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
      exact TState.side_canon hC hS1 hSle hτS s hs hnd hij ho hμ (hσ.erase i) (not_mem_erase_self hσ i)
        (fun hm => hj (List.mem_of_mem_erase hm)) (Or.inr rfl) h₁ h₂
  · by_cases hj : j ∈ σ
    · have p₁ : σ.Perm (σ.erase j ++ [j]) := perm_erase_append hj
      have ht : toggle j σ = σ.erase j := by simp [toggle, hj]
      have h₁ : s.Side C (σ.erase j ++ j :: []) i z B :=
        (TState.side_perm hC hS1 hSle hτS hs p₁ hσ).mp h
      have h₂ : s.Side C (σ.erase j ++ []) i z' B' := by
        rw [List.append_nil, ← ht]
        exact h'
      obtain ⟨hB', hB, hn1, hn2⟩ := TState.side_canon hC hS1 hSle hτS s hs hnd hij ho hμ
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
      exact TState.side_canon hC hS1 hSle hτS s hs hnd hij ho hμ hσ hi hj (Or.inl rfl) h₁ h₂

structure TState.CertCommon [DecidableEq ι] (C : RankCtx α) (s : TState ι α)
    (lam m : ℕ → ℕ) (seq σ : List ι) : Prop where
  consecutive : seq <:+: s.labels
  two : 2 ≤ seq.length
  sub : ∀ a ∈ σ, a ∈ seq
  nodup : σ.Nodup
  c1 : ∀ a₀ a₁, seq[0]? = some a₀ → seq[1]? = some a₁ →
    ∃ ρ : List ι, ρ.Nodup ∧ (∀ a ∈ ρ, a = a₀ ∨ a = a₁) ∧
      ((∃ z z' B B', s.Side C ρ a₁ z B ∧ s.Side C (toggle a₀ ρ) a₁ z' B' ∧ z ≠ z') ∨
       (∃ z z' B B', s.Side C ρ a₀ z B ∧ s.Side C (toggle a₁ ρ) a₀ z' B' ∧ z ≠ z'))
  c3 : ∀ a₀ a₁, seq[0]? = some a₀ → seq[1]? = some a₁ →
    ∃ z z' B B', s.Side C σ a₁ z B ∧ s.Side C (toggle a₀ σ) a₁ z' B' ∧
      z.length * B' ≤ z'.length * B ∧ (z'.length * B = z.length * B' → a₀ ∉ σ)
  c4 : ∀ p a a', 2 ≤ p → seq[p]? = some a → seq[p - 1]? = some a' →
    ∃ z B, s.Side C (toggle a σ) a' z B ∧ lam (m (p - 1)) * B < 2 * z.length

theorem TState.CertCommon.interval [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    {lam m : ℕ → ℕ} {seq σ : List ι} (h : s.CertCommon C lam m seq σ) {p : ℕ} {a a' : ι}
    (hp : 1 ≤ p) (ha : seq[p]? = some a) (ha' : seq[p + 1]? = some a')
    {P x k y S b : List α} (ho : s.Occ C a P x k y S b)
    (hμ : (x ++ k ++ y).length + (4 * C.S + 3 * C.τ + 3) * b.length ≤ C.n * b.length)
    {z : List α} {B : ℕ} (hside : s.Side C σ a z B) :
    B = b.length ∧
      lam (m p) * b.length < 2 * z.length + 2 * (C.S * b.length + (C.τ + 1) * b.length) := by
  obtain ⟨d, hd⟩ := getElem?_of_infix h.consecutive
  have hd' := hd (p + 1) a' ha'
  rw [← Nat.add_assoc] at hd'
  have hij : succOf a s.labels = some a' :=
    succOf_of_getElem? s.labels (d + p) hnd (hd p a ha) hd'
  obtain ⟨z', B', hside', hgt⟩ := h.c4 (p + 1) a' a (by omega) ha' (by simpa using ha)
  have e : p + 1 - 1 = p := by omega
  rw [e] at hgt
  obtain ⟨hB, hB', -, hn2⟩ :=
    TState.side_toggle_succ hC hS1 hSle hτS s hs hnd hij h.nodup ho hμ hside hside'
  rw [hB'] at hgt
  exact ⟨hB, by omega⟩

theorem label_eq_of_interval {lam m : ℕ → ℕ} {μ p q zp zq bp bq : ℕ}
    (hm : ∀ i, m i = 1 ∨ m i = 2) (hgap : lam 2 + 2 * μ ≤ lam 1)
    (hbp : 0 < bp) (hbq : 0 < bq)
    (hp₁ : lam (m p) * bp < 2 * zp + 2 * (μ * bp)) (hp₂ : 2 * zp ≤ lam (m p) * bp)
    (hq₁ : lam (m q) * bq < 2 * zq + 2 * (μ * bq)) (hq₂ : 2 * zq ≤ lam (m q) * bq)
    (heq : zp * bq = zq * bp) : m p = m q := by
  have key : ∀ {l₁ l₂ z₁ z₂ b₁ b₂ : ℕ}, 0 < b₁ → 0 < b₂ →
      l₁ * b₁ < 2 * z₁ + 2 * (μ * b₁) → 2 * z₂ ≤ l₂ * b₂ → z₁ * b₂ = z₂ * b₁ →
      l₁ < l₂ + 2 * μ := by
    intro l₁ l₂ z₁ z₂ b₁ b₂ h1 h2 h3 h4 h5
    by_contra hcon
    have hcon' : l₂ + 2 * μ ≤ l₁ := by omega
    have h6 := Nat.mul_le_mul_right (b₁ * b₂) hcon'
    have h7 := mul_lt_mul_of_pos_right h3 h2
    have h8 := Nat.mul_le_mul_right b₁ h4
    have e6 : (l₂ + 2 * μ) * (b₁ * b₂) = l₂ * (b₁ * b₂) + 2 * (μ * (b₁ * b₂)) := by ring
    have e7l : l₁ * b₁ * b₂ = l₁ * (b₁ * b₂) := by ring
    have e7r : (2 * z₁ + 2 * (μ * b₁)) * b₂ = 2 * (z₁ * b₂) + 2 * (μ * (b₁ * b₂)) := by ring
    have e8l : 2 * z₂ * b₁ = 2 * (z₁ * b₂) := by
      rw [h5]
      ring
    have e8r : l₂ * b₂ * b₁ = l₂ * (b₁ * b₂) := by ring
    rw [e6] at h6
    rw [e7l, e7r] at h7
    rw [e8l, e8r] at h8
    omega
  rcases hm p with h1 | h1 <;> rcases hm q with h2 | h2
  · rw [h1, h2]
  · exfalso
    rw [h1] at hp₁
    rw [h2] at hq₂
    have := key hbp hbq hp₁ hq₂ heq
    omega
  · exfalso
    rw [h1] at hp₂
    rw [h2] at hq₁
    have := key hbq hbp hq₁ hp₂ heq.symm
    omega
  · rw [h1, h2]

end BurnsideOdd
