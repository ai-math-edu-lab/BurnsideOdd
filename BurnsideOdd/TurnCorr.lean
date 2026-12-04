import BurnsideOdd.Prop520WordB
import BurnsideOdd.Lemma65
import Mathlib.SetTheory.Cardinal.Arithmetic

namespace BurnsideOdd

namespace TC

variable {α ι κ : Type*}

theorem before_total [DecidableEq ι] {a b : ι} :
    ∀ l : List ι, a ∈ l → b ∈ l → a ≠ b → Before a b l ∨ Before b a l := by
  intro l
  induction l with
  | nil => intro ha; simp at ha
  | cons c l ih =>
    intro ha hb hab
    by_cases hca : c = a
    · left
      rw [hca, before_cons_self]
      rcases List.mem_cons.mp hb with e | e
      · exact absurd (hca.symm.trans e.symm) hab
      · exact e
    · by_cases hcb : c = b
      · right
        rw [hcb, before_cons_self]
        rcases List.mem_cons.mp ha with e | e
        · exact absurd (e.trans hcb) hab
        · exact e
      · rw [before_cons_ne hca, before_cons_ne hcb]
        have ha' : a ∈ l := by
          rcases List.mem_cons.mp ha with e | e
          · exact absurd e.symm hca
          · exact e
        have hb' : b ∈ l := by
          rcases List.mem_cons.mp hb with e | e
          · exact absurd e.symm hcb
          · exact e
        exact ih ha' hb' hab

theorem before_erase [DecidableEq ι] {a b c : ι} (hca : c ≠ a) (hcb : c ≠ b) :
    ∀ l : List ι, Before a b (l.erase c) ↔ Before a b l := by
  intro l
  induction l with
  | nil => simp
  | cons d l ih =>
    by_cases hdc : d = c
    · subst hdc
      rw [List.erase_cons_head, before_cons_ne hca]
    · rw [List.erase_cons_tail (by simpa using hdc)]
      by_cases hda : d = a
      · subst hda
        rw [before_cons_self, before_cons_self]
        constructor
        · intro h
          exact List.mem_of_mem_erase h
        · intro h
          exact (List.mem_erase_of_ne (Ne.symm hcb)).mpr h
      · rw [before_cons_ne hda, before_cons_ne hda]
        exact ih

theorem mem_labels_run [DecidableEq ι] (C : RankCtx α) {a : ι} :
    ∀ (σ : List ι) (s : TState ι α), s.labels.Nodup →
      (a ∈ (s.run C σ).labels ↔ a ∈ s.labels ∧ a ∉ σ) := by
  intro σ
  induction σ with
  | nil =>
    intro s _
    simp [TState.run]
  | cons c σ ih =>
    intro s hnd
    show a ∈ ((s.step C c).run C σ).labels ↔ _
    rw [ih (s.step C c) (by rw [TState.labels_step]; exact hnd.erase c), TState.labels_step,
      List.Nodup.mem_erase_iff hnd]
    simp only [List.mem_cons, not_or]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h2, h1, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h2, h1⟩, h3⟩

theorem before_run [DecidableEq ι] (C : RankCtx α) {a b : ι} :
    ∀ (σ : List ι) (s : TState ι α), a ∉ σ → b ∉ σ →
      (Before a b (s.run C σ).labels ↔ Before a b s.labels) := by
  intro σ
  induction σ with
  | nil =>
    intro s _ _
    simp [TState.run]
  | cons c σ ih =>
    intro s ha hb
    show Before a b ((s.step C c).run C σ).labels ↔ _
    rw [ih (s.step C c) (fun h => ha (List.mem_cons_of_mem _ h))
      (fun h => hb (List.mem_cons_of_mem _ h)), TState.labels_step]
    exact before_erase (fun e => ha (by simp [e])) (fun e => hb (by simp [e])) _

theorem run_append [DecidableEq ι] (C : RankCtx α) (σ ρ : List ι) (s : TState ι α) :
    s.run C (σ ++ ρ) = (s.run C σ).run C ρ := by
  simp [TState.run, List.foldl_append]

theorem run_cons [DecidableEq ι] (C : RankCtx α) (a : ι) (σ : List ι) (s : TState ι α) :
    s.run C (a :: σ) = (s.step C a).run C σ := rfl

theorem split_at {P w S Q k R : List α} (h : P ++ w ++ S = Q ++ k ++ R)
    (h1 : P.length ≤ Q.length) (h2 : Q.length + k.length ≤ P.length + w.length) :
    ∃ x y, w = x ++ k ++ y ∧ Q = P ++ x ∧ R = y ++ S := by
  have hP : P <+: Q := by
    have p1 : P <+: Q ++ k ++ R := by
      rw [← h, List.append_assoc]
      exact List.prefix_append _ _
    have p2 : Q <+: Q ++ k ++ R := by
      rw [List.append_assoc]
      exact List.prefix_append _ _
    exact List.prefix_of_prefix_length_le p1 p2 h1
  obtain ⟨x, hx⟩ := hP
  subst hx
  have h' : w ++ S = x ++ k ++ R := by
    have : P ++ (w ++ S) = P ++ (x ++ k ++ R) := by
      simpa [List.append_assoc] using h
    exact List.append_cancel_left this
  have hxk : x ++ k <+: w := by
    have p1 : x ++ k <+: w ++ S := by
      rw [h']
      exact List.prefix_append _ _
    have p2 : w <+: w ++ S := List.prefix_append _ _
    refine List.prefix_of_prefix_length_le p1 p2 ?_
    simp only [List.length_append] at h2 ⊢
    omega
  obtain ⟨y, hy⟩ := hxk
  refine ⟨x, y, hy.symm, rfl, ?_⟩
  have : (x ++ k) ++ (y ++ S) = (x ++ k) ++ R := by
    rw [← List.append_assoc, hy, h', List.append_assoc]
  exact (List.append_cancel_left this).symm

variable {C : RankCtx α}

theorem occ_eq_of_piece (hC : C.Axioms) {P₁ w₁ S₁ P₂ w₂ S₂ Q k R b : List α}
    (h₁ : P₁ ++ w₁ ++ S₁ = Q ++ k ++ R) (h₂ : P₂ ++ w₂ ++ S₂ = Q ++ k ++ R)
    (hM₁ : C.MaxOcc P₁ w₁ S₁) (hM₂ : C.MaxOcc P₂ w₂ S₂)
    (i₁ : P₁.length ≤ Q.length) (j₁ : Q.length + k.length ≤ P₁.length + w₁.length)
    (i₂ : P₂.length ≤ Q.length) (j₂ : Q.length + k.length ≤ P₂.length + w₂.length)
    (hb : b ∈ C.Root) (hk : FracPower b k) (hlen : (C.τ + 1) * b.length ≤ k.length) :
    P₁ = P₂ ∧ w₁ = w₂ ∧ S₁ = S₂ := by
  obtain ⟨x₁, y₁, hw₁, hQ₁, hR₁⟩ := split_at h₁ i₁ j₁
  obtain ⟨x₂, y₂, hw₂, hQ₂, hR₂⟩ := split_at h₂ i₂ j₂
  rw [hw₁] at hM₁
  rw [hw₂] at hM₂
  obtain ⟨hx, hy⟩ := hC.maxOcc_unique hM₁ hM₂ (hQ₁.symm.trans hQ₂) (hR₁.symm.trans hR₂) hb hk
    hlen
  subst hx hy
  have hP : P₁ = P₂ := List.append_cancel_right (hQ₁.symm.trans hQ₂)
  have hS : S₁ = S₂ := List.append_cancel_left (hR₁.symm.trans hR₂)
  exact ⟨hP, by rw [hw₁, hw₂], hS⟩

theorem maxOcc_start_lt_of_end_lt {P₁ w₁ S₁ P₂ w₂ S₂ : List α}
    (h : P₁ ++ w₁ ++ S₁ = P₂ ++ w₂ ++ S₂) (hM₁ : C.MaxOcc P₁ w₁ S₁) (hM₂ : C.MaxOcc P₂ w₂ S₂)
    (hlt : P₁.length + w₁.length < P₂.length + w₂.length) : P₁.length < P₂.length := by
  by_contra hcon
  obtain ⟨x, y, hw, hQ, hR⟩ := split_at h.symm (by omega) (by omega)
  have hfr : C.IsFrac (x ++ w₁ ++ y) := by rw [← hw]; exact hM₂.1
  have hy := (hM₁.2 x y P₂ S₂ hQ hR hfr).2
  subst hy
  have := congrArg List.length hw
  simp only [List.length_append, List.length_nil] at this
  have := congrArg List.length hQ
  simp only [List.length_append] at this
  omega

theorem maxOcc_end_lt_of_start_lt {P₁ w₁ S₁ P₂ w₂ S₂ : List α}
    (h : P₁ ++ w₁ ++ S₁ = P₂ ++ w₂ ++ S₂) (hM₁ : C.MaxOcc P₁ w₁ S₁) (hM₂ : C.MaxOcc P₂ w₂ S₂)
    (hlt : P₁.length < P₂.length) : P₁.length + w₁.length < P₂.length + w₂.length := by
  by_contra hcon
  obtain ⟨x, y, hw, hQ, hR⟩ := split_at h (by omega) (by omega)
  have hfr : C.IsFrac (x ++ w₂ ++ y) := by rw [← hw]; exact hM₁.1
  have hx := (hM₂.2 x y P₁ S₁ hQ hR hfr).1
  subst hx
  have := congrArg List.length hQ
  simp only [List.length_append, List.length_nil] at this
  omega

theorem same_end (hC : C.Axioms) {P₁ x₁ k₁ y₁ P₂ x₂ k₂ y₂ S b₁ b₂ : List α}
    (h : P₁ ++ (x₁ ++ k₁ ++ y₁) ++ S = P₂ ++ (x₂ ++ k₂ ++ y₂) ++ S)
    (hM₁ : C.MaxOcc P₁ (x₁ ++ k₁ ++ y₁) S) (hM₂ : C.MaxOcc P₂ (x₂ ++ k₂ ++ y₂) S)
    (hb₁ : b₁ ∈ C.Root) (hk₁ : FracPower b₁ k₁) (hl₁ : (C.τ + 1) * b₁.length ≤ k₁.length)
    (hb₂ : b₂ ∈ C.Root) (hk₂ : FracPower b₂ k₂) (hl₂ : (C.τ + 1) * b₂.length ≤ k₂.length) :
    P₁ = P₂ ∧ x₁ ++ k₁ ++ y₁ = x₂ ++ k₂ ++ y₂ := by
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  rcases le_total (k₁.length + y₁.length) (k₂.length + y₂.length) with hle | hle
  · have e1 : P₁ ++ (x₁ ++ k₁ ++ y₁) ++ S = (P₁ ++ x₁) ++ k₁ ++ (y₁ ++ S) := by
      simp [List.append_assoc]
    obtain ⟨hP, hw, -⟩ := occ_eq_of_piece hC e1 (h.symm.trans e1) hM₁ hM₂
      (by simp) (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
      hb₁ hk₁ hl₁
    exact ⟨hP, hw⟩
  · have e1 : P₂ ++ (x₂ ++ k₂ ++ y₂) ++ S = (P₂ ++ x₂) ++ k₂ ++ (y₂ ++ S) := by
      simp [List.append_assoc]
    obtain ⟨hP, hw, -⟩ := occ_eq_of_piece hC (h.trans e1) e1 hM₁ hM₂
      (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
      (by simp) (by simp only [List.length_append]; omega) hb₂ hk₂ hl₂
    exact ⟨hP, hw⟩

theorem same_start (hC : C.Axioms) {P x₁ k₁ y₁ S₁ x₂ k₂ y₂ S₂ b₁ b₂ : List α}
    (h : P ++ (x₁ ++ k₁ ++ y₁) ++ S₁ = P ++ (x₂ ++ k₂ ++ y₂) ++ S₂)
    (hM₁ : C.MaxOcc P (x₁ ++ k₁ ++ y₁) S₁) (hM₂ : C.MaxOcc P (x₂ ++ k₂ ++ y₂) S₂)
    (hb₁ : b₁ ∈ C.Root) (hk₁ : FracPower b₁ k₁) (hl₁ : (C.τ + 1) * b₁.length ≤ k₁.length)
    (hb₂ : b₂ ∈ C.Root) (hk₂ : FracPower b₂ k₂) (hl₂ : (C.τ + 1) * b₂.length ≤ k₂.length) :
    x₁ ++ k₁ ++ y₁ = x₂ ++ k₂ ++ y₂ ∧ S₁ = S₂ := by
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  rcases le_total (x₁.length + k₁.length) (x₂.length + k₂.length) with hle | hle
  · have e1 : P ++ (x₁ ++ k₁ ++ y₁) ++ S₁ = (P ++ x₁) ++ k₁ ++ (y₁ ++ S₁) := by
      simp [List.append_assoc]
    obtain ⟨-, hw, hS⟩ := occ_eq_of_piece hC e1 (h.symm.trans e1) hM₁ hM₂
      (by simp) (by simp only [List.length_append]; omega)
      (by simp) (by simp only [List.length_append]; omega) hb₁ hk₁ hl₁
    exact ⟨hw, hS⟩
  · have e1 : P ++ (x₂ ++ k₂ ++ y₂) ++ S₂ = (P ++ x₂) ++ k₂ ++ (y₂ ++ S₂) := by
      simp [List.append_assoc]
    obtain ⟨-, hw, hS⟩ := occ_eq_of_piece hC (h.trans e1) e1 hM₁ hM₂
      (by simp) (by simp only [List.length_append]; omega)
      (by simp) (by simp only [List.length_append]; omega) hb₂ hk₂ hl₂
    exact ⟨hw, hS⟩

structure Std (C : RankCtx α) : Prop where
  ax : C.Axioms
  S1 : 1 ≤ C.S
  Sle : C.S ≤ C.τ + 1
  τS : C.τ ≤ 2 * C.S + 2

theorem occAux_pre_len [DecidableEq ι] {m : ι} {P x k y S b : List α} :
    ∀ (t : List (ι × List α × List α)) (pre g : List α),
      OccAux C m P x k y S b pre g t → (pre ++ g).length ≤ (P ++ x).length := by
  intro t
  induction t with
  | nil => intro pre g h; simp only [OccAux] at h
  | cons p t ih =>
    obtain ⟨ℓ, k', G⟩ := p
    intro pre g h
    by_cases hℓ : ℓ = m
    · subst hℓ
      rw [occAux_head] at h
      rw [h.1]
    · rw [occAux_tail C hℓ] at h
      have := ih _ _ h
      simp only [List.length_append] at this ⊢
      omega

theorem occAux_end_before [DecidableEq ι] (hC : C.Axioms) (hS1 : 1 ≤ C.S) {a b' : ι}
    {P x k y S c P₂ x₂ k₂ y₂ S₂ c₂ : List α} :
    ∀ (t : List (ι × List α × List α)) (pre g yp : List α) (cl : Bool),
      InvG C pre g yp cl t → (t.map (fun p => p.1)).Nodup → Before a b' (t.map (fun p => p.1)) →
      OccAux C a P x k y S c pre g t → OccAux C b' P₂ x₂ k₂ y₂ S₂ c₂ pre g t →
      (P ++ (x ++ k ++ y)).length < (P₂ ++ x₂).length := by
  intro t
  induction t with
  | nil => intro pre g yp cl _ _ h; simp [Before] at h
  | cons p t ih =>
    obtain ⟨ℓ, k', G⟩ := p
    intro pre g yp cl hinv hnd hbef hocc hocc₂
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hℓt, hndt⟩ := hnd
    simp only [InvG] at hinv
    obtain ⟨xc, yc, cr, hcore, -, -, hN₁, -, hi⟩ := hinv
    by_cases hℓ : ℓ = a
    · subst hℓ
      rw [List.map_cons, before_cons_self] at hbef
      have hne : ℓ ≠ b' := fun e => hℓt (by rw [e]; exact hbef)
      rw [occAux_head] at hocc
      obtain ⟨hP, hk', hS, hM, hb, hf, hk⟩ := hocc
      subst hk'
      obtain ⟨-, hy⟩ := hC.coreG_occ_eq hcore hP hS hM hb hf hk
      have htne : t ≠ [] := by rintro rfl; simp at hbef
      obtain ⟨N₁, hG, hsN₁⟩ := hN₁ htne
      have hN₁ne := hC.sep_ne_nil hS1 hsN₁
      have hN₁l : 0 < N₁.length := List.length_pos_iff.mpr hN₁ne
      rw [occAux_tail C hne] at hocc₂
      have h2 := occAux_pre_len t _ _ hocc₂
      have e1 : (pre ++ g).length = (P ++ x).length := by rw [hP]
      have e2 : G.length = y.length + N₁.length := by rw [hG, hy, List.length_append]
      simp only [List.length_append] at h2 e1 ⊢
      omega
    · have hℓb : ℓ ≠ b' := by
        intro e
        subst e
        rw [List.map_cons, before_cons_ne hℓ] at hbef
        exact hℓt (before_mem _ hbef).2
      rw [List.map_cons, before_cons_ne hℓ] at hbef
      rw [occAux_tail C hℓ] at hocc
      rw [occAux_tail C hℓb] at hocc₂
      exact ih _ _ _ _ hi hndt hbef hocc hocc₂

theorem occ_end_before [DecidableEq ι] (K : Std C) {s : TState ι α} (hs : s.InvG C)
    (hnd : s.labels.Nodup) {a b : ι} (hab : Before a b s.labels)
    {P x k y S c P₂ x₂ k₂ y₂ S₂ c₂ : List α} (h : s.Occ C a P x k y S c)
    (h₂ : s.Occ C b P₂ x₂ k₂ y₂ S₂ c₂) :
    (P ++ (x ++ k ++ y)).length < (P₂ ++ x₂).length := by
  obtain ⟨-, yp, cl, hi⟩ := hs
  exact occAux_end_before K.ax K.S1 s.tail [] s.head yp cl hi hnd hab h h₂

theorem occ_start_lt [DecidableEq ι] (K : Std C) {s : TState ι α} (hs : s.InvG C)
    (hnd : s.labels.Nodup) {a b : ι} (hab : Before a b s.labels)
    {P x k y S c P₂ x₂ k₂ y₂ S₂ c₂ : List α} (h : s.Occ C a P x k y S c)
    (h₂ : s.Occ C b P₂ x₂ k₂ y₂ S₂ c₂) : P.length < P₂.length := by
  have hlt := occ_end_before K hs hnd hab h h₂
  by_contra hcon
  obtain ⟨hM, hc, hfc, hkc⟩ := occAux_data _ _ _ h
  obtain ⟨hM₂, -, -, -⟩ := occAux_data _ _ _ h₂
  have hw := TState.occ_word h
  have hw₂ := TState.occ_word h₂
  have e1 : P ++ (x ++ k ++ y) ++ S = (P ++ x) ++ k ++ (y ++ S) := by
    simp [List.append_assoc]
  simp only [List.length_append] at hlt
  obtain ⟨hPP, hww, -⟩ := occ_eq_of_piece K.ax e1 (hw₂.symm.trans (hw.trans e1)) hM hM₂
    (by simp) (by simp only [List.length_append]; omega)
    (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
    hc (RankCtx.fracPower_core hfc) hkc
  have := congrArg List.length hww
  have hPl := congrArg List.length hPP
  simp only [List.length_append] at this
  omega

theorem occ_step_keep_left [DecidableEq ι] (K : Std C) {s : TState ι α} (hs : s.InvG C)
    (hnd : s.labels.Nodup) {m j : ι} (hmj : Before m j s.labels) {P x k y S c : List α}
    (h : s.Occ C m P x k y S c) :
    ∃ y' S' c', (s.step C j).Occ C m P x k y' S' c' ∧ c'.length = c.length := by
  have hne : m ≠ j := before_ne _ hnd hmj
  obtain ⟨P', x', y', S', b', h', hb', -, -, hx, -⟩ :=
    TState.occ_step K.ax K.S1 K.Sle K.τS hne s hs h
  obtain ⟨-, hPx⟩ := occAux_step_before s.tail [] s.head hnd hmj h h'
  have hxl : x'.length = x.length :=
    hx (fun hp => before_asymm _ hnd (before_of_succOf _ (succOf_of_predOf hnd hp)) hmj)
  obtain ⟨hP, hx'⟩ := List.append_inj' hPx hxl
  subst hP hx'
  exact ⟨y', S', b', h', hb'⟩

theorem occ_step_keep_right [DecidableEq ι] (K : Std C) {s : TState ι α} (hs : s.InvG C)
    (hnd : s.labels.Nodup) {m j : ι} (hjm : Before j m s.labels) {P x k y S c : List α}
    (h : s.Occ C m P x k y S c) :
    ∃ P' x' c', (s.step C j).Occ C m P' x' k y S c' ∧ c'.length = c.length := by
  have hne : m ≠ j := (before_ne _ hnd hjm).symm
  obtain ⟨P', x', y', S', b', h', hb', -, -, -, hy⟩ :=
    TState.occ_step K.ax K.S1 K.Sle K.τS hne s hs h
  obtain ⟨-, hyS⟩ := occAux_step_after s.tail [] s.head hnd hjm h h'
  have hyl : y'.length = y.length :=
    hy (fun hsucc => before_asymm _ hnd (before_of_succOf _ hsucc) hjm)
  obtain ⟨hy', hS'⟩ := List.append_inj hyS hyl
  subst hy' hS'
  exact ⟨P', x', b', h', hb'⟩

def SameOcc [DecidableEq ι] [DecidableEq κ] (C : RankCtx α) (s : TState ι α) (a : ι)
    (t : TState κ α) (b : κ) : Prop :=
  ∀ P x k y S c, s.Occ C a P x k y S c →
    ∃ x' k' y' c', t.Occ C b P x' k' y' S c' ∧ x ++ k ++ y = x' ++ k' ++ y'

structure Sim [DecidableEq ι] [DecidableEq κ] (C : RankCtx α) (s : TState ι α)
    (t : TState κ α) (D : ι → Prop) (f : ι → κ) : Prop where
  word : s.word = t.word
  mem : ∀ a, D a → a ∈ s.labels ∧ f a ∈ t.labels
  occ : ∀ a, D a → SameOcc C s a t (f a)

theorem before_transfer [DecidableEq ι] [DecidableEq κ] (K : Std C) {s : TState ι α}
    {t : TState κ α} (hs : s.InvG C) (hnd : s.labels.Nodup) (ht : t.InvG C)
    (hndt : t.labels.Nodup) {a b : ι} {a' b' : κ} (hab : Before a b s.labels)
    (ha' : a' ∈ t.labels) (hb' : b' ∈ t.labels) (hne : a' ≠ b')
    {P x k y S c P₂ x₂ k₂ y₂ S₂ c₂ x' k' y' S' c' x₂' k₂' y₂' S₂' c₂' : List α}
    (h : s.Occ C a P x k y S c) (h₂ : s.Occ C b P₂ x₂ k₂ y₂ S₂ c₂)
    (h' : t.Occ C a' P x' k' y' S' c') (h₂' : t.Occ C b' P₂ x₂' k₂' y₂' S₂' c₂') :
    Before a' b' t.labels := by
  rcases before_total _ ha' hb' hne with e | e
  · exact e
  · exfalso
    have l1 := occ_start_lt K hs hnd hab h h₂
    have l2 := occ_start_lt K ht hndt e h₂' h'
    omega

theorem label_eq_of_occ [DecidableEq ι] (K : Std C) {s : TState ι α} (hs : s.InvG C)
    (hnd : s.labels.Nodup) {a b : ι} (ha : a ∈ s.labels) (hb : b ∈ s.labels)
    {P x k y S c x₂ k₂ y₂ S₂ c₂ : List α}
    (h : s.Occ C a P x k y S c) (h₂ : s.Occ C b P x₂ k₂ y₂ S₂ c₂) : a = b := by
  by_contra hab
  rcases before_total _ ha hb hab with e | e
  · have := occ_start_lt K hs hnd e h h₂
    omega
  · have := occ_start_lt K hs hnd e h₂ h
    omega

theorem sim_ne [DecidableEq ι] [DecidableEq κ] (K : Std C) {s : TState ι α} {t : TState κ α}
    (hs : s.InvG C) (hnd : s.labels.Nodup) {D : ι → Prop} {f : ι → κ} (hsim : Sim C s t D f)
    {a b : ι} (ha : D a) (hb : D b) (hab : a ≠ b) : f a ≠ f b := by
  intro e
  obtain ⟨has, -⟩ := hsim.mem a ha
  obtain ⟨hbs, -⟩ := hsim.mem b hb
  obtain ⟨P, x, k, y, S, c, h⟩ := TState.occ_exists hs has
  obtain ⟨P₂, x₂, k₂, y₂, S₂, c₂, h₂⟩ := TState.occ_exists hs hbs
  obtain ⟨x', k', y', c', h', -⟩ := hsim.occ a ha P x k y S c h
  obtain ⟨x₂', k₂', y₂', c₂', h₂', -⟩ := hsim.occ b hb P₂ x₂ k₂ y₂ S₂ c₂ h₂
  rw [e] at h'
  obtain ⟨hPP, -⟩ := TState.occ_unique K.ax h' h₂'
  subst hPP
  exact hab (label_eq_of_occ K hs hnd has hbs h h₂)

theorem sim_step [DecidableEq ι] [DecidableEq κ] (K : Std C) {s : TState ι α}
    {t : TState κ α} (hs : s.InvG C) (hnd : s.labels.Nodup) (ht : t.InvG C)
    (hndt : t.labels.Nodup) {D : ι → Prop} {f : ι → κ} (hsim : Sim C s t D f) {a₀ : ι}
    (ha₀ : D a₀) : Sim C (s.step C a₀) (t.step C (f a₀)) (fun a => D a ∧ a ≠ a₀) f := by
  obtain ⟨ha₀s, ha₀t⟩ := hsim.mem a₀ ha₀
  obtain ⟨P, x, k, y, S, c, h⟩ := TState.occ_exists hs ha₀s
  obtain ⟨x', k', y', c', h', hw⟩ := hsim.occ a₀ ha₀ P x k y S c h
  have hs' := hs
  obtain ⟨-, yp, cl, hi⟩ := hs'
  obtain ⟨r, hr, v, hv⟩ := ofWord_occAux_compl K.ax _ _ _ _ _ hi h
  have w1 := TState.step_word_of_occ K.ax K.S1 K.Sle K.τS s hs h hr hv
  have w2 := TState.step_word_of_occ K.ax K.S1 K.Sle K.τS t ht h' hr (by rw [← hw]; exact hv)
  refine ⟨by rw [w1, w2], ?_, ?_⟩
  · rintro b ⟨hb, hba⟩
    obtain ⟨hbs, hbt⟩ := hsim.mem b hb
    exact ⟨TState.mem_labels_step C hbs hba,
      TState.mem_labels_step C hbt (sim_ne K hs hnd hsim hb ha₀ hba)⟩
  · rintro b ⟨hb, hba⟩ P₁ x₁ k₁ y₁ S₁ c₁ h₁
    obtain ⟨hbs, hbt⟩ := hsim.mem b hb
    have hfne := sim_ne K hs hnd hsim hb ha₀ hba
    obtain ⟨P₂, x₂, k₂, y₂, S₂, c₂, h₂⟩ := TState.occ_exists hs hbs
    obtain ⟨x₂', k₂', y₂', c₂', h₂', hw₂⟩ := hsim.occ b hb P₂ x₂ k₂ y₂ S₂ c₂ h₂
    have hwrd : (s.step C a₀).word = (t.step C (f a₀)).word := by rw [w1, w2]
    rcases before_total _ ha₀s hbs (Ne.symm hba) with e | e
    ·
      have e' := before_transfer K hs hnd ht hndt e ha₀t hbt (Ne.symm hfne) h h₂ h' h₂'
      obtain ⟨P₃, x₃, c₃, h₃, -⟩ := occ_step_keep_right K hs hnd e h₂
      obtain ⟨P₄, x₄, c₄, h₄, -⟩ := occ_step_keep_right K ht hndt e' h₂'
      obtain ⟨eP, ex, ek, ey, eS, -⟩ := TState.occ_unique K.ax h₁ h₃
      subst eP ex ek ey eS
      obtain ⟨hM₃, hc₃, hfc₃, hkc₃⟩ := occAux_data _ _ _ h₃
      obtain ⟨hM₄, hc₄, hfc₄, hkc₄⟩ := occAux_data _ _ _ h₄
      have W := (TState.occ_word h₃).symm.trans (hwrd.trans (TState.occ_word h₄))
      obtain ⟨hPP, hww⟩ := same_end K.ax W hM₃ hM₄ hc₃ (RankCtx.fracPower_core hfc₃) hkc₃ hc₄
        (RankCtx.fracPower_core hfc₄) hkc₄
      subst hPP
      exact ⟨x₄, k₂', y₂', c₄, h₄, hww⟩
    ·
      have e' := before_transfer K hs hnd ht hndt e hbt ha₀t hfne h₂ h h₂' h'
      obtain ⟨y₃, S₃, c₃, h₃, -⟩ := occ_step_keep_left K hs hnd e h₂
      obtain ⟨y₄, S₄, c₄, h₄, -⟩ := occ_step_keep_left K ht hndt e' h₂'
      obtain ⟨eP, ex, ek, ey, eS, -⟩ := TState.occ_unique K.ax h₁ h₃
      subst eP ex ek ey eS
      obtain ⟨hM₃, hc₃, hfc₃, hkc₃⟩ := occAux_data _ _ _ h₃
      obtain ⟨hM₄, hc₄, hfc₄, hkc₄⟩ := occAux_data _ _ _ h₄
      have W := (TState.occ_word h₃).symm.trans (hwrd.trans (TState.occ_word h₄))
      obtain ⟨hww, hSS⟩ := same_start K.ax W hM₃ hM₄ hc₃ (RankCtx.fracPower_core hfc₃) hkc₃ hc₄
        (RankCtx.fracPower_core hfc₄) hkc₄
      subst hSS
      exact ⟨x₂', k₂', y₄, c₄, h₄, hww⟩

theorem labels_nodup_step [DecidableEq ι] (C : RankCtx α) {s : TState ι α} (h : s.labels.Nodup)
    (a : ι) : (s.step C a).labels.Nodup := by
  rw [TState.labels_step]
  exact h.erase a

theorem sim_run [DecidableEq ι] [DecidableEq κ] (K : Std C) {f : ι → κ} :
    ∀ (γ : List ι) (D : ι → Prop) (s : TState ι α) (t : TState κ α), s.InvG C →
      s.labels.Nodup → t.InvG C → t.labels.Nodup → Sim C s t D f → γ.Nodup → (∀ a ∈ γ, D a) →
      Sim C (s.run C γ) (t.run C (γ.map f)) (fun a => D a ∧ a ∉ γ) f := by
  intro γ
  induction γ with
  | nil =>
    intro D s t _ _ _ _ h _ _
    exact ⟨h.word, fun a ha => h.mem a ha.1, fun a ha => h.occ a ha.1⟩
  | cons a₀ γ ih =>
    intro D s t hs hnd ht hndt h hγ hD
    obtain ⟨ha₀γ, hγ'⟩ := List.nodup_cons.mp hγ
    have h1 := sim_step K hs hnd ht hndt h (hD a₀ (by simp))
    have h2 := ih (fun a => D a ∧ a ≠ a₀) (s.step C a₀) (t.step C (f a₀))
      (TState.invG_step K.ax K.S1 K.Sle K.τS a₀ s hs) (labels_nodup_step C hnd a₀)
      (TState.invG_step K.ax K.S1 K.Sle K.τS (f a₀) t ht) (labels_nodup_step C hndt (f a₀)) h1 hγ'
      (fun a ha => ⟨hD a (List.mem_cons_of_mem _ ha), fun e => ha₀γ (e ▸ ha)⟩)
    refine ⟨h2.word, fun a ha => h2.mem a ⟨⟨ha.1, fun e => ha.2 (by simp [e])⟩,
      fun e => ha.2 (List.mem_cons_of_mem _ e)⟩, fun a ha => h2.occ a ⟨⟨ha.1, fun e => ha.2
        (by simp [e])⟩, fun e => ha.2 (List.mem_cons_of_mem _ e)⟩⟩

theorem hat_same_start (hC : C.Axioms) {P x k y S y₂ S₂ b P₁ w₁ S₁ P₂ w₂ S₂' : List α}
    (hb : b ∈ C.Root) (hfb : FracPower b (x ++ k ++ y)) (hkb : (C.τ + 1) * b.length ≤ k.length)
    (hμ : (x ++ k ++ y).length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    (hμ₂ : (x ++ k ++ y₂).length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    (hh₁ : C.HatOcc P (x ++ k ++ y) S P₁ w₁ S₁) (hh₂ : C.HatOcc P (x ++ k ++ y₂) S₂ P₂ w₂ S₂') :
    P₁ = P₂ := by
  have hτ1 := hC.tau_pos hb
  have hbl := (hC.root_primitive b hb).length_pos
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ b.length
  have hTm : b.length ≤ C.τ * b.length := Nat.le_mul_of_pos_left _ hτ1
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁', ha, hv, T, hLh, -, hw, hMw⟩ := hh₁
  obtain ⟨aq, vq, Lq, G₁, G₂, G₃, vq', K₁, K₂, K₃, Rq', xq₁, wq₁, haq, hvq, Tq, hLq, -, hwq,
    hMq⟩ := hh₂
  rw [hw] at hMw
  rw [hwq] at hMq
  have hu : (x ++ k ++ y).length = x.length + k.length + y.length := by
    simp only [List.length_append]
  have huq : (x ++ k ++ y₂).length = x.length + k.length + y₂.length := by
    simp only [List.length_append]
  have hal : a.length = b.length :=
    hC.root_length_eq hb ha hfb (RankCtx.IsCompl.fracPower hv) (by omega)
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hc₀pos : 0 < (winv C.inv a).length := by
    rw [hc₀l, hal]
    exact hbl
  have haql : aq.length = b.length :=
    hC.root_length_eq hb haq (RankCtx.fracPower_core hfb)
      (RankCtx.fracPower_core (RankCtx.IsCompl.fracPower hvq)) hkb
  have haq_eq : aq = a := by
    obtain ⟨w₀, hw₀, -⟩ := hv
    obtain ⟨wq₀, hwq₀, -⟩ := hvq
    exact prefix_root_eq (p := x ++ k) (r := y ++ w₀) (r' := y₂ ++ wq₀)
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
    (show G₂ ++ vq' ++ (K₁ ++ winv C.inv (x ++ k ++ y₂)) =
        (List.replicate C.n (winv C.inv a)).flatten by
      rw [← hvq.append_winv, Tq.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hG₂) (by rw [hc₀l, hal]; omega)
  exact (hC.hat_anchor_left hc₀ T Tq hLh hv's hδ hMw hLq hvqs hδq hMq).1

theorem hat_same_end (hC : C.Axioms) {P x k y S P₂ x₂ b P₁ w₁ S₁ P₃ w₃ S₃ : List α}
    (hb : b ∈ C.Root) (hfb : FracPower b (x ++ k ++ y)) (hkb : (C.τ + 1) * b.length ≤ k.length)
    (hμ : (x ++ k ++ y).length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    (hμ₂ : (x₂ ++ k ++ y).length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    (hh₁ : C.HatOcc P (x ++ k ++ y) S P₁ w₁ S₁) (hh₂ : C.HatOcc P₂ (x₂ ++ k ++ y) S P₃ w₃ S₃) :
    S₁ = S₃ := by
  have hτ1 := hC.tau_pos hb
  have hbl := (hC.root_primitive b hb).length_pos
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ b.length
  have hTm : b.length ≤ C.τ * b.length := Nat.le_mul_of_pos_left _ hτ1
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁', ha, hv, T, -, hRh, hw, hMw⟩ := hh₁
  obtain ⟨aq, vq, Lq, G₁, G₂, G₃, vq', K₁, K₂, K₃, Rq', xq₁, wq₁, haq, hvq, Tq, -, hRq, hwq,
    hMq⟩ := hh₂
  rw [hw] at hMw
  rw [hwq] at hMq
  have hu : (x ++ k ++ y).length = x.length + k.length + y.length := by
    simp only [List.length_append]
  have huq : (x₂ ++ k ++ y).length = x₂.length + k.length + y.length := by
    simp only [List.length_append]
  have hal : a.length = b.length :=
    hC.root_length_eq hb ha hfb (RankCtx.IsCompl.fracPower hv) (by omega)
  have halpos : 0 < a.length := by
    rw [hal]
    exact hbl
  have haql : aq.length = b.length :=
    hC.root_length_eq hb haq (RankCtx.fracPower_core hfb)
      (RankCtx.fracPower_core (RankCtx.IsCompl.fracPower hvq)) hkb
  have haqpos : 0 < aq.length := by
    rw [haql]
    exact hbl
  obtain ⟨w₀, hw₀, hrp⟩ := hv.rotate_pow halpos
  obtain ⟨wq₀, hwq₀, hrpq⟩ := hvq.rotate_pow haqpos
  have hqq : aq.rotate (x₂ ++ k ++ y).length = a.rotate (x ++ k ++ y).length :=
    suffix_root_eq (p := k ++ y) (r := w₀ ++ x) (r' := wq₀ ++ x₂)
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
    exact ⟨winv C.inv (x₂ ++ k ++ y) ++ G₂ ++ vq', [], by simp [Tq.hv, List.append_assoc]⟩
  have hK₁ : K₁.length < C.S * c.length :=
    hC.runs Tq.side_E₁ hc ⟨C.n, iK₁⟩ ⟨[], [], by simp⟩
  have hcostq := hC.cost_remainder haq hvq Tq
  obtain ⟨hcsDq, hcsEq, hcsLq⟩ := hC.cost_sides haq hvq Tq
  have hlenq := hvq.length
  have hvlq := Tq.length_v
  rw [haql] at hcostq hlenq hcsDq hcsEq
  obtain ⟨ρq, δq, hvqs, hδq⟩ := pow_split_right (m₁ := C.S) (m₂ := C.τ + 1) hcpos
    (show (winv C.inv (x₂ ++ k ++ y) ++ G₂) ++ vq' ++ K₁ = (List.replicate C.n c).flatten by
      rw [← hrpq, Tq.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hK₁) (by rw [hcl]; omega)
  exact (hC.hat_anchor_right hc T Tq hRh hv's hδ hMw hRq hvqs hδq hMq).1

theorem hatOcc_core (hC : C.Axioms) {P u S P' w S' b : List α} (hb : b ∈ C.Root)
    (hfb : FracPower b u) (hub : (C.τ + 1) * b.length ≤ u.length)
    (hμ : u.length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    (hh : C.HatOcc P u S P' w S') :
    ∃ X K Y d, w = X ++ K ++ Y ∧ d ∈ C.Root ∧ FracPower d K ∧
      (C.τ + 1) * d.length ≤ K.length ∧ C.MaxOcc P' w S' := by
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, ha, hv, T, -, -, hw, hMw⟩ := hh
  have hal : a.length = b.length := hC.root_length_eq hb ha hfb (RankCtx.IsCompl.fracPower hv) hub
  have hcost := hC.cost_remainder ha hv T
  obtain ⟨hcsD, hcsE, hcsL⟩ := hC.cost_sides ha hv T
  have hlen := hv.length
  have hvl := T.length_v
  rw [hal] at hcost hlen hcsD hcsE
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have e1 : (2 * C.S + C.τ + 1) * b.length = 2 * (C.S * b.length) + (C.τ + 1) * b.length := by
    ring
  refine ⟨x₁, v', w₁, winv C.inv a, hw, hc₀, ⟨C.n, hv'v.trans hvb.isInfix⟩, ?_, hMw⟩
  rw [hc₀l, hal]
  omega

structure Half [DecidableEq ι] [DecidableEq κ] (C : RankCtx α) (s : TState ι α)
    (t : TState κ α) (u : ι) (g : κ) (D : ι → Prop) (f : ι → κ) : Prop where
  hs : s.InvG C
  hnd : s.labels.Nodup
  ht : t.InvG C
  hndt : t.labels.Nodup
  hu : u ∈ s.labels
  hg : g ∈ t.labels
  hDu : ∀ a, D a → a ≠ u
  hDg : ∀ a, D a → f a ≠ g
  sim1 : Sim C (s.step C u) t D f
  sim2 : Sim C s (t.step C g) D f
  ord : ∀ a, D a → (Before u a s.labels ↔ Before g (f a) t.labels)
  base : ∀ P x k y S c, s.Occ C u P x k y S c → ∀ P₁ w S₁, C.HatOcc P (x ++ k ++ y) S P₁ w S₁ →
    ∃ x' k' y' c', t.Occ C g P₁ x' k' y' S₁ c' ∧ w = x' ++ k' ++ y'
  bound : ∀ γ : List ι, γ.Nodup → u ∉ γ → ∀ P x k y S c, (s.run C γ).Occ C u P x k y S c →
    (x ++ k ++ y).length + (2 * C.S + C.τ + 1) * c.length ≤ C.n * c.length

theorem run_erase_of_not_mem [DecidableEq ι] (C : RankCtx α) {a : ι} :
    ∀ (γ : List ι) (s : TState ι α), a ∉ s.labels → s.run C γ = s.run C (γ.erase a) := by
  intro γ
  induction γ with
  | nil => intro s _; rfl
  | cons c γ ih =>
    intro s ha
    by_cases hca : c = a
    · subst hca
      rw [List.erase_cons_head, run_cons, TState.step_of_not_mem C c s ha]
    · rw [List.erase_cons_tail (by simpa using hca), run_cons, run_cons]
      apply ih
      rw [TState.labels_step]
      exact fun h => ha (List.mem_of_mem_erase h)

theorem Half.step_comm [DecidableEq ι] (K : Std C) {s : TState ι α} (hs : s.InvG C) {a b : ι}
    (hab : a ≠ b) : (s.step C a).step C b = (s.step C b).step C a :=
  TState.step_comm_of_invG K.ax K.S1 K.Sle K.τS hs hab

theorem Half.step [DecidableEq ι] [DecidableEq κ] (K : Std C) {s : TState ι α}
    {t : TState κ α} {u : ι} {g : κ} {D : ι → Prop} {f : ι → κ} (H : Half C s t u g D f)
    {a₀ : ι} (ha₀ : D a₀) :
    Half C (s.step C a₀) (t.step C (f a₀)) u g (fun a => D a ∧ a ≠ a₀) f := by
  have hau := H.hDu a₀ ha₀
  have hfg := H.hDg a₀ ha₀
  obtain ⟨ha₀s, -⟩ := H.sim2.mem a₀ ha₀
  obtain ⟨-, ha₀t⟩ := H.sim1.mem a₀ ha₀
  have hs₁ := TState.invG_step K.ax K.S1 K.Sle K.τS a₀ s H.hs
  have ht₁ := TState.invG_step K.ax K.S1 K.Sle K.τS (f a₀) t H.ht
  have hsu := TState.invG_step K.ax K.S1 K.Sle K.τS u s H.hs
  have htg := TState.invG_step K.ax K.S1 K.Sle K.τS g t H.ht
  have sim1' : Sim C ((s.step C a₀).step C u) (t.step C (f a₀)) (fun a => D a ∧ a ≠ a₀) f := by
    have h := sim_step K hsu (labels_nodup_step C H.hnd u) H.ht H.hndt H.sim1 ha₀
    rw [Half.step_comm K H.hs hau.symm] at h
    exact h
  have sim2' : Sim C (s.step C a₀) ((t.step C (f a₀)).step C g) (fun a => D a ∧ a ≠ a₀) f := by
    have h := sim_step K H.hs H.hnd htg (labels_nodup_step C H.hndt g) H.sim2 ha₀
    rw [Half.step_comm K H.ht hfg.symm] at h
    exact h
  refine ⟨hs₁, labels_nodup_step C H.hnd a₀, ht₁, labels_nodup_step C H.hndt (f a₀),
    TState.mem_labels_step C H.hu hau.symm, TState.mem_labels_step C H.hg hfg.symm,
    fun a ha => H.hDu a ha.1, fun a ha => H.hDg a ha.1, sim1', sim2', ?_, ?_, ?_⟩
  · rintro a ⟨ha, haa⟩
    rw [TState.labels_step, TState.labels_step, before_erase hau (Ne.symm haa),
      before_erase hfg (sim_ne K H.hs H.hnd H.sim2 ha₀ ha (Ne.symm haa))]
    exact H.ord a ha
  ·
    intro P₁ x₁ k₁ y₁ S₁ c₁ h₁ P' w S' hh
    obtain ⟨P, x, k, y, S, c, h⟩ := TState.occ_exists H.hs H.hu
    obtain ⟨hM, hc, hfc, hkc⟩ := occAux_data _ _ _ h
    have hb0 := H.bound [] (by simp) (by simp) P x k y S c h
    have hbud0 := TState.occ_budget K.ax H.hs h
    have ebud0 : (2 * C.S + C.τ + 2) * c.length =
        2 * (C.S * c.length) + C.τ * c.length + 2 * c.length := by ring
    have hτ1 := K.ax.tau_pos hc
    have hcl := (K.ax.root_primitive c hc).length_pos
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ c.length
    have hτc := tauS_mul K.τS c.length
    have hA : P ++ (x ++ k ++ y) ++ S ∈ C.Can := by
      rw [← TState.occ_word h]
      exact H.hs.1
    have hku : (C.τ + 1) * c.length ≤ (x ++ k ++ y).length := by
      simp only [List.length_append]
      omega
    obtain ⟨P₀, w₀, S₀, hh₀⟩ := K.ax.hatOcc_exists hA hM hc hfc hku (by omega)
    obtain ⟨xg, kg, yg, cg, hog, hw₀⟩ := H.base P x k y S c h P₀ w₀ S₀ hh₀
    have hb1 : ∀ P x k y S c, (s.step C a₀).Occ C u P x k y S c →
        (x ++ k ++ y).length + (2 * C.S + C.τ + 1) * c.length ≤ C.n * c.length :=
      fun P x k y S c h => H.bound [a₀] (by simp) (by simp [hau.symm]) P x k y S c h
    have hW : (t.step C (f a₀)).word = P' ++ w ++ S' := by
      obtain ⟨r, v, hr, hv, hcan⟩ := hh.word
      rw [← sim1'.word, TState.step_word_of_occ K.ax K.S1 K.Sle K.τS _ hs₁ h₁ hr hv, hcan]
    have hcl₁ : c₁.length = c.length := by
      rcases before_total _ H.hu ha₀s hau.symm with e | e
      · obtain ⟨y₂, S₂, c₂, h₂, hc₂⟩ := occ_step_keep_left K H.hs H.hnd e h
        obtain ⟨-, -, -, -, -, e6⟩ := TState.occ_unique K.ax h₂ h₁
        rw [e6, hc₂]
      · obtain ⟨P₂, x₂, c₂, h₂, hc₂⟩ := occ_step_keep_right K H.hs H.hnd e h
        obtain ⟨-, -, -, -, -, e6⟩ := TState.occ_unique K.ax h₂ h₁
        rw [e6, hc₂]
    obtain ⟨hM₁, hc₁', hfc₁, hkc₁⟩ := occAux_data _ _ _ h₁
    have hb₁ := hb1 P₁ x₁ k₁ y₁ S₁ c₁ h₁
    rw [hcl₁] at hb₁
    have hku₁ : (C.τ + 1) * c₁.length ≤ (x₁ ++ k₁ ++ y₁).length := by
      simp only [List.length_append]
      omega
    have e21 : (2 * C.S + C.τ + 1) * c.length = 2 * (C.S * c.length) + C.τ * c.length +
        c.length := by ring
    obtain ⟨X, Kw, Y, d, hwXY, hd, hfd, hKd, hMw⟩ := hatOcc_core K.ax hc₁' hfc₁ hku₁
      (by rw [hcl₁]; omega) hh
    rcases before_total _ H.hu ha₀s hau.symm with e | e
    ·
      have e' : Before g (f a₀) t.labels := (H.ord a₀ ha₀).mp e
      obtain ⟨y₂, S₂, c₂, h₂, -⟩ := occ_step_keep_left K H.hs H.hnd e h
      obtain ⟨eP, ex, ek, ey, eS, -⟩ := TState.occ_unique K.ax h₁ h₂
      subst eP ex ek ey eS
      have hPP : P₀ = P' := hat_same_start K.ax hc hfc hkc hb0 hb₁ hh₀ hh
      subst hPP
      obtain ⟨yg', Sg', cg', hog', -⟩ := occ_step_keep_left K H.ht H.hndt e' hog
      obtain ⟨hMg, hcg, hfcg, hkcg⟩ := occAux_data _ _ _ hog'
      have W := (TState.occ_word hog').symm.trans hW
      rw [hwXY] at W hMw
      obtain ⟨hww, hSS⟩ := same_start K.ax W hMg hMw hcg (RankCtx.fracPower_core hfcg) hkcg hd hfd
        hKd
      subst hSS
      exact ⟨xg, kg, yg', cg', hog', by rw [hwXY, hww]⟩
    ·
      have e' : Before (f a₀) g t.labels := by
        rcases before_total _ H.hg ha₀t hfg.symm with e2 | e2
        · exact absurd ((H.ord a₀ ha₀).mpr e2) (fun h3 => before_asymm _ H.hnd h3 e)
        · exact e2
      obtain ⟨P₂, x₂, c₂, h₂, -⟩ := occ_step_keep_right K H.hs H.hnd e h
      obtain ⟨eP, ex, ek, ey, eS, -⟩ := TState.occ_unique K.ax h₁ h₂
      subst eP ex ek ey eS
      have hSS : S₀ = S' := hat_same_end K.ax hc hfc hkc hb0 hb₁ hh₀ hh
      subst hSS
      obtain ⟨Pg', xg', cg', hog', -⟩ := occ_step_keep_right K H.ht H.hndt e' hog
      obtain ⟨hMg, hcg, hfcg, hkcg⟩ := occAux_data _ _ _ hog'
      have W := (TState.occ_word hog').symm.trans hW
      rw [hwXY] at W hMw
      obtain ⟨hPP, hww⟩ := same_end K.ax W hMg hMw hcg (RankCtx.fracPower_core hfcg) hkcg hd hfd
        hKd
      subst hPP
      exact ⟨xg', kg, yg, cg', hog', by rw [hwXY, hww]⟩
  · intro γ hγ huγ P x k y S c h
    have hna : a₀ ∉ (s.step C a₀).labels := by
      rw [TState.labels_step]
      exact not_mem_erase_self H.hnd a₀
    rw [run_erase_of_not_mem C γ (s.step C a₀) hna] at h
    exact H.bound (a₀ :: γ.erase a₀)
      (List.nodup_cons.mpr ⟨not_mem_erase_self hγ a₀, hγ.erase a₀⟩)
      (by
        simp only [List.mem_cons, not_or]
        exact ⟨hau.symm, fun hm => huγ (List.mem_of_mem_erase hm)⟩) P x k y S c h

theorem Half.mono [DecidableEq ι] [DecidableEq κ] {s : TState ι α} {t : TState κ α} {u : ι}
    {g : κ} {D D' : ι → Prop} {f : ι → κ} (H : Half C s t u g D f) (hD : ∀ a, D' a → D a) :
    Half C s t u g D' f :=
  ⟨H.hs, H.hnd, H.ht, H.hndt, H.hu, H.hg, fun a ha => H.hDu a (hD a ha),
    fun a ha => H.hDg a (hD a ha),
    ⟨H.sim1.word, fun a ha => H.sim1.mem a (hD a ha), fun a ha => H.sim1.occ a (hD a ha)⟩,
    ⟨H.sim2.word, fun a ha => H.sim2.mem a (hD a ha), fun a ha => H.sim2.occ a (hD a ha)⟩,
    fun a ha => H.ord a (hD a ha), H.base, H.bound⟩

theorem Half.run [DecidableEq ι] [DecidableEq κ] (K : Std C) {u : ι} {g : κ} {f : ι → κ} :
    ∀ (γ : List ι) (D : ι → Prop) (s : TState ι α) (t : TState κ α), Half C s t u g D f →
      γ.Nodup → (∀ a ∈ γ, D a) →
      Half C (s.run C γ) (t.run C (γ.map f)) u g (fun a => D a ∧ a ∉ γ) f := by
  intro γ
  induction γ with
  | nil =>
    intro D s t H _ _
    exact H.mono (fun a ha => ha.1)
  | cons a₀ γ ih =>
    intro D s t H hγ hD
    obtain ⟨ha₀γ, hγ'⟩ := List.nodup_cons.mp hγ
    have H1 := H.step K (hD a₀ (by simp))
    have H2 := ih (fun a => D a ∧ a ≠ a₀) _ _ H1 hγ'
      (fun a ha => ⟨hD a (List.mem_cons_of_mem _ ha), fun e => ha₀γ (e ▸ ha)⟩)
    exact H2.mono (fun a ha => ⟨⟨ha.1, fun e => ha.2 (by simp [e])⟩,
      fun e => ha.2 (List.mem_cons_of_mem _ e)⟩)

theorem exists_succ_of_before [DecidableEq ι] {u a : ι} :
    ∀ l : List ι, Before u a l → ∃ q, succOf u l = some q := by
  intro l
  induction l with
  | nil => intro h; simp [Before] at h
  | cons c l ih =>
    intro h
    by_cases hcu : c = u
    · subst hcu
      rw [before_cons_self] at h
      cases l with
      | nil => simp at h
      | cons d l => exact ⟨d, by rw [succOf_cons_self]; rfl⟩
    · rw [before_cons_ne hcu] at h
      obtain ⟨q, hq⟩ := ih h
      exact ⟨q, by rw [succOf_cons_ne hcu]; exact hq⟩

theorem exists_pred_of_before [DecidableEq ι] {a u : ι} :
    ∀ l : List ι, l.Nodup → Before a u l → ∃ p, succOf p l = some u ∧ (a = p ∨ Before a p l) := by
  intro l
  induction l generalizing a with
  | nil => intro _ h; simp [Before] at h
  | cons c l ih =>
    intro hnd h
    obtain ⟨hcl, hl⟩ := List.nodup_cons.mp hnd
    by_cases hca : c = a
    · subst hca
      rw [before_cons_self] at h
      cases l with
      | nil => simp at h
      | cons d l =>
        by_cases hdu : d = u
        · subst hdu
          exact ⟨c, by rw [succOf_cons_self]; rfl, Or.inl rfl⟩
        · have hu' : u ∈ l := by
            rcases List.mem_cons.mp h with e | e
            · exact absurd e.symm hdu
            · exact e
          have hdb : Before d u (d :: l) := by rw [before_cons_self]; exact hu'
          obtain ⟨p, hp, -⟩ := ih hl hdb
          have hpl : p ∈ d :: l := succOf_mem_self _ hp
          have hcp : c ≠ p := fun e => hcl (e ▸ hpl)
          exact ⟨p, by rw [succOf_cons_ne hcp]; exact hp, Or.inr (by rw [before_cons_self]; exact hpl)⟩
    · rw [before_cons_ne hca] at h
      obtain ⟨p, hp, hap⟩ := ih hl h
      have hpl : p ∈ l := succOf_mem_self _ hp
      have hcp : c ≠ p := fun e => hcl (e ▸ hpl)
      refine ⟨p, by rw [succOf_cons_ne hcp]; exact hp, ?_⟩
      rcases hap with e | e
      · exact Or.inl e
      · exact Or.inr (by rw [before_cons_ne hca]; exact e)

theorem before_of_lt {a b : ℕ} :
    ∀ l : List ℕ, l.Pairwise (· < ·) → a ∈ l → b ∈ l → a < b → Before a b l := by
  intro l
  induction l with
  | nil => intro _ ha; simp at ha
  | cons c l ih =>
    intro hs ha hb hab
    rw [List.pairwise_cons] at hs
    by_cases hca : c = a
    · subst hca
      rw [before_cons_self]
      rcases List.mem_cons.mp hb with e | e
      · omega
      · exact e
    · rw [before_cons_ne hca]
      have ha' : a ∈ l := by
        rcases List.mem_cons.mp ha with e | e
        · exact absurd e.symm hca
        · exact e
      have hb' : b ∈ l := by
        rcases List.mem_cons.mp hb with e | e
        · exfalso
          have := hs.1 a ha'
          omega
        · exact e
      exact ih hs.2 ha' hb' hab

theorem lt_of_before {a b : ℕ} (l : List ℕ) (hs : l.Pairwise (· < ·)) (h : Before a b l) :
    a < b := by
  have hnd : l.Nodup := hs.imp (fun h => Nat.ne_of_lt h)
  obtain ⟨ha, hb⟩ := before_mem _ h
  have hne := before_ne _ hnd h
  rcases Nat.lt_or_gt_of_ne hne with e | e
  · exact e
  · exact absurd (before_of_lt l hs hb ha e) (fun h' => before_asymm _ hnd h h')

theorem hat_before_succ [DecidableEq ι] (K : Std C) {s : TState ι α} (hs : s.InvG C)
    (hnd : s.labels.Nodup) {u q : ι} (huq : succOf u s.labels = some q)
    {P x k y S b a v : List α} (h : s.Occ C u P x k y S b) (ha : a ∈ C.Root)
    (hv : C.IsCompl a (x ++ k ++ y) v) (h1 : C.τ * a.length ≤ (x ++ k ++ y).length)
    (h2 : (x ++ k ++ y).length < C.n * a.length)
    {L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α} (T : C.Type2 P S v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {Pg x₁ : List α} (hLh : L' ++ D₃ = Pg ++ x₁)
    {Pq xq kq yq Sq bq : List α} (hq : (s.step C u).Occ C q Pq xq kq yq Sq bq) :
    Pg.length < Pq.length := by
  have hA : P ++ (x ++ k ++ y) ++ S ∈ C.Can := by
    rw [← TState.occ_word h]
    exact hs.1
  obtain ⟨hM, -, -, -⟩ := occAux_data _ _ _ h
  have hqs : q ∈ s.labels := succOf_mem _ huq
  obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, h₂⟩ := TState.occ_exists hs hqs
  have hs' := hs
  obtain ⟨-, yp, cl, hi⟩ := hs'
  obtain ⟨N₁, N₂, hsN₁, -, hS, hPx₂, -, -⟩ := occAux_adj K.ax s.tail [] s.head yp cl hi hnd huq h h₂
  obtain ⟨hM₂, hb₂, hfb₂, hkb₂⟩ := occAux_data _ _ _ h₂
  obtain ⟨Mr, -, -, hR', P', x', hB, hMn, -, -, hcase⟩ :=
    K.ax.update_right ha hA hM hv h1 h2 T hv' hS hsN₁ hM₂ hPx₂ hb₂ hfb₂ hkb₂ K.Sle
  have huq' : Before u q s.labels := before_of_succOf _ huq
  obtain ⟨P'', x'', c'', h'', -⟩ := occ_step_keep_right K hs hnd huq' h₂
  obtain ⟨eP, ex, ek, ey, eS, -⟩ := TState.occ_unique K.ax hq h''
  subst eP ex ek ey eS
  have hw := TState.step_word_of_occ K.ax K.S1 K.Sle K.τS s hs h ha hv
  have W : Pq ++ (xq ++ kq ++ yq) ++ Sq = P' ++ (x' ++ kq ++ yq) ++ Sq := by
    rw [← TState.occ_word hq, hw, T.hres, hR']
    have e : L' ++ D₃ ++ v' ++ E₃ ++ (Mr ++ (kq ++ yq ++ Sq)) =
        ((L' ++ D₃ ++ v' ++ E₃) ++ Mr) ++ (kq ++ yq ++ Sq) := by simp [List.append_assoc]
    rw [e, hB]
    simp [List.append_assoc]
  obtain ⟨hMq, hcq, hfcq, hkcq⟩ := occAux_data _ _ _ hq
  obtain ⟨hPP, -⟩ := same_end K.ax W hMq hMn hcq (RankCtx.fracPower_core hfcq) hkcq hb₂
    (RankCtx.fracPower_core hfb₂) hkb₂
  subst hPP
  have hv'ne : 0 < v'.length := List.length_pos_iff.mpr T.hne
  have l1 := congrArg List.length hLh
  have l2 := congrArg List.length hB
  simp only [List.length_append] at l1 l2
  rcases hcase with ⟨Bb, hBb, hMr⟩ | ⟨Y, hx', hcase2⟩
  · have l3 := congrArg List.length hMr
    have hBl : 0 < Bb.length := List.length_pos_iff.mpr hBb
    simp only [List.length_append] at l3
    omega
  · have l3 := congrArg List.length hx'
    simp only [List.length_append] at l3
    rcases hcase2 with ⟨as, hE⟩ | ⟨cs, bs, hY, hv'', hcs⟩
    · have l4 := congrArg List.length hE
      simp only [List.length_append] at l4
      omega
    · have l4 := congrArg List.length hY
      have l5 := congrArg List.length hv''
      have hcl : 0 < cs.length := List.length_pos_iff.mpr hcs
      simp only [List.length_append] at l4 l5
      omega

theorem hat_after_pred [DecidableEq ι] (K : Std C) {s : TState ι α} (hs : s.InvG C)
    (hnd : s.labels.Nodup) {p u : ι} (hpu : succOf p s.labels = some u)
    {P x k y S b a v : List α} (h : s.Occ C u P x k y S b) (ha : a ∈ C.Root)
    (hv : C.IsCompl a (x ++ k ++ y) v) (h1 : C.τ * a.length ≤ (x ++ k ++ y).length)
    (h2 : (x ++ k ++ y).length < C.n * a.length)
    {L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α} (T : C.Type2 P S v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {Pg x₁ w₁ Sg : List α}
    (hLh : L' ++ D₃ = Pg ++ x₁) (hRh : E₃ ++ R' = w₁ ++ Sg)
    (hMg : C.MaxOcc Pg (x₁ ++ v' ++ w₁) Sg)
    {Pp xp kp yp Sp bp : List α} (hp : (s.step C u).Occ C p Pp xp kp yp Sp bp) :
    Pp.length < Pg.length := by
  have hA : P ++ (x ++ k ++ y) ++ S ∈ C.Can := by
    rw [← TState.occ_word h]
    exact hs.1
  obtain ⟨hM, -, -, -⟩ := occAux_data _ _ _ h
  have hps : p ∈ s.labels := succOf_mem_self _ hpu
  obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, h₂⟩ := TState.occ_exists hs hps
  have hs' := hs
  obtain ⟨-, yp', cl, hi⟩ := hs'
  obtain ⟨N₁, N₂, -, hsN₂, -, -, hPe, hyS⟩ := occAux_adj K.ax s.tail [] s.head yp' cl hi hnd hpu h₂ h
  obtain ⟨hM₂, hb₂, hfb₂, hkb₂⟩ := occAux_data _ _ _ h₂
  obtain ⟨Ml, -, -, hL', y', S', hB, hMn, -, -, hcase⟩ :=
    K.ax.update_left ha hA hM hv h1 h2 T hv' hPe hsN₂ hM₂ hyS hb₂ hfb₂ hkb₂ K.Sle
  have hpu' : Before p u s.labels := before_of_succOf _ hpu
  obtain ⟨y'', S'', c'', h'', -⟩ := occ_step_keep_left K hs hnd hpu' h₂
  obtain ⟨eP, ex, ek, ey, eS, -⟩ := TState.occ_unique K.ax hp h''
  subst eP ex ek ey eS
  have hw := TState.step_word_of_occ K.ax K.S1 K.Sle K.τS s hs h ha hv
  have hBw : (s.step C u).word = L' ++ D₃ ++ v' ++ E₃ ++ R' := by rw [hw, T.hres]
  have W : Pp ++ (xp ++ kp ++ yp) ++ Sp = Pp ++ (xp ++ kp ++ y') ++ S' := by
    rw [← TState.occ_word hp, hBw, hL']
    have e : (Pp ++ xp ++ kp) ++ Ml ++ D₃ ++ v' ++ E₃ ++ R' =
        (Pp ++ xp ++ kp) ++ (Ml ++ (D₃ ++ v' ++ E₃ ++ R')) := by simp [List.append_assoc]
    rw [e, hB]
    simp [List.append_assoc]
  obtain ⟨hMp, hcp, hfcp, hkcp⟩ := occAux_data _ _ _ hp
  obtain ⟨hww, hSS⟩ := same_start K.ax W hMp hMn hcp (RankCtx.fracPower_core hfcp) hkcp hb₂
    (RankCtx.fracPower_core hfb₂) hkb₂
  have hyy : yp = y' := List.append_cancel_left hww
  subst hyy hSS
  have Wg : Pp ++ (xp ++ kp ++ yp) ++ Sp = Pg ++ (x₁ ++ v' ++ w₁) ++ Sg := by
    rw [← TState.occ_word hp, hBw]
    have e : L' ++ D₃ ++ v' ++ E₃ ++ R' = (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
      simp [List.append_assoc]
    rw [e, hLh, hRh]
    simp [List.append_assoc]
  apply maxOcc_start_lt_of_end_lt Wg hMp hMg
  have l1 := congrArg List.length hLh
  have l2 := congrArg List.length hL'
  simp only [List.length_append] at l1 l2 ⊢
  have hv'ne : 0 < v'.length := List.length_pos_iff.mpr T.hne
  rcases hcase with ⟨Bb, hBb, hMl⟩ | ⟨Y, hy', hcase2⟩
  · have l3 := congrArg List.length hMl
    have hBl : 0 < Bb.length := List.length_pos_iff.mpr hBb
    simp only [List.length_append] at l3
    omega
  · have l3 := congrArg List.length hy'
    simp only [List.length_append] at l3
    rcases hcase2 with ⟨bs, hD⟩ | ⟨as, ds, hY, hv'', hds⟩
    · have l4 := congrArg List.length hD
      simp only [List.length_append] at l4
      omega
    · have l4 := congrArg List.length hY
      have l5 := congrArg List.length hv''
      have hdl : 0 < ds.length := List.length_pos_iff.mpr hds
      simp only [List.length_append] at l4 l5
      omega

end TC

end BurnsideOdd
