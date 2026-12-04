import BurnsideOdd.RankR

namespace BurnsideOdd

namespace RankR

variable {m n τ k : ℕ}

section Sym

variable {ι ι' α : Type*} [DecidableEq ι] [DecidableEq ι']

set_option linter.unusedSectionVars false

theorem sys_absWin_rev (Y : SideSys ι α) (lam m : ℕ → ℕ) (tie : ι → Bool) (β : List ι) (a : ι)
    (x : Bool) : Y.rev.AbsWin lam m tie β a x ↔ Y.AbsWin lam m tie β a x := by
  have e : Y.rev.shift β = (Y.shift β).rev := rfl
  unfold SideSys.AbsWin
  rw [e, SideSys.winsU_rev, SideSys.winsV_rev]

theorem sys_canCfg_rev (Y : SideSys ι α) (lam m : ℕ → ℕ) (tie : ι → Bool) :
    Y.rev.canCfg lam m tie = (Y.canCfg lam m tie).reverse := by
  unfold SideSys.canCfg
  rw [← List.filter_reverse]
  apply List.filter_congr
  intro a _
  rw [decide_eq_decide]
  exact sys_absWin_rev Y lam m tie [] a true

structure SysIso (Y : SideSys ι α) (Y' : SideSys ι' α) (φ : ι → ι') (φ' : ι' → ι)
    (ψ ψ' : List α → List α) : Prop where
  labels : Y'.labels = Y.labels.map φ
  left : ∀ a ∈ Y.labels, φ' (φ a) = a
  ψl : ∀ z, ψ' (ψ z) = z
  ψr : ∀ z, ψ (ψ' z) = z
  len : ∀ z, (ψ z).length = z.length
  side : ∀ γ : List ι, (∀ c ∈ γ, c ∈ Y.labels) → ∀ a ∈ Y.labels, ∀ (z' : List α) (B : ℕ),
    Y'.Side (γ.map φ) (φ a) z' B ↔ ∃ z, Y.Side γ a z B ∧ z' = ψ z

theorem toggle_sub' {L l : List ι} (hl : ∀ c ∈ l, c ∈ L) {a : ι} (ha : a ∈ L) :
    ∀ c ∈ toggle a l, c ∈ L := by
  intro c hc
  unfold toggle at hc
  split_ifs at hc with h
  · exact hl c (List.mem_of_mem_erase hc)
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact ha
    · exact hl c hc

namespace SysIso

variable {Y : SideSys ι α} {Y' : SideSys ι' α} {φ : ι → ι'} {φ' : ι' → ι}
  {ψ ψ' : List α → List α}

theorem inj (I : SysIso Y Y' φ φ' ψ ψ') {a b : ι} (ha : a ∈ Y.labels) (hb : b ∈ Y.labels)
    (h : φ a = φ b) : a = b := by
  rw [← I.left a ha, h, I.left b hb]

theorem mem_labels (I : SysIso Y Y' φ φ' ψ ψ') {a : ι} (ha : a ∈ Y.labels) :
    φ a ∈ Y'.labels := by
  rw [I.labels]
  exact List.mem_map_of_mem ha

theorem right (I : SysIso Y Y' φ φ' ψ ψ') {a' : ι'} (ha : a' ∈ Y'.labels) :
    φ' a' ∈ Y.labels ∧ φ (φ' a') = a' := by
  rw [I.labels] at ha
  obtain ⟨a, h, rfl⟩ := List.mem_map.mp ha
  rw [I.left a h]
  exact ⟨h, rfl⟩

theorem map_left (I : SysIso Y Y' φ φ' ψ ψ') : (Y.labels.map φ).map φ' = Y.labels := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id Y.labels]
  exact List.map_congr_left (fun a ha => I.left a ha)

theorem mem_map (I : SysIso Y Y' φ φ' ψ ψ') {l : List ι} (hl : ∀ c ∈ l, c ∈ Y.labels) {a : ι}
    (ha : a ∈ Y.labels) : φ a ∈ l.map φ ↔ a ∈ l := by
  constructor
  · intro h
    obtain ⟨b, hb, e⟩ := List.mem_map.mp h
    rw [← I.inj (hl b hb) ha e]
    exact hb
  · exact List.mem_map_of_mem

theorem nodup_map (I : SysIso Y Y' φ φ' ψ ψ') {l : List ι} (hl : ∀ c ∈ l, c ∈ Y.labels) :
    (l.map φ).Nodup ↔ l.Nodup :=
  ⟨List.Nodup.of_map φ, List.Nodup.map_on (fun x hx y hy e => I.inj (hl x hx) (hl y hy) e)⟩

theorem sub_map (I : SysIso Y Y' φ φ' ψ ψ') {l : List ι} (hl : ∀ c ∈ l, c ∈ Y.labels) :
    ∀ c ∈ l.map φ, c ∈ Y'.labels := by
  intro c hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
  exact I.mem_labels (hl b hb)

theorem pull (I : SysIso Y Y' φ φ' ψ ψ') {l' : List ι'} (hl : ∀ c ∈ l', c ∈ Y'.labels) :
    (∀ c ∈ l'.map φ', c ∈ Y.labels) ∧ l' = (l'.map φ').map φ := by
  constructor
  · intro c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact (I.right (hl c' hc')).1
  · rw [List.map_map]
    conv_lhs => rw [← List.map_id l']
    exact List.map_congr_left (fun c hc => (I.right (hl c hc)).2.symm)

theorem erase_map (I : SysIso Y Y' φ φ' ψ ψ') {l : List ι} (hl : ∀ c ∈ l, c ∈ Y.labels) {a : ι}
    (ha : a ∈ Y.labels) : (l.map φ).erase (φ a) = (l.erase a).map φ := by
  induction l with
  | nil => simp
  | cons b t ih =>
    have hb := hl b (by simp)
    have ht : ∀ c ∈ t, c ∈ Y.labels := fun c hc => hl c (by simp [hc])
    by_cases e : b = a
    · subst e
      simp
    · have e' : φ b ≠ φ a := fun h => e (I.inj hb ha h)
      simp only [List.map_cons, List.erase_cons, beq_iff_eq, e, e', ite_false, ih ht]

theorem toggle_map (I : SysIso Y Y' φ φ' ψ ψ') {l : List ι} (hl : ∀ c ∈ l, c ∈ Y.labels) {a : ι}
    (ha : a ∈ Y.labels) : toggle (φ a) (l.map φ) = (toggle a l).map φ := by
  unfold toggle
  by_cases h : a ∈ l
  · rw [if_pos ((I.mem_map hl ha).mpr h), if_pos h, I.erase_map hl ha]
  · rw [if_neg (fun h' => h ((I.mem_map hl ha).mp h')), if_neg h, List.map_cons]

theorem succOf_map (I : SysIso Y Y' φ φ' ψ ψ') {l : List ι} (hl : ∀ c ∈ l, c ∈ Y.labels) {a : ι}
    (ha : a ∈ Y.labels) : succOf (φ a) (l.map φ) = (succOf a l).map φ := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    have hb := hl b (by simp)
    have ht : ∀ c ∈ t, c ∈ Y.labels := fun c hc => hl c (by simp [hc])
    simp only [List.map_cons, succOf]
    by_cases e : b = a
    · subst e
      simp [List.head?_map]
    · have e' : φ b ≠ φ a := fun h => e (I.inj hb ha h)
      rw [if_neg e', if_neg e, ih ht]

theorem side_of (I : SysIso Y Y' φ φ' ψ ψ') {γ : List ι} (hγ : ∀ c ∈ γ, c ∈ Y.labels) {a : ι}
    (ha : a ∈ Y.labels) {z : List α} {B : ℕ} (h : Y.Side γ a z B) :
    Y'.Side (γ.map φ) (φ a) (ψ z) B :=
  (I.side γ hγ a ha (ψ z) B).mpr ⟨z, h, rfl⟩

theorem symm (I : SysIso Y Y' φ φ' ψ ψ') : SysIso Y' Y φ' φ ψ' ψ where
  labels := by rw [I.labels, I.map_left]
  left := fun a' ha' => (I.right ha').2
  ψl := I.ψr
  ψr := I.ψl
  len := fun z => by
    have := I.len (ψ' z)
    rw [I.ψr] at this
    exact this.symm
  side := by
    intro γ' hγ' a' ha' z B
    obtain ⟨hγ, eγ⟩ := I.pull hγ'
    obtain ⟨ha, ea⟩ := I.right ha'
    constructor
    · intro hs
      refine ⟨ψ z, ?_, (I.ψl z).symm⟩
      have := I.side_of hγ ha hs
      rwa [← eγ, ea] at this
    · rintro ⟨z', hs, rfl⟩
      have hs' : Y'.Side ((γ'.map φ').map φ) (φ (φ' a')) z' B := by rw [← eγ, ea]; exact hs
      obtain ⟨z₀, h0, e⟩ := (I.side _ hγ _ ha z' B).mp hs'
      rw [e, I.ψl]
      exact h0

theorem rev (I : SysIso Y Y' φ φ' ψ ψ') : SysIso Y.rev Y'.rev φ φ' ψ ψ' where
  labels := by
    show Y'.labels.reverse = Y.labels.reverse.map φ
    rw [I.labels, List.map_reverse]
  left := fun a ha => I.left a (List.mem_reverse.mp ha)
  ψl := I.ψl
  ψr := I.ψr
  len := I.len
  side := fun γ hγ a ha =>
    I.side γ (fun c hc => List.mem_reverse.mp (hγ c hc)) a (List.mem_reverse.mp ha)

theorem essNonIso (I : SysIso Y Y' φ φ' ψ ψ') {a₀ a₁ : ι} (h0 : a₀ ∈ Y.labels)
    (h1 : a₁ ∈ Y.labels) (h : Y.EssNonIso a₀ a₁) : Y'.EssNonIso (φ a₀) (φ a₁) := by
  obtain ⟨ρ, nρ, hρ, hc⟩ := h
  have hρL : ∀ c ∈ ρ, c ∈ Y.labels := fun c hc => by
    rcases hρ c hc with rfl | rfl
    · exact h0
    · exact h1
  refine ⟨ρ.map φ, (I.nodup_map hρL).mpr nρ, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    rcases hρ c hc with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have hne : ∀ z z' : List α, z ≠ z' → ψ z ≠ ψ z' := fun z z' hn e =>
      hn (by rw [← I.ψl z, e, I.ψl])
    rcases hc with ⟨z, z', B, B', s1, s2, ne⟩ | ⟨z, z', B, B', s1, s2, ne⟩
    · refine Or.inl ⟨ψ z, ψ z', B, B', I.side_of hρL h1 s1, ?_, hne z z' ne⟩
      rw [I.toggle_map hρL h0]
      exact I.side_of (toggle_sub' hρL h0) h1 s2
    · refine Or.inr ⟨ψ z, ψ z', B, B', I.side_of hρL h0 s1, ?_, hne z z' ne⟩
      rw [I.toggle_map hρL h1]
      exact I.side_of (toggle_sub' hρL h1) h0 s2

theorem cand (I : SysIso Y Y' φ φ' ψ ψ') {lam m : ℕ → ℕ} {kind : Bool} {seq σ : List ι}
    (h : Y.Cand lam m kind seq σ) : Y'.Cand lam m kind (seq.map φ) (σ.map φ) := by
  have hseq : ∀ c ∈ seq, c ∈ Y.labels := fun c hc => h.common.consecutive.subset hc
  have hσ : ∀ c ∈ σ, c ∈ Y.labels := fun c hc => hseq c (h.common.sub c hc)
  have hget : ∀ (i : ℕ) (a' : ι'), (seq.map φ)[i]? = some a' → ∃ a, seq[i]? = some a ∧ a' = φ a := by
    intro i a' e
    rw [List.getElem?_map] at e
    cases h' : seq[i]? with
    | none => rw [h'] at e; simp at e
    | some a =>
      rw [h'] at e
      simp only [Option.map_some, Option.some.injEq] at e
      exact ⟨a, rfl, e.symm⟩
  have hmg : ∀ (i : ℕ) (a : ι), seq[i]? = some a → a ∈ Y.labels :=
    fun i a e => hseq a (List.mem_of_getElem? e)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [I.labels]
    exact h.common.consecutive.map φ
  · rw [List.length_map]
    exact h.common.two
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact List.mem_map_of_mem (h.common.sub b hb)
  · exact (I.nodup_map hσ).mpr h.common.nodup
  · intro a₀' a₁' e0 e1
    obtain ⟨a₀, e0', rfl⟩ := hget 0 a₀' e0
    obtain ⟨a₁, e1', rfl⟩ := hget 1 a₁' e1
    exact I.essNonIso (hmg _ _ e0') (hmg _ _ e1') (h.common.c1 a₀ a₁ e0' e1')
  · intro a₀' a₁' e0 e1
    obtain ⟨a₀, e0', rfl⟩ := hget 0 a₀' e0
    obtain ⟨a₁, e1', rfl⟩ := hget 1 a₁' e1
    have h0 := hmg _ _ e0'
    have h1 := hmg _ _ e1'
    obtain ⟨z, z', B, B', s1, s2, l1, l2⟩ := h.common.c3 a₀ a₁ e0' e1'
    refine ⟨ψ z, ψ z', B, B', I.side_of hσ h1 s1, ?_, by rw [I.len, I.len]; exact l1, ?_⟩
    · rw [I.toggle_map hσ h0]
      exact I.side_of (toggle_sub' hσ h0) h1 s2
    · rw [I.len, I.len]
      intro e hm
      exact l2 e ((I.mem_map hσ h0).mp hm)
  · intro p a' b' hp e1 e2
    obtain ⟨a, e1', rfl⟩ := hget p a' e1
    obtain ⟨b, e2', rfl⟩ := hget (p - 1) b' e2
    obtain ⟨z, B, s, l⟩ := h.common.c4 p a b hp e1' e2'
    refine ⟨ψ z, B, ?_, by rw [I.len]; exact l⟩
    rw [I.toggle_map hσ (hmg _ _ e1')]
    exact I.side_of (toggle_sub' hσ (hmg _ _ e1')) (hmg _ _ e2') s
  · intro p a' hp1 hp2 e
    rw [List.length_map] at hp2
    obtain ⟨a, e', rfl⟩ := hget p a' e
    obtain ⟨z, B, s, l⟩ := h.c2 p a hp1 hp2 e'
    exact ⟨ψ z, B, I.side_of hσ (hmg _ _ e') s, by rw [I.len]; exact l⟩
  · intro a' e
    rw [List.getLast?_map] at e
    cases h' : seq.getLast? with
    | none => rw [h'] at e; simp at e
    | some a =>
      rw [h'] at e
      simp only [Option.map_some, Option.some.injEq] at e
      subst e
      obtain ⟨z, B, s, l⟩ := h.last a h'
      exact ⟨ψ z, B, I.side_of hσ (hseq a (List.mem_of_getLast? h')) s,
        by rw [I.len, List.length_map]; exact l⟩
  · intro a' ℓ' e hr
    rw [List.getLast?_map] at e
    cases h' : seq.getLast? with
    | none => rw [h'] at e; simp at e
    | some a =>
      rw [h'] at e
      simp only [Option.map_some, Option.some.injEq] at e
      subst e
      have ha := hseq a (List.mem_of_getLast? h')
      obtain ⟨l₁, l₂, l₃, er⟩ := hr
      have hℓ : ℓ' ∈ Y'.labels := by rw [er]; simp
      obtain ⟨hℓL, eℓ⟩ := I.right hℓ
      have hr' : RightOf Y.labels a (φ' ℓ') := by
        refine ⟨l₁.map φ', l₂.map φ', l₃.map φ', ?_⟩
        rw [← I.map_left, ← I.labels, er]
        simp [I.left a ha]
      obtain ⟨z, B, s, l⟩ := h.c5 a (φ' ℓ') h' hr'
      have hs : ∀ c ∈ φ' ℓ' :: σ, c ∈ Y.labels := by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hℓL
        · exact hσ c hc
      have := I.side_of hs ha s
      rw [List.map_cons, eℓ] at this
      exact ⟨ψ z, B, this, by rw [I.len, List.length_map]; exact l⟩

theorem hasSeq (I : SysIso Y Y' φ φ' ψ ψ') {lam m : ℕ → ℕ} {kind : Bool} {a q : ι} {f : Bool}
    (h : Y.HasSeq lam m kind a q f) : Y'.HasSeq lam m kind (φ a) (φ q) f := by
  obtain ⟨seq, σ, hc, e0, e1, hf⟩ := h
  have hseq : ∀ c ∈ seq, c ∈ Y.labels := fun c hc' => hc.common.consecutive.subset hc'
  have hσ : ∀ c ∈ σ, c ∈ Y.labels := fun c hc' => hseq c (hc.common.sub c hc')
  have hq : q ∈ Y.labels := hseq q (List.mem_of_getElem? e1)
  refine ⟨seq.map φ, σ.map φ, I.cand hc, ?_, ?_, ?_⟩
  · rw [List.getElem?_map, e0]
    rfl
  · rw [List.getElem?_map, e1]
    rfl
  · rw [I.mem_map hσ hq]
    exact hf

theorem admSide (I : SysIso Y Y' φ φ' ψ ψ') {lam m : ℕ → ℕ} {a : ι} {γ : List ι}
    (ha : a ∈ Y.labels) (hγ : ∀ c ∈ γ, c ∈ Y.labels) (h : Y.AdmSide lam m a γ) :
    Y'.AdmSide lam m (φ a) (γ.map φ) := by
  intro q' hq'
  rw [I.labels, I.succOf_map (fun c hc => hc) ha] at hq'
  cases hs : succOf a Y.labels with
  | none => rw [hs] at hq'; simp at hq'
  | some q =>
    rw [hs] at hq'
    simp only [Option.map_some, Option.some.injEq] at hq'
    subst hq'
    have hq : q ∈ Y.labels := succOf_mem _ hs
    obtain ⟨h1, h2⟩ := h q hs
    constructor
    · intro hm
      obtain ⟨e, c⟩ := h1 ((I.mem_map hγ hq).mp hm)
      exact ⟨I.essNonIso ha hq e, I.hasSeq c⟩
    · intro hm e
      have e' := I.symm.essNonIso (I.mem_labels ha) (I.mem_labels hq) e
      rw [I.left a ha, I.left q hq] at e'
      exact I.hasSeq (h2 (fun h' => hm ((I.mem_map hγ hq).mpr h')) e')

theorem adm (I : SysIso Y Y' φ φ' ψ ψ') {lam m : ℕ → ℕ} {a : ι} {γ : List ι}
    (ha : a ∈ Y.labels) (h : Y.Adm lam m a γ) : Y'.Adm lam m (φ a) (γ.map φ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨(I.nodup_map h2).mpr h1, I.sub_map h2, fun h' => h3 ((I.mem_map h2 ha).mp h'),
    I.admSide ha h2 h4, ?_⟩
  exact I.rev.admSide (List.mem_reverse.mpr ha) (fun c hc => List.mem_reverse.mpr (h2 c hc)) h5

theorem shiftNil (I : SysIso Y Y' φ φ' ψ ψ') :
    SysIso (Y.shift []) (Y'.shift []) φ φ' ψ ψ' where
  labels := I.labels
  left := I.left
  ψl := I.ψl
  ψr := I.ψr
  len := I.len
  side := by
    intro γ hγ a ha z' B
    constructor
    · rintro ⟨δ', nδ', hδ', hs⟩
      have hmem' : ∀ x, x ∈ δ' ↔ x ∈ γ.map φ := fun x => by
        have := hδ' x
        simpa using this
      have hδ'L : ∀ c ∈ δ', c ∈ Y'.labels := fun c hc => I.sub_map hγ c ((hmem' c).mp hc)
      obtain ⟨hδL, eδ⟩ := I.pull hδ'L
      rw [eδ] at hs nδ'
      obtain ⟨z, hz, rfl⟩ := (I.side _ hδL a ha z' B).mp hs
      refine ⟨z, ⟨δ'.map φ', (I.nodup_map hδL).mp nδ', ?_, hz⟩, rfl⟩
      intro x
      simp only [List.not_mem_nil, false_iff, not_not]
      constructor
      · intro hx
        obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ((hmem' c').mp hc')
        rw [I.left c (hγ c hc)]
        exact hc
      · intro hx
        have h1 : φ x ∈ δ' := (hmem' _).mpr (List.mem_map_of_mem hx)
        have h2 := List.mem_map_of_mem (f := φ') h1
        rwa [I.left x (hγ x hx)] at h2
    · rintro ⟨z, ⟨δ, nδ, hδ, hs⟩, rfl⟩
      have hmem : ∀ x, x ∈ δ ↔ x ∈ γ := fun x => by
        have := hδ x
        simpa using this
      have hδL : ∀ c ∈ δ, c ∈ Y.labels := fun c hc => hγ c ((hmem c).mp hc)
      refine ⟨δ.map φ, (I.nodup_map hδL).mpr nδ, ?_, I.side_of hδL ha hs⟩
      intro x
      simp only [List.not_mem_nil, false_iff, not_not, List.mem_map, hmem]

theorem lenU (I : SysIso Y Y' φ φ' ψ ψ') {lam m : ℕ → ℕ} {a : ι} {N : ℕ} (ha : a ∈ Y.labels)
    (h : Y.LenU lam m a N) : Y'.LenU lam m (φ a) N := by
  obtain ⟨γ, z, B, hA, hs, hl⟩ := h
  exact ⟨γ.map φ, ψ z, B, I.adm ha hA, I.side_of hA.2.1 ha hs, by rw [I.len, hl]⟩

theorem lenV (I : SysIso Y Y' φ φ' ψ ψ') {lam m : ℕ → ℕ} {a : ι} {N : ℕ} (ha : a ∈ Y.labels)
    (h : Y.LenV lam m a N) : Y'.LenV lam m (φ a) N := by
  obtain ⟨γ, z, B, hA, hs, hl⟩ := h
  have hγ : ∀ c ∈ a :: γ, c ∈ Y.labels := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ha
    · exact hA.2.1 c hc
  exact ⟨γ.map φ, ψ z, B, I.adm ha hA, I.side_of hγ ha hs, by rw [I.len, hl]⟩

theorem lenU_eq (I : SysIso Y Y' φ φ' ψ ψ') (lam m : ℕ → ℕ) {a : ι} (ha : a ∈ Y.labels) :
    Y'.LenU lam m (φ a) = Y.LenU lam m a := by
  funext N
  apply propext
  refine ⟨fun h => ?_, I.lenU ha⟩
  have := I.symm.lenU (I.mem_labels ha) h
  rwa [I.left a ha] at this

theorem lenV_eq (I : SysIso Y Y' φ φ' ψ ψ') (lam m : ℕ → ℕ) {a : ι} (ha : a ∈ Y.labels) :
    Y'.LenV lam m (φ a) = Y.LenV lam m a := by
  funext N
  apply propext
  refine ⟨fun h => ?_, I.lenV ha⟩
  have := I.symm.lenV (I.mem_labels ha) h
  rwa [I.left a ha] at this

theorem winsU (I : SysIso Y Y' φ φ' ψ ψ') (lam m : ℕ → ℕ) (t : Prop) {a : ι}
    (ha : a ∈ Y.labels) : Y'.WinsU lam m t (φ a) ↔ Y.WinsU lam m t a := by
  unfold SideSys.WinsU SideSys.MinU SideSys.MinV
  rw [I.lenU_eq lam m ha, I.lenV_eq lam m ha]

theorem winsV (I : SysIso Y Y' φ φ' ψ ψ') (lam m : ℕ → ℕ) (t : Prop) {a : ι}
    (ha : a ∈ Y.labels) : Y'.WinsV lam m t (φ a) ↔ Y.WinsV lam m t a := by
  unfold SideSys.WinsV SideSys.MinU SideSys.MinV
  rw [I.lenU_eq lam m ha, I.lenV_eq lam m ha]

theorem absWin (I : SysIso Y Y' φ φ' ψ ψ') (lam m : ℕ → ℕ) {tie : ι → Bool} {tie' : ι' → Bool}
    {a : ι} (ha : a ∈ Y.labels) (htie : tie' (φ a) = tie a) (x : Bool) :
    Y'.AbsWin lam m tie' [] (φ a) x ↔ Y.AbsWin lam m tie [] a x := by
  have hs := I.shiftNil
  have e1 : decide (φ a ∈ ([] : List ι')) = false := by simp
  have e2 : decide (a ∈ ([] : List ι)) = false := by simp
  unfold SideSys.AbsWin
  rw [hs.winsU lam m _ ha, hs.winsV lam m _ ha, htie, e1, e2]

theorem canCfg (I : SysIso Y Y' φ φ' ψ ψ') (lam m : ℕ → ℕ) {tie : ι → Bool}
    {tie' : ι' → Bool} (htie : ∀ a ∈ Y.labels, tie' (φ a) = tie a) :
    Y'.canCfg lam m tie' = (Y.canCfg lam m tie).map φ := by
  unfold SideSys.canCfg
  rw [I.labels, List.filter_map]
  congr 1
  apply List.filter_congr
  intro a ha
  simp only [Function.comp]
  rw [decide_eq_decide]
  exact I.absWin lam m ha (htie a ha) true

end SysIso

end Sym

section Mirror

variable (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)

noncomputable abbrev stW (Y : Wd m) : TState ℕ (Fin m × Bool) :=
  TState.ofWord (ctxR T) (5 * τ + 3) Y

structure MirrorAt (Y : Wd m) (φ φ' : ℕ → ℕ) : Prop where
  labels : (stW T (FreeGroup.invRev Y)).labels = (stW T Y).labels.reverse.map φ
  left : ∀ a ∈ (stW T Y).labels, φ' (φ a) = a
  side : ∀ γ : List ℕ, (∀ c ∈ γ, c ∈ (stW T Y).labels) → ∀ a ∈ (stW T Y).labels,
    ∀ (z' : Wd m) (B : ℕ), (stW T (FreeGroup.invRev Y)).Side (ctxR T) (γ.map φ) (φ a) z' B ↔
      ∃ z, (stW T Y).Side (ctxR T) γ a z B ∧ z' = FreeGroup.invRev z
  run : ∀ K : List ℕ, (∀ a ∈ K, a ∈ (stW T Y).labels) → K.Nodup →
    ((stW T (FreeGroup.invRev Y)).run (ctxR T) (K.reverse.map φ)).word =
      FreeGroup.invRev ((stW T Y).run (ctxR T) K).word

theorem mirror_iso {Y : Wd m} {φ φ' : ℕ → ℕ} (h : MirrorAt T Y φ φ') :
    SysIso ((stW T Y).sys (ctxR T)).rev ((stW T (FreeGroup.invRev Y)).sys (ctxR T)) φ φ'
      FreeGroup.invRev FreeGroup.invRev where
  labels := h.labels
  left := fun a ha => h.left a (List.mem_reverse.mp ha)
  ψl := fun _ => FreeGroup.invRev_invRev
  ψr := fun _ => FreeGroup.invRev_invRev
  len := fun _ => FreeGroup.invRev_length
  side := fun γ hγ a ha =>
    h.side γ (fun c hc => List.mem_reverse.mp (hγ c hc)) a (List.mem_reverse.mp ha)

theorem canRw_inv_of_mirror (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) {Y : Wd m}
    (hY : Y ∈ S47.SCan (ctxR T) ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1)) {φ φ' : ℕ → ℕ}
    (h : MirrorAt T Y φ φ') (htie : ∀ a ∈ (stW T Y).labels,
      tieW (FreeGroup.invRev Y) (φ a) = tieW Y a) :
    canRw T tieW (FreeGroup.invRev Y) = FreeGroup.invRev (canRw T tieW Y) := by
  have hC := (hyps T (by omega) hτ (by omega)).1
  have HY := wordHyp_of_lam T (by omega) (by omega) hY
  have hnd := TState.ofWord_nodup hC HY
  have I := mirror_iso T h
  show TState.canWord (ctxR T) (stW T (FreeGroup.invRev Y)) (thr n τ) mSeq
      (tieW (FreeGroup.invRev Y)) =
    FreeGroup.invRev (TState.canWord (ctxR T) (stW T Y) (thr n τ) mSeq (tieW Y))
  unfold TState.canWord
  rw [I.canCfg (thr n τ) mSeq (tie := tieW Y)
    (fun a ha => htie a (List.mem_reverse.mp ha)), sys_canCfg_rev]
  have hsub : List.Sublist (((stW T Y).sys (ctxR T)).canCfg (thr n τ) mSeq (tieW Y))
      (stW T Y).labels := by
    unfold SideSys.canCfg
    exact List.filter_sublist
  exact h.run _ (fun a ha => hsub.subset ha) (hnd.sublist hsub)

end Mirror

end RankR

end BurnsideOdd
