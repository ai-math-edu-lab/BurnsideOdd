import BurnsideOdd.Lemma510D
import BurnsideOdd.TieBreak4

namespace BurnsideOdd

namespace L510

set_option linter.unusedSectionVars false

section Lists

variable {ι : Type*} [DecidableEq ι]

theorem succOf_append_iff {q x : ι} :
    ∀ (W T : List ι), (W ++ T).Nodup → q ∈ W →
      (succOf x (W ++ T) = some q ↔ succOf x W = some q) := by
  intro W
  induction W with
  | nil => intro T _ hq; simp at hq
  | cons c W ih =>
    intro T hnd hq
    obtain ⟨hc, hnd'⟩ := List.nodup_cons.mp hnd
    show succOf x (c :: (W ++ T)) = some q ↔ succOf x (c :: W) = some q
    simp only [succOf]
    by_cases hcx : c = x
    · simp only [hcx, ↓reduceIte]
      cases W with
      | nil =>
        simp only [List.nil_append, List.head?_nil, reduceCtorEq, iff_false]
        intro hT
        have hqc : q = c := by simpa using hq
        have hqT : q ∈ T := List.mem_of_mem_head? hT
        rw [hqc] at hqT
        exact hc (by simpa using hqT)
      | cons d W' => simp
    · simp only [hcx, ↓reduceIte]
      rcases List.mem_cons.mp hq with e | hqW
      · subst e
        constructor
        · intro h
          exact absurd (succOf_mem _ h) hc
        · intro h
          exact absurd (List.mem_append_left T (succOf_mem _ h)) hc
      · exact ih T hnd' hqW

theorem succOf_append_mem {p q : ι} {W T : List ι} (hnd : (W ++ T).Nodup) (hq : q ∈ W)
    (h : succOf p (W ++ T) = some q) : p ∈ W :=
  succOf_mem_self _ ((succOf_append_iff W T hnd hq).mp h)

theorem infix_of_head_mem {l T V : List ι} (hnd : (T ++ V).Nodup) (hl : l <:+: T ++ V) {a : ι}
    (h0 : l[0]? = some a) (ha : a ∈ V) : l <:+: V := by
  obtain ⟨s, t, hst⟩ := hl
  have e : s ++ (l ++ t) = T ++ V := by rw [← hst]; simp [List.append_assoc]
  rcases List.append_eq_append_iff.mp e with ⟨a', hT, hV⟩ | ⟨c', hs, hV⟩
  ·
    cases a' with
    | nil =>
      simp only [List.nil_append] at hV
      exact ⟨[], t, by simpa using hV⟩
    | cons b a'' =>
      exfalso
      cases l with
      | nil => simp at h0
      | cons c l' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
        subst h0
        simp only [List.cons_append, List.cons.injEq] at hV
        obtain ⟨rfl, -⟩ := hV
        have hbT : c ∈ T := by rw [hT]; simp
        exact List.disjoint_of_nodup_append hnd hbT ha
  ·
    exact ⟨c', t, by rw [hV]; simp [List.append_assoc]⟩

theorem rightOf_suffix {T T' V : List ι} (hnd : (T ++ V).Nodup) {a ℓ : ι} (ha : a ∈ V)
    (h : RightOf (T ++ V) a ℓ) : RightOf (T' ++ V) a ℓ ∧ ℓ ∈ V := by
  obtain ⟨l₁, l₂, l₃, e⟩ := h
  have e' : T ++ V = l₁ ++ (a :: (l₂ ++ ℓ :: l₃)) := by rw [e]; simp
  rcases List.append_eq_append_iff.mp e' with ⟨c, hl₁, hV⟩ | ⟨c, hT, hX⟩
  ·
    refine ⟨⟨T' ++ c, l₂, l₃, ?_⟩, ?_⟩
    · rw [hV]; simp [List.append_assoc]
    · rw [hV]; simp
  ·
    cases c with
    | nil =>
      simp only [List.nil_append] at hX
      refine ⟨⟨T', l₂, l₃, ?_⟩, ?_⟩
      · rw [← hX]; simp
      · rw [← hX]; simp
    | cons d c' =>
      exfalso
      simp only [List.cons_append, List.cons.injEq] at hX
      obtain ⟨rfl, -⟩ := hX
      have : a ∈ T := by rw [hT]; simp
      exact List.disjoint_of_nodup_append hnd this ha

theorem mem_of_getLast? {l : List ι} {a : ι} (h : l.getLast? = some a) : a ∈ l :=
  List.mem_of_getLast? h

theorem toggle_sub {P : ι → Prop} {a : ι} {σ : List ι} (ha : P a) (hσ : ∀ c ∈ σ, P c) :
    ∀ c ∈ toggle a σ, P c := by
  intro c hc
  unfold toggle at hc
  split at hc
  · exact hσ c (List.mem_of_mem_erase hc)
  · rcases List.mem_cons.mp hc with rfl | h
    · exact ha
    · exact hσ c h

end Lists

section Abstract

variable {ι α : Type*} [DecidableEq ι]

def SideEqOn (Y₁ Y₂ : SideSys ι α) (P : ι → Prop) : Prop :=
  ∀ ρ : List ι, ρ.Nodup → (∀ c ∈ ρ, P c) → ∀ i, P i → ∀ (z : List α) (B : ℕ),
    Y₁.Side ρ i z B ↔ Y₂.Side ρ i z B

variable {Y₁ Y₂ : SideSys ι α} {P : ι → Prop}

theorem SideEqOn.symm (h : SideEqOn Y₁ Y₂ P) : SideEqOn Y₂ Y₁ P :=
  fun ρ nρ hρ i hi z B => (h ρ nρ hρ i hi z B).symm

theorem SideEqOn.rev (h : SideEqOn Y₁ Y₂ P) : SideEqOn Y₁.rev Y₂.rev P := h

theorem SideEqOn.mono {P' : ι → Prop} (h : SideEqOn Y₁ Y₂ P) (hP : ∀ c, P' c → P c) :
    SideEqOn Y₁ Y₂ P' :=
  fun ρ nρ hρ i hi z B => h ρ nρ (fun c hc => hP c (hρ c hc)) i (hP i hi) z B

theorem SideEqOn.ess (h : SideEqOn Y₁ Y₂ P) {a₀ a₁ : ι} (h0 : P a₀) (h1 : P a₁)
    (H : Y₁.EssNonIso a₀ a₁) : Y₂.EssNonIso a₀ a₁ := by
  obtain ⟨ρ, nρ, sρ, hc⟩ := H
  have hρ : ∀ c ∈ ρ, P c := fun c hc => by
    rcases sρ c hc with rfl | rfl
    · exact h0
    · exact h1
  refine ⟨ρ, nρ, sρ, ?_⟩
  rcases hc with ⟨z, z', B, B', s1, s2, s3⟩ | ⟨z, z', B, B', s1, s2, s3⟩
  · exact Or.inl ⟨z, z', B, B', (h ρ nρ hρ _ h1 _ _).mp s1,
      (h _ (toggle_nodup nρ) (toggle_sub h0 hρ) _ h1 _ _).mp s2, s3⟩
  · exact Or.inr ⟨z, z', B, B', (h ρ nρ hρ _ h0 _ _).mp s1,
      (h _ (toggle_nodup nρ) (toggle_sub h1 hρ) _ h0 _ _).mp s2, s3⟩

theorem cand_suffix {T₁ T₂ V : List ι} (e₁ : Y₁.labels = T₁ ++ V) (e₂ : Y₂.labels = T₂ ++ V)
    (hnd₁ : Y₁.labels.Nodup) (hnd₂ : Y₂.labels.Nodup) (hs : SideEqOn Y₁ Y₂ (· ∈ V))
    {lam m : ℕ → ℕ} {kind : Bool} {seq σ : List ι} (c : Y₁.Cand lam m kind seq σ) {a : ι}
    (h0 : seq[0]? = some a) (ha : a ∈ V) : Y₂.Cand lam m kind seq σ := by
  have hcons : seq <:+: V :=
    infix_of_head_mem (by rw [← e₁]; exact hnd₁) (by rw [← e₁]; exact c.common.consecutive) h0 ha
  have hseqV : ∀ x ∈ seq, x ∈ V := fun x hx => hcons.subset hx
  have hσV : ∀ x ∈ σ, x ∈ V := fun x hx => hseqV x (c.common.sub x hx)
  have nσ := c.common.nodup
  have gm : ∀ {p : ℕ} {x : ι}, seq[p]? = some x → x ∈ V :=
    fun hx => hseqV _ (List.mem_of_getElem? hx)
  refine ⟨⟨?_, c.common.two, c.common.sub, nσ, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [e₂]
    exact hcons.trans (List.suffix_append T₂ V).isInfix
  · intro a₀ a₁ h0' h1'
    obtain ⟨ρ, nρ, sρ, hc⟩ := c.common.c1 a₀ a₁ h0' h1'
    have hρ : ∀ x ∈ ρ, x ∈ V := fun x hx => by
      rcases sρ x hx with rfl | rfl
      · exact gm h0'
      · exact gm h1'
    refine ⟨ρ, nρ, sρ, ?_⟩
    rcases hc with ⟨z, z', B, B', s1, s2, s3⟩ | ⟨z, z', B, B', s1, s2, s3⟩
    · exact Or.inl ⟨z, z', B, B', (hs ρ nρ hρ _ (gm h1') _ _).mp s1,
        (hs _ (toggle_nodup nρ) (toggle_sub (gm h0') hρ) _ (gm h1') _ _).mp s2, s3⟩
    · exact Or.inr ⟨z, z', B, B', (hs ρ nρ hρ _ (gm h0') _ _).mp s1,
        (hs _ (toggle_nodup nρ) (toggle_sub (gm h1') hρ) _ (gm h0') _ _).mp s2, s3⟩
  · intro a₀ a₁ h0' h1'
    obtain ⟨z, z', B, B', s1, s2, l1, l2⟩ := c.common.c3 a₀ a₁ h0' h1'
    exact ⟨z, z', B, B', (hs σ nσ hσV _ (gm h1') _ _).mp s1,
      (hs _ (toggle_nodup nσ) (toggle_sub (gm h0') hσV) _ (gm h1') _ _).mp s2, l1, l2⟩
  · intro p a' a'' hp h1' h2'
    obtain ⟨z, B, s, l⟩ := c.common.c4 p a' a'' hp h1' h2'
    exact ⟨z, B, (hs _ (toggle_nodup nσ) (toggle_sub (gm h1') hσV) _ (gm h2') _ _).mp s, l⟩
  · intro p a' h1' h2' h3'
    obtain ⟨z, B, s, l⟩ := c.c2 p a' h1' h2' h3'
    exact ⟨z, B, (hs σ nσ hσV _ (gm h3') _ _).mp s, l⟩
  · intro a' ha'
    obtain ⟨z, B, s, l⟩ := c.last a' ha'
    exact ⟨z, B, (hs σ nσ hσV _ (hseqV _ (mem_of_getLast? ha')) _ _).mp s, l⟩
  · intro a' ℓ ha' hr
    have ha'V : a' ∈ V := hseqV _ (mem_of_getLast? ha')
    rw [e₂] at hr
    obtain ⟨hr₁, hℓV⟩ := rightOf_suffix (T' := T₁) (by rw [← e₂]; exact hnd₂) ha'V hr
    rw [← e₁] at hr₁
    obtain ⟨z, B, s, l⟩ := c.c5 a' ℓ ha' hr₁
    have hℓ : ℓ ∉ σ := fun hm =>
      SideSys.NdAgree.not_mem_of_rightOf hnd₁ c.common.consecutive ha' hr₁ (c.common.sub ℓ hm)
    have hcfg : ∀ x ∈ ℓ :: σ, x ∈ V := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hℓV
      · exact hσV x hx
    exact ⟨z, B, (hs _ (List.nodup_cons.mpr ⟨hℓ, nσ⟩) hcfg _ ha'V _ _).mp s, l⟩

theorem hasSeq_suffix {T₁ T₂ V : List ι} (e₁ : Y₁.labels = T₁ ++ V) (e₂ : Y₂.labels = T₂ ++ V)
    (hnd₁ : Y₁.labels.Nodup) (hnd₂ : Y₂.labels.Nodup) (hs : SideEqOn Y₁ Y₂ (· ∈ V))
    {lam m : ℕ → ℕ} {kind : Bool} {a q : ι} {f : Bool} (ha : a ∈ V)
    (H : Y₁.HasSeq lam m kind a q f) : Y₂.HasSeq lam m kind a q f := by
  obtain ⟨seq, σ, c, h0, h1, hf⟩ := H
  exact ⟨seq, σ, cand_suffix e₁ e₂ hnd₁ hnd₂ hs c h0 ha, h0, h1, hf⟩

structure LocAt (Y₁ Y₂ : SideSys ι α) (W T₁ T₂ : List ι) (a q : ι) : Prop where
  ax₁ : Y₁.Ax
  ax₂ : Y₂.Ax
  e₁ : Y₁.labels = W ++ T₁
  e₂ : Y₂.labels = W ++ T₂
  side : SideEqOn Y₁ Y₂ (· ∈ W)
  ha : a ∈ W
  hq : succOf a W = some q

theorem LocAt.symm {W T₁ T₂ : List ι} {a q : ι} (h : LocAt Y₁ Y₂ W T₁ T₂ a q) : LocAt Y₂ Y₁ W T₂ T₁ a q :=
  ⟨h.ax₂, h.ax₁, h.e₂, h.e₁, h.side.symm, h.ha, h.hq⟩

variable {W T₁ T₂ : List ι} {a q : ι}

theorem LocAt.nd₁ (h : LocAt Y₁ Y₂ W T₁ T₂ a q) : (W ++ T₁).Nodup := by rw [← h.e₁]; exact h.ax₁.nodup

theorem LocAt.nd₂ (h : LocAt Y₁ Y₂ W T₁ T₂ a q) : (W ++ T₂).Nodup := by rw [← h.e₂]; exact h.ax₂.nodup

theorem LocAt.qW (h : LocAt Y₁ Y₂ W T₁ T₂ a q) : q ∈ W := succOf_mem _ h.hq

theorem LocAt.succ₁ (h : LocAt Y₁ Y₂ W T₁ T₂ a q) : succOf a Y₁.labels = some q := by
  rw [h.e₁]; exact (succOf_append_iff W T₁ h.nd₁ h.qW).mpr h.hq

theorem LocAt.succ₂ (h : LocAt Y₁ Y₂ W T₁ T₂ a q) : succOf a Y₂.labels = some q := by
  rw [h.e₂]; exact (succOf_append_iff W T₂ h.nd₂ h.qW).mpr h.hq

theorem LocAt.pred (h : LocAt Y₁ Y₂ W T₁ T₂ a q) {p : ι} (hp : succOf a Y₂.rev.labels = some p) :
    succOf a Y₁.rev.labels = some p ∧ p ∈ W := by
  have h1 : succOf p Y₂.labels = some a := (succOf_reverse h.ax₂.nodup).mp hp
  rw [h.e₂] at h1
  have h2 := (succOf_append_iff W T₂ h.nd₂ h.ha).mp h1
  refine ⟨(succOf_reverse h.ax₁.nodup).mpr ?_, succOf_mem_self _ h2⟩
  rw [h.e₁]
  exact (succOf_append_iff W T₁ h.nd₁ h.ha).mpr h2

theorem LocAt.hasSeqLeft (h : LocAt Y₁ Y₂ W T₁ T₂ a q) {lam m : ℕ → ℕ} {kind : Bool} {p : ι}
    {f : Bool} (H : Y₁.rev.HasSeq lam m kind a p f) : Y₂.rev.HasSeq lam m kind a p f := by
  have e₁ : Y₁.rev.labels = T₁.reverse ++ W.reverse := by
    show Y₁.labels.reverse = _; rw [h.e₁, List.reverse_append]
  have e₂ : Y₂.rev.labels = T₂.reverse ++ W.reverse := by
    show Y₂.labels.reverse = _; rw [h.e₂, List.reverse_append]
  exact hasSeq_suffix e₁ e₂ (List.nodup_reverse.mpr h.ax₁.nodup)
    (List.nodup_reverse.mpr h.ax₂.nodup)
    (h.side.rev.mono (fun c hc => List.mem_reverse.mp hc)) (List.mem_reverse.mpr h.ha) H

theorem LocAt.adm (h : LocAt Y₁ Y₂ W T₁ T₂ a q) {lam m : ℕ → ℕ}
    (hcert : ∀ f, Y₁.CertR lam m a q f ↔ Y₂.CertR lam m a q f) {γ : List ι}
    (hA : Y₁.Adm lam m a γ) : Y₂.Adm lam m a (γ.filter (fun c => decide (c ∈ W))) := by
  obtain ⟨n1, l1, a1, r1, lf1⟩ := hA
  have hmem : ∀ c, c ∈ γ.filter (fun c => decide (c ∈ W)) ↔ c ∈ γ ∧ c ∈ W := by
    intro c; simp [List.mem_filter]
  refine ⟨n1.filter _, fun c hc => ?_, fun hc => a1 ((hmem a).mp hc).1, ?_, ?_⟩
  · rw [h.e₂]; exact List.mem_append_left _ ((hmem c).mp hc).2
  · intro q' hq'
    have e : q' = q := Option.some.inj (hq'.symm.trans h.succ₂)
    subst e
    obtain ⟨r1a, r1b⟩ := r1 q' h.succ₁
    refine ⟨fun hm => ?_, fun hm hE => ?_⟩
    · obtain ⟨e1, e2⟩ := r1a ((hmem q').mp hm).1
      exact ⟨h.side.ess h.ha h.qW e1, (hcert true).mp e2⟩
    · have hn : q' ∉ γ := fun hγ => hm ((hmem q').mpr ⟨hγ, h.qW⟩)
      exact (hcert false).mp (r1b hn (h.side.symm.ess h.ha h.qW hE))
  · intro p hp
    obtain ⟨hp1, hpW⟩ := h.pred hp
    obtain ⟨l1a, l1b⟩ := lf1 p hp1
    refine ⟨fun hm => ?_, fun hm hE => ?_⟩
    · obtain ⟨e1, e2⟩ := l1a ((hmem p).mp hm).1
      exact ⟨h.side.rev.ess h.ha hpW e1, h.hasSeqLeft e2⟩
    · have hn : p ∉ γ := fun hγ => hm ((hmem p).mpr ⟨hγ, hpW⟩)
      exact h.hasSeqLeft (l1b hn (h.side.symm.rev.ess h.ha hpW hE))

theorem LocAt.side_filter (h : LocAt Y₁ Y₂ W T₁ T₂ a q) {δ : List ι} (nδ : δ.Nodup)
    (lδ : ∀ c ∈ δ, c ∈ Y₁.labels) {z : List α} {B : ℕ} (hz : Y₁.Side δ a z B) :
    ∃ z' B', Y₂.Side (δ.filter (fun c => decide (c ∈ W))) a z' B' ∧ z'.length = z.length := by
  have hmem : ∀ c, c ∈ δ.filter (fun c => decide (c ∈ W)) ↔ c ∈ δ ∧ c ∈ W := by
    intro c; simp [List.mem_filter]
  have haL : a ∈ Y₁.labels := by rw [h.e₁]; exact List.mem_append_left _ h.ha
  have nδ₀ := nδ.filter (fun c => decide (c ∈ W))
  have lδ₀ : ∀ c ∈ δ.filter (fun c => decide (c ∈ W)), c ∈ Y₁.labels :=
    fun c hc => lδ c ((hmem c).mp hc).1
  obtain ⟨z₀, B₀, hz₀⟩ := h.ax₁.exists_side haL nδ₀
  have hpre : ∀ c, succOf c Y₁.labels = some a → c ∈ W := fun c hc =>
    succOf_append_mem h.nd₁ h.ha (by rw [← h.e₁]; exact hc)
  obtain ⟨-, hl⟩ := h.ax₁.congr haL nδ nδ₀ lδ lδ₀
    ⟨fun hm => (hmem a).mpr ⟨hm, h.ha⟩, fun hm => ((hmem a).mp hm).1⟩
    ⟨fun ⟨c, hc, hs⟩ => ⟨c, (hmem c).mpr ⟨hc, hpre c hs⟩, hs⟩,
      fun ⟨c, hc, hs⟩ => ⟨c, ((hmem c).mp hc).1, hs⟩⟩
    ⟨fun ⟨c, hc, hs⟩ => by
        have e : c = q := Option.some.inj (hs.symm.trans h.succ₁)
        exact ⟨c, (hmem c).mpr ⟨hc, by rw [e]; exact h.qW⟩, hs⟩,
      fun ⟨c, hc, hs⟩ => ⟨c, ((hmem c).mp hc).1, hs⟩⟩ hz hz₀
  refine ⟨z₀, B₀, (h.side _ nδ₀ (fun c hc => ((hmem c).mp hc).2) a h.ha z₀ B₀).mp hz₀, hl.symm⟩

theorem LocAt.lenU (h : LocAt Y₁ Y₂ W T₁ T₂ a q) {lam m : ℕ → ℕ}
    (hcert : ∀ f, Y₁.CertR lam m a q f ↔ Y₂.CertR lam m a q f) {N : ℕ}
    (H : Y₁.LenU lam m a N) : Y₂.LenU lam m a N := by
  obtain ⟨γ, z, B, hA, hz, hl⟩ := H
  obtain ⟨z', B', hz', hl'⟩ := h.side_filter hA.1 hA.2.1 hz
  exact ⟨_, z', B', h.adm hcert hA, hz', by rw [hl', hl]⟩

theorem LocAt.lenV (h : LocAt Y₁ Y₂ W T₁ T₂ a q) {lam m : ℕ → ℕ}
    (hcert : ∀ f, Y₁.CertR lam m a q f ↔ Y₂.CertR lam m a q f) {N : ℕ}
    (H : Y₁.LenV lam m a N) : Y₂.LenV lam m a N := by
  obtain ⟨γ, z, B, hA, hz, hl⟩ := H
  have haL : a ∈ Y₁.labels := by rw [h.e₁]; exact List.mem_append_left _ h.ha
  have hδ : ∀ c ∈ a :: γ, c ∈ Y₁.labels := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact haL
    · exact hA.2.1 c hc
  obtain ⟨z', B', hz', hl'⟩ := h.side_filter (List.nodup_cons.mpr ⟨hA.2.2.1, hA.1⟩) hδ hz
  rw [List.filter_cons_of_pos (by simpa using h.ha)] at hz'
  exact ⟨_, z', B', h.adm hcert hA, hz', by rw [hl', hl]⟩

theorem LocAt.lenU_eq (h : LocAt Y₁ Y₂ W T₁ T₂ a q) {lam m : ℕ → ℕ}
    (hcert : ∀ f, Y₁.CertR lam m a q f ↔ Y₂.CertR lam m a q f) :
    Y₁.LenU lam m a = Y₂.LenU lam m a := by
  funext N
  exact propext ⟨h.lenU hcert, h.symm.lenU (fun f => (hcert f).symm)⟩

theorem LocAt.lenV_eq (h : LocAt Y₁ Y₂ W T₁ T₂ a q) {lam m : ℕ → ℕ}
    (hcert : ∀ f, Y₁.CertR lam m a q f ↔ Y₂.CertR lam m a q f) :
    Y₁.LenV lam m a = Y₂.LenV lam m a := by
  funext N
  exact propext ⟨h.lenV hcert, h.symm.lenV (fun f => (hcert f).symm)⟩

theorem LocAt.winsV (h : LocAt Y₁ Y₂ W T₁ T₂ a q) {lam m : ℕ → ℕ}
    (hcert : ∀ f, Y₁.CertR lam m a q f ↔ Y₂.CertR lam m a q f) (t : Prop) :
    Y₁.WinsV lam m t a ↔ Y₂.WinsV lam m t a := by
  unfold SideSys.WinsV SideSys.MinU SideSys.MinV
  rw [h.lenU_eq hcert, h.lenV_eq hcert]

theorem LocAt.certR_iff (h : LocAt Y₁ Y₂ W T₁ T₂ a q) {lam m : ℕ → ℕ}
    (hR : ∀ kind seq σ, Y₁.Cand lam m kind seq σ → seq[0]? = some a → Y₂.Cand lam m kind seq σ)
    (f : Bool) : Y₁.CertR lam m a q f ↔ Y₂.CertR lam m a q f := by
  constructor
  · rintro ⟨seq, σ, c, h0, h1, hf⟩
    exact ⟨seq, σ, hR _ _ _ c h0, h0, h1, hf⟩
  · rintro ⟨seq, σ, c, h0, h1, hf⟩
    have hE₂ : Y₂.EssNonIso a q := c.common.c1 a q h0 h1
    have hE₁ : Y₁.EssNonIso a q := h.side.symm.ess h.ha h.qW hE₂
    obtain ⟨seq', σ', kind', c', h0', h1', hf'⟩ :=
      SideSys.exists_cand h.ax₁ lam m h.succ₁ hE₁ f
    cases kind' with
    | true => exact ⟨seq', σ', c', h0', h1', hf'⟩
    | false =>
      exact (SideSys.not_certR_and_uncertR h.ax₂ ⟨seq, σ, c, h0, h1, hf⟩
        ⟨seq', σ', hR _ _ _ c' h0', h0', h1', hf'⟩).elim

end Abstract

section Prefix

variable {α : Type*} {C : RankCtx α} {θ : ℕ}

def EndIn (C : RankCtx α) (θ : ℕ) (A X : List α) (i : ℕ) : Prop :=
  ∃ u S, C.LongOcc θ A (A.take i) u S ∧ i + u.length < X.length

theorem take_prefix_eq {X R R' : List α} {i : ℕ} (hi : i ≤ X.length) :
    (X ++ R).take i = (X ++ R').take i := by
  rw [List.take_append_of_le_length hi, List.take_append_of_le_length hi]

theorem take_length_of_le {A : List α} {i : ℕ} (hi : i ≤ A.length) : (A.take i).length = i := by
  rw [List.length_take]; omega

theorem EndIn.transfer {X R R' : List α} {i : ℕ} (h : EndIn C θ (X ++ R) X i) :
    EndIn C θ (X ++ R') X i := by
  obtain ⟨u, S, hl, hlt⟩ := h
  have hiX : i ≤ X.length := by omega
  have hi : ((X ++ R).take i).length = i :=
    take_length_of_le (by simp only [List.length_append]; omega)
  obtain ⟨S', h'⟩ := L519.longOcc_common_prefix (R' := R') hl (by rw [hi]; exact hlt)
  rw [take_prefix_eq (R' := R') hiX] at h'
  exact ⟨u, S', h', hlt⟩

theorem EndIn.of_lt {X R : List α} {i j : ℕ} (hj : EndIn C θ (X ++ R) X j) (hij : i < j)
    {u S : List α} (hi : C.LongOcc θ (X ++ R) ((X ++ R).take i) u S) :
    EndIn C θ (X ++ R) X i := by
  obtain ⟨v, S', hl, hlt⟩ := hj
  have hjA : j ≤ (X ++ R).length := by simp only [List.length_append]; omega
  have hiA : i ≤ (X ++ R).length := by omega
  have h := TC.maxOcc_end_lt_of_start_lt (C := C) (hi.1.symm.trans hl.1) hi.2.1 hl.2.1
    (by rw [take_length_of_le hiA, take_length_of_le hjA]; exact hij)
  rw [take_length_of_le hiA, take_length_of_le hjA] at h
  exact ⟨u, S, hi, by omega⟩

theorem EndIn.mem {X R : List α} {i : ℕ} (h : EndIn C θ (X ++ R) X i) :
    i ∈ C.longStarts θ (X ++ R) := by
  obtain ⟨u, S, hl, hlt⟩ := h
  rw [RankCtx.mem_longStarts]
  exact ⟨by simp only [List.length_append]; omega, u, S, hl⟩

theorem longStarts_split {X R R' : List α} {j : ℕ} (hj : EndIn C θ (X ++ R) X j) :
    ∃ W T₁ T₂, C.longStarts θ (X ++ R) = W ++ j :: T₁ ∧ C.longStarts θ (X ++ R') = W ++ j :: T₂ ∧
      ∀ i ∈ W, i < j ∧ EndIn C θ (X ++ R) X i ∧ EndIn C θ (X ++ R') X i := by
  classical
  have hj' : EndIn C θ (X ++ R') X j := hj.transfer
  have hjA := RankCtx.mem_longStarts.mp hj.mem
  have hjA' := RankCtx.mem_longStarts.mp hj'.mem
  set p : List α → ℕ → Bool := fun A i => decide (∃ u S, C.LongOcc θ A (A.take i) u S) with hp
  have hsplit : ∀ A : List α, j ≤ A.length → C.longStarts θ A =
      (List.range j).filter (p A) ++ (List.filter (p A) [j] ++
        ((List.range (A.length - j)).map (j + 1 + ·)).filter (p A)) := by
    intro A hjl
    unfold RankCtx.longStarts
    rw [show A.length + 1 = (j + 1) + (A.length - j) by omega, List.range_add, List.range_succ,
      List.filter_append, List.filter_append, List.append_assoc]
  have hpj : ∀ A : List α, (∃ u S, C.LongOcc θ A (A.take j) u S) →
      List.filter (p A) [j] = [j] := by
    intro A h
    rw [List.filter_cons_of_pos (by rw [hp]; exact decide_eq_true h)]
    rfl
  have hagree : (List.range j).filter (p (X ++ R)) = (List.range j).filter (p (X ++ R')) := by
    apply List.filter_congr
    intro i hi
    rw [List.mem_range] at hi
    rw [hp]
    simp only
    rw [decide_eq_decide]
    constructor
    · rintro ⟨u, S, h⟩
      obtain ⟨u', S', h', -⟩ := (hj.of_lt hi h).transfer (R' := R')
      exact ⟨u', S', h'⟩
    · rintro ⟨u, S, h⟩
      obtain ⟨u', S', h', -⟩ := (hj'.of_lt hi h).transfer (R' := R)
      exact ⟨u', S', h'⟩
  refine ⟨(List.range j).filter (p (X ++ R)),
    ((List.range ((X ++ R).length - j)).map (j + 1 + ·)).filter (p (X ++ R)),
    ((List.range ((X ++ R').length - j)).map (j + 1 + ·)).filter (p (X ++ R')), ?_, ?_, ?_⟩
  · rw [hsplit _ hjA.1, hpj _ hjA.2]; rfl
  · rw [hsplit _ hjA'.1, hpj _ hjA'.2, ← hagree]; rfl
  · intro i hi
    rw [List.mem_filter, List.mem_range] at hi
    obtain ⟨hij, hpi⟩ := hi
    rw [hp, decide_eq_true_eq] at hpi
    obtain ⟨u, S, h⟩ := hpi
    have e1 := hj.of_lt hij h
    exact ⟨hij, e1, e1.transfer⟩

theorem inX_of_endIn (hC : C.Axioms) {X R : List α} (H : C.WordHyp θ (X ++ R)) {i : ℕ}
    (h : EndIn C θ (X ++ R) X i) : InX C θ (X ++ R) X i := by
  have hm := h.mem
  obtain ⟨u, S, hl, hlt⟩ := h
  have hiA : i ≤ (X ++ R).length := by simp only [List.length_append]; omega
  refine ⟨by rw [TState.ofWord_labels hC H]; exact hm, ?_⟩
  intro P x k y S₀ b ho
  obtain ⟨hP, hlong⟩ := TState.ofWord_occ hC H ho
  obtain ⟨-, e2, -⟩ := C.maxOcc_eq_of_start hlong.1 hl.1 hlong.2.1 hl.2.1
    (by rw [hP, take_length_of_le hiA])
  have := congrArg List.length e2
  simp only [List.length_append] at this ⊢
  omega

theorem side_prefix_dir (K : TC.Std C) {X R₁ R₂ : List α} (H₁ : C.WordHyp θ (X ++ R₁))
    (H₂ : C.WordHyp θ (X ++ R₂)) {W T : List ℕ} {j : ℕ}
    (hl : (TState.ofWord C θ (X ++ R₁)).labels = W ++ j :: T)
    (hW : ∀ i ∈ W, i < j ∧ EndIn C θ (X ++ R₁) X i) (hj : EndIn C θ (X ++ R₁) X j)
    {ρ : List ℕ} (nρ : ρ.Nodup) (hρ : ∀ c ∈ ρ, c ∈ W) {i : ℕ} (hi : i ∈ W) {z : List α} {B : ℕ}
    (hz : (TState.ofWord C θ (X ++ R₁)).Side C ρ i z B) :
    (TState.ofWord C θ (X ++ R₂)).Side C ρ i z B := by
  have hC := K.ax
  have hD : ∀ c, (c ∈ W ∨ c = j) → InX C θ (X ++ R₁) X c := by
    rintro c (hc | rfl)
    · exact inX_of_endIn hC H₁ (hW c hc).2
    · exact inX_of_endIn hC H₁ hj
  have hbef : ∀ c ∈ W, Before c j (TState.ofWord C θ (X ++ R₁)).labels := by
    intro c hc
    obtain ⟨W₁, W₂, hW₁⟩ := List.append_of_mem hc
    rw [hl, hW₁, show W₁ ++ c :: W₂ ++ j :: T = W₁ ++ c :: (W₂ ++ j :: T) by simp]
    exact SideSys.NdAgree.before_split W₁ _ (by simp)
  have hjρ : j ∉ ρ := fun hm => Nat.lt_irrefl j (hW j (hρ j hm)).1
  exact side_transfer K (TState.ofWord_invG hC H₁) (TState.ofWord_nodup hC H₁)
    (TState.ofWord_invG hC H₂) (TState.ofWord_nodup hC H₂) (TState.ofWord_bounded hC H₁)
    (TState.ofWord_bounded hC H₂) (psim_ofWord hC H₁ H₂) nρ
    (fun c hc => hD c (Or.inl (hρ c hc))) (hD j (Or.inr rfl)) hjρ
    (fun c hc => hbef c (hρ c hc)) (hD i (Or.inl hi)) (hbef i hi) hz

theorem prefix_loc (K : TC.Std C) {X R R' : List α} (H : C.WordHyp θ (X ++ R))
    (H' : C.WordHyp θ (X ++ R')) {a q j : ℕ}
    (hq : succOf a (TState.ofWord C θ (X ++ R)).labels = some q)
    (hj : succOf q (TState.ofWord C θ (X ++ R)).labels = some j)
    (hjX : EndIn C θ (X ++ R) X j) :
    ∃ W T₁ T₂, LocAt ((TState.ofWord C θ (X ++ R)).sys C) ((TState.ofWord C θ (X ++ R')).sys C)
      W T₁ T₂ a q := by
  have hC := K.ax
  obtain ⟨W, T₁, T₂, e₁, e₂, hW⟩ := longStarts_split (R' := R') hjX
  have l₁ : (TState.ofWord C θ (X ++ R)).labels = W ++ j :: T₁ := by
    rw [TState.ofWord_labels hC H, e₁]
  have l₂ : (TState.ofWord C θ (X ++ R')).labels = W ++ j :: T₂ := by
    rw [TState.ofWord_labels hC H', e₂]
  have hsort := TState.ofWord_sorted hC H
  have hqj : q < j := ofWord_succOf_lt _ hsort hj
  have haq : a < q := ofWord_succOf_lt _ hsort hq
  have hT : ∀ x ∈ T₁, j < x := by
    rw [l₁, List.pairwise_append] at hsort
    exact (List.pairwise_cons.mp hsort.2.1).1
  have memW : ∀ x ∈ (TState.ofWord C θ (X ++ R)).labels, x < j → x ∈ W := by
    intro x hx hxj
    rw [l₁] at hx
    rcases List.mem_append.mp hx with h | h
    · exact h
    · rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := hT x h; omega
  have qW := memW q (succOf_mem _ hq) hqj
  have aW := memW a (succOf_mem_self _ hq) (by omega)
  have hnd₁ : (W ++ j :: T₁).Nodup := by rw [← l₁]; exact TState.ofWord_nodup hC H
  have hqW : succOf a W = some q :=
    (succOf_append_iff W (j :: T₁) hnd₁ qW).mp (by rw [← l₁]; exact hq)
  refine ⟨W, j :: T₁, j :: T₂, ⟨H.sysAx hC, H'.sysAx hC, l₁, l₂, ?_, aW, hqW⟩⟩
  intro ρ nρ hρ i hi z B
  constructor
  · exact side_prefix_dir K H H' l₁ (fun i hi => ⟨(hW i hi).1, (hW i hi).2.1⟩) hjX nρ hρ hi
  · exact side_prefix_dir K H' H l₂ (fun i hi => ⟨(hW i hi).1, (hW i hi).2.2⟩) hjX.transfer nρ
      hρ hi

theorem mem_canCfgW_iff (hC : C.Axioms) {A : List α} (H : C.WordHyp θ A) {lam m : ℕ → ℕ}
    (tie : ℕ → Bool) {a : ℕ} (ha : a ∈ (TState.ofWord C θ A).labels) :
    a ∈ C.canCfgW θ lam m tie A ↔
      ((TState.ofWord C θ A).sys C).WinsV lam m (tie a = false) a := by
  unfold RankCtx.canCfgW
  rw [SideSys.mem_canCfg_iff_winsV ha]
  have nd := TState.ndAgree_shift_nil hC H
  have hnd := TState.ofWord_nodup hC H
  have e : decide (a ∈ ([] : List ℕ)) = false := by simp
  rw [e]
  unfold SideSys.WinsV SideSys.MinU SideSys.MinV
  rw [nd.lenU_eq hnd, nd.lenV_eq hnd]

theorem winsV_prefix (K : TC.Std C) {X R R' : List α} (H : C.WordHyp θ (X ++ R))
    (H' : C.WordHyp θ (X ++ R')) {a q j : ℕ}
    (hq : succOf a (TState.ofWord C θ (X ++ R)).labels = some q)
    (hj : succOf q (TState.ofWord C θ (X ++ R)).labels = some j)
    (hjX : EndIn C θ (X ++ R) X j) {lam m : ℕ → ℕ}
    (hR : ∀ kind seq σ, (TState.ofWord C θ (X ++ R)).Cand C lam m kind seq σ →
      seq[0]? = some a → (TState.ofWord C θ (X ++ R')).Cand C lam m kind seq σ) (t : Prop) :
    ((TState.ofWord C θ (X ++ R)).sys C).WinsV lam m t a ↔
      ((TState.ofWord C θ (X ++ R')).sys C).WinsV lam m t a := by
  obtain ⟨W, T₁, T₂, h⟩ := prefix_loc K H H' hq hj hjX
  exact h.winsV (h.certR_iff (fun kind seq σ c h0 =>
    TState.cand_sys_iff.mp (hR kind seq σ (TState.cand_sys_iff.mpr c) h0))) t

theorem canCfgW_prefix (K : TC.Std C) {X R R' : List α} (H : C.WordHyp θ (X ++ R))
    (H' : C.WordHyp θ (X ++ R')) {a q j : ℕ}
    (hq : succOf a (TState.ofWord C θ (X ++ R)).labels = some q)
    (hj : succOf q (TState.ofWord C θ (X ++ R)).labels = some j)
    (hjX : EndIn C θ (X ++ R) X j) {lam m : ℕ → ℕ}
    (hR : ∀ kind seq σ, (TState.ofWord C θ (X ++ R)).Cand C lam m kind seq σ →
      seq[0]? = some a → (TState.ofWord C θ (X ++ R')).Cand C lam m kind seq σ)
    {tie tie' : ℕ → Bool} (htie : tie' a = tie a) :
    a ∈ C.canCfgW θ lam m tie (X ++ R) ↔ a ∈ C.canCfgW θ lam m tie' (X ++ R') := by
  obtain ⟨W, T₁, T₂, h⟩ := prefix_loc K H H' hq hj hjX
  have ha₁ : a ∈ (TState.ofWord C θ (X ++ R)).labels := succOf_mem_self _ hq
  have ha₂ : a ∈ (TState.ofWord C θ (X ++ R')).labels := by
    have := h.e₂; show a ∈ ((TState.ofWord C θ (X ++ R')).sys C).labels
    rw [this]; exact List.mem_append_left _ h.ha
  rw [mem_canCfgW_iff K.ax H tie ha₁, mem_canCfgW_iff K.ax H' tie' ha₂, htie]
  exact winsV_prefix K H H' hq hj hjX hR _

end Prefix

end L510

end BurnsideOdd
