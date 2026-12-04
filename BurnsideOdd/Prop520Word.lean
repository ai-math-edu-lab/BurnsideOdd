import BurnsideOdd.OfWord

namespace BurnsideOdd

variable {α ι κ : Type*}

theorem p520_succOf_erase_of_ne [DecidableEq ι] {l : List ι} {c a q : ι} (hca : c ≠ a)
    (h : succOf a l = some q) (hqc : q ≠ c) : succOf a (l.erase c) = some q := by
  rw [succOf_erase hca l (fun e => hqc (Option.some.inj (h.symm.trans e)))]
  exact h

theorem p520_succOf_of_erase [DecidableEq ι] {l : List ι} (hnd : l.Nodup) {c x a : ι}
    (hxc : x ≠ c) (h : succOf x (l.erase c) = some a) :
    succOf x l = some a ∨ (succOf x l = some c ∧ succOf c l = some a) := by
  by_cases hx : succOf x l = some c
  · right
    refine ⟨hx, ?_⟩
    rw [← succOf_erase_succ l hnd hx]
    exact h
  · left
    rw [← succOf_erase (Ne.symm hxc) l hx]
    exact h

theorem p520_not_mem_of_middle {x y : List ι} {c : ι} (h : (x ++ c :: y).Nodup) :
    c ∉ x ∧ c ∉ y := by
  have h2 := (List.nodup_cons.mp (List.nodup_middle.mp h)).1
  exact ⟨fun hm => h2 (List.mem_append_left _ hm), fun hm => h2 (List.mem_append_right _ hm)⟩

theorem p520_infix_erase [DecidableEq ι] {seq l : List ι} {c : ι} (h : seq <:+: l)
    (hc : c ∉ seq) : seq <:+: l.erase c := by
  obtain ⟨s, t, rfl⟩ := h
  by_cases hs : c ∈ s
  · refine ⟨s.erase c, t, ?_⟩
    rw [List.append_assoc s, List.erase_append_left _ hs, List.append_assoc]
  · refine ⟨s, t.erase c, ?_⟩
    have hsq : c ∉ s ++ seq := by
      intro hm
      rcases List.mem_append.mp hm with h1 | h1
      · exact hs h1
      · exact hc h1
    rw [List.erase_append_right _ hsq]

theorem p520_infix_erase_last [DecidableEq ι] {s l : List ι} {c : ι} (hnd : l.Nodup)
    (h : s ++ [c] <:+: l) : s <:+: l.erase c := by
  obtain ⟨p, t, rfl⟩ := h
  have e : p ++ (s ++ [c]) ++ t = (p ++ s) ++ c :: t := by simp
  rw [e] at hnd ⊢
  have hc := (p520_not_mem_of_middle hnd).1
  rw [List.erase_append_right _ hc, List.erase_cons_head]
  exact ⟨p, t, by simp⟩

theorem p520_rightOf_of_sublist {a ℓ : ι} : ∀ (l : List ι), List.Sublist [a, ℓ] l → RightOf l a ℓ := by
  intro l
  induction l with
  | nil =>
    intro h
    simp at h
  | cons x l ih =>
    intro h
    cases h with
    | cons _ h' =>
      obtain ⟨l₁, l₂, l₃, e⟩ := ih h'
      exact ⟨x :: l₁, l₂, l₃, by rw [e]; simp⟩
    | cons_cons _ h' =>
      obtain ⟨l₂, l₃, e⟩ := List.append_of_mem (List.singleton_sublist.mp h')
      exact ⟨[], l₂, l₃, by rw [e]; simp⟩

theorem p520_sublist_of_rightOf {l : List ι} {a ℓ : ι} (h : RightOf l a ℓ) : List.Sublist [a, ℓ] l := by
  obtain ⟨l₁, l₂, l₃, rfl⟩ := h
  have h1 : List.Sublist [a, ℓ] (a :: (l₂ ++ ℓ :: l₃)) :=
    List.Sublist.cons_cons a (List.singleton_sublist.mpr (by simp))
  have e : l₁ ++ a :: l₂ ++ ℓ :: l₃ = l₁ ++ a :: (l₂ ++ ℓ :: l₃) := by simp
  rw [e]
  exact h1.trans (List.sublist_append_right _ _)

theorem p520_rightOf_of_erase [DecidableEq ι] {l : List ι} {c a ℓ : ι}
    (h : RightOf (l.erase c) a ℓ) : RightOf l a ℓ :=
  p520_rightOf_of_sublist _ ((p520_sublist_of_rightOf h).trans (List.erase_sublist ..))

theorem p520_reverse_erase [DecidableEq ι] {l : List ι} (hnd : l.Nodup) (c : ι) :
    (l.erase c).reverse = l.reverse.erase c := by
  by_cases hc : c ∈ l
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hc
    obtain ⟨hs, ht⟩ := p520_not_mem_of_middle hnd
    have ht' : c ∉ t.reverse := by simpa using ht
    rw [List.erase_append_right _ hs, List.erase_cons_head, List.reverse_append,
      List.reverse_append, List.reverse_cons, List.append_assoc,
      List.erase_append_right _ ht', List.singleton_append, List.erase_cons_head]
  · rw [List.erase_of_not_mem hc, List.erase_of_not_mem (by simpa using hc)]

theorem p520_far {L seq : List ι} [DecidableEq ι] (hnd : L.Nodup) {d : ℕ}
    (hd : ∀ (p : ℕ) (a : ι), seq[p]? = some a → L[d + p]? = some a) {p k : ℕ} {x y : ι}
    (hx : seq[p]? = some x) (hy : seq[k]? = some y) (hpk : p + 2 ≤ k) :
    x ≠ y ∧ succOf x L ≠ some y ∧ succOf y L ≠ some x := by
  have hx' := hd p x hx
  have hy' := hd k y hy
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rw [e] at hx'
    have := nodup_getElem?_inj L _ _ hnd hx' hy'
    omega
  · have h1 := getElem?_succ_of_succOf L (d + p) hnd hx' e
    have := nodup_getElem?_inj L _ _ hnd h1 hy'
    omega
  · have h1 := getElem?_succ_of_succOf L (d + k) hnd hy' e
    have := nodup_getElem?_inj L _ _ hnd h1 hx'
    omega

theorem p520_no_cycle3 [DecidableEq ι] {L : List ι} (hnd : L.Nodup) {x y z : ι}
    (h1 : succOf x L = some y) (h2 : succOf y L = some z) (h3 : succOf z L = some x) : False := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (succOf_mem_self L h1)
  have e1 := getElem?_succ_of_succOf L i hnd hi h1
  have e2 := getElem?_succ_of_succOf L (i + 1) hnd e1 h2
  have e3 := getElem?_succ_of_succOf L (i + 1 + 1) hnd e2 h3
  have := nodup_getElem?_inj L _ _ hnd e3 hi
  omega

def SideSys.without [DecidableEq ι] (Y : SideSys ι α) (c : ι) : SideSys ι α :=
  ⟨Y.labels.erase c, fun γ a z B => Y.Side (γ.erase c) a z B⟩

def SideSys.Short [DecidableEq ι] (Y : SideSys ι α) (lam m : ℕ → ℕ) (c : ι) : Prop :=
  ∀ (γ : List ι) (z : List α) (B : ℕ), Y.Cfg γ → Y.Side γ c z B →
    (c ∉ γ → ∀ p, 2 * z.length ≤ lam (m p) * B) ∧ (c ∈ γ → ∀ p, lam (m p) * B < 2 * z.length)

namespace SideSys

variable [DecidableEq ι]

theorem without_side_iff (Y : SideSys ι α) {c : ι} {γ : List ι} (h : c ∉ γ) {a : ι}
    {z : List α} {B : ℕ} : (Y.without c).Side γ a z B ↔ Y.Side γ a z B := by
  show Y.Side (γ.erase c) a z B ↔ _
  rw [List.erase_of_not_mem h]

theorem without_not_mem {Y : SideSys ι α} (hY : Y.Ax) {c : ι} {γ : List ι}
    (h : ∀ x ∈ γ, x ∈ (Y.without c).labels) : c ∉ γ :=
  fun hm => (hY.nodup.mem_erase_iff.mp (h c hm)).1 rfl

theorem without_cfg {Y : SideSys ι α} (hY : Y.Ax) {c : ι} {γ : List ι}
    (h : (Y.without c).Cfg γ) : Y.Cfg γ ∧ c ∉ γ :=
  ⟨⟨h.1, fun x hx => List.mem_of_mem_erase (h.2 x hx)⟩, without_not_mem hY h.2⟩

theorem cfg_without {Y : SideSys ι α} (hY : Y.Ax) {c : ι} {γ : List ι} (h : Y.Cfg γ)
    (hc : c ∉ γ) : (Y.without c).Cfg γ :=
  ⟨h.1, fun x hx => hY.nodup.mem_erase_iff.mpr ⟨fun e => hc (e ▸ hx), h.2 x hx⟩⟩

theorem without_mem {Y : SideSys ι α} (hY : Y.Ax) {c a : ι} (ha : a ∈ (Y.without c).labels) :
    a ≠ c ∧ a ∈ Y.labels :=
  hY.nodup.mem_erase_iff.mp ha

theorem wo_nbL {L : List ι} (hnd : L.Nodup) {c a : ι} (hac : a ≠ c) {σ : List ι}
    (hcσ : c ∉ σ) :
    (∃ m ∈ σ, succOf m L = some a) ↔
      (succOf c L ≠ some a ∧ ∃ m ∈ σ, succOf m (L.erase c) = some a) := by
  constructor
  · rintro ⟨m, hm, hs⟩
    have hmc : m ≠ c := fun e => hcσ (e ▸ hm)
    refine ⟨fun h => hmc (succOf_inj L hnd hs h), m, hm, ?_⟩
    exact p520_succOf_erase_of_ne (Ne.symm hmc) hs hac
  · rintro ⟨hne, m, hm, hs⟩
    have hmc : m ≠ c := fun e => hcσ (e ▸ hm)
    rcases p520_succOf_of_erase hnd hmc hs with h | ⟨-, h⟩
    · exact ⟨m, hm, h⟩
    · exact absurd h hne

theorem wo_nbR {L : List ι} {c a : ι} (hac : a ≠ c) {σ : List ι} (hcσ : c ∉ σ) :
    (∃ m ∈ σ, succOf a L = some m) ↔
      (succOf a L ≠ some c ∧ ∃ m ∈ σ, succOf a (L.erase c) = some m) := by
  constructor
  · rintro ⟨m, hm, hs⟩
    have hmc : m ≠ c := fun e => hcσ (e ▸ hm)
    refine ⟨fun h => hmc (Option.some.inj (hs.symm.trans h)), m, hm, ?_⟩
    exact p520_succOf_erase_of_ne (Ne.symm hac) hs hmc
  · rintro ⟨hne, m, hm, hs⟩
    refine ⟨m, hm, ?_⟩
    rw [← succOf_erase (Ne.symm hac) L hne]
    exact hs

theorem Ax.without {Y : SideSys ι α} (hY : Y.Ax) (c : ι) : (Y.without c).Ax where
  nodup := hY.nodup.erase c
  exists_side := by
    intro a ha γ hγ
    exact hY.exists_side (List.mem_of_mem_erase ha) (hγ.erase c)
  root := by
    intro a ha γ γ' z z' B B' hγ hγ' h h'
    exact hY.root (List.mem_of_mem_erase ha) (hγ.erase c) (hγ'.erase c) h h'
  congr := by
    intro a ha σ γ hσ hγ lσ lγ h0 hL hR z₁ z₂ B₁ B₂ h₁ h₂
    have hnd := hY.nodup
    have hcσ : c ∉ σ := without_not_mem hY lσ
    have hcγ : c ∉ γ := without_not_mem hY lγ
    have hac : a ≠ c := (hnd.mem_erase_iff.mp ha).1
    have h₁' : Y.Side σ a z₁ B₁ := (without_side_iff Y hcσ).mp h₁
    have h₂' : Y.Side γ a z₂ B₂ := (without_side_iff Y hcγ).mp h₂
    refine hY.congr (List.mem_of_mem_erase ha) hσ hγ
      (fun m hm => List.mem_of_mem_erase (lσ m hm)) (fun m hm => List.mem_of_mem_erase (lγ m hm))
      h0 ?_ ?_ h₁' h₂'
    · rw [wo_nbL hnd hac hcσ, wo_nbL hnd hac hcγ]
      exact and_congr_right (fun _ => hL)
    · rw [wo_nbR hac hcσ, wo_nbR hac hcγ]
      exact and_congr_right (fun _ => hR)
  additive := by
    intro p a q hpa haq c₁ c₂ c₃ c₄ n₁ n₂ n₃ n₄ l₁ l₂ l₃ l₄ a12 aUpper aTop pUpper p24 q12 q34
      z₁ z₂ z₃ z₄ B₁ B₂ B₃ B₄ h₁ h₂ h₃ h₄
    have hnd := hY.nodup
    have hpa' : succOf p (Y.labels.erase c) = some a := hpa
    have haq' : succOf a (Y.labels.erase c) = some q := haq
    have k₁ := without_not_mem hY l₁
    have k₂ := without_not_mem hY l₂
    have k₃ := without_not_mem hY l₃
    have k₄ := without_not_mem hY l₄
    have s₁ : Y.Side c₁ a z₁ B₁ := (without_side_iff Y k₁).mp h₁
    have s₂ : Y.Side c₂ a z₂ B₂ := (without_side_iff Y k₂).mp h₂
    have s₃ : Y.Side c₃ a z₃ B₃ := (without_side_iff Y k₃).mp h₃
    have s₄ : Y.Side c₄ a z₄ B₄ := (without_side_iff Y k₄).mp h₄
    have g₁ : Y.Cfg c₁ := ⟨n₁, fun x hx => List.mem_of_mem_erase (l₁ x hx)⟩
    have g₂ : Y.Cfg c₂ := ⟨n₂, fun x hx => List.mem_of_mem_erase (l₂ x hx)⟩
    have g₃ : Y.Cfg c₃ := ⟨n₃, fun x hx => List.mem_of_mem_erase (l₃ x hx)⟩
    have g₄ : Y.Cfg c₄ := ⟨n₄, fun x hx => List.mem_of_mem_erase (l₄ x hx)⟩
    have hamem : a ∈ Y.labels.erase c := succOf_mem _ hpa'
    have ha : a ∈ Y.labels := List.mem_of_mem_erase hamem
    have hac : a ≠ c := (hnd.mem_erase_iff.mp hamem).1
    have hpc : p ≠ c := (hnd.mem_erase_iff.mp (succOf_mem_self _ hpa')).1
    by_cases hpC : succOf p Y.labels = some c
    · have hca : succOf c Y.labels = some a := by
        rw [← succOf_erase_succ _ hnd hpC]
        exact hpa'
      have haq0 : succOf a Y.labels = some q := by
        rcases p520_succOf_of_erase hnd hac haq' with h | ⟨h, -⟩
        · exact h
        · exact absurd h (succOf_asymm _ hnd hca)
      have noL : ∀ (γ : List ι), c ∉ γ → ∀ p', succOf p' Y.labels = some a → p' ∉ γ := by
        intro γ hcγ p' hp' hm
        have e : p' = c := succOf_inj _ hnd hp' hca
        exact hcγ (e ▸ hm)
      have e12 := (hY.congr3 ha g₁ g₂ a12
        (fun p' hp' => ⟨fun h => absurd h (noL c₁ k₁ p' hp'), fun h => absurd h (noL c₂ k₂ p' hp')⟩)
        (fun q' hq' => by
          rw [Option.some.inj (hq'.symm.trans haq0)]
          exact q12) s₁ s₂).2
      have e34 := (hY.congr3 ha g₃ g₄ (aUpper.symm.trans aTop)
        (fun p' hp' => ⟨fun h => absurd h (noL c₃ k₃ p' hp'), fun h => absurd h (noL c₄ k₄ p' hp')⟩)
        (fun q' hq' => by
          rw [Option.some.inj (hq'.symm.trans haq0)]
          exact q34) s₃ s₄).2
      omega
    · have hpa0 : succOf p Y.labels = some a := by
        rcases p520_succOf_of_erase hnd hpc hpa' with h | ⟨h, -⟩
        · exact h
        · exact absurd h hpC
      by_cases haC : succOf a Y.labels = some c
      · have noR : ∀ (γ : List ι), c ∉ γ → ∀ q', succOf a Y.labels = some q' → q' ∉ γ := by
          intro γ hcγ q' hq' hm
          have e : q' = c := Option.some.inj (hq'.symm.trans haC)
          exact hcγ (e ▸ hm)
        have eUpper := (hY.congr3 ha g₁ g₃ aUpper
          (fun p' hp' => by
            rw [succOf_inj _ hnd hp' hpa0]
            exact pUpper)
          (fun q' hq' => ⟨fun h => absurd h (noR c₁ k₁ q' hq'), fun h => absurd h (noR c₃ k₃ q' hq')⟩)
          s₁ s₃).2
        have e24 := (hY.congr3 ha g₂ g₄ (a12.symm.trans aTop)
          (fun p' hp' => by
            rw [succOf_inj _ hnd hp' hpa0]
            exact p24)
          (fun q' hq' => ⟨fun h => absurd h (noR c₂ k₂ q' hq'), fun h => absurd h (noR c₄ k₄ q' hq')⟩)
          s₂ s₄).2
        omega
      · have haq0 : succOf a Y.labels = some q := by
          rcases p520_succOf_of_erase hnd hac haq' with h | ⟨h, -⟩
          · exact h
          · exact absurd h haC
        exact hY.additive hpa0 haq0 n₁ n₂ n₃ n₄ g₁.2 g₂.2 g₃.2 g₄.2 a12 aUpper aTop pUpper p24 q12 q34
          s₁ s₂ s₃ s₄

theorem LenDetect.without {Y : SideSys ι α} (hY : Y.Ax) (hD : Y.LenDetect) (c : ι) :
    (Y.without c).LenDetect := by
  intro t u ht hut ρ ρ' hρ hρ' hag hu z z' B B' h h' hl
  obtain ⟨g, hcρ⟩ := without_cfg hY hρ
  obtain ⟨g', hcρ'⟩ := without_cfg hY hρ'
  exact hD t u (List.mem_of_mem_erase ht) hut ρ ρ' g g' hag hu z z' B B'
    ((without_side_iff Y hcρ).mp h) ((without_side_iff Y hcρ').mp h') hl

theorem Short.without {Y : SideSys ι α} {lam m : ℕ → ℕ} {c : ι} (hS : Y.Short lam m c)
    (hY : Y.Ax) (d : ι) : (Y.without d).Short lam m c := by
  intro γ z B hγ hz
  obtain ⟨g, hdγ⟩ := without_cfg hY hγ
  exact hS γ z B g ((without_side_iff Y hdγ).mp hz)

theorem without_slen {Y : SideSys ι α} (hY : Y.Ax) {c a : ι} (ha : a ∈ (Y.without c).labels)
    {γ : List ι} (hγ : Y.Cfg γ) (hcγ : c ∉ γ) : (Y.without c).slen a γ = Y.slen a γ := by
  have hY' := hY.without c
  have ha' : a ∈ Y.labels := List.mem_of_mem_erase ha
  obtain ⟨z, B, hz⟩ := hY.exists_side ha' hγ.1
  have hz' : (Y.without c).Side γ a z B := (without_side_iff Y hcγ).mpr hz
  rw [slen_eq hY' ha (cfg_without hY hγ hcγ) hz', slen_eq hY ha' hγ hz]

theorem without_rootOf {Y : SideSys ι α} (hY : Y.Ax) {c a : ι}
    (ha : a ∈ (Y.without c).labels) : (Y.without c).rootOf a = Y.rootOf a := by
  have hY' := hY.without c
  have ha' : a ∈ Y.labels := List.mem_of_mem_erase ha
  obtain ⟨z, B, hz⟩ := hY.exists_side ha' (γ := []) List.nodup_nil
  have hz' : (Y.without c).Side [] a z B := (without_side_iff Y (by simp)).mpr hz
  rw [root_eq hY' ha (cfg_nil _) hz', root_eq hY ha' (cfg_nil _) hz]

theorem essNonIso_without {Y : SideSys ι α} {c a₀ a₁ : ι} (h0 : a₀ ≠ c) (h1 : a₁ ≠ c) :
    (Y.without c).EssNonIso a₀ a₁ ↔ Y.EssNonIso a₀ a₁ := by
  have key : ∀ ρ : List ι, (∀ a ∈ ρ, a = a₀ ∨ a = a₁) → c ∉ ρ ∧ c ∉ toggle a₀ ρ ∧
      c ∉ toggle a₁ ρ := by
    intro ρ hρ
    have hcρ : c ∉ ρ := fun hm => (hρ c hm).elim (fun e => h0 e.symm) (fun e => h1 e.symm)
    exact ⟨hcρ, fun hm => hcρ ((mem_toggle_of_ne (Ne.symm h0)).mp hm),
      fun hm => hcρ ((mem_toggle_of_ne (Ne.symm h1)).mp hm)⟩
  constructor
  · rintro ⟨ρ, nρ, sρ, hc⟩
    obtain ⟨k0, k1, k2⟩ := key ρ sρ
    refine ⟨ρ, nρ, sρ, ?_⟩
    rcases hc with ⟨z, z', B, B', hz, hz', hne⟩ | ⟨z, z', B, B', hz, hz', hne⟩
    · exact Or.inl ⟨z, z', B, B', (without_side_iff Y k0).mp hz,
        (without_side_iff Y k1).mp hz', hne⟩
    · exact Or.inr ⟨z, z', B, B', (without_side_iff Y k0).mp hz,
        (without_side_iff Y k2).mp hz', hne⟩
  · rintro ⟨ρ, nρ, sρ, hc⟩
    obtain ⟨k0, k1, k2⟩ := key ρ sρ
    refine ⟨ρ, nρ, sρ, ?_⟩
    rcases hc with ⟨z, z', B, B', hz, hz', hne⟩ | ⟨z, z', B, B', hz, hz', hne⟩
    · exact Or.inl ⟨z, z', B, B', (without_side_iff Y k0).mpr hz,
        (without_side_iff Y k1).mpr hz', hne⟩
    · exact Or.inr ⟨z, z', B, B', (without_side_iff Y k0).mpr hz,
        (without_side_iff Y k2).mpr hz', hne⟩

theorem without_slen_far {Y : SideSys ι α} (hY : Y.Ax) {c x : ι} (hx : x ∈ Y.labels)
    (hxc : x ≠ c) (h1 : succOf x Y.labels ≠ some c) (h2 : succOf c Y.labels ≠ some x)
    {δ δ' : List ι} (hδ : Y.Cfg δ) (hδ' : Y.Cfg δ') (hcδ' : c ∉ δ')
    (hm : ∀ y, y ≠ c → (y ∈ δ' ↔ y ∈ δ)) : (Y.without c).slen x δ' = Y.slen x δ := by
  have hx' : x ∈ (Y.without c).labels := hY.nodup.mem_erase_iff.mpr ⟨hxc, hx⟩
  rw [without_slen hY hx' hδ' hcδ']
  apply slen_congr hY hx hδ' hδ (hm x hxc)
  · intro p hp
    exact hm p (fun e => h2 (e ▸ hp))
  · intro q hq
    exact hm q (fun e => h1 (e ▸ hq))

theorem cand_without {Y : SideSys ι α} (hY : Y.Ax) {lam m : ℕ → ℕ} {c : ι}
    (hS : Y.Short lam m c) {kind : Bool} {seq σ : List ι}
    (h : Y.Cand lam m kind seq σ) (h0 : seq[0]? ≠ some c) (h1 : seq[1]? ≠ some c) :
    ∃ seq' σ', (Y.without c).Cand lam m kind seq' σ' ∧ seq'[0]? = seq[0]? ∧
      seq'[1]? = seq[1]? ∧ (∀ x, x ≠ c → (x ∈ σ' ↔ x ∈ σ)) ∧
      (seq' = seq ∨ seq = seq' ++ [c]) := by
  have hnd := hY.nodup
  have hY' := hY.without c
  have hcons := h.common.consecutive
  obtain ⟨d, hd⟩ := getElem?_of_infix hcons
  have hσ : Y.Cfg σ := ⟨h.common.nodup, fun x hx => hcons.subset (h.common.sub x hx)⟩
  have hml : ∀ (p : ℕ) (a : ι), seq[p]? = some a → a ∈ Y.labels :=
    fun p a hp => hcons.subset (List.mem_of_getElem? hp)
  have snd : seq.Nodup := hnd.sublist hcons.sublist
  have memL' : ∀ x, x ∈ Y.labels → x ≠ c → x ∈ (Y.without c).labels :=
    fun x hx hxc => hnd.mem_erase_iff.mpr ⟨hxc, hx⟩
  by_cases hcs : c ∈ seq
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hcs
    have hilt := lt_of_getElem? hi
    have hi2 : 2 ≤ i := by
      by_contra hlt
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact h0 hi
      · exact h1 hi
    have hlast : i + 1 = seq.length := by
      by_contra hne
      have hlt : i + 1 < seq.length := by omega
      obtain ⟨a, ha⟩ : ∃ a, seq[i + 1]? = some a := ⟨seq[i + 1], List.getElem?_eq_getElem hlt⟩
      by_cases hcσ : c ∈ σ
      · obtain ⟨z, B, hz, hle⟩ := h.c2 i c (by omega) hlt hi
        have := (hS σ z B hσ hz).2 hcσ i
        omega
      · have hi' : seq[i + 1 - 1]? = some c := by simpa using hi
        obtain ⟨z, B, hz, hlt'⟩ := h.common.c4 (i + 1) a c (by omega) ha hi'
        have hac : a ≠ c := fun e => by
          rw [e] at ha
          have := nodup_getElem?_inj seq _ _ snd ha hi
          omega
        have hcg : c ∉ toggle a σ := fun hm => hcσ ((mem_toggle_of_ne (Ne.symm hac)).mp hm)
        have := (hS _ z B (hσ.tog (hml _ _ ha)) hz).1 hcg (i + 1 - 1)
        omega
    have hci : seq[i] = c := by
      rw [List.getElem?_eq_getElem hilt] at hi
      exact Option.some.inj hi
    have hseq : seq = seq.take i ++ [c] := by
      have e1 : seq.drop i = [c] := by
        rw [List.drop_eq_getElem_cons hilt, hci, List.drop_eq_nil_of_le (by omega)]
      calc seq = seq.take i ++ seq.drop i := (List.take_append_drop i seq).symm
        _ = seq.take i ++ [c] := by rw [e1]
    set s := seq.take i with hs_def
    have hslen : s.length = i := by
      have := congrArg List.length hseq
      simp only [List.length_append, List.length_singleton] at this
      omega
    have hsget : ∀ p, p < i → s[p]? = seq[p]? := by
      intro p hp
      rw [hseq, List.getElem?_append_left (by omega)]
    obtain ⟨a', ha'⟩ : ∃ a', seq[i - 1]? = some a' :=
      ⟨seq[i - 1], List.getElem?_eq_getElem (by omega)⟩
    have hgl : s.getLast? = some a' := by
      rw [List.getLast?_eq_getElem?, hslen, hsget _ (by omega)]
      exact ha'
    have hgl0 : seq.getLast? = some c := by
      rw [List.getLast?_eq_getElem?, show seq.length - 1 = i by omega]
      exact hi
    obtain ⟨zc, Bc, hzc, hcmp⟩ := h.last c hgl0
    have hσ' : Y.Cfg (σ.erase c) := hσ.erase c
    have hcσ' : c ∉ σ.erase c := not_mem_erase_self h.common.nodup c
    have hσ'Y' : (Y.without c).Cfg (σ.erase c) := cfg_without hY hσ' hcσ'
    have mσ' : ∀ y, y ≠ c → (y ∈ σ.erase c ↔ y ∈ σ) := fun y hy => List.mem_erase_of_ne hy
    have hfar : ∀ (p : ℕ) (x : ι), seq[p]? = some x → p + 2 ≤ i →
        x ≠ c ∧ succOf x Y.labels ≠ some c ∧ succOf c Y.labels ≠ some x :=
      fun p x hx hp => p520_far hnd hd hx hi hp
    have hne_c : ∀ (p : ℕ) (x : ι), seq[p]? = some x → p < i → x ≠ c := by
      intro p x hx hp e
      rw [e] at hx
      have := nodup_getElem?_inj seq _ _ snd hx hi
      omega
    have ha'L := hml _ _ ha'
    have ha'c := hne_c _ _ ha' (by omega)
    have hroot' : ∀ x, x ∈ Y.labels → x ≠ c → (Y.without c).rootOf x = Y.rootOf x :=
      fun x hx hxc => without_rootOf hY (memL' x hx hxc)
    obtain ⟨hL, htie⟩ := h.lc hY
    have hlast' : Cmp kind (2 * (Y.without c).slen a' (σ.erase c))
        (lam (m (s.length - 1)) * (Y.without c).rootOf a') := by
      rw [without_slen hY (memL' _ ha'L ha'c) hσ' hcσ', hroot' _ ha'L ha'c, hslen]
      by_cases hcσ : c ∈ σ
      · have hk : kind = false := by
          have hb := (hS σ zc Bc hσ hzc).2 hcσ (seq.length - 1)
          cases kind
          · rfl
          · exact absurd (cmp_true.mp hcmp) (by omega)
        rw [hk]
        have k := hL.c4 i c a' hi2 hi ha'
        have e : toggle c σ = σ.erase c := by simp [toggle, hcσ]
        rw [e] at k
        exact cmp_false.mpr k
      · have hk : kind = true := by
          have hb := (hS σ zc Bc hσ hzc).1 hcσ (seq.length - 1)
          cases kind
          · exact absurd (cmp_false.mp hcmp) (by omega)
          · rfl
        rw [hk, List.erase_of_not_mem hcσ]
        exact cmp_true.mpr (hL.c2 (i - 1) a' (by omega) (by omega) ha')
    have hcons' : s <:+: (Y.without c).labels := by
      have : s ++ [c] <:+: Y.labels := by rw [← hseq]; exact hcons
      exact p520_infix_erase_last hnd this
    have hs0 : s[0]? = seq[0]? := hsget 0 (by omega)
    have hs1 : s[1]? = seq[1]? := hsget 1 (by omega)
    have hLC : (Y.without c).LC lam m kind s (σ.erase c) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      ·
        intro a₀ a₁ e0 e1
        rw [hs0] at e0
        rw [hs1] at e1
        have ha₀ := hml _ _ e0
        have ha₁ := hml _ _ e1
        have h0c := hne_c _ _ e0 (by omega)
        have h1c := hne_c _ _ e1 (by omega)
        have h01 : a₀ ≠ a₁ := fun e => by
          rw [e] at e0
          have := nodup_getElem?_inj seq _ _ snd e0 e1
          omega
        have hc0 : c ∉ toggle a₀ (σ.erase c) :=
          fun hm => hcσ' ((mem_toggle_of_ne (Ne.symm h0c)).mp hm)
        rw [without_slen hY (memL' _ ha₁ h1c) hσ' hcσ',
          without_slen hY (memL' _ ha₁ h1c) (hσ'.tog ha₀) hc0]
        have k := hL.c3 a₀ a₁ e0 e1
        by_cases hcσ : c ∈ σ
        · have e : σ.erase c = toggle c σ := by simp [toggle, hcσ]
          rw [e]
          have hadd := slen_add hY ha₁ ha₀ (hml _ _ hi) h01 (Ne.symm h1c) h0c hσ
          omega
        · rw [List.erase_of_not_mem hcσ]
          exact k
      ·
        intro p a a'' hp ha ha''
        have hpi : p < i := by have := lt_of_getElem? ha; omega
        rw [hsget _ hpi] at ha
        rw [hsget _ (by omega)] at ha''
        have hac := hne_c _ _ ha hpi
        obtain ⟨f1, f2, f3⟩ := hfar _ _ ha'' (by omega)
        have hca : c ∉ toggle a (σ.erase c) :=
          fun hm => hcσ' ((mem_toggle_of_ne (Ne.symm hac)).mp hm)
        rw [without_slen_far hY (hml _ _ ha'') f1 f2 f3 (hσ.tog (hml _ _ ha))
          (hσ'.tog (hml _ _ ha)) hca (fun y hy => by
            rw [mem_toggle_iff (hσ.erase c).1, mem_toggle_iff hσ.1, mσ' y hy]),
          hroot' _ (hml _ _ ha'') f1]
        exact hL.c4 p a a'' hp ha ha''
      ·
        intro p a hp hlt ha
        rw [hslen] at hlt
        rw [hsget _ (by omega)] at ha
        obtain ⟨f1, f2, f3⟩ := hfar _ _ ha (by omega)
        rw [without_slen_far hY (hml _ _ ha) f1 f2 f3 hσ hσ' hcσ' mσ',
          hroot' _ (hml _ _ ha) f1]
        exact hL.c2 p a hp (by omega) ha
      ·
        intro x hx
        rw [hgl] at hx
        rw [← Option.some.inj hx]
        exact hlast'
      ·
        intro x ℓ hx hr
        rw [hgl] at hx
        rw [← Option.some.inj hx] at hr ⊢
        have hℓ' := mem_of_rightOf hr
        have hℓc : ℓ ≠ c := (without_mem hY hℓ').1
        have hrL : RightOf Y.labels a' ℓ := p520_rightOf_of_erase hr
        obtain ⟨n1, n2⟩ := rightOf_not_pred hnd (hd _ _ ha') hrL
        have hsa : succOf a' Y.labels = some c := by
          apply seq_succ hnd hd ha'
          rw [show i - 1 + 1 = i by omega]
          exact hi
        have hcℓ : c ∉ toggle ℓ (σ.erase c) :=
          fun hm => hcσ' ((mem_toggle_of_ne (Ne.symm hℓc)).mp hm)
        have e : (Y.without c).slen a' (toggle ℓ (σ.erase c)) =
            (Y.without c).slen a' (σ.erase c) := by
          rw [without_slen hY (memL' _ ha'L ha'c) (hσ'.tog (without_mem hY hℓ').2) hcℓ,
            without_slen hY (memL' _ ha'L ha'c) hσ' hcσ']
          exact slen_toggle_far hY ha'L (without_mem hY hℓ').2 hσ' n1 n2
            (fun e => hℓc (Option.some.inj (e.symm.trans hsa)))
        rw [e]
        exact hlast'
    have htie' : ∀ a₀ a₁, s[0]? = some a₀ → s[1]? = some a₁ →
        (Y.without c).slen a₁ (toggle a₀ (σ.erase c)) = (Y.without c).slen a₁ (σ.erase c) →
        a₀ ∉ σ.erase c := by
      intro a₀ a₁ e0 e1 heq hm
      rw [hs0] at e0
      rw [hs1] at e1
      have ha₀ := hml _ _ e0
      have ha₁ := hml _ _ e1
      have h0c := hne_c _ _ e0 (by omega)
      have h1c := hne_c _ _ e1 (by omega)
      have h01 : a₀ ≠ a₁ := fun e => by
        rw [e] at e0
        have := nodup_getElem?_inj seq _ _ snd e0 e1
        omega
      have hc0 : c ∉ toggle a₀ (σ.erase c) :=
        fun hm' => hcσ' ((mem_toggle_of_ne (Ne.symm h0c)).mp hm')
      rw [without_slen hY (memL' _ ha₁ h1c) hσ' hcσ',
        without_slen hY (memL' _ ha₁ h1c) (hσ'.tog ha₀) hc0] at heq
      apply htie a₀ a₁ e0 e1 ?_ ((mσ' a₀ h0c).mp hm)
      by_cases hcσ : c ∈ σ
      · have e : σ.erase c = toggle c σ := by simp [toggle, hcσ]
        rw [e] at heq
        have hadd := slen_add hY ha₁ ha₀ (hml _ _ hi) h01 (Ne.symm h1c) h0c hσ
        omega
      · rw [List.erase_of_not_mem hcσ] at heq
        exact heq
    have hc1' : ∀ a₀ a₁, s[0]? = some a₀ → s[1]? = some a₁ →
        (Y.without c).EssNonIso a₀ a₁ := by
      intro a₀ a₁ e0 e1
      rw [hs0] at e0
      rw [hs1] at e1
      exact (essNonIso_without (hne_c _ _ e0 (by omega)) (hne_c _ _ e1 (by omega))).mpr
        (h.common.c1 a₀ a₁ e0 e1)
    have hsub' : ∀ a ∈ σ.erase c, a ∈ s := by
      intro a ha
      have hac : a ≠ c := fun e => hcσ' (e ▸ ha)
      have := h.common.sub a ((mσ' a hac).mp ha)
      rw [hseq] at this
      rcases List.mem_append.mp this with h' | h'
      · exact h'
      · exact absurd (List.mem_singleton.mp h') hac
    refine ⟨s, σ.erase c, cand_of_lc hY' hcons' (by omega) hsub' (h.common.nodup.erase c) hc1'
      hLC htie', hs0, hs1, mσ', Or.inr hseq⟩
  · have hcσ : c ∉ σ := fun hm => hcs (h.common.sub c hm)
    have tr : ∀ γ, c ∉ γ → ∀ a z B, Y.Side γ a z B → (Y.without c).Side γ a z B :=
      fun γ hγ a z B h => (without_side_iff Y hγ).mpr h
    have hcL : ∀ x, x ∈ seq → x ≠ c := fun x hx e => hcs (e ▸ hx)
    have hct : ∀ a, a ∈ seq → c ∉ toggle a σ :=
      fun a ha hm => hcσ ((mem_toggle_of_ne (Ne.symm (hcL a ha))).mp hm)
    refine ⟨seq, σ, ⟨⟨p520_infix_erase hcons hcs, h.common.two, h.common.sub, h.common.nodup,
      ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, rfl, rfl, fun x _ => Iff.rfl, Or.inl rfl⟩
    · intro a₀ a₁ e0 e1
      exact (essNonIso_without (hcL a₀ (List.mem_of_getElem? e0))
        (hcL a₁ (List.mem_of_getElem? e1))).mpr (h.common.c1 a₀ a₁ e0 e1)
    · intro a₀ a₁ e0 e1
      obtain ⟨z, z', B, B', hz, hz', hle, ht⟩ := h.common.c3 a₀ a₁ e0 e1
      exact ⟨z, z', B, B', tr σ hcσ _ _ _ hz, tr _ (hct a₀ (List.mem_of_getElem? e0)) _ _ _ hz',
        hle, ht⟩
    · intro p a a'' hp ha ha''
      obtain ⟨z, B, hz, hlt⟩ := h.common.c4 p a a'' hp ha ha''
      exact ⟨z, B, tr _ (hct a (List.mem_of_getElem? ha)) _ _ _ hz, hlt⟩
    · intro p a hp hlt ha
      obtain ⟨z, B, hz, hle⟩ := h.c2 p a hp hlt ha
      exact ⟨z, B, tr σ hcσ _ _ _ hz, hle⟩
    · intro a ha
      obtain ⟨z, B, hz, hle⟩ := h.last a ha
      exact ⟨z, B, tr σ hcσ _ _ _ hz, hle⟩
    · intro a ℓ ha hr
      obtain ⟨z, B, hz, hle⟩ := h.c5 a ℓ ha (p520_rightOf_of_erase hr)
      have hℓc : ℓ ≠ c := (without_mem hY (mem_of_rightOf hr)).1
      have hcℓ : c ∉ ℓ :: σ := by
        intro hm
        rcases List.mem_cons.mp hm with e | e
        · exact hℓc e.symm
        · exact hcσ e
      exact ⟨z, B, tr _ hcℓ _ _ _ hz, hle⟩

theorem hasSeq_without_iff {Y : SideSys ι α} (hY : Y.Ax) {lam m : ℕ → ℕ} {c : ι}
    (hS : Y.Short lam m c) {a q : ι} (haq : succOf a Y.labels = some q) (hac : a ≠ c)
    (hqc : q ≠ c) (kind f : Bool) :
    Y.HasSeq lam m kind a q f ↔ (Y.without c).HasSeq lam m kind a q f := by
  have na : some a ≠ some c := fun e => hac (Option.some.inj e)
  have nq : some q ≠ some c := fun e => hqc (Option.some.inj e)
  constructor
  · rintro ⟨seq, σ, h, h0, h1, hf⟩
    obtain ⟨seq', σ', h', e0, e1, hm, -⟩ :=
      cand_without hY hS h (by rw [h0]; exact na) (by rw [h1]; exact nq)
    exact ⟨seq', σ', h', e0.trans h0, e1.trans h1, (hm q hqc).trans hf⟩
  · rintro ⟨seq', σ', h', h0', h1', hf'⟩
    have hE : Y.EssNonIso a q := (essNonIso_without hac hqc).mp (h'.common.c1 a q h0' h1')
    obtain ⟨seq, σ, κ, h, h0, h1, hf⟩ := exists_cand hY lam m haq hE f
    obtain ⟨seq'', σ'', h'', e0, -, hm, -⟩ :=
      cand_without hY hS h (by rw [h0]; exact na) (by rw [h1]; exact nq)
    have hk := (Cand.unique_full (hY.without c) h' h'' h0' (e0.trans h0) h1'
      (hf'.trans (hf.symm.trans (hm q hqc).symm))).2.2
    rw [hk]
    exact ⟨seq, σ, h, h0, h1, hf⟩

theorem not_certR_short {Y : SideSys ι α} {lam m : ℕ → ℕ} {c a : ι} (hS : Y.Short lam m c) :
    ¬ Y.CertR lam m a c true := by
  rintro ⟨seq, σ, h, -, h1, hf⟩
  have hcσ : c ∈ σ := hf.mpr rfl
  have hσ : Y.Cfg σ :=
    ⟨h.common.nodup, fun x hx => h.common.consecutive.subset (h.common.sub x hx)⟩
  have h2 := h.common.two
  by_cases hlen : seq.length = 2
  · have hgl : seq.getLast? = some c := by
      rw [List.getLast?_eq_getElem?, hlen]
      exact h1
    obtain ⟨z, B, hz, hcmp⟩ := h.last c hgl
    have := (hS σ z B hσ hz).2 hcσ (seq.length - 1)
    exact absurd (cmp_true.mp hcmp) (by omega)
  · obtain ⟨z, B, hz, hle⟩ := h.c2 1 c le_rfl (by omega) h1
    have := (hS σ z B hσ hz).2 hcσ 1
    omega

theorem certR_short {Y : SideSys ι α} (hY : Y.Ax) {lam m : ℕ → ℕ} {c a : ι}
    (hS : Y.Short lam m c) (hac : succOf a Y.labels = some c) (hE : Y.EssNonIso a c) :
    Y.CertR lam m a c false := by
  obtain ⟨seq, σ, kind, h, h0, h1, hf⟩ := exists_cand hY lam m hac hE false
  have hcσ : c ∉ σ := fun hm => Bool.false_ne_true (hf.mp hm)
  have hσ : Y.Cfg σ :=
    ⟨h.common.nodup, fun x hx => h.common.consecutive.subset (h.common.sub x hx)⟩
  have h2 := h.common.two
  cases kind
  · exfalso
    by_cases hlen : seq.length = 2
    · have hgl : seq.getLast? = some c := by
        rw [List.getLast?_eq_getElem?, hlen]
        exact h1
      obtain ⟨z, B, hz, hcmp⟩ := h.last c hgl
      have := (hS σ z B hσ hz).1 hcσ (seq.length - 1)
      exact absurd (cmp_false.mp hcmp) (by omega)
    · have hlt : 2 < seq.length := by omega
      obtain ⟨a₂, ha₂⟩ : ∃ a₂, seq[2]? = some a₂ := ⟨seq[2], List.getElem?_eq_getElem hlt⟩
      obtain ⟨z, B, hz, hlt'⟩ := h.common.c4 2 a₂ c le_rfl ha₂ h1
      have snd : seq.Nodup := hY.nodup.sublist h.common.consecutive.sublist
      have h2c : a₂ ≠ c := fun e => by
        rw [e] at ha₂
        have := nodup_getElem?_inj seq _ _ snd ha₂ h1
        omega
      have hct : c ∉ toggle a₂ σ := fun hm => hcσ ((mem_toggle_of_ne (Ne.symm h2c)).mp hm)
      have hσ' := hσ.tog (h.common.consecutive.subset (List.mem_of_getElem? ha₂))
      have := (hS _ z B hσ' hz).1 hct (2 - 1)
      omega
  · exact ⟨seq, σ, h, h0, h1, hf⟩

theorem not_essNonIso_far {Y : SideSys ι α} (hY : Y.Ax) (hD : Y.LenDetect) {a b : ι}
    (ha : a ∈ Y.labels) (hb : b ∈ Y.labels) (hab : a ≠ b) (h1 : succOf a Y.labels ≠ some b)
    (h2 : succOf b Y.labels ≠ some a) : ¬ Y.EssNonIso a b := by
  rintro ⟨ρ, nρ, sρ, hc⟩
  have hρ : Y.Cfg ρ := ⟨nρ, fun x hx => (sρ x hx).elim (fun e => e ▸ ha) (fun e => e ▸ hb)⟩
  rcases hc with ⟨z, z', B, B', hz, hz', hne⟩ | ⟨z, z', B, B', hz, hz', hne⟩
  · have hl : z.length = z'.length := by
      rw [← slen_eq hY hb hρ hz, ← slen_eq hY hb (hρ.tog ha) hz']
      exact (slen_toggle_far hY hb ha hρ hab h1 h2).symm
    refine hne (hD b a hb hab ρ (toggle a ρ) hρ (hρ.tog ha)
      (fun x hx => (mem_toggle_of_ne hx).symm) ?_ z z' B B' hz hz' hl)
    rw [mem_toggle_self nρ]
    tauto
  · have hl : z.length = z'.length := by
      rw [← slen_eq hY ha hρ hz, ← slen_eq hY ha (hρ.tog hb) hz']
      exact (slen_toggle_far hY ha hb hρ (Ne.symm hab) h2 h1).symm
    refine hne (hD a b ha (Ne.symm hab) ρ (toggle b ρ) hρ (hρ.tog hb)
      (fun x hx => (mem_toggle_of_ne hx).symm) ?_ z z' B B' hz hz' hl)
    rw [mem_toggle_self nρ]
    tauto

theorem admSide_congr {Y : SideSys ι α} {lam m : ℕ → ℕ} {a : ι} {γ γ' : List ι}
    (h : ∀ q, succOf a Y.labels = some q → (q ∈ γ ↔ q ∈ γ')) :
    Y.AdmSide lam m a γ ↔ Y.AdmSide lam m a γ' := by
  unfold AdmSide
  constructor
  · intro H q hq
    obtain ⟨h1, h2⟩ := H q hq
    exact ⟨fun hm => h1 ((h q hq).mpr hm), fun hm => h2 (fun hm' => hm ((h q hq).mp hm'))⟩
  · intro H q hq
    obtain ⟨h1, h2⟩ := H q hq
    exact ⟨fun hm => h1 ((h q hq).mp hm), fun hm => h2 (fun hm' => hm ((h q hq).mpr hm'))⟩

theorem admSide_without {Y : SideSys ι α} (hY : Y.Ax) {lam m : ℕ → ℕ} {c a : ι}
    (hS : Y.Short lam m c) (hac : a ≠ c) (hR : succOf a Y.labels ≠ some c) (γ : List ι) :
    Y.AdmSide lam m a γ ↔ (Y.without c).AdmSide lam m a γ := by
  have e : ∀ q, succOf a (Y.without c).labels = some q ↔ succOf a Y.labels = some q := by
    intro q
    show succOf a (Y.labels.erase c) = some q ↔ _
    rw [succOf_erase (Ne.symm hac) _ hR]
  have hqc : ∀ q, succOf a Y.labels = some q → q ≠ c := fun q hq e' => hR (e' ▸ hq)
  unfold AdmSide
  constructor
  · intro H q hq
    have hq' := (e q).mp hq
    obtain ⟨h1, h2⟩ := H q hq'
    refine ⟨fun hm => ?_, fun hm hE => ?_⟩
    · obtain ⟨hE, hC⟩ := h1 hm
      exact ⟨(essNonIso_without hac (hqc q hq')).mpr hE,
        (hasSeq_without_iff hY hS hq' hac (hqc q hq') true true).mp hC⟩
    · exact (hasSeq_without_iff hY hS hq' hac (hqc q hq') true false).mp
        (h2 hm ((essNonIso_without hac (hqc q hq')).mp hE))
  · intro H q hq
    have hq' := (e q).mpr hq
    obtain ⟨h1, h2⟩ := H q hq'
    refine ⟨fun hm => ?_, fun hm hE => ?_⟩
    · obtain ⟨hE, hC⟩ := h1 hm
      exact ⟨(essNonIso_without hac (hqc q hq)).mp hE,
        (hasSeq_without_iff hY hS hq hac (hqc q hq) true true).mpr hC⟩
    · exact (hasSeq_without_iff hY hS hq hac (hqc q hq) true false).mpr
        (h2 hm ((essNonIso_without hac (hqc q hq)).mpr hE))

theorem admSide_short {Y : SideSys ι α} (hY : Y.Ax) (hD : Y.LenDetect) {lam m : ℕ → ℕ}
    {c a : ι} (hS : Y.Short lam m c) (hac : succOf a Y.labels = some c) (γ : List ι) :
    (Y.AdmSide lam m a γ ↔ c ∉ γ) ∧
      ((Y.without c).AdmSide lam m a γ ↔ ∀ q, succOf c Y.labels = some q → q ∉ γ) := by
  have hnd := hY.nodup
  have ha : a ∈ Y.labels := succOf_mem_self _ hac
  have hac' : a ≠ c := succOf_ne _ hnd hac
  refine ⟨⟨fun H hm => not_certR_short hS ((H c hac).1 hm).2, fun hc q hq => ?_⟩, ?_⟩
  · have e : q = c := Option.some.inj (hq.symm.trans hac)
    rw [e]
    exact ⟨fun hm => absurd hm hc, fun _ hE => certR_short hY hS hac hE⟩
  · have e : ∀ q, succOf a (Y.without c).labels = some q ↔ succOf c Y.labels = some q := by
      intro q
      show succOf a (Y.labels.erase c) = some q ↔ _
      rw [succOf_erase_succ _ hnd hac]
    have hnE : ∀ q, succOf c Y.labels = some q → ¬ (Y.without c).EssNonIso a q := by
      intro q hcq hE
      have hqc : q ≠ c := (succOf_ne _ hnd hcq).symm
      have hqL : q ∈ Y.labels := succOf_mem _ hcq
      have haq : a ≠ q := by
        intro e'
        rw [← e'] at hcq
        exact succOf_asymm _ hnd hac hcq
      refine not_essNonIso_far hY hD ha hqL haq ?_ ?_ ((essNonIso_without hac' hqc).mp hE)
      · intro e'
        exact hqc (Option.some.inj (e'.symm.trans hac))
      · intro e'
        exact p520_no_cycle3 hnd hac hcq e'
    unfold AdmSide
    constructor
    · intro H q hq hm
      exact hnE q hq ((H q ((e q).mpr hq)).1 hm).1
    · intro H q hq
      have hq' := (e q).mp hq
      exact ⟨fun hm => absurd hm (H q hq'), fun _ hE => absurd hE (hnE q hq')⟩

theorem Short.rev {Y : SideSys ι α} {lam m : ℕ → ℕ} {c : ι} (hS : Y.Short lam m c) :
    Y.rev.Short lam m c :=
  fun γ z B hγ hz => hS γ z B (cfg_rev hγ) hz

theorem LenDetect.rev {Y : SideSys ι α} (hD : Y.LenDetect) : Y.rev.LenDetect := by
  intro t u ht hut ρ ρ' hρ hρ' hag hu z z' B B' h h' hl
  exact hD t u (SideSys.mem_of_mem_rev ht) hut ρ ρ' (cfg_rev hρ) (cfg_rev hρ') hag hu z z' B B'
    h h' hl

theorem LenDetect.shift {Y : SideSys ι α} (hD : Y.LenDetect) {β : List ι} (hβ : Y.Cfg β) :
    (Y.shift β).LenDetect := by
  intro t u ht hut ρ ρ' hρ hρ' hag hu z z' B B' h h' hl
  obtain ⟨δ, nδ, mδ, hδ⟩ := h
  obtain ⟨δ', nδ', mδ', hδ'⟩ := h'
  refine hD t u ht hut δ δ' (cfg_of_frame hβ.2 hρ.2 nδ mδ) (cfg_of_frame hβ.2 hρ'.2 nδ' mδ')
    ?_ ?_ z z' B B' hδ hδ' hl
  · intro x hx
    rw [mδ x, mδ' x, hag x hx]
  · rw [mδ u, mδ' u]
    tauto

theorem Short.shift {Y : SideSys ι α} {lam m : ℕ → ℕ} {c : ι} (hS : Y.Short lam m c)
    {β : List ι} (hβ : Y.Cfg β) (hcβ : c ∉ β) : (Y.shift β).Short lam m c := by
  intro γ z B hγ hz
  obtain ⟨δ, nδ, mδ, hδ⟩ := hz
  have hδc : Y.Cfg δ := cfg_of_frame hβ.2 hγ.2 nδ mδ
  have e : c ∈ δ ↔ c ∈ γ := by
    rw [mδ c]
    tauto
  obtain ⟨k1, k2⟩ := hS δ z B hδc hδ
  exact ⟨fun h => k1 (fun h' => h (e.mp h')), fun h => k2 (e.mpr h)⟩

theorem rev_without {Y : SideSys ι α} (hY : Y.Ax) (c : ι) :
    (Y.without c).rev = Y.rev.without c := by
  show (⟨(Y.labels.erase c).reverse, (Y.without c).Side⟩ : SideSys ι α) =
    ⟨Y.labels.reverse.erase c, (Y.without c).Side⟩
  rw [p520_reverse_erase hY.nodup c]

theorem lenUV_without_aux {Y : SideSys ι α} (hY : Y.Ax) (hD : Y.LenDetect) {lam m : ℕ → ℕ}
    {c a : ι} (hS : Y.Short lam m c) (ha : a ∈ (Y.without c).labels)
    (hcl : succOf c Y.labels ≠ some a) :
    (∀ N, Y.LenU lam m a N ↔ (Y.without c).LenU lam m a N) ∧
      (∀ N, Y.LenV lam m a N ↔ (Y.without c).LenV lam m a N) := by
  have hnd := hY.nodup
  have hY' := hY.without c
  obtain ⟨hac, haL⟩ := without_mem hY ha
  have hRrev : succOf a Y.rev.labels ≠ some c := fun e => hcl ((succOf_reverse hnd).mp e)
  have hrevA : ∀ γ, Y.rev.AdmSide lam m a γ ↔ (Y.without c).rev.AdmSide lam m a γ := by
    intro γ
    rw [rev_without hY c]
    exact admSide_without hY.rev hS.rev hac hRrev γ
  have slenEq : ∀ δ δ', Y.Cfg δ → Y.Cfg δ' →
      (∀ x, (x = a ∨ succOf x Y.labels = some a ∨ succOf a Y.labels = some x) →
        (x ∈ δ ↔ x ∈ δ')) → Y.slen a δ = Y.slen a δ' := by
    intro δ δ' h1 h2 hx
    exact slen_congr hY haL h1 h2 (hx a (Or.inl rfl)) (fun p hp => hx p (Or.inr (Or.inl hp)))
      (fun q hq => hx q (Or.inr (Or.inr hq)))
  have consEq : ∀ (δ δ' : List ι) (x : ι), (x ≠ a → (x ∈ δ ↔ x ∈ δ')) →
      (x ∈ a :: δ ↔ x ∈ a :: δ') := by
    intro δ δ' x hx
    by_cases hxa : x = a
    · simp [hxa]
    · rw [mem_cons_iff_of_ne hxa, mem_cons_iff_of_ne hxa]
      exact hx hxa
  have bwd : ∀ γ, (Y.without c).Adm lam m a γ → Y.Adm lam m a γ ∧ c ∉ γ := by
    intro γ hA
    obtain ⟨n, l, haγ, hR, hL⟩ := hA
    have hcγ : c ∉ γ := without_not_mem hY l
    refine ⟨⟨n, fun x hx => List.mem_of_mem_erase (l x hx), haγ, ?_, (hrevA γ).mpr hL⟩, hcγ⟩
    by_cases hC : succOf a Y.labels = some c
    · exact (admSide_short hY hD hS hC γ).1.mpr hcγ
    · exact (admSide_without hY hS hac hC γ).mpr hR
  have fwd : ∀ γ, Y.Adm lam m a γ → ∃ γ', (Y.without c).Adm lam m a γ' ∧ c ∉ γ' ∧
      Y.slen a γ' = Y.slen a γ ∧ Y.slen a (a :: γ') = Y.slen a (a :: γ) := by
    intro γ hA
    obtain ⟨n, l, haγ, hR, hL⟩ := hA
    have hγ : Y.Cfg γ := ⟨n, l⟩
    by_cases hC : succOf a Y.labels = some c
    · have hcγ : c ∉ γ := (admSide_short hY hD hS hC γ).1.mp hR
      have mem' : ∀ x, x ∈ γ.filter (fun x => decide (succOf c Y.labels ≠ some x)) ↔
          x ∈ γ ∧ succOf c Y.labels ≠ some x := by
        intro x
        simp
      have keep : ∀ x, (x = a ∨ succOf x Y.labels = some a ∨ succOf a Y.labels = some x) →
          (x ∈ γ.filter (fun x => decide (succOf c Y.labels ≠ some x)) ↔ x ∈ γ) := by
        intro x hx
        rw [mem' x]
        refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
        intro e
        rcases hx with rfl | hx | hx
        · exact hcl e
        · exact p520_no_cycle3 hnd hx hC e
        · have : x = c := Option.some.inj (hx.symm.trans hC)
          rw [this] at e
          exact succOf_ne _ hnd e rfl
      set γ' := γ.filter (fun x => decide (succOf c Y.labels ≠ some x)) with hγ'def
      have hγ'Y : Y.Cfg γ' := ⟨n.filter _, fun x hx => l x ((mem' x).mp hx).1⟩
      have hcγ' : c ∉ γ' := fun hm => hcγ ((mem' c).mp hm).1
      have haγ' : a ∉ γ' := fun hm => haγ ((mem' a).mp hm).1
      refine ⟨γ', ⟨hγ'Y.1, (cfg_without hY hγ'Y hcγ').2, haγ', ?_, ?_⟩, hcγ', ?_, ?_⟩
      · exact (admSide_short hY hD hS hC γ').2.mpr (fun q hq hm => ((mem' q).mp hm).2 hq)
      · refine (hrevA γ').mp ((admSide_congr ?_).mp hL)
        intro q hq
        exact (keep q (Or.inr (Or.inl ((succOf_reverse hnd).mp hq)))).symm
      · exact slenEq _ _ hγ'Y hγ keep
      · exact slenEq _ _ (hγ'Y.cons haL haγ') (hγ.cons haL haγ)
          (fun x hx => consEq _ _ x (fun _ => keep x hx))
    · have keep : ∀ x, x ≠ c → (x ∈ γ.erase c ↔ x ∈ γ) := fun x hx => List.mem_erase_of_ne hx
      have hcγ' : c ∉ γ.erase c := not_mem_erase_self n c
      have hγ'Y : Y.Cfg (γ.erase c) := hγ.erase c
      have haγ' : a ∉ γ.erase c := fun hm => haγ ((keep a hac).mp hm)
      have nb : ∀ x, (x = a ∨ succOf x Y.labels = some a ∨ succOf a Y.labels = some x) → x ≠ c := by
        intro x hx e
        rw [e] at hx
        rcases hx with hx | hx | hx
        · exact hac hx.symm
        · exact hcl hx
        · exact hC hx
      refine ⟨γ.erase c, ⟨hγ'Y.1, (cfg_without hY hγ'Y hcγ').2, haγ', ?_, ?_⟩, hcγ', ?_, ?_⟩
      · refine (admSide_without hY hS hac hC _).mp ((admSide_congr ?_).mp hR)
        intro q hq
        exact (keep q (nb q (Or.inr (Or.inr hq)))).symm
      · refine (hrevA _).mp ((admSide_congr ?_).mp hL)
        intro q hq
        exact (keep q (nb q (Or.inr (Or.inl ((succOf_reverse hnd).mp hq))))).symm
      · exact slenEq _ _ hγ'Y hγ (fun x hx => keep x (nb x hx))
      · exact slenEq _ _ (hγ'Y.cons haL haγ') (hγ.cons haL haγ)
          (fun x hx => consEq _ _ x (fun _ => keep x (nb x hx)))
  constructor
  · intro N
    constructor
    · rintro ⟨γ, z, B, hA, hz, hN⟩
      obtain ⟨γ', hA', hcγ', e1, -⟩ := fwd γ hA
      have hγ'Y : Y.Cfg γ' := (without_cfg hY ⟨hA'.1, hA'.2.1⟩).1
      obtain ⟨z', B', hz'⟩ := hY'.exists_side ha hA'.1
      refine ⟨γ', z', B', hA', hz', ?_⟩
      rw [← slen_eq hY' ha ⟨hA'.1, hA'.2.1⟩ hz', without_slen hY ha hγ'Y hcγ', e1,
        slen_eq hY haL ⟨hA.1, hA.2.1⟩ hz, hN]
    · rintro ⟨γ, z, B, hA, hz, hN⟩
      obtain ⟨hA', hcγ⟩ := bwd γ hA
      exact ⟨γ, z, B, hA', (without_side_iff Y hcγ).mp hz, hN⟩
  · intro N
    constructor
    · rintro ⟨γ, z, B, hA, hz, hN⟩
      obtain ⟨γ', hA', hcγ', -, e2⟩ := fwd γ hA
      have hγ'Y : Y.Cfg γ' := (without_cfg hY ⟨hA'.1, hA'.2.1⟩).1
      have hc' : Y.Cfg (a :: γ') := hγ'Y.cons haL hA'.2.2.1
      have hca : c ∉ a :: γ' := by
        intro hm
        rcases List.mem_cons.mp hm with e | e
        · exact hac e.symm
        · exact hcγ' e
      obtain ⟨z', B', hz'⟩ := hY'.exists_side ha hc'.1
      refine ⟨γ', z', B', hA', hz', ?_⟩
      rw [← slen_eq hY' ha (cfg_without hY hc' hca) hz', without_slen hY ha hc' hca, e2,
        slen_eq hY haL (SideSys.Cfg.cons (Y := Y) ⟨hA.1, hA.2.1⟩ haL hA.2.2.1) hz, hN]
    · rintro ⟨γ, z, B, hA, hz, hN⟩
      obtain ⟨hA', hcγ⟩ := bwd γ hA
      have hca : c ∉ a :: γ := by
        intro hm
        rcases List.mem_cons.mp hm with e | e
        · exact hac e.symm
        · exact hcγ e
      exact ⟨γ, z, B, hA', (without_side_iff Y hca).mp hz, hN⟩

theorem lenUV_without {Y : SideSys ι α} (hY : Y.Ax) (hD : Y.LenDetect) {lam m : ℕ → ℕ}
    {c a : ι} (hS : Y.Short lam m c) (ha : a ∈ (Y.without c).labels) :
    (∀ N, Y.LenU lam m a N ↔ (Y.without c).LenU lam m a N) ∧
      (∀ N, Y.LenV lam m a N ↔ (Y.without c).LenV lam m a N) := by
  by_cases hcl : succOf c Y.labels = some a
  · have hnd := hY.nodup
    have hcl' : succOf c Y.rev.labels ≠ some a := by
      intro e
      exact succOf_asymm _ hnd hcl ((succOf_reverse hnd).mp e)
    have ha' : a ∈ (Y.rev.without c).labels := by
      rw [← rev_without hY c]
      exact List.mem_reverse.mpr ha
    obtain ⟨h1, h2⟩ := lenUV_without_aux hY.rev hD.rev hS.rev ha' hcl'
    rw [← rev_without hY c] at h1 h2
    exact ⟨fun N => lenU_rev.symm.trans ((h1 N).trans lenU_rev),
      fun N => lenV_rev.symm.trans ((h2 N).trans lenV_rev)⟩
  · exact lenUV_without_aux hY hD hS ha hcl

theorem short_not_winsV {Y : SideSys ι α} (hY : Y.Ax) {lam m : ℕ → ℕ} {c : ι}
    (hc : c ∈ Y.labels) (hS : Y.Short lam m c) (t : Prop) : ¬ Y.WinsV lam m t c := by
  rintro ⟨NU, NV, hU, hV, hw⟩
  obtain ⟨⟨γu, zu, Bu, hAu, hzu, hNU⟩, -⟩ := hU
  obtain ⟨⟨γv, zv, Bv, hAv, hzv, hNV⟩, -⟩ := hV
  have hγu : Y.Cfg γu := ⟨hAu.1, hAu.2.1⟩
  have hγv : Y.Cfg (c :: γv) := SideSys.Cfg.cons (Y := Y) ⟨hAv.1, hAv.2.1⟩ hc hAv.2.2.1
  have k1 := (hS γu zu Bu hγu hzu).1 hAu.2.2.1 0
  have k2 := (hS _ zv Bv hγv hzv).2 (by simp) 0
  have eB : Bu = Bv := (hY.root hc hγu.1 hγv.1 hzu hzv).1
  rw [eB] at k1
  rcases hw with h | ⟨h, -⟩ <;> omega

theorem short_not_mem_canCfg {Y : SideSys ι α} (hY : Y.Ax) {lam m : ℕ → ℕ} {c : ι}
    (hS : Y.Short lam m c) (tie : ι → Bool) : c ∉ Y.canCfg lam m tie := by
  intro hm
  have hc : c ∈ Y.labels := (mem_canCfg.mp hm).1
  exact short_not_winsV (hY.shift (cfg_nil Y)) hc (hS.shift (cfg_nil Y) (by simp)) _
    ((mem_canCfg_iff_winsV hc).mp hm)

def withoutAll (Y : SideSys ι α) : List ι → SideSys ι α
  | [] => Y
  | c :: D => (Y.without c).withoutAll D

theorem withoutAll_mem {Y : SideSys ι α} (hY : Y.Ax) :
    ∀ (D : List ι) {a : ι}, a ∈ (Y.withoutAll D).labels → a ∈ Y.labels ∧ a ∉ D := by
  intro D
  induction D generalizing Y with
  | nil =>
    intro a ha
    exact ⟨ha, by simp⟩
  | cons c D ih =>
    intro a ha
    obtain ⟨h1, h2⟩ := ih (hY.without c) ha
    obtain ⟨h3, h4⟩ := without_mem hY h1
    refine ⟨h4, fun hm => ?_⟩
    rcases List.mem_cons.mp hm with e | e
    · exact h3 e
    · exact h2 e

theorem withoutAll_labels {Y : SideSys ι α} (hY : Y.Ax) :
    ∀ D : List ι, (Y.withoutAll D).labels = Y.labels.filter (fun x => decide (x ∉ D)) := by
  intro D
  induction D generalizing Y with
  | nil =>
    show Y.labels = _
    simp
  | cons c D ih =>
    show ((Y.without c).withoutAll D).labels = _
    rw [ih (hY.without c)]
    show (Y.labels.erase c).filter _ = _
    rw [hY.nodup.erase_eq_filter c, List.filter_filter]
    congr 1
    funext x
    by_cases h1 : x = c <;> by_cases h2 : x ∈ D <;> simp [h1, h2]

theorem withoutAll_side_iff (Y : SideSys ι α) :
    ∀ (D : List ι) {γ : List ι}, (∀ d ∈ D, d ∉ γ) → ∀ {a : ι} {z : List α} {B : ℕ},
      ((Y.withoutAll D).Side γ a z B ↔ Y.Side γ a z B) := by
  intro D
  induction D generalizing Y with
  | nil =>
    intro γ _ a z B
    exact Iff.rfl
  | cons c D ih =>
    intro γ hγ a z B
    show ((Y.without c).withoutAll D).Side γ a z B ↔ _
    rw [ih (Y.without c) (fun d hd => hγ d (List.mem_cons_of_mem _ hd))]
    exact without_side_iff Y (hγ c (by simp))

theorem Ax.withoutAll {Y : SideSys ι α} (hY : Y.Ax) :
    ∀ D : List ι, (Y.withoutAll D).Ax := by
  intro D
  induction D generalizing Y with
  | nil => exact hY
  | cons c D ih => exact ih (hY.without c)

theorem lenUV_withoutAll {Y : SideSys ι α} (hY : Y.Ax) (hD : Y.LenDetect) {lam m : ℕ → ℕ} :
    ∀ (D : List ι), (∀ d ∈ D, Y.Short lam m d) → ∀ (a : ι), a ∈ (Y.withoutAll D).labels →
      Y.LenU lam m a = (Y.withoutAll D).LenU lam m a ∧
        Y.LenV lam m a = (Y.withoutAll D).LenV lam m a := by
  intro D
  induction D generalizing Y with
  | nil =>
    intro _ a _
    exact ⟨rfl, rfl⟩
  | cons c D ih =>
    intro hS a ha
    have hS' : ∀ d ∈ D, (Y.without c).Short lam m d :=
      fun d hd => (hS d (List.mem_cons_of_mem _ hd)).without hY c
    obtain ⟨e1, e2⟩ := ih (hY.without c) (hD.without hY c) hS' a ha
    have ha1 : a ∈ (Y.without c).labels := (withoutAll_mem (hY.without c) D ha).1
    obtain ⟨f1, f2⟩ := lenUV_without hY hD (hS c (by simp)) ha1
    refine ⟨?_, ?_⟩
    · funext N
      exact propext ((f1 N).trans (by rw [e1]; rfl))
    · funext N
      exact propext ((f2 N).trans (by rw [e2]; rfl))

end SideSys

theorem p520_map_erase [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (a : ι) :
    ∀ l : List ι, (l.erase a).map e = (l.map e).erase (e a) := by
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : x = a
    · subst hx
      simp
    · have hx' : e x ≠ e a := fun h => hx (e.injective h)
      simp [List.erase_cons, hx, hx', ih]

theorem p520_map_toggle [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (a : ι) (σ : List ι) :
    (toggle a σ).map e = toggle (e a) (σ.map e) := by
  by_cases h : a ∈ σ
  · have h' : e a ∈ σ.map e := List.mem_map_of_mem h
    simp only [toggle, h, h', if_true]
    exact p520_map_erase e a σ
  · have h' : e a ∉ σ.map e := by
      intro hm
      obtain ⟨x, hx, hxa⟩ := List.mem_map.mp hm
      exact h (e.injective hxa ▸ hx)
    simp only [toggle, h, h', if_false, List.map_cons]

theorem p520_mem_map_equiv (e : ι ≃ κ) {x : ι} {l : List ι} : e x ∈ l.map e ↔ x ∈ l := by
  constructor
  · intro hm
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
    exact e.injective hyx ▸ hy
  · exact List.mem_map_of_mem

theorem p520_succOf_map [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (a : ι) :
    ∀ l : List ι, succOf (e a) (l.map e) = (succOf a l).map e := by
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : x = a
    · subst hx
      simp only [List.map_cons, succOf_cons_self, List.head?_map]
    · have hx' : e x ≠ e a := fun h => hx (e.injective h)
      simp only [List.map_cons, succOf_cons_ne hx', succOf_cons_ne hx, ih]

theorem p520_rightOf_map (e : ι ≃ κ) {l : List ι} {a ℓ : ι} :
    RightOf (l.map e) (e a) (e ℓ) ↔ RightOf l a ℓ := by
  constructor
  · intro h
    have h1 := (p520_sublist_of_rightOf h).map e.symm
    simp only [List.map_cons, List.map_nil, Equiv.symm_apply_apply, List.map_map] at h1
    have e1 : (⇑e.symm ∘ ⇑e) = id := by
      funext x
      simp
    rw [e1, List.map_id] at h1
    exact p520_rightOf_of_sublist _ h1
  · intro h
    have h1 := (p520_sublist_of_rightOf h).map e
    simp only [List.map_cons, List.map_nil] at h1
    exact p520_rightOf_of_sublist _ h1

namespace SideSys

variable [DecidableEq ι] [DecidableEq κ]

def Rel (Y₁ : SideSys ι α) (Y₂ : SideSys κ α) (e : ι ≃ κ) : Prop :=
  Y₂.labels = Y₁.labels.map e ∧
    ∀ (γ : List ι), (∀ x ∈ γ, x ∈ Y₁.labels) → ∀ a ∈ Y₁.labels, ∀ (z : List α) (B : ℕ),
      (Y₁.Side γ a z B ↔ Y₂.Side (γ.map e) (e a) z B)

theorem Rel.mem {Y₁ : SideSys ι α} {Y₂ : SideSys κ α} {e : ι ≃ κ} (R : Rel Y₁ Y₂ e) {a : ι} :
    e a ∈ Y₂.labels ↔ a ∈ Y₁.labels := by
  rw [R.1]
  exact p520_mem_map_equiv e

theorem Rel.symm {Y₁ : SideSys ι α} {Y₂ : SideSys κ α} {e : ι ≃ κ} (R : Rel Y₁ Y₂ e) :
    Rel Y₂ Y₁ e.symm := by
  have hl : Y₁.labels = Y₂.labels.map e.symm := by
    rw [R.1, List.map_map]
    have e1 : (⇑e.symm ∘ ⇑e) = id := by
      funext x
      simp
    rw [e1, List.map_id]
  refine ⟨hl, ?_⟩
  intro γ hγ a ha z B
  have hγ' : ∀ x ∈ γ.map e.symm, x ∈ Y₁.labels := by
    intro x hx
    rw [hl]
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map_of_mem (hγ y hy)
  have ha' : e.symm a ∈ Y₁.labels := by
    rw [hl]
    exact List.mem_map_of_mem ha
  have k := R.2 (γ.map e.symm) hγ' (e.symm a) ha' z B
  rw [List.map_map] at k
  have e1 : (⇑e ∘ ⇑e.symm) = id := by
    funext x
    simp
  rw [e1, List.map_id, Equiv.apply_symm_apply] at k
  exact k.symm

theorem Rel.rev {Y₁ : SideSys ι α} {Y₂ : SideSys κ α} {e : ι ≃ κ} (R : Rel Y₁ Y₂ e) :
    Rel Y₁.rev Y₂.rev e := by
  refine ⟨?_, ?_⟩
  · show Y₂.labels.reverse = Y₁.labels.reverse.map e
    rw [R.1, List.map_reverse]
  · intro γ hγ a ha z B
    exact R.2 γ (fun x hx => SideSys.mem_of_mem_rev (hγ x hx)) a (SideSys.mem_of_mem_rev ha) z B

theorem Rel.essNonIso {Y₁ : SideSys ι α} {Y₂ : SideSys κ α} {e : ι ≃ κ} (R : Rel Y₁ Y₂ e)
    {a b : ι} (ha : a ∈ Y₁.labels) (hb : b ∈ Y₁.labels) (h : Y₁.EssNonIso a b) :
    Y₂.EssNonIso (e a) (e b) := by
  obtain ⟨ρ, nρ, sρ, hc⟩ := h
  have lρ : ∀ x ∈ ρ, x ∈ Y₁.labels :=
    fun x hx => (sρ x hx).elim (fun h => h ▸ ha) (fun h => h ▸ hb)
  have lt : ∀ j, j ∈ Y₁.labels → ∀ x ∈ toggle j ρ, x ∈ Y₁.labels :=
    fun j hj x hx => (mem_of_mem_toggle hx).elim (fun h => h ▸ hj) (lρ x)
  refine ⟨ρ.map e, nρ.map e.injective, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rcases sρ y hy with h | h
    · exact Or.inl (h ▸ rfl)
    · exact Or.inr (h ▸ rfl)
  · rcases hc with ⟨z, z', B, B', hz, hz', hne⟩ | ⟨z, z', B, B', hz, hz', hne⟩
    · refine Or.inl ⟨z, z', B, B', (R.2 ρ lρ b hb z B).mp hz, ?_, hne⟩
      rw [← p520_map_toggle]
      exact (R.2 _ (lt a ha) b hb z' B').mp hz'
    · refine Or.inr ⟨z, z', B, B', (R.2 ρ lρ a ha z B).mp hz, ?_, hne⟩
      rw [← p520_map_toggle]
      exact (R.2 _ (lt b hb) a ha z' B').mp hz'

theorem Rel.essNonIso_iff {Y₁ : SideSys ι α} {Y₂ : SideSys κ α} {e : ι ≃ κ} (R : Rel Y₁ Y₂ e)
    {a b : ι} (ha : a ∈ Y₁.labels) (hb : b ∈ Y₁.labels) :
    Y₁.EssNonIso a b ↔ Y₂.EssNonIso (e a) (e b) := by
  refine ⟨R.essNonIso ha hb, fun h => ?_⟩
  have k := R.symm.essNonIso (R.mem.mpr ha) (R.mem.mpr hb) h
  simpa using k

theorem Rel.cand {Y₁ : SideSys ι α} {Y₂ : SideSys κ α} {e : ι ≃ κ} (R : Rel Y₁ Y₂ e)
    {lam m : ℕ → ℕ} {kind : Bool} {seq σ : List ι} (h : Y₁.Cand lam m kind seq σ) :
    Y₂.Cand lam m kind (seq.map e) (σ.map e) := by
  have hcons := h.common.consecutive
  have hml : ∀ x ∈ seq, x ∈ Y₁.labels := fun x hx => hcons.subset hx
  have lσ : ∀ x ∈ σ, x ∈ Y₁.labels := fun x hx => hml x (h.common.sub x hx)
  have lt : ∀ j, j ∈ Y₁.labels → ∀ x ∈ toggle j σ, x ∈ Y₁.labels :=
    fun j hj x hx => (mem_of_mem_toggle hx).elim (fun h => h ▸ hj) (lσ x)
  have pre : ∀ (p : ℕ) (a' : κ), (seq.map e)[p]? = some a' →
      ∃ a, seq[p]? = some a ∧ e a = a' := by
    intro p a' hp
    rw [List.getElem?_map] at hp
    exact Option.map_eq_some_iff.mp hp
  refine ⟨⟨?_, ?_, ?_, h.common.nodup.map e.injective, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [R.1]
    exact hcons.map e
  · rw [List.length_map]
    exact h.common.two
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map_of_mem (h.common.sub y hy)
  · intro a₀' a₁' e0 e1
    obtain ⟨a₀, h0, rfl⟩ := pre 0 a₀' e0
    obtain ⟨a₁, h1, rfl⟩ := pre 1 a₁' e1
    exact R.essNonIso (hml _ (List.mem_of_getElem? h0)) (hml _ (List.mem_of_getElem? h1))
      (h.common.c1 a₀ a₁ h0 h1)
  · intro a₀' a₁' e0 e1
    obtain ⟨a₀, h0, rfl⟩ := pre 0 a₀' e0
    obtain ⟨a₁, h1, rfl⟩ := pre 1 a₁' e1
    have ha₀ := hml _ (List.mem_of_getElem? h0)
    have ha₁ := hml _ (List.mem_of_getElem? h1)
    obtain ⟨z, z', B, B', hz, hz', hle, ht⟩ := h.common.c3 a₀ a₁ h0 h1
    refine ⟨z, z', B, B', (R.2 σ lσ a₁ ha₁ z B).mp hz, ?_, hle, fun heq hm => ?_⟩
    · rw [← p520_map_toggle]
      exact (R.2 _ (lt a₀ ha₀) a₁ ha₁ z' B').mp hz'
    · exact ht heq ((p520_mem_map_equiv e).mp hm)
  · intro p a' a'' hp ha' ha''
    obtain ⟨a, h1, rfl⟩ := pre p a' ha'
    obtain ⟨b, h2, rfl⟩ := pre (p - 1) a'' ha''
    obtain ⟨z, B, hz, hlt⟩ := h.common.c4 p a b hp h1 h2
    refine ⟨z, B, ?_, hlt⟩
    rw [← p520_map_toggle]
    exact (R.2 _ (lt a (hml _ (List.mem_of_getElem? h1))) b (hml _ (List.mem_of_getElem? h2))
      z B).mp hz
  · intro p a' hp hlt ha'
    obtain ⟨a, h1, rfl⟩ := pre p a' ha'
    rw [List.length_map] at hlt
    obtain ⟨z, B, hz, hle⟩ := h.c2 p a hp hlt h1
    exact ⟨z, B, (R.2 σ lσ a (hml _ (List.mem_of_getElem? h1)) z B).mp hz, hle⟩
  · intro a' ha'
    rw [List.getLast?_map] at ha'
    obtain ⟨a, h1, rfl⟩ := Option.map_eq_some_iff.mp ha'
    obtain ⟨z, B, hz, hle⟩ := h.last a h1
    rw [List.length_map]
    exact ⟨z, B, (R.2 σ lσ a (hml _ (List.mem_of_getElem? (getLast_getElem? h1))) z B).mp hz,
      hle⟩
  · intro a' ℓ' ha' hr
    rw [List.getLast?_map] at ha'
    obtain ⟨a, h1, rfl⟩ := Option.map_eq_some_iff.mp ha'
    have hℓ : ℓ' ∈ Y₂.labels := mem_of_rightOf hr
    rw [R.1] at hℓ hr
    obtain ⟨ℓ, hℓ1, rfl⟩ := List.mem_map.mp hℓ
    obtain ⟨z, B, hz, hle⟩ := h.c5 a ℓ h1 ((p520_rightOf_map e).mp hr)
    rw [List.length_map]
    refine ⟨z, B, ?_, hle⟩
    have k := (R.2 (ℓ :: σ) (fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hℓ1) (lσ x))
      a (hml _ (List.mem_of_getElem? (getLast_getElem? h1))) z B).mp hz
    simpa using k

theorem Rel.hasSeq {Y₁ : SideSys ι α} {Y₂ : SideSys κ α} {e : ι ≃ κ} (R : Rel Y₁ Y₂ e)
    {lam m : ℕ → ℕ} {kind : Bool} {a q : ι} {f : Bool} (h : Y₁.HasSeq lam m kind a q f) :
    Y₂.HasSeq lam m kind (e a) (e q) f := by
  obtain ⟨seq, σ, hc, h0, h1, hf⟩ := h
  refine ⟨seq.map e, σ.map e, R.cand hc, ?_, ?_, ?_⟩
  · rw [List.getElem?_map, h0]
    rfl
  · rw [List.getElem?_map, h1]
    rfl
  · exact (p520_mem_map_equiv e).trans hf

theorem Rel.hasSeq_iff {Y₁ : SideSys ι α} {Y₂ : SideSys κ α} {e : ι ≃ κ} (R : Rel Y₁ Y₂ e)
    {lam m : ℕ → ℕ} {kind : Bool} {a q : ι} {f : Bool} :
    Y₁.HasSeq lam m kind a q f ↔ Y₂.HasSeq lam m kind (e a) (e q) f := by
  refine ⟨R.hasSeq, fun h => ?_⟩
  have k := R.symm.hasSeq h
  simpa using k

theorem Rel.admSide {Y₁ : SideSys ι α} {Y₂ : SideSys κ α} {e : ι ≃ κ} (R : Rel Y₁ Y₂ e)
    {lam m : ℕ → ℕ} {a : ι} (ha : a ∈ Y₁.labels) (γ : List ι) :
    Y₁.AdmSide lam m a γ ↔ Y₂.AdmSide lam m (e a) (γ.map e) := by
  have hs : ∀ q', succOf (e a) Y₂.labels = some q' ↔ ∃ q, q' = e q ∧ succOf a Y₁.labels = some q := by
    intro q'
    rw [R.1, p520_succOf_map]
    constructor
    · intro h
      obtain ⟨q, h1, h2⟩ := Option.map_eq_some_iff.mp h
      exact ⟨q, h2.symm, h1⟩
    · rintro ⟨q, rfl, h⟩
      rw [h]
      rfl
  unfold AdmSide
  constructor
  · intro H q' hq'
    obtain ⟨q, rfl, hq⟩ := (hs q').mp hq'
    have hqL : q ∈ Y₁.labels := succOf_mem _ hq
    obtain ⟨h1, h2⟩ := H q hq
    refine ⟨fun hm => ?_, fun hm hE => ?_⟩
    · obtain ⟨hE, hC⟩ := h1 ((p520_mem_map_equiv e).mp hm)
      exact ⟨(R.essNonIso_iff ha hqL).mp hE, R.hasSeq_iff.mp hC⟩
    · exact R.hasSeq_iff.mp (h2 (fun hm' => hm ((p520_mem_map_equiv e).mpr hm'))
        ((R.essNonIso_iff ha hqL).mpr hE))
  · intro H q hq
    have hqL : q ∈ Y₁.labels := succOf_mem _ hq
    obtain ⟨h1, h2⟩ := H (e q) ((hs (e q)).mpr ⟨q, rfl, hq⟩)
    refine ⟨fun hm => ?_, fun hm hE => ?_⟩
    · obtain ⟨hE, hC⟩ := h1 ((p520_mem_map_equiv e).mpr hm)
      exact ⟨(R.essNonIso_iff ha hqL).mpr hE, R.hasSeq_iff.mpr hC⟩
    · exact R.hasSeq_iff.mpr (h2 (fun hm' => hm ((p520_mem_map_equiv e).mp hm'))
        ((R.essNonIso_iff ha hqL).mp hE))

theorem Rel.adm {Y₁ : SideSys ι α} {Y₂ : SideSys κ α} {e : ι ≃ κ} (R : Rel Y₁ Y₂ e)
    {lam m : ℕ → ℕ} {a : ι} (ha : a ∈ Y₁.labels) {γ : List ι} (h : Y₁.Adm lam m a γ) :
    Y₂.Adm lam m (e a) (γ.map e) := by
  obtain ⟨n, l, haγ, hR, hL⟩ := h
  refine ⟨n.map e.injective, ?_, fun hm => haγ ((p520_mem_map_equiv e).mp hm),
    (R.admSide ha γ).mp hR, (R.rev.admSide (List.mem_reverse.mpr ha) γ).mp hL⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact R.mem.mpr (l y hy)

theorem Rel.lenU {Y₁ : SideSys ι α} {Y₂ : SideSys κ α} {e : ι ≃ κ} (R : Rel Y₁ Y₂ e)
    {lam m : ℕ → ℕ} {a : ι} (ha : a ∈ Y₁.labels) {N : ℕ} (h : Y₁.LenU lam m a N) :
    Y₂.LenU lam m (e a) N := by
  obtain ⟨γ, z, B, hA, hz, hN⟩ := h
  exact ⟨γ.map e, z, B, R.adm ha hA, (R.2 γ hA.2.1 a ha z B).mp hz, hN⟩

theorem Rel.lenV {Y₁ : SideSys ι α} {Y₂ : SideSys κ α} {e : ι ≃ κ} (R : Rel Y₁ Y₂ e)
    {lam m : ℕ → ℕ} {a : ι} (ha : a ∈ Y₁.labels) {N : ℕ} (h : Y₁.LenV lam m a N) :
    Y₂.LenV lam m (e a) N := by
  obtain ⟨γ, z, B, hA, hz, hN⟩ := h
  refine ⟨γ.map e, z, B, R.adm ha hA, ?_, hN⟩
  have k := (R.2 (a :: γ) (fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ha) (hA.2.1 x))
    a ha z B).mp hz
  simpa using k

theorem Rel.lenUV_eq {Y₁ : SideSys ι α} {Y₂ : SideSys κ α} {e : ι ≃ κ} (R : Rel Y₁ Y₂ e)
    {lam m : ℕ → ℕ} {a : ι} (ha : a ∈ Y₁.labels) :
    Y₂.LenU lam m (e a) = Y₁.LenU lam m a ∧ Y₂.LenV lam m (e a) = Y₁.LenV lam m a := by
  have ha' : e a ∈ Y₂.labels := R.mem.mpr ha
  refine ⟨funext fun N => propext ⟨fun h => ?_, R.lenU ha⟩,
    funext fun N => propext ⟨fun h => ?_, R.lenV ha⟩⟩
  · have k := R.symm.lenU ha' h
    simpa using k
  · have k := R.symm.lenV ha' h
    simpa using k

theorem short_of_small {Y : SideSys ι α} (hY : Y.Ax) {n E K : ℕ} (hQ : Y.Quant n E K)
    {lam m : ℕ → ℕ} {θ : ℕ} (hlo : ∀ p, 2 * θ + 4 * E ≤ lam (m p))
    (hhi : ∀ p, lam (m p) + 2 * K + 4 * E + 2 * θ ≤ 2 * n) {c : ι} (hc : c ∈ Y.labels)
    {γ₀ : List ι} (hγ₀ : Y.Cfg γ₀) (hcγ₀ : c ∉ γ₀) {z₀ : List α} {B₀ : ℕ}
    (hz₀ : Y.Side γ₀ c z₀ B₀) (hsmall : z₀.length < θ * B₀) : Y.Short lam m c := by
  have small : ∀ (γ : List ι) (z : List α) (B : ℕ), Y.Cfg γ → c ∉ γ → Y.Side γ c z B →
      B = B₀ ∧ z.length < θ * B + 2 * (E * B) := by
    intro γ z B hγ hcγ hz
    have eB : B = B₀ := (hY.root hc hγ.1 hγ₀.1 hz hz₀).1
    have t := hQ.two hc hγ.1 hγ₀.1 hγ.2 hγ₀.2 ⟨fun h => absurd h hcγ, fun h => absurd h hcγ₀⟩
      hz hz₀
    rw [eB] at t ⊢
    exact ⟨rfl, by omega⟩
  intro γ z B hγ hz
  refine ⟨fun hcγ p => ?_, fun hcγ p => ?_⟩
  · obtain ⟨-, h1⟩ := small γ z B hγ hcγ hz
    have h2 := Nat.mul_le_mul_right B (hlo p)
    have e : (2 * θ + 4 * E) * B = 2 * (θ * B) + 4 * (E * B) := by ring
    rw [e] at h2
    omega
  · obtain ⟨u, Bu, hu⟩ := hY.exists_side hc (hγ.erase c).1
    obtain ⟨eBu, h1⟩ := small _ u Bu (hγ.erase c) (not_mem_erase_self hγ.1 c) hu
    have eB : B = B₀ := (hY.root hc hγ.1 hγ₀.1 hz hz₀).1
    rw [eBu, ← eB] at h1
    obtain ⟨cp, -⟩ := hQ.compl hc hγ.1 hγ.2 hcγ hz hu
    have h2 := Nat.mul_le_mul_right B (hhi p)
    have e : (lam (m p) + 2 * K + 4 * E + 2 * θ) * B =
        lam (m p) * B + 2 * (K * B) + 4 * (E * B) + 2 * (θ * B) := by
      ring
    have e' : (2 * n) * B = 2 * (n * B) := by ring
    rw [e, e'] at h2
    omega

theorem winsU_of_len {Y₁ : SideSys ι α} {Y₂ : SideSys κ α} {lam m : ℕ → ℕ} {a₁ : ι} {a₂ : κ}
    (eU : Y₂.LenU lam m a₂ = Y₁.LenU lam m a₁) (eV : Y₂.LenV lam m a₂ = Y₁.LenV lam m a₁)
    (t : Prop) : Y₂.WinsU lam m t a₂ ↔ Y₁.WinsU lam m t a₁ := by
  unfold WinsU MinU MinV
  rw [eU, eV]

theorem winsV_of_len {Y₁ : SideSys ι α} {Y₂ : SideSys κ α} {lam m : ℕ → ℕ} {a₁ : ι} {a₂ : κ}
    (eU : Y₂.LenU lam m a₂ = Y₁.LenU lam m a₁) (eV : Y₂.LenV lam m a₂ = Y₁.LenV lam m a₁)
    (t : Prop) : Y₂.WinsV lam m t a₂ ↔ Y₁.WinsV lam m t a₁ := by
  unfold WinsV MinU MinV
  rw [eU, eV]

theorem canCfg_turn {Y₁ : SideSys ι α} {Y₂ : SideSys κ α} (h₁ : Y₁.Ax) (d₁ : Y₁.LenDetect)
    (h₂ : Y₂.Ax) (d₂ : Y₂.LenDetect) {n E K : ℕ} (q₁ : Y₁.Quant n E K) {lam m : ℕ → ℕ}
    (hlam : n + K + 4 * E ≤ lam (m 1)) {u : ι} (hu : u ∈ Y₁.labels) {Down : List ι}
    {Up : List κ} (huD : u ∉ Down) (sD : ∀ d ∈ Down, Y₁.Short lam m d)
    (sU : ∀ d ∈ Up, Y₂.Short lam m d) {e : ι ≃ κ}
    (R : Rel ((Y₁.shift [u]).withoutAll Down) ((Y₂.shift []).withoutAll Up) e)
    {tie₁ : ι → Bool} {tie₂ : κ → Bool}
    (htie : ∀ a ∈ Y₁.labels, a ∉ Down → tie₂ (e a) = (if a = u then !tie₁ a else tie₁ a)) :
    (∀ d ∈ Down, d ∉ Y₁.canCfg lam m tie₁) ∧
    ∀ b, b ∈ Y₂.canCfg lam m tie₂ ↔
      ∃ a, a ∈ Y₁.labels ∧ a ∉ Down ∧ e a = b ∧ a ∈ toggle u (Y₁.canCfg lam m tie₁) := by
  have hcfg : Y₁.Cfg [u] := ⟨by simp, by simp [hu]⟩
  have hZ := h₁.shift hcfg
  have dZ := d₁.shift hcfg
  have hW := h₂.shift (cfg_nil Y₂)
  have dW := d₂.shift (cfg_nil Y₂)
  have sDZ : ∀ d ∈ Down, (Y₁.shift [u]).Short lam m d := by
    intro d hd
    refine (sD d hd).shift hcfg ?_
    intro hm
    rw [List.mem_singleton.mp hm] at hd
    exact huD hd
  have sUW : ∀ d ∈ Up, (Y₂.shift []).Short lam m d :=
    fun d hd => (sU d hd).shift (cfg_nil Y₂) (by simp)
  have LZ := lenUV_withoutAll hZ dZ Down sDZ
  have LW := lenUV_withoutAll hW dW Up sUW
  have labZ : ((Y₁.shift [u]).withoutAll Down).labels =
      Y₁.labels.filter (fun x => decide (x ∉ Down)) := withoutAll_labels hZ Down
  have labW : ((Y₂.shift []).withoutAll Up).labels =
      Y₂.labels.filter (fun x => decide (x ∉ Up)) := withoutAll_labels hW Up
  have memZ : ∀ a, a ∈ ((Y₁.shift [u]).withoutAll Down).labels ↔ a ∈ Y₁.labels ∧ a ∉ Down := by
    intro a
    rw [labZ]
    simp
  have memW : ∀ b, b ∈ ((Y₂.shift []).withoutAll Up).labels ↔ b ∈ Y₂.labels ∧ b ∉ Up := by
    intro b
    rw [labW]
    simp
  have key : ∀ a, a ∈ Y₁.labels → a ∉ Down → ∀ t : Prop,
      ((Y₂.shift []).WinsV lam m t (e a) ↔ (Y₁.shift [u]).WinsV lam m t a) ∧
      ((Y₂.shift []).WinsU lam m t (e a) ↔ (Y₁.shift [u]).WinsU lam m t a) := by
    intro a ha haD t
    have ha' := (memZ a).mpr ⟨ha, haD⟩
    have hea : e a ∈ ((Y₂.shift []).withoutAll Up).labels := R.mem.mpr ha'
    obtain ⟨z1, z2⟩ := LZ a ha'
    obtain ⟨w1, w2⟩ := LW (e a) hea
    obtain ⟨r1, r2⟩ := R.lenUV_eq ha'
    have eU : (Y₂.shift []).LenU lam m (e a) = (Y₁.shift [u]).LenU lam m a := by
      rw [w1, r1, ← z1]
    have eV : (Y₂.shift []).LenV lam m (e a) = (Y₁.shift [u]).LenV lam m a := by
      rw [w2, r2, ← z2]
    exact ⟨winsV_of_len eU eV t, winsU_of_len eU eV t⟩
  have hK₁ : (Y₁.canCfg lam m tie₁).Nodup := (canCfg_cfg h₁ lam m tie₁).1
  have memK₁ : ∀ a, a ∈ Y₁.labels → (a ∈ Y₁.canCfg lam m tie₁ ↔ Y₁.AbsWin lam m tie₁ [u] a true) := by
    intro a ha
    rw [mem_canCfg, absWin_frame_indep h₁ d₁ tie₁ [u] hcfg a ha true]
    exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩
  refine ⟨fun d hd => short_not_mem_canCfg h₁ (sD d hd) tie₁, ?_⟩
  have main : ∀ a, a ∈ Y₁.labels → a ∉ Down →
      (e a ∈ Y₂.canCfg lam m tie₂ ↔ a ∈ toggle u (Y₁.canCfg lam m tie₁)) := by
    intro a ha haD
    have hea : e a ∈ Y₂.labels := ((memW (e a)).mp (R.mem.mpr ((memZ a).mpr ⟨ha, haD⟩))).1
    rw [mem_canCfg_iff_winsV hea]
    simp only [List.not_mem_nil, decide_false]
    by_cases hau : a = u
    · subst hau
      rw [mem_toggle_self hK₁, memK₁ a ha]
      have ht : (tie₂ (e a) = false) = (tie₁ a = true) := by
        rw [htie a ha haD, if_pos rfl]
        cases tie₁ a <;> simp
      rw [ht, (key a ha haD _).1]
      have hd : decide (a ∈ [a]) = true := by simp
      unfold AbsWin
      rw [hd]
      simp only [Bool.not_true]
      constructor
      · intro hV hor
        rcases hor with ⟨hU, -⟩ | ⟨-, hf⟩
        · exact not_winsU_and_winsV hU hV
        · exact Bool.false_ne_true hf.symm
      · intro hn
        rcases winner_exists hZ (q₁.shift h₁ hcfg) hlam hu (tie₁ a = true) with hU | hV
        · exact absurd (Or.inl ⟨hU, by simp⟩) hn
        · exact hV
    · rw [mem_toggle_of_ne hau, memK₁ a ha]
      have ht : (tie₂ (e a) = false) = (tie₁ a = false) := by
        rw [htie a ha haD, if_neg hau]
      rw [ht, (key a ha haD _).1]
      have hd : decide (a ∈ [u]) = false := by simp [hau]
      unfold AbsWin
      rw [hd]
      simp only [Bool.not_false]
      constructor
      · intro hV
        exact Or.inr ⟨hV, by simp⟩
      · rintro (⟨-, hf⟩ | ⟨hV, -⟩)
        · exact absurd hf.symm Bool.false_ne_true
        · exact hV
  intro b
  constructor
  · intro hb
    have hbL : b ∈ Y₂.labels := (mem_canCfg.mp hb).1
    have hbU : b ∉ Up := fun hm => short_not_mem_canCfg h₂ (sU b hm) tie₂ hb
    have hbW := (memW b).mpr ⟨hbL, hbU⟩
    rw [R.1] at hbW
    obtain ⟨a, haZ, rfl⟩ := List.mem_map.mp hbW
    obtain ⟨ha, haD⟩ := (memZ a).mp haZ
    exact ⟨a, ha, haD, rfl, (main a ha haD).mp hb⟩
  · rintro ⟨a, ha, haD, rfl, h⟩
    exact (main a ha haD).mpr h

end SideSys

section Words

variable {C : RankCtx α} {θ : ℕ} {A B : List α}

structure RankCtx.TurnCorr (C : RankCtx α) (θ : ℕ) (A B : List α) (u : ℕ) (e : ℕ ≃ ℕ)
    (Down Up : List ℕ) : Prop where
  u_mem : u ∈ (TState.ofWord C θ A).labels
  u_down : u ∉ Down
  labels : ((TState.ofWord C θ A).labels.filter (fun x => decide (x ∉ Down))).map e =
    (TState.ofWord C θ B).labels.filter (fun x => decide (x ∉ Up))
  side : ∀ γ : List ℕ, γ.Nodup → (∀ x ∈ γ, x ∈ (TState.ofWord C θ A).labels ∧ x ∉ Down) →
    ∀ a, a ∈ (TState.ofWord C θ A).labels → a ∉ Down → ∀ (z : List α) (b : ℕ),
      ((TState.ofWord C θ A).Side C (toggle u γ) a z b ↔
        (TState.ofWord C θ B).Side C (γ.map e) (e a) z b)
  word : ∀ γ : List ℕ, γ.Nodup → (∀ x ∈ γ, x ∈ (TState.ofWord C θ A).labels ∧ x ∉ Down) →
    ((TState.ofWord C θ A).run C (toggle u γ)).word = ((TState.ofWord C θ B).run C (γ.map e)).word
  down_small : ∀ d ∈ Down, d ∈ (TState.ofWord C θ A).labels ∧
    ∃ (z : List α) (b : ℕ), (TState.ofWord C θ A).Side C [u] d z b ∧ z.length < θ * b
  up_small : ∀ d ∈ Up, d ∈ (TState.ofWord C θ B).labels ∧
    ∃ (z : List α) (b : ℕ), (TState.ofWord C θ B).Side C [e u] d z b ∧ z.length < θ * b

theorem RankCtx.WordHyp.sysAx (hC : C.Axioms) (H : C.WordHyp θ A) :
    ((TState.ofWord C θ A).sys C).Ax :=
  TState.sys_ax hC H.S_pos H.S_le H.τ_le (TState.ofWord_invG hC H) (TState.ofWord_nodup hC H)
    (TState.ofWord_bounded hC H)

theorem RankCtx.WordHyp.sysDetect (hC : C.Axioms) (H : C.WordHyp θ A) :
    ((TState.ofWord C θ A).sys C).LenDetect :=
  TState.sys_lenDetect hC H.S_pos H.S_le H.τ_le (TState.ofWord_invG hC H)
    (TState.ofWord_nodup hC H) (TState.ofWord_bounded hC H)

theorem RankCtx.WordHyp.sysQuant (hC : C.Axioms) (H : C.WordHyp θ A) :
    ((TState.ofWord C θ A).sys C).Quant C.n (C.S + C.τ + 1) (2 * C.S) :=
  TState.sys_quant hC H.S_pos H.S_le H.τ_le (TState.ofWord_invG hC H)
    (TState.ofWord_nodup hC H) (TState.ofWord_bounded hC H)

theorem RankCtx.TurnCorr.rel (hC : C.Axioms) (HA : C.WordHyp θ A) (HB : C.WordHyp θ B)
    {u : ℕ} {e : ℕ ≃ ℕ} {Down Up : List ℕ} (corr : C.TurnCorr θ A B u e Down Up) :
    SideSys.Rel ((((TState.ofWord C θ A).sys C).shift [u]).withoutAll Down)
      ((((TState.ofWord C θ B).sys C).shift []).withoutAll Up) e := by
  have hA := HA.sysAx hC
  have hB := HB.sysAx hC
  have hcfg : ((TState.ofWord C θ A).sys C).Cfg [u] :=
    ⟨by simp, fun x hx => by rw [List.mem_singleton.mp hx]; exact corr.u_mem⟩
  have hZ := hA.shift hcfg
  have hW := hB.shift (SideSys.cfg_nil _)
  have labZ := SideSys.withoutAll_labels hZ Down
  have labW := SideSys.withoutAll_labels hW Up
  have memZ : ∀ x, x ∈ ((((TState.ofWord C θ A).sys C).shift [u]).withoutAll Down).labels ↔
      x ∈ (TState.ofWord C θ A).labels ∧ x ∉ Down := by
    intro x
    rw [labZ, List.mem_filter, decide_eq_true_eq]
    exact Iff.rfl
  have memW : ∀ x, x ∈ ((((TState.ofWord C θ B).sys C).shift []).withoutAll Up).labels ↔
      x ∈ (TState.ofWord C θ B).labels ∧ x ∉ Up := by
    intro x
    rw [labW, List.mem_filter, decide_eq_true_eq]
    exact Iff.rfl
  have hlab : ((((TState.ofWord C θ B).sys C).shift []).withoutAll Up).labels =
      ((((TState.ofWord C θ A).sys C).shift [u]).withoutAll Down).labels.map e := by
    rw [labZ, labW]
    exact corr.labels.symm
  refine ⟨hlab, ?_⟩
  intro γ hγ a ha z b
  obtain ⟨haL, haD⟩ := (memZ a).mp ha
  have hγ' : ∀ x ∈ γ, x ∈ (TState.ofWord C θ A).labels ∧ x ∉ Down :=
    fun x hx => (memZ x).mp (hγ x hx)
  have hγD : ∀ d ∈ Down, d ∉ γ := fun d hd hm => (hγ' d hm).2 hd
  have hγU : ∀ d ∈ Up, d ∉ γ.map e := by
    intro d hd hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    have h1 : e x ∈ ((((TState.ofWord C θ B).sys C).shift []).withoutAll Up).labels := by
      rw [hlab]
      exact List.mem_map_of_mem (hγ x hx)
    exact ((memW _).mp h1).2 hd
  rw [SideSys.withoutAll_side_iff _ Down hγD, SideSys.withoutAll_side_iff _ Up hγU]
  have nA := TState.ofWord_nodup hC HA
  have mγ₀ : ∀ x, x ∈ (TState.ofWord C θ A).labels.filter (fun x => decide (x ∈ γ)) ↔ x ∈ γ := by
    intro x
    rw [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨(hγ' x h).1, h⟩⟩
  have nγ₀ : ((TState.ofWord C θ A).labels.filter (fun x => decide (x ∈ γ))).Nodup := nA.filter _
  have key := corr.side _ nγ₀ (fun x hx => hγ' x ((mγ₀ x).mp hx)) a haL haD z b
  constructor
  · rintro ⟨δ, nδ, mδ, hδ⟩
    have hp : δ.Perm (toggle u ((TState.ofWord C θ A).labels.filter (fun x => decide (x ∈ γ)))) := by
      refine (List.perm_ext_iff_of_nodup nδ (toggle_nodup nγ₀)).mpr (fun x => ?_)
      rw [mδ x, mem_toggle_iff nγ₀, mγ₀ x, List.mem_singleton]
    have h1 := (TState.side_perm hC HA.S_pos HA.S_le HA.τ_le (TState.ofWord_invG hC HA) hp nδ).mp hδ
    refine ⟨_, nγ₀.map e.injective, fun x => ?_, key.mp h1⟩
    simp only [List.not_mem_nil, false_iff, not_not, List.mem_map, mγ₀]
  · rintro ⟨δ', nδ', mδ', hδ'⟩
    have hp : δ'.Perm (((TState.ofWord C θ A).labels.filter (fun x => decide (x ∈ γ))).map e) := by
      refine (List.perm_ext_iff_of_nodup nδ' (nγ₀.map e.injective)).mpr (fun x => ?_)
      rw [mδ' x]
      simp only [List.not_mem_nil, false_iff, not_not, List.mem_map, mγ₀]
    have h1 := (TState.side_perm hC HB.S_pos HB.S_le HB.τ_le (TState.ofWord_invG hC HB) hp nδ').mp
      hδ'
    refine ⟨_, toggle_nodup nγ₀, fun x => ?_, key.mpr h1⟩
    rw [mem_toggle_iff nγ₀, mγ₀ x, List.mem_singleton]

theorem RankCtx.prop_5_20_word (hC : C.Axioms) (HA : C.WordHyp θ A) (HB : C.WordHyp θ B)
    {lam m : ℕ → ℕ}
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1)) (hlo : ∀ p, 2 * θ + 4 * (C.S + C.τ + 1) ≤ lam (m p))
    (hhi : ∀ p, lam (m p) + 2 * (2 * C.S) + 4 * (C.S + C.τ + 1) + 2 * θ ≤ 2 * C.n)
    {u : ℕ} {e : ℕ ≃ ℕ} {Down Up : List ℕ} (corr : C.TurnCorr θ A B u e Down Up)
    {tieA tieB : ℕ → Bool}
    (htie : ∀ a ∈ (TState.ofWord C θ A).labels, a ∉ Down →
      tieB (e a) = (if a = u then !tieA a else tieA a)) :
    C.canR θ lam m tieA A = C.canR θ lam m tieB B := by
  have h₁ := HA.sysAx hC
  have h₂ := HB.sysAx hC
  have d₁ := HA.sysDetect hC
  have d₂ := HB.sysDetect hC
  have q₁ := HA.sysQuant hC
  have q₂ := HB.sysQuant hC
  have huL : u ∈ (TState.ofWord C θ A).labels := corr.u_mem
  have heu : e u ∈ (TState.ofWord C θ B).labels ∧ e u ∉ Up := by
    have h1 : e u ∈ ((TState.ofWord C θ A).labels.filter (fun x => decide (x ∉ Down))).map e :=
      List.mem_map_of_mem (by rw [List.mem_filter, decide_eq_true_eq]; exact ⟨huL, corr.u_down⟩)
    rw [corr.labels, List.mem_filter, decide_eq_true_eq] at h1
    exact h1
  have sD : ∀ d ∈ Down, ((TState.ofWord C θ A).sys C).Short lam m d := by
    intro d hd
    obtain ⟨hdL, z, b, hz, hsm⟩ := corr.down_small d hd
    have hdu : d ∉ [u] := by
      intro hm
      rw [List.mem_singleton.mp hm] at hd
      exact corr.u_down hd
    exact SideSys.short_of_small h₁ q₁ hlo hhi hdL
      ⟨by simp, fun x hx => by rw [List.mem_singleton.mp hx]; exact huL⟩ hdu hz hsm
  have sU : ∀ d ∈ Up, ((TState.ofWord C θ B).sys C).Short lam m d := by
    intro d hd
    obtain ⟨hdL, z, b, hz, hsm⟩ := corr.up_small d hd
    have hdu : d ∉ [e u] := by
      intro hm
      rw [List.mem_singleton.mp hm] at hd
      exact heu.2 hd
    exact SideSys.short_of_small h₂ q₂ hlo hhi hdL
      ⟨by simp, fun x hx => by rw [List.mem_singleton.mp hx]; exact heu.1⟩ hdu hz hsm
  obtain ⟨hDown, hK⟩ := SideSys.canCfg_turn h₁ d₁ h₂ d₂ q₁ hlam huL corr.u_down sD sU
    (corr.rel hC HA HB) htie
  set KA := ((TState.ofWord C θ A).sys C).canCfg lam m tieA with hKA
  set KB := ((TState.ofWord C θ B).sys C).canCfg lam m tieB with hKB
  have nKA : KA.Nodup := (SideSys.canCfg_cfg h₁ lam m tieA).1
  have nKB : KB.Nodup := (SideSys.canCfg_cfg h₂ lam m tieB).1
  have lKA : ∀ x ∈ KA, x ∈ (TState.ofWord C θ A).labels := (SideSys.canCfg_cfg h₁ lam m tieA).2
  have hγ : ∀ x ∈ toggle u KA, x ∈ (TState.ofWord C θ A).labels ∧ x ∉ Down := by
    intro x hx
    rcases mem_of_mem_toggle hx with e1 | e1
    · rw [e1]
      exact ⟨huL, corr.u_down⟩
    · exact ⟨lKA x e1, fun hd => hDown x hd e1⟩
  have nγ : (toggle u KA).Nodup := toggle_nodup nKA
  have w1 : C.canR θ lam m tieA A = ((TState.ofWord C θ A).run C KA).word := rfl
  have w2 : C.canR θ lam m tieB B = ((TState.ofWord C θ B).run C KB).word := rfl
  have p1 : KA.Perm (toggle u (toggle u KA)) :=
    (List.perm_ext_iff_of_nodup nKA (toggle_nodup nγ)).mpr (fun x => (mem_toggle_toggle nKA).symm)
  have p2 : ((toggle u KA).map e).Perm KB := by
    refine (List.perm_ext_iff_of_nodup (nγ.map e.injective) nKB).mpr (fun x => ?_)
    rw [hK x, List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, (hγ a ha).1, (hγ a ha).2, rfl, ha⟩
    · rintro ⟨a, -, -, rfl, ha⟩
      exact ⟨a, ha, rfl⟩
  rw [w1, w2, TState.ofWord_run_perm hC HA p1 nKA, corr.word _ nγ hγ,
    TState.ofWord_run_perm hC HB p2 (nγ.map e.injective)]

end Words

end BurnsideOdd
