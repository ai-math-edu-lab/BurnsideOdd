import BurnsideOdd.CertJ

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace CertM

variable {α : Type*} {C : RankCtx α}

theorem mem_of_succ_chain {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    ∀ M : List ℕ, M.Pairwise (· < ·) →
      (∀ i a b, M[i]? = some a → M[i + 1]? = some b → succOf a l = some b) →
      ∀ y ∈ l, (∃ a ∈ M, a ≤ y) → (∃ b ∈ M, y ≤ b) → y ∈ M := by
  intro M
  induction M with
  | nil =>
    intro _ _ y _ h _
    obtain ⟨a, ha, _⟩ := h
    simp at ha
  | cons a M ih =>
    intro hs hsucc y hy h1 h2
    obtain ⟨a₁, ha₁, e1⟩ := h1
    obtain ⟨b, hb, e2⟩ := h2
    have hrest := List.pairwise_cons.mp hs
    have hay : a ≤ y := by
      rcases List.mem_cons.mp ha₁ with e | e
      · rw [← e]
        exact e1
      · exact le_trans (le_of_lt (hrest.1 a₁ e)) e1
    rcases Nat.eq_or_lt_of_le hay with e | hlt
    · rw [← e]
      simp
    · apply List.mem_cons_of_mem
      have hbM : b ∈ M := by
        rcases List.mem_cons.mp hb with e | e
        · subst e
          omega
        · exact e
      cases M with
      | nil => simp at hbM
      | cons c M' =>
        have hac : succOf a l = some c := hsucc 0 a c rfl rfl
        have hcy : c ≤ y := (succOf_lt_le l hl hac).2 y hy hlt
        exact ih hrest.2 (fun i a' b' h h' => hsucc (i + 1) a' b' (by simpa using h)
          (by simpa using h')) y hy ⟨c, by simp, hcy⟩ ⟨b, hbM, e2⟩

theorem len_toggle_far {Y : SideSys ℕ α} (hY : Y.Ax) {a c : ℕ} (ha : a ∈ Y.labels)
    (hc : c ∈ Y.labels) (hne : c ≠ a) (h1 : succOf a Y.labels ≠ some c)
    (h2 : succOf c Y.labels ≠ some a) {ρ : List ℕ} (hρ : ρ.Nodup) (lρ : ∀ x ∈ ρ, x ∈ Y.labels)
    {z z' : List α} {B B' : ℕ} (hs : Y.Side ρ a z B) (hs' : Y.Side (toggle c ρ) a z' B') :
    B = B' ∧ z.length = z'.length := by
  have lρ' : ∀ x ∈ toggle c ρ, x ∈ Y.labels := by
    intro x hx
    rcases mem_of_mem_toggle hx with e | e
    · rw [e]
      exact hc
    · exact lρ x e
  refine hY.congr ha hρ (toggle_nodup hρ) lρ lρ' (mem_toggle_of_ne (Ne.symm hne)).symm ?_ ?_ hs hs'
  · constructor
    · rintro ⟨x, hx, hxs⟩
      have hxc : x ≠ c := fun e => h2 (e ▸ hxs)
      exact ⟨x, (mem_toggle_of_ne hxc).mpr hx, hxs⟩
    · rintro ⟨x, hx, hxs⟩
      have hxc : x ≠ c := fun e => h2 (e ▸ hxs)
      exact ⟨x, (mem_toggle_of_ne hxc).mp hx, hxs⟩
  · constructor
    · rintro ⟨x, hx, hxs⟩
      have hxc : x ≠ c := fun e => h1 (e ▸ hxs)
      exact ⟨x, (mem_toggle_of_ne hxc).mpr hx, hxs⟩
    · rintro ⟨x, hx, hxs⟩
      have hxc : x ≠ c := fun e => h1 (e ▸ hxs)
      exact ⟨x, (mem_toggle_of_ne hxc).mp hx, hxs⟩

theorem pre_transport_gen (hC : C.Axioms) {θ : ℕ} {X W : List α} (HX : C.WordHyp θ X)
    (HW : C.WordHyp θ W) {σ : List ℕ} {E : ℕ ≃ ℕ} {L : ℕ → Prop}
    (H : Corr C θ X σ W E L) {Y₀ : SideSys ℕ α}
    (hlab : Y₀.labels.Sublist (TState.ofWord C θ X).labels)
    (hside : ∀ ρ : List ℕ, ρ.Nodup → (∀ x ∈ ρ, L x) → ∀ a, L a → ∀ (z : List α) (B : ℕ),
      (Y₀.Side ρ a z B ↔ (TState.ofWord C θ X).Side C (sdiff σ ρ) a z B))
    {lam m : ℕ → ℕ} {seq γ : List ℕ}
    (hc : Y₀.Pre lam m seq γ) (hlive : ∀ a ∈ seq, L a) :
    ((TState.ofWord C θ W).sys C).Pre lam m (seq.map E) (γ.map E) := by
  have hcons : seq <:+: Y₀.labels := hc.common.consecutive
  have hsortX : Y₀.labels.Pairwise (· < ·) := (TState.ofWord_sorted hC HX).sublist hlab
  have hsortW := TState.ofWord_sorted hC HW
  have hndW := TState.ofWord_nodup hC HW
  have hYW := HW.sysAx hC
  have hseqs : seq.Pairwise (· < ·) := hsortX.sublist hcons.sublist
  have hγnd : γ.Nodup := hc.common.nodup
  have hγL : ∀ x ∈ γ, L x := fun x hx => hlive x (hc.common.sub x hx)
  have hidxL : ∀ p a, seq[p]? = some a → L a := fun p a h => hlive a (List.mem_of_getElem? h)
  have T : ∀ ρ : List ℕ, ρ.Nodup → (∀ x ∈ ρ, L x) → ∀ a, L a → ∀ (z : List α) (B : ℕ),
      (Y₀.Side ρ a z B ↔
        (TState.ofWord C θ W).Side C (ρ.map E) (E a) z B) :=
    fun ρ hρ hρL a ha z B => (hside ρ hρ hρL a ha z B).trans (H.side ρ hρ hρL a ha z B)
  have hTog : ∀ a, L a → ∀ ρ : List ℕ, ρ.Nodup → (∀ x ∈ ρ, L x) → ∀ x ∈ toggle a ρ, L x := by
    intro a ha ρ _ hρL x hx
    rcases mem_of_mem_toggle hx with e | e
    · rw [e]; exact ha
    · exact hρL x e
  have hMs : (seq.map E).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact hseqs.imp_of_mem (fun hx hy hxy => H.mono _ _ (hlive _ hx) (hlive _ hy) hxy)
  have hγW : ∀ x ∈ γ.map E, x ∈ (TState.ofWord C θ W).labels := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (H.mem y (hγL y hy)).2
  have hc1 : ∀ b₀ b₁, (seq.map E)[0]? = some b₀ → (seq.map E)[1]? = some b₁ →
      ∃ ρ : List ℕ, ρ.Nodup ∧ (∀ a ∈ ρ, a = b₀ ∨ a = b₁) ∧
        ((∃ z z' B B', (TState.ofWord C θ W).Side C ρ b₁ z B ∧
            (TState.ofWord C θ W).Side C (toggle b₀ ρ) b₁ z' B' ∧ z ≠ z') ∨
         (∃ z z' B B', (TState.ofWord C θ W).Side C ρ b₀ z B ∧
            (TState.ofWord C θ W).Side C (toggle b₁ ρ) b₀ z' B' ∧ z ≠ z')) := by
    intro b₀ b₁ h0 h1
    obtain ⟨a₀, h0', rfl⟩ := getElem?_map_some h0
    obtain ⟨a₁, h1', rfl⟩ := getElem?_map_some h1
    have hL0 := hidxL 0 a₀ h0'
    have hL1 := hidxL 1 a₁ h1'
    obtain ⟨ρ, nρ, sρ, hcl⟩ := hc.common.c1 a₀ a₁ h0' h1'
    have hρL : ∀ x ∈ ρ, L x := fun x hx => (sρ x hx).elim (fun e => e ▸ hL0) (fun e => e ▸ hL1)
    refine ⟨ρ.map E, nρ.map E.injective, fun b hb => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
      rcases sρ x hx with e | e
      · exact Or.inl (by rw [e])
      · exact Or.inr (by rw [e])
    · rcases hcl with ⟨z, z', B, B', s1, s2, s3⟩ | ⟨z, z', B, B', s1, s2, s3⟩
      · refine Or.inl ⟨z, z', B, B', (T ρ nρ hρL a₁ hL1 z B).mp s1, ?_, s3⟩
        have := (T (toggle a₀ ρ) (toggle_nodup nρ) (hTog a₀ hL0 ρ nρ hρL) a₁ hL1 z' B').mp s2
        rwa [map_toggle] at this
      · refine Or.inr ⟨z, z', B, B', (T ρ nρ hρL a₀ hL0 z B).mp s1, ?_, s3⟩
        have := (T (toggle a₁ ρ) (toggle_nodup nρ) (hTog a₁ hL1 ρ nρ hρL) a₀ hL0 z' B').mp s2
        rwa [map_toggle] at this
  have hsucc : ∀ i a b, seq[i]? = some a → seq[i + 1]? = some b →
      succOf (E a) (TState.ofWord C θ W).labels = some (E b) := by
    intro i a b ha hb
    have hLa := hidxL i a ha
    have hLb := hidxL (i + 1) b hb
    obtain ⟨hi1, hb'⟩ := List.getElem?_eq_some_iff.mp hb
    obtain ⟨hi0, ha'⟩ := List.getElem?_eq_some_iff.mp ha
    have hab : a < b := by
      rw [← ha', ← hb']
      exact List.pairwise_iff_getElem.mp hseqs i (i + 1) hi0 hi1 (by omega)
    have hEab : E a < E b := H.mono a b hLa hLb hab
    have haW := (H.mem a hLa).2
    have hbW := (H.mem b hLb).2
    by_contra hne
    have hfar2 : succOf (E b) (TState.ofWord C θ W).labels ≠ some (E a) := fun h => by
      have := (succOf_lt_le _ hsortW h).1
      omega
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi
      have hE := hc1 (E a) (E b) (by simp [List.getElem?_map, ha])
        (by simp [List.getElem?_map, hb])
      rcases TState.adjacent_of_essNonIso hC HW.S_pos HW.S_le HW.τ_le (TState.ofWord_invG hC HW)
          hndW (TState.ofWord_bounded hC HW) haW hbW (ne_of_lt hEab) hE with h | h
      · exact hne h
      · exact hfar2 h
    · obtain ⟨z, B, s1, s2⟩ := hc.c2 i a hi hi1 ha
      obtain ⟨z', B', s1', s2'⟩ := hc.common.c4 (i + 1) b a (by omega) hb (by simpa using ha)
      have t1 := (T γ hγnd hγL a hLa z B).mp s1
      have t2 := (T (toggle b γ) (toggle_nodup hγnd) (hTog b hLb γ hγnd hγL) a hLa z' B').mp s1'
      rw [map_toggle] at t2
      obtain ⟨eB, eL⟩ := len_toggle_far hYW haW hbW (ne_of_gt hEab) hne hfar2
        (hγnd.map E.injective) hγW t1 t2
      simp only [Nat.add_sub_cancel] at s2'
      rw [← eB, ← eL] at s2'
      exact absurd s2' (not_lt.mpr s2)
  have hcons' : seq.map E <:+: (TState.ofWord C θ W).labels := by
    apply infix_of_convex _ _ hsortW hMs
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      exact (H.mem a (hlive a ha)).2
    · exact mem_of_succ_chain hsortW _ hMs (fun i b b' h h' => by
        obtain ⟨a, ha, rfl⟩ := getElem?_map_some h
        obtain ⟨a', ha', rfl⟩ := getElem?_map_some h'
        exact hsucc i a a' ha ha')
  refine ⟨⟨hcons', by simpa using hc.common.two, ?_, hγnd.map E.injective, hc1, ?_, ?_⟩, ?_⟩
  ·
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    exact List.mem_map_of_mem (hc.common.sub x hx)
  ·
    intro b₀ b₁ h0 h1
    obtain ⟨a₀, h0', rfl⟩ := getElem?_map_some h0
    obtain ⟨a₁, h1', rfl⟩ := getElem?_map_some h1
    have hL0 := hidxL 0 a₀ h0'
    have hL1 := hidxL 1 a₁ h1'
    obtain ⟨z, z', B, B', s1, s2, s3, s4⟩ := hc.common.c3 a₀ a₁ h0' h1'
    refine ⟨z, z', B, B', (T γ hγnd hγL a₁ hL1 z B).mp s1, ?_, s3, fun e hm => ?_⟩
    · have := (T (toggle a₀ γ) (toggle_nodup hγnd) (hTog a₀ hL0 γ hγnd hγL) a₁ hL1 z' B').mp s2
      rwa [map_toggle] at this
    · obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hm
      exact s4 e (E.injective hxe ▸ hx)
  ·
    intro p b b' hp hb hb'
    obtain ⟨a, ha, rfl⟩ := getElem?_map_some hb
    obtain ⟨a', ha', rfl⟩ := getElem?_map_some hb'
    obtain ⟨z, B, s1, s2⟩ := hc.common.c4 p a a' hp ha ha'
    refine ⟨z, B, ?_, s2⟩
    have := (T (toggle a γ) (toggle_nodup hγnd) (hTog a (hidxL p a ha) γ hγnd hγL) a'
      (hidxL _ a' ha') z B).mp s1
    rwa [map_toggle] at this
  ·
    intro p b hp hlt hb
    obtain ⟨a, ha, rfl⟩ := getElem?_map_some hb
    obtain ⟨z, B, s1, s2⟩ := hc.c2 p a hp (by simpa using hlt) ha
    exact ⟨z, B, (T γ hγnd hγL a (hidxL p a ha) z B).mp s1, s2⟩

theorem cand_of_pre (hC : C.Axioms) {θ : ℕ} {W : List α} (HW : C.WordHyp θ W)
    {lam m : ℕ → ℕ} {M γ : List ℕ} (hP : ((TState.ofWord C θ W).sys C).Pre lam m M γ) :
    ∃ (kind' : Bool) (M' γ' : List ℕ), (TState.ofWord C θ W).Cand C lam m kind' M' γ' ∧
      M <+: M' := by
  obtain ⟨pre, rest, hl⟩ := hP.common.consecutive
  obtain ⟨M', γ', kind', hc', hpre, -⟩ :=
    SideSys.Pre.exists_cand (HW.sysAx hC) rest pre M γ hl.symm hP
  exact ⟨kind', M', γ', TState.cand_sys_iff.mpr hc', hpre⟩

theorem cand_transport_new (hC : C.Axioms) {θ : ℕ} {lam m : ℕ → ℕ} {tie : ℕ → Bool}
    {X : List α} (HR : RunWordHyp C θ lam m tie X) {E : ℕ ≃ ℕ}
    (H : Corr C θ X (C.canCfgW θ lam m tie X) (C.canR θ lam m tie X) E (LiveR C θ lam m tie X))
    {lam' m' : ℕ → ℕ} {kind : Bool} {seq σ' : List ℕ}
    (hc : (TState.ofWord C θ X).Cand C lam' m' kind seq σ')
    (hlive : ∀ a ∈ seq, LiveR C θ lam m tie X a) :
    ∃ (kind' : Bool) (seq' γ : List ℕ),
      (TState.ofWord C θ (C.canR θ lam m tie X)).Cand C lam' m' kind' seq' γ ∧
      seq.map E <+: seq' := by
  have HX := HR.self
  have hY := HX.sysAx hC
  have hcfg := SideSys.canCfg_cfg hY lam m tie
  obtain ⟨γ, hγ⟩ := cand_frame hC HX hcfg.1 hcfg.2 hc
  have hP := pre_transport_gen hC HX HR.canR H (Y₀ := ((TState.ofWord C θ X).sys C).shift
    (C.canCfgW θ lam m tie X)) (List.Sublist.refl _)
    (fun ρ hρ _ a _ z B => shift_side_iff hC HX hcfg.1 hρ) ⟨hγ.common, hγ.c2⟩ hlive
  exact cand_of_pre hC HR.canR hP

theorem certE_last_dead_new (hC : C.Axioms) {θ : ℕ} {lam m : ℕ → ℕ} {tie : ℕ → Bool}
    {X : List α}
    (hlo : ∀ p, 2 * θ + 4 * (C.S + C.τ + 1) ≤ lam (m p))
    (hhi : ∀ p, lam (m p) + 2 * (2 * C.S) + 4 * (C.S + C.τ + 1) + 2 * θ ≤ 2 * C.n)
    (HR : RunWordHyp C θ lam m tie X) {E : ℕ ≃ ℕ}
    (H : Corr C θ X (C.canCfgW θ lam m tie X) (C.canR θ lam m tie X) E (LiveR C θ lam m tie X))
    {kind : Bool} {seq σ' : List ℕ} {c : ℕ}
    (hc : (TState.ofWord C θ X).Cand C lam m kind (seq ++ [c]) σ') (h2 : 2 ≤ seq.length)
    (hcσ : c ∉ C.canCfgW θ lam m tie X) (hdead : ¬ LiveR C θ lam m tie X c)
    (hlive : ∀ a ∈ seq, LiveR C θ lam m tie X a) :
    ∃ (kind' : Bool) (seq' γ : List ℕ),
      (TState.ofWord C θ (C.canR θ lam m tie X)).Cand C lam m kind' seq' γ ∧
      seq.map E <+: seq' := by
  have HX := HR.self
  have hY := HX.sysAx hC
  have hD := HX.sysDetect hC
  have hcfg := SideSys.canCfg_cfg hY lam m tie
  have hcX : c ∈ (TState.ofWord C θ X).labels := hc.common.consecutive.subset (by simp)
  have hS : ((TState.ofWord C θ X).sys C).Short lam m c := by
    unfold LiveR Live at hdead
    push Not at hdead
    obtain ⟨i, -, -, z, b, hz, hlt⟩ := hdead hcX
    exact SideSys.short_of_small hY (HX.sysQuant hC) hlo hhi hcX
      ⟨hcfg.1.sublist (List.take_sublist _ _), fun x hx => hcfg.2 x (List.mem_of_mem_take hx)⟩
      (fun hm => hcσ (List.mem_of_mem_take hm)) hz hlt
  have hnd : (seq ++ [c]).Nodup := hY.nodup.sublist hc.common.consecutive.sublist
  have hcs : c ∉ seq := not_mem_of_nodup_append_single hnd
  have hidx : ∀ i, i < seq.length → (seq ++ [c])[i]? ≠ some c := by
    intro i hi h
    rw [List.getElem?_append_left hi] at h
    exact hcs (List.mem_of_getElem? h)
  obtain ⟨seq', σ'', hc', -, -, -, hor⟩ := SideSys.cand_without hY hS (TState.cand_sys_iff.mp hc)
    (hidx 0 (by omega)) (hidx 1 (by omega))
  have hseq : seq' = seq := by
    rcases hor with e | e
    · exfalso
      have : c ∈ (((TState.ofWord C θ X).sys C).without c).labels :=
        hc'.common.consecutive.subset (by rw [e]; simp)
      exact (hY.nodup.mem_erase_iff.mp this).1 rfl
    · exact (List.append_cancel_right e).symm
  subst hseq
  have hZ := hY.without c
  have hDZ := hD.without hY c
  have hNd : (((TState.ofWord C θ X).sys C).without c).NdAgree
      ((((TState.ofWord C θ X).sys C).without c).shift []) := by
    refine ⟨rfl, fun γ hγ a z B => ⟨fun h => ⟨γ, hγ, fun x => by simp, h⟩, ?_⟩⟩
    rintro ⟨δ, nδ, mδ, hs⟩
    have hp : δ.Perm γ := (List.perm_ext_iff_of_nodup nδ hγ).mpr (fun x => by rw [mδ x]; simp)
    exact (TState.side_perm hC HX.S_pos HX.S_le HX.τ_le (TState.ofWord_invG hC HX) (hp.erase c)
      (nδ.erase c)).mp hs
  have h0 := hNd.cand hZ.nodup hc'
  have hσZ : ∀ x ∈ C.canCfgW θ lam m tie X,
      x ∈ (((TState.ofWord C θ X).sys C).without c).labels ∧ x ∉ ([] : List ℕ) := by
    intro x hx
    refine ⟨hY.nodup.mem_erase_iff.mpr ⟨fun e => hcσ (e ▸ hx), hcfg.2 x hx⟩, by simp⟩
  have := cand_frame_append hZ hDZ (C.canCfgW θ lam m tie X) [] (SideSys.cfg_nil _) hcfg.1 hσZ
    ⟨σ'', h0⟩
  simp only [List.nil_append] at this
  obtain ⟨γ, hγ⟩ := this
  have hside : ∀ ρ : List ℕ, ρ.Nodup → (∀ x ∈ ρ, LiveR C θ lam m tie X x) → ∀ a,
      LiveR C θ lam m tie X a → ∀ (z : List α) (B : ℕ),
      (((((TState.ofWord C θ X).sys C).without c).shift (C.canCfgW θ lam m tie X)).Side ρ a z B ↔
        (TState.ofWord C θ X).Side C (sdiff (C.canCfgW θ lam m tie X) ρ) a z B) := by
    intro ρ hρ hρL a _ z B
    have hcρ : c ∉ ρ := fun h => hdead (hρL c h)
    constructor
    · rintro ⟨δ, nδ, mδ, hs⟩
      have hcδ : c ∉ δ := by
        rw [mδ c]
        simp [hcσ, hcρ]
      change (TState.ofWord C θ X).Side C (δ.erase c) a z B at hs
      rw [List.erase_of_not_mem hcδ] at hs
      have hp : δ.Perm (sdiff (C.canCfgW θ lam m tie X) ρ) :=
        (List.perm_ext_iff_of_nodup nδ (sdiff_nodup hcfg.1 hρ)).mpr
          (fun x => by rw [mδ x, mem_sdiff]; tauto)
      exact (TState.side_perm hC HX.S_pos HX.S_le HX.τ_le (TState.ofWord_invG hC HX) hp nδ).mp hs
    · intro h
      refine ⟨sdiff (C.canCfgW θ lam m tie X) ρ, sdiff_nodup hcfg.1 hρ,
        fun x => by rw [mem_sdiff]; tauto, ?_⟩
      have hcδ : c ∉ sdiff (C.canCfgW θ lam m tie X) ρ := by
        rw [mem_sdiff]
        tauto
      show (TState.ofWord C θ X).Side C ((sdiff (C.canCfgW θ lam m tie X) ρ).erase c) a z B
      rw [List.erase_of_not_mem hcδ]
      exact h
  have hP := pre_transport_gen hC HX HR.canR H
    (Y₀ := (((TState.ofWord C θ X).sys C).without c).shift (C.canCfgW θ lam m tie X))
    (List.erase_sublist ..) hside ⟨hγ.common, hγ.c2⟩ hlive
  exact cand_of_pre hC HR.canR hP

end CertM

end BurnsideOdd
