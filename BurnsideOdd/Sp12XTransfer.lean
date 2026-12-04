import BurnsideOdd.Sp12XLayout
import BurnsideOdd.RightXP

namespace BurnsideOdd.Sp12X

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin Loc4 GapMid

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ}

theorem candidate_stays {A : List α} (ax : C.Axioms) (H : C.WordHyp θ A)
    {W T : List ℕ} (eq : (TState.ofWord C θ A).labels = W++T)
    (isol : ∀ a ∈ W, ∀ b, b ∉ W → succOf a (TState.ofWord C θ A).labels = some b →
      ¬ (TState.ofWord C θ A).EssNonIso C a b) {seq σ : List ℕ} {kind : Bool} {a : ℕ}
    (hc : (TState.ofWord C θ A).Cand C lam m kind seq σ) (head : seq[0]?=some a)
    (hin : a ∈ W) : seq <:+: W := by
  have bound : ∀ p (hp : p < seq.length), seq[p] ∈ W := by
    intro p
    induction p with
    | zero => intro hp; rw [List.getElem?_eq_getElem hp,Option.some.injEq] at head; rwa [head]
    | succ p ih =>
      intro hp
      have prev := ih (by omega)
      by_contra ext
      have get₀ : seq[p+1-1]? = some seq[p] := by simp [List.getElem?_eq_getElem (by omega : p<seq.length)]
      have get₁ := List.getElem?_eq_getElem hp
      have next := succOf_of_infix hc.common.consecutive (TState.ofWord_nodup ax H)
        (List.getElem?_eq_getElem (by omega : p < seq.length)) get₁
      exact isol _ prev _ ext next (LemFR.cand_consec_ess ax H hc (by omega : 1 ≤ p+1) get₀ get₁)
  have allIn : ∀ x ∈ seq, x ∈ W := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    exact bound j hj
  have ci := hc.common.consecutive
  rw [eq] at ci
  obtain ⟨u,v,e,hu,hv⟩ := Sp12C.infix_append_split ci
  have nd := TState.ofWord_nodup ax H
  rw [eq] at nd
  have nv : v = [] := by
    cases v with
    | nil => rfl
    | cons x xs =>
      exfalso
      have xt := hv.subset (List.mem_cons_self ..)
      have xw := allIn x (by rw [e]; simp)
      exact List.disjoint_of_nodup_append nd xw xt
  simpa only [e,nv,List.append_nil] using (show u <:+: W from hu)

theorem prefix_candidate {Y₁ Y₂ : SideSys ℕ α} {V T₁ T₂ : List ℕ}
    (e₁ : Y₁.labels=V++T₁) (e₂ : Y₂.labels=V++T₂) (ax : Y₂.Ax)
    (ord₁ : Y₁.labels.Pairwise (· < ·)) (ord₂ : Y₂.labels.Pairwise (· < ·))
    (hs : SideEqOn Y₁ Y₂ (· ∈ V)) {kind : Bool} {seq σ : List ℕ}
    (c : Y₁.Cand lam m kind seq σ) (hcons : seq <:+: V)
    (isol : ∀ a ∈ V, ∀ b, b ∉ V → succOf a Y₂.labels = some b → ¬ (Y₂.shift []).EssNonIso a b) :
    Y₂.Cand lam m kind seq σ := by
  have hseqV : ∀ x ∈ seq, x ∈ V := fun x hx => hcons.subset hx
  have hσV : ∀ x ∈ σ, x ∈ V := fun x hx => hseqV x (c.common.sub x hx)
  have nσ := c.common.nodup
  have gm : ∀ {p : ℕ} {x : ℕ}, seq[p]? = some x → x ∈ V :=
    fun hx => hseqV _ (List.mem_of_getElem? hx)
  refine ⟨⟨?_, c.common.two, c.common.sub, nσ, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [e₂]
    exact hcons.trans (List.prefix_append V T₂).isInfix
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
  · intro a' b ha' hr
    have aV := hseqV _ (List.mem_of_getLast? ha')
    have am : a' ∈ Y₂.labels := e₂ ▸ List.mem_append_left _ aV
    obtain ⟨ab,bm⟩ := rightOf_lt ord₂ hr
    by_cases bV : b ∈ V
    · have hr₁ := CertM.rightOf_of_lt ord₁ (e₁ ▸ List.mem_append_left _ aV)
        (e₁ ▸ List.mem_append_left _ bV) ab
      obtain ⟨z,B,s,pass⟩ := c.c5 a' b ha' hr₁
      have nb := SideSys.NdAgree.not_mem_of_rightOf (ord₁.imp (fun lt => Nat.ne_of_lt lt))
        c.common.consecutive ha' hr₁
      have nd : (b::σ).Nodup := List.nodup_cons.mpr ⟨fun h => nb (c.common.sub _ h),nσ⟩
      exact ⟨z,B,(hs _ nd (by simpa using And.intro bV hσV) _ aV _ _).mp s,pass⟩
    · obtain ⟨z,B,s,pass⟩ := c.last a' ha'
      have s₂ := (hs _ nσ hσV _ aV _ _).mp s
      have nb : b ∉ σ := fun h => bV (hσV _ h)
      have cfg : Y₂.Cfg σ := ⟨nσ,fun x hx => e₂ ▸ List.mem_append_left _ (hσV _ hx)⟩
      have cfg' : Y₂.Cfg (b::σ) := ⟨List.nodup_cons.mpr ⟨nb,nσ⟩,by simpa using And.intro bm cfg.2⟩
      obtain ⟨z',B',side⟩ := ax.exists_side am cfg'.1
      have cmp := SideSys.slen_eq_of_iso ax am cfg cfg' (by simp [Nat.ne_of_lt ab]) (by
        intro d adj dep
        by_cases same : d=b
        · subst d
          exfalso
          apply dep
          refine ⟨adj,?_⟩
          rcases adj with h | h
          · exact isol _ aV _ bV h
          · have := ofWord_succOf_lt _ ord₂ h; omega
        · simp [same])
      rw [SideSys.slen_eq ax am cfg s₂,SideSys.slen_eq ax am cfg' side] at cmp
      have base := (ax.root am nσ cfg'.1 s₂ side).1
      exact ⟨z',B',side,by rwa [← cmp,← base]⟩

theorem marked_prefix [LinearOrder α] (ax : C.Axioms)
    (hlam : C.n+2*C.S+4*(C.S+C.τ+1) ≤ lam (m 1)) {A B P u S S' : List α}
    (H : C.WordHyp θ A) (H' : C.WordHyp θ B)
    (hl : C.LongOcc θ A P u S) (hl' : C.LongOcc θ B P u S')
    {W T₁ T₂ : List ℕ} (e₁ : (TState.ofWord C θ A).labels=W++T₁)
    (e₂ : (TState.ofWord C θ B).labels=W++T₂) (aw : P.length ∈ W)
    (hs : SideEqOn ((TState.ofWord C θ A).sys C) ((TState.ofWord C θ B).sys C) (· ∈ W))
    (iso₁ : ∀ a ∈ W, ∀ b, b ∉ W → succOf a (TState.ofWord C θ A).labels = some b →
      ¬ (TState.ofWord C θ A).EssNonIso C a b)
    (iso₂ : ∀ a ∈ W, ∀ b, b ∉ W → succOf a (TState.ofWord C θ B).labels = some b →
      ¬ (TState.ofWord C θ B).EssNonIso C a b) :
    P.length ∈ C.canCfgW θ lam m (C.tieC θ lam m A) A ↔
    P.length ∈ C.canCfgW θ lam m (C.tieC θ lam m B) B := by
  let a := P.length
  have ha := (TState.ofWord_occ_of_long ax H hl).1
  have hb := (TState.ofWord_occ_of_long ax H' hl').1
  have transfer : ∀ kind seq σ, ((TState.ofWord C θ A).sys C).Cand lam m kind seq σ →
      seq[0]?=some a → ((TState.ofWord C θ B).sys C).Cand lam m kind seq σ := by
    intro kind seq σ c h0
    apply prefix_candidate e₁ e₂ (H'.sysAx ax) (TState.ofWord_sorted ax H) (TState.ofWord_sorted ax H') hs c
      (candidate_stays ax H e₁ iso₁ (TState.cand_sys_iff.mpr c) h0 aw)
    intro i hi j hj su he
    exact iso₂ i hi j hj su ((TState.ndAgree_shift_nil ax H').symm.essNonIso he)
  have key : ∀ t, (((TState.ofWord C θ A).sys C).WinsV lam m t a ↔
      ((TState.ofWord C θ B).sys C).WinsV lam m t a) ∧ C.tieC θ lam m B a = C.tieC θ lam m A a := by
    intro t
    cases eq : succOf a W with
    | some q =>
      have loc : LocAt ((TState.ofWord C θ A).sys C) ((TState.ofWord C θ B).sys C)
          W T₁ T₂ a q := ⟨H.sysAx ax,H'.sysAx ax,e₁,e₂,hs,aw,eq⟩
      have cert := loc.certR_iff transfer
      refine ⟨loc.winsV cert t,?_⟩
      unfold RankCtx.tieC
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨r,p,u₀,v₀,mark,win⟩
        exact ⟨r,p,u₀,v₀,tieData_loc ax H' H loc.symm (fun b => (cert b).symm) hlam hl' hl rfl mark,win⟩
      · rintro ⟨r,p,u₀,v₀,mark,win⟩
        exact ⟨r,p,u₀,v₀,tieData_loc ax H H' loc cert hlam hl hl' rfl mark,win⟩
    | none =>
      have loc : LocEnd ((TState.ofWord C θ A).sys C) ((TState.ofWord C θ B).sys C)
          W T₁ T₂ a := by
        refine ⟨H.sysAx ax,H'.sysAx ax,e₁,e₂,hs,aw,eq,?_,?_⟩
        · intro j hj
          apply iso₁ _ aw _ _ hj
          intro jw
          have nd := TState.ofWord_nodup ax H
          change succOf a (TState.ofWord C θ A).labels=some j at hj
          rw [e₁] at nd hj
          rw [(succOf_append_iff _ _ nd jw).mp hj] at eq; contradiction
        · intro j hj
          apply iso₂ _ aw _ _ hj
          intro jw
          have nd := TState.ofWord_nodup ax H'
          change succOf a (TState.ofWord C θ B).labels=some j at hj
          rw [e₂] at nd hj
          rw [(succOf_append_iff _ _ nd jw).mp hj] at eq; contradiction
      refine ⟨loc.winsV t,?_⟩
      unfold RankCtx.tieC
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨r,p,u₀,v₀,mark,win⟩
        exact ⟨r,p,u₀,v₀,tieData_locEnd ax H' H loc.symm hlam hl' hl rfl mark,win⟩
      · rintro ⟨r,p,u₀,v₀,mark,win⟩
        exact ⟨r,p,u₀,v₀,tieData_locEnd ax H H' loc hlam hl hl' rfl mark,win⟩
  change a ∈ _ ↔ a ∈ _
  rw [mem_canCfgW_iff ax H _ ha,mem_canCfgW_iff ax H' _ hb,(key True).2]
  exact (key _).1

end BurnsideOdd.Sp12X
