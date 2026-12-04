import BurnsideOdd.Sp12UWinner

namespace BurnsideOdd.Sp12U

open RankCtx L510 Blk Thin S71c

theorem one_sided_decision {α : Type*} [LinearOrder α] {C : RankCtx α} {θ : ℕ}
    {Z A P u S S' : List α} {W U V : List ℕ} {lam m : ℕ → ℕ}
    (ax : C.Axioms) (H : C.WordHyp θ Z) (HA : C.WordHyp θ A)
    (top : C.n + 2*C.S + 4*(C.S+C.τ+1) ≤ lam (m 1))
    (occ : C.LongOcc θ Z P u S) (occ' : C.LongOcc θ A P u S')
    (h : SharedEnd ((TState.ofWord C θ Z).sys C) ((TState.ofWord C θ A).sys C) W U V P.length)
    (iso : ∀ q, succOf P.length (TState.ofWord C θ Z).labels=some q →
      ¬ (TState.ofWord C θ Z).EssNonIso C P.length q)
    (keep : ∀ q, succOf P.length (TState.ofWord C θ A).labels=some q → ∀ γ z z' B B',
      γ.Nodup → P.length ∉ γ → (TState.ofWord C θ A).Side C γ P.length z B →
      (TState.ofWord C θ A).Side C (toggle q γ) P.length z' B' → z.length=z'.length)
    (fixed : C.canCfgW θ lam m (C.tieC θ lam m A) A=[])
    (on : P.length ∈ C.canCfgW θ lam m (C.tieC θ lam m Z) Z) : False := by
  classical
  let a := P.length
  let X := (TState.ofWord C θ Z).sys C
  let Y := (TState.ofWord C θ A).sys C
  have az := (TState.ofWord_occ_of_long ax H occ).1
  have aa := (TState.ofWord_occ_of_long ax HA occ').1
  have offX (q) (s : succOf a X.labels=some q) (e : X.EssNonIso a q) : X.CertR lam m a q false :=
    (iso q s e).elim
  have offY (q) (s : succOf a Y.labels=some q) (e : Y.EssNonIso a q) : Y.CertR lam m a q false := by
    have label := succOf_mem _ s
    rcases SideSys.winner_exists (HA.sysAx ax) (HA.sysQuant ax) top label (C.tieC θ lam m A q=false) with hu|hv
    · exact (SideSys.lemma_5_17 (HA.sysAx ax) (HA.sysQuant ax) top s e _).1 hu
    · have mem := (mem_canCfgW_iff ax HA _ label).mpr hv
      rw [fixed] at mem
      exact (List.not_mem_nil mem).elim
  obtain ⟨nu,nv,mu,mv,win⟩ := (mem_canCfgW_iff ax H _ az).mp on
  obtain ⟨rB,pB,nuB,nvB,tdB⟩ := C.tieData_exists ax HA top aa
  obtain ⟨muB,mvB,_⟩ := tdB.minUV
  have eu : nu=nuB := le_antisymm (mu.2 _ (h.symm.lenU_kept offX keep muB.1))
    (muB.2 _ (h.lenU offY iso mu.1))
  have ev : nvB≤nv := mvB.2 _ (h.lenV offY iso mv.1)
  have goal : Y.WinsV lam m (C.tieC θ lam m A a=false) a := by
    refine ⟨nuB,nvB,muB,mvB,?_⟩
    rcases win with lt|⟨eq,tie⟩
    · exact Or.inl (by omega)
    by_cases better : nvB<nuB
    · exact Or.inl better
    have equalV : nvB=nv := by omega
    subst nuB
    subst nvB
    refine Or.inr ⟨eq,?_⟩
    have bit : C.tieC θ lam m Z a=true := by
      cases b : C.tieC θ lam m Z a
      · exact absurd b tie
      · rfl
    unfold RankCtx.tieC at bit ⊢
    obtain ⟨r,p,U₀,V₀,td,arc⟩ := of_decide_eq_true bit
    have eU := LeastOf.unique td.minUV.1 mu
    have eV := LeastOf.unique td.minUV.2.1 mv
    subst U₀
    subst V₀
    obtain ⟨b,hb,fb,big⟩ := occ.2.2
    have theta := H.θ_low
    have overlap := le_trans (Nat.mul_le_mul_right b.length (show C.τ+1≤θ by omega)) big
    obtain ⟨er,ep⟩ := RankCtx.TieData.point_left ax H HA td tdB
      ⟨P,u,S,u,S',u,[],[],b,occ,rfl,occ',rfl,by simp,by simp,hb,fb,overlap⟩
      (fun LU LV LU' LV' m₁ m₂ => by
        obtain ⟨_,_,l,v⟩ := (HA.sysAx ax).markL_unique aa (h.markL offY iso muB mvB m₁) m₂
        exact ⟨l,v⟩)
    have yes : ∃ r p U V, C.TieData θ lam m A a r p U V ∧
        (V<U ∨ U=V ∧ (tieCut C.inv (C.rel r) p).tieAbs C.inv=true) :=
      ⟨rB,pB,nu,nv,tdB,by simpa only [←er,←ep] using arc⟩
    rw [decide_eq_true yes];decide
  have mem := (mem_canCfgW_iff ax HA _ aa).mpr goal
  rw [fixed] at mem
  exact List.not_mem_nil mem

end BurnsideOdd.Sp12U
