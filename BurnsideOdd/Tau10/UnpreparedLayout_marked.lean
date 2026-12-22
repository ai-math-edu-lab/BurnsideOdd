import BurnsideOdd.Sp12UDecision

namespace BurnsideOdd.Sp12U

open RankCtx L510 Blk Thin S71c

theorem fixed_min_strict {α : Type*} [LinearOrder α] {C : RankCtx α} {θ : ℕ}
    {Z A P u S S' : List α} {W U V : List ℕ} {lam m : ℕ → ℕ}
    (ax : C.Axioms) (H : C.WordHyp θ Z) (HA : C.WordHyp θ A)
    (top : C.n + 2*C.S + 4*(C.S+C.τ+1) ≤ lam (m 1))
    (occ : C.LongOcc θ Z P u S) (occ' : C.LongOcc θ A P u S')
    (h : SharedEnd ((TState.ofWord C θ Z).sys C) ((TState.ofWord C θ A).sys C) W U V P.length)
    (iso : ∀ q, succOf P.length (TState.ofWord C θ Z).labels=some q →
      ¬ (TState.ofWord C θ Z).EssNonIso C P.length q)
    (fixed : C.canCfgW θ lam m (C.tieC θ lam m A) A=[])
    (on : P.length ∈ C.canCfgW θ lam m (C.tieC θ lam m Z) Z) :
    ∃ nA nZ, ((TState.ofWord C θ A).sys C).MinU lam m P.length nA ∧
      ((TState.ofWord C θ Z).sys C).MinU lam m P.length nZ ∧ nA < nZ := by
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
  refine ⟨nuB,nu,muB,mu,?_⟩
  by_contra! hnot
  have eu : nu=nuB := le_antisymm hnot (muB.2 _ (h.lenU offY iso mu.1))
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

theorem fixed_successor_shortens {α : Type*} {Y₁ Y₂ : SideSys ℕ α} {W T₁ T₂ : List ℕ} {a : ℕ} (h : SharedEnd Y₁ Y₂ W T₁ T₂ a) {lam m : ℕ → ℕ} {N : ℕ}
    (off : ∀ q, succOf a Y₂.labels=some q → Y₂.EssNonIso a q → Y₂.CertR lam m a q false)
    {M : ℕ} (mn : Y₂.MinU lam m a M) (lt : N<M)
    (H : Y₁.LenU lam m a N) :
    ∃ q γ z z' B B', succOf a Y₁.labels=some q ∧ Y₁.Adm lam m a γ ∧ q ∈ γ ∧
      Y₁.Side γ a z B ∧ Y₁.Side (toggle q γ) a z' B' ∧ z.length=N ∧ M≤z'.length := by
  classical
  obtain ⟨γ,z,b,adm,side,len⟩ := H
  have ha : a ∈ Y₁.labels := by rw [h.e₁];exact List.mem_append_left _ h.ha
  by_cases existsOn : ∃ q, succOf a Y₁.labels=some q ∧ q ∈ γ
  · obtain ⟨q,succ,on⟩ := existsOn
    have out := h.succ_notW₁ succ
    have nd := toggle_nodup (j:=q) adm.1
    obtain ⟨z',b',s'⟩ := h.ax₁.exists_side ha nd
    have sub (i) (hi : i∈toggle q γ) : i∈Y₁.labels :=
      (mem_of_mem_toggle hi).elim (fun e => e ▸ succOf_mem _ succ) (adm.2.1 _)
    have no (c) (sc : succOf a Y₁.labels=some c) : c∉toggle q γ := by
      obtain rfl := Option.some.inj (sc.symm.trans succ)
      exact fun hh => (BurnsideOdd.mem_toggle_self adm.1).mp hh on
    obtain ⟨v,B,sv,lv⟩ := h.side_filter nd sub no s'
    have filter_eq : (toggle q γ).filter (fun c => decide (c ∈ W))=γ.filter (fun c => decide (c∈W)) := by
      rw [toggle,ite_eq_left on,adm.1.erase_eq_filter,List.filter_filter]
      apply List.filter_congr
      intro i _
      by_cases iq : i=q
      · subst i;simp [out]
      · simp [iq]
    rw [filter_eq] at sv
    have competitor : Y₂.LenU lam m a z'.length :=
      ⟨_,v,B,h.adm off adm,sv,lv⟩
    exact ⟨q,γ,z,z',b,b',succ,adm,on,side,s',len,mn.2 _ competitor⟩
  · obtain ⟨v,B,sv,lv⟩ := h.side_filter adm.1 adm.2.1 (fun c sc on => existsOn ⟨c,sc,on⟩) side
    have competitor : Y₂.LenU lam m a N := ⟨_,_,_,h.adm off adm,sv,lv.trans len⟩
    exact (Nat.not_lt_of_ge (mn.2 _ competitor) lt).elim

theorem bare_shortening {α : Type*} {Y : SideSys ℕ α} (ax : Y.Ax)
    (ord : Y.labels.Pairwise (· < ·)) {a q : ℕ} (sq : succOf a Y.labels=some q)
    {lam m : ℕ → ℕ} {γ : List ℕ} (ad : Y.Adm lam m a γ) (on : q∈γ)
    {x y x₀ y₀ : List α} {B B' D D' : ℕ}
    (sx : Y.Side γ a x B) (sy : Y.Side (toggle q γ) a y B')
    (sb : Y.Side [q] a x₀ D) (se : Y.Side [] a y₀ D') :
    x.length+y₀.length = x₀.length+y.length := by
  have aq : a<q := ofWord_succOf_lt _ ord sq
  have qmem := succOf_mem _ sq
  have am := succOf_mem_self _ sq
  have nd := toggle_nodup (j:=q) ad.1
  have sub (j) (hj : j∈toggle q γ) : j∈Y.labels :=
    (mem_of_mem_toggle hj).elim (fun e => e ▸ qmem) (ad.2.1 _)
  have qoff : q ∉ toggle q γ := fun h => (mem_toggle_self ad.1).mp h on
  have aoff : a ∉ toggle q γ := fun h => ad.2.2.1 ((mem_toggle_of_ne (Nat.ne_of_lt aq)).mp h)
  have one : ∀ j ∈ [q], j ∈ Y.labels := by simpa using qmem
  by_cases pred : ∃ p, succOf p Y.labels=some a
  · obtain ⟨p,pa⟩ := pred
    have pq : p≠q := Nat.ne_of_lt (lt_trans (ofWord_succOf_lt _ ord pa) aq)
    exact ax.additive pa sq ad.1 (by simp) nd (by simp) ad.2.1 one sub (by simp)
      (by simp [ad.2.2.1,Nat.ne_of_lt aq]) (by simp [ad.2.2.1,aoff])
      (by simp [ad.2.2.1]) (mem_toggle_of_ne pq).symm
      (by simp [pq]) (by simp [on]) (by simp [qoff]) sx sb sy se
  · have none (σ : List ℕ) : ¬ ∃ j ∈ σ, succOf j Y.labels=some a :=
      fun ⟨j,_,hj⟩ => pred ⟨j,hj⟩
    have ex : x.length=x₀.length := (ax.congr am ad.1 (by simp) ad.2.1 one
      (by simp [ad.2.2.1,Nat.ne_of_lt aq]) (iff_of_false (none _) (none _))
      (iff_of_true ⟨q,on,sq⟩ ⟨q,by simp,sq⟩) sx sb).2
    have no : ¬ ∃ j ∈ toggle q γ, succOf a Y.labels=some j := by
      rintro ⟨j,hj,sc⟩
      obtain rfl := Option.some.inj (sc.symm.trans sq)
      exact qoff hj
    have ey : y.length=y₀.length := (ax.congr am nd (by simp) sub (by simp)
      (by simp [aoff]) (iff_of_false (none _) (none _)) (by simp [no]) sy se).2
    omega

end BurnsideOdd.Sp12U
