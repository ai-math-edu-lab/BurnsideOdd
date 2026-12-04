import BurnsideOdd.Sp12UShared
import BurnsideOdd.Sp12AZOff

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AZ

open RankCtx RankR L510 Blk Thin S71c Sp12U

section Shared

variable {ι α : Type*} [DecidableEq ι] {Y₁ Y₂ : SideSys ι α} {W T₁ T₂ : List ι} {a : ι}

def NoOn (Y : SideSys ι α) (lam m : ℕ → ℕ) (a : ι) : Prop :=
  ∀ c, succOf a Y.labels = some c → ¬ (Y.EssNonIso a c ∧ Y.CertR lam m a c true)

theorem noOn_of_unc {Y : SideSys ι α} {lam m : ℕ → ℕ} {a : ι}
    (unc : ∀ c, succOf a Y.labels = some c → ¬ Y.CertR lam m a c true) : NoOn Y lam m a :=
  fun c hc h => unc c hc h.2

theorem SharedEnd.lenU' (h : SharedEnd Y₁ Y₂ W T₁ T₂ a) {lam m : ℕ → ℕ} {N : ℕ}
    (off : ∀ q, succOf a Y₂.labels=some q → Y₂.EssNonIso a q → Y₂.CertR lam m a q false)
    (no : NoOn Y₁ lam m a) (H : Y₁.LenU lam m a N) : Y₂.LenU lam m a N := by
  obtain ⟨γ, z, B, hA, hz, hl⟩ := H
  obtain ⟨z', B', hz', hl'⟩ := h.side_filter hA.1 hA.2.1
    (fun c hq hc => no c hq ((hA.2.2.2.1 c hq).1 hc)) hz
  exact ⟨_, z', B', h.adm off hA, hz', by rw [hl', hl]⟩

end Shared

section Decision

variable {α : Type*} [LinearOrder α] {C : RankCtx α} {θ : ℕ}

theorem one_sided_uncert {Z A P u S S' : List α} {W U V : List ℕ} {lam m : ℕ → ℕ}
    (ax : C.Axioms) (H : C.WordHyp θ Z) (HA : C.WordHyp θ A)
    (top : C.n + 2*C.S + 4*(C.S+C.τ+1) ≤ lam (m 1))
    (occ : C.LongOcc θ Z P u S) (occ' : C.LongOcc θ A P u S')
    (h : SharedEnd ((TState.ofWord C θ Z).sys C) ((TState.ofWord C θ A).sys C) W U V P.length)
    (iso : ∀ q, succOf P.length (TState.ofWord C θ Z).labels=some q →
      ¬ (TState.ofWord C θ Z).EssNonIso C P.length q)
    (unc : ∀ q, succOf P.length (TState.ofWord C θ A).labels=some q →
      ¬ ((TState.ofWord C θ A).sys C).CertR lam m P.length q true)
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
  have eu : nu=nuB := le_antisymm (mu.2 _ (Sp12AZ.SharedEnd.lenU' h.symm offX (noOn_of_unc unc) muB.1))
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

theorem corner_decision {n : ℕ} {Z A P u S S' : List α} {W U V : List ℕ}
    (hn : 449 ≤ n) (ax : C.Axioms) (H : C.WordHyp θ Z) (HA : C.WordHyp θ A)
    (top : C.n + 2*C.S + 4*(C.S+C.τ+1) ≤ thr n 12 (mSeq 1))
    (quant : ((TState.ofWord C θ A).sys C).Quant n 25 24)
    (occ : C.LongOcc θ Z P u S) (occ' : C.LongOcc θ A P u S')
    (h : SharedEnd ((TState.ofWord C θ Z).sys C) ((TState.ofWord C θ A).sys C) W U V P.length)
    (iso : ∀ q, succOf P.length (TState.ofWord C θ Z).labels=some q →
      ¬ (TState.ofWord C θ Z).EssNonIso C P.length q)
    (cor : ∀ q, succOf P.length (TState.ofWord C θ A).labels=some q →
      Corners ((TState.ofWord C θ A).sys C) P.length q 88 25)
    (fixed : C.canCfgW θ (thr n 12) mSeq (C.tieC θ (thr n 12) mSeq A) A=[])
    (on : P.length ∈ C.canCfgW θ (thr n 12) mSeq (C.tieC θ (thr n 12) mSeq Z) Z) : False :=
  one_sided_uncert ax H HA top occ occ' h iso
    (fun q s => uncertified_of_corners hn (HA.sysAx ax) quant s (cor q s)) fixed on

theorem mixed_decision {n : ℕ} {Z A P u S S' : List α} {W U V : List ℕ}
    (hn : 449 ≤ n) (ax : C.Axioms) (H : C.WordHyp θ Z) (HA : C.WordHyp θ A)
    (top : C.n + 2*C.S + 4*(C.S+C.τ+1) ≤ thr n 12 (mSeq 1))
    (quant : ((TState.ofWord C θ A).sys C).Quant n 25 24)
    (occ : C.LongOcc θ Z P u S) (occ' : C.LongOcc θ A P u S')
    (h : SharedEnd ((TState.ofWord C θ Z).sys C) ((TState.ofWord C θ A).sys C) W U V P.length)
    (iso : ∀ q, succOf P.length (TState.ofWord C θ Z).labels=some q →
      ¬ (TState.ofWord C θ Z).EssNonIso C P.length q)
    (alt : ∀ q, succOf P.length (TState.ofWord C θ A).labels=some q →
      (∀ γ z z' B B', γ.Nodup → P.length ∉ γ → (TState.ofWord C θ A).Side C γ P.length z B →
        (TState.ofWord C θ A).Side C (toggle q γ) P.length z' B' → z.length=z'.length) ∨
      Corners ((TState.ofWord C θ A).sys C) P.length q 88 25)
    (fixed : C.canCfgW θ (thr n 12) mSeq (C.tieC θ (thr n 12) mSeq A) A=[])
    (on : P.length ∈ C.canCfgW θ (thr n 12) mSeq (C.tieC θ (thr n 12) mSeq Z) Z) : False := by
  cases hs : succOf P.length (TState.ofWord C θ A).labels with
  | none =>
    exact one_sided_decision ax H HA top occ occ' h iso
      (fun q s => by rw [hs] at s; cases s) fixed on
  | some q =>
    rcases alt q hs with k | c
    · refine one_sided_decision ax H HA top occ occ' h iso (fun q' s => ?_) fixed on
      rw [hs] at s
      obtain rfl := Option.some.inj s
      exact k
    · refine corner_decision hn ax H HA top quant occ occ' h iso (fun q' s => ?_) fixed on
      rw [hs] at s
      obtain rfl := Option.some.inj s
      exact c

end Decision

section Tower

open Ind S71 S71b S71d GapMid RunCls Sp12C Sp12X

theorem guard_false {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449≤n)
    {Z A P u S S' : Wd m} {W U V : List ℕ}
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-137)) (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (occ' : (ctxR T).LongOcc 63 A P u S')
    (h : SharedEnd ((TState.ofWord (ctxR T) 63 Z).sys (ctxR T))
      ((TState.ofWord (ctxR T) 63 A).sys (ctxR T)) W U V P.length)
    (iso : ∀ q, succOf P.length (TState.ofWord (ctxR T) 63 Z).labels=some q →
      ¬ (TState.ofWord (ctxR T) 63 Z).EssNonIso (ctxR T) P.length q)
    (alt : ∀ q, succOf P.length (TState.ofWord (ctxR T) 63 A).labels=some q →
      (∀ γ z z' B B', γ.Nodup → P.length ∉ γ →
        (TState.ofWord (ctxR T) 63 A).Side (ctxR T) γ P.length z B →
        (TState.ofWord (ctxR T) 63 A).Side (ctxR T) (toggle q γ) P.length z' B' →
          z.length=z'.length) ∨
      Corners ((TState.ofWord (ctxR T) 63 A).sys (ctxR T)) P.length q 88 25) : False := by
  classical
  let := fbOrd m
  have K := ctxR_std T (by decide) (by omega)
  have H := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-137+88≤n;linarith) scan
  obtain ⟨HA,fixed⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T (T.dec k) spec odd (by decide) hn can
  exact mixed_decision hn K.ax H HA (thr_ok (by decide : 4≤12) (by omega : 32*12+14≤n)).1
    (HA.sysQuant K.ax) turn.1 occ' h iso alt fixed turn.2

end Tower

end BurnsideOdd.Sp12AZ
