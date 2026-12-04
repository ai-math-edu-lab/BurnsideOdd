import BurnsideOdd.SideSys

namespace BurnsideOdd

variable {α ι : Type*}

def TState.sys [DecidableEq ι] (C : RankCtx α) (s : TState ι α) : SideSys ι α :=
  ⟨s.labels, s.Side C⟩

theorem TState.sys_ax [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) (hBd : s.Bounded C) :
    (s.sys C).Ax where
  nodup := hnd
  exists_side := by
    intro a hal γ nγ
    exact TState.side_exists hC hS1 hSle hτS hs hnd hBd hal nγ
  root := by
    intro a hal γ γ' z z' B B' nγ nγ' h h'
    have hal' : a ∈ s.labels := hal
    obtain ⟨P, x, k, y, S, b, ho⟩ := TState.occ_exists hs hal'
    have e1 := TState.side_root_len hC hS1 hSle hτS hs nγ ho h
    have e2 := TState.side_root_len hC hS1 hSle hτS hs nγ' ho h'
    have hbl := (hC.root_primitive b (occAux_root _ _ _ ho)).length_pos
    exact ⟨e1.trans e2.symm, by rw [e1]; exact hbl⟩
  congr := by
    intro a hal σ γ nσ nγ lσ lγ ha hL hR z₁ z₂ B₁ B₂ h₁ h₂
    have hal' : a ∈ s.labels := hal
    obtain ⟨P, x, k, y, S, b, ho⟩ := TState.occ_exists hs hal'
    exact TState.side_congr hC hS1 hSle hτS hs hnd nσ nγ lσ lγ ha hL hR ho (hBd a hal' P x k y S b ho)
      (TState.nbBound_of_bounded hBd a) h₁ h₂
  additive := by
    intro p a q hpa haq c₁ c₂ c₃ c₄ n₁ n₂ n₃ n₄ l₁ l₂ l₃ l₄ a12 aUpper aTop pUpper p24 q12 q34
      z₁ z₂ z₃ z₄ B₁ B₂ B₃ B₄ h₁ h₂ h₃ h₄
    exact TState.side_additive hC hS1 hSle hτS hs hnd hBd hpa haq n₁ n₂ n₃ n₄ l₁ l₂ l₃ l₄
      a12 aUpper aTop pUpper p24 q12 q34 h₁ h₂ h₃ h₄

theorem TState.certCommon_sys_iff [DecidableEq ι] {C : RankCtx α} {s : TState ι α}
    {lam m : ℕ → ℕ} {seq σ : List ι} :
    s.CertCommon C lam m seq σ ↔ (s.sys C).CertCommon lam m seq σ :=
  ⟨fun h => ⟨h.consecutive, h.two, h.sub, h.nodup, h.c1, h.c3, h.c4⟩,
    fun h => ⟨h.consecutive, h.two, h.sub, h.nodup, h.c1, h.c3, h.c4⟩⟩

theorem TState.cand_sys_iff [DecidableEq ι] {C : RankCtx α} {s : TState ι α}
    {lam m : ℕ → ℕ} {kind : Bool} {seq σ : List ι} :
    s.Cand C lam m kind seq σ ↔ (s.sys C).Cand lam m kind seq σ :=
  ⟨fun h => ⟨TState.certCommon_sys_iff.mp h.common, h.c2, h.last, h.c5⟩,
    fun h => ⟨TState.certCommon_sys_iff.mpr h.common, h.c2, h.last, h.c5⟩⟩

def TState.CandLeft [DecidableEq ι] (C : RankCtx α) (s : TState ι α) (lam m : ℕ → ℕ)
    (kind : Bool) (seq σ : List ι) : Prop :=
  (s.sys C).rev.Cand lam m kind seq σ

end BurnsideOdd
