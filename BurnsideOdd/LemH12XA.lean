import BurnsideOdd.LemH12X

namespace BurnsideOdd.LemH12X

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls Shifts12

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

local notation "C" => RankR.ctxR T
local notation "θ" => 5 * τ + 3
local notation "st" W => TState.ofWord C (θ) W
local notation "outW" X => RankR.canRw T (RankR.tieCR T) X

def NewStart (W : Wd m) (σ : List ℕ) (c : ℕ) : Prop :=
  c ∉ σ ∧ ∃ v B, (st W).Side C σ c v B ∧ v.length < (θ) * B

theorem new_bound {W : Wd m} (hC : (C).Axioms) (H : (C).WordHyp (θ) W)
    {σ : List ℕ} (nd : σ.Nodup) {c : ℕ} {w a : Wd m} (hw : OccAt C (θ) W c w)
    (hnew : NewStart T W σ c) (ha : a ∈ (C).Root) (hf : FracPower a w) :
    c ∉ σ ∧ (∃ p ∈ σ, Adj T W p c ∨ Adj T W c p) ∧
    ∀ eL eR, (∀ p, Adj T W p c → Allow T W (· ∈ σ) p a eL) →
      (∀ p, Adj T W c p → Allow T W (· ∈ σ) p a eR) →
      w.length < ((θ) + eL + eR) * a.length := by
  obtain ⟨hc,v,B,hv,hlt⟩ := hnew
  have bound : ∀ eL eR, (∀ p, Adj T W p c → Allow T W (· ∈ σ) p a eL) →
      (∀ p, Adj T W c p → Allow T W (· ∈ σ) p a eR) →
      w.length < ((θ) + eL + eR) * a.length := by
    intro eL eR hL hR
    obtain ⟨rfl',le',-⟩ := kept_bounds T hC H nd (fun d hd => hd) hc hw ha hf hv hL hR
    rw [rfl'] at hlt
    rw [Nat.add_assoc, Nat.add_mul]
    omega
  refine ⟨hc, ?_, bound⟩
  by_contra hn
  obtain ⟨a',ha',hf',hmeas⟩ := hw.root
  have hb := bound 0 0
    (fun p ap => allow_not T (fun h => hn ⟨p,h,Or.inl ap⟩))
    (fun p ap => allow_not T (fun h => hn ⟨p,h,Or.inr ap⟩))
  have hlen : a.length = a'.length := hC.root_length_eq ha' ha hf' hf
    ((Nat.mul_le_mul_right a'.length (show (C).τ+1 ≤ (θ) by change τ+1 ≤ _; omega)).trans hmeas)
  simp only [Nat.add_zero,hlen] at hb
  omega

theorem sdiff_self (σ : List ℕ) : CertM.sdiff σ σ = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c hc
  have := CertM.mem_sdiff.mp hc
  tauto

abbrev Corresponds (X : Wd m) (E : ℕ ≃ ℕ) : Prop :=
  CertM.Corr C (θ) X (turnedX T X) (outW X) E (CertM.LiveT T X)

noncomputable abbrev reverseLabels (X : Wd m) (E : ℕ ≃ ℕ) := (turnedX T X).map E

theorem reverse_cfg {X : Wd m} {E : ℕ ≃ ℕ} (hc : Corresponds T X E)
    (nd : (turnedX T X).Nodup) (hlive : ∀ x ∈ turnedX T X, CertM.LiveT T X x) :
    (sysW T (outW X)).Cfg (reverseLabels T X E) := by
  refine ⟨nd.map E.injective, ?_⟩
  intro c h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  exact (hc.mem _ (hlive _ hj)).2

theorem turned_bound {X : Wd m} {E : ℕ ≃ ℕ} (hC : (C).Axioms)
    (HW : (C).WordHyp (θ) (outW X)) (hc : Corresponds T X E)
    (hX : X ∈ S47.SCan C ((n : ℚ) - ((11*τ+6 : ℕ) : ℚ)))
    (nd : (turnedX T X).Nodup) (live : ∀ x ∈ turnedX T X, CertM.LiveT T X x)
    {c : ℕ} {w a : Wd m} (hw : OccAt C (θ) (outW X) c w)
    (ht : c ∈ reverseLabels T X E) (ha : a ∈ (C).Root) (hf : FracPower a w)
    {eL eR : ℕ}
    (hL : ∀ p, Adj T (outW X) p c → Allow T (outW X) (· ∈ reverseLabels T X E) p a eL)
    (hR : ∀ p, Adj T (outW X) c p → Allow T (outW X) (· ∈ reverseLabels T X E) p a eR) :
    (9*τ+6)*a.length < w.length + (eL+eR)*a.length := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
  let σ := reverseLabels T X E
  have hm : E j ∈ σ := List.mem_map_of_mem hj
  have cfg := reverse_cfg T hc nd live
  have hcW := (hc.mem _ (live _ hj)).2
  have ax := HW.sysAx hC
  obtain ⟨v,B,hv⟩ := ax.exists_side hcW (cfg.1.erase (E j))
  obtain ⟨hat,B',hhat⟩ := ax.exists_side hcW cfg.1
  have eqB := (ax.root hcW (cfg.1.erase (E j)) cfg.1 hv hhat).1
  subst B'
  have hcomp := ((HW.sysQuant hC).compl hcW cfg.1 cfg.2 hm hhat hv).1
  obtain ⟨hb,-,hup⟩ := kept_bounds T hC HW (cfg.1.erase (E j))
    (fun d hd => List.mem_of_mem_erase hd) (not_mem_erase_self cfg.1 _) hw ha hf hv hL hR
  have hnil := (hc.side _ nd live j (live _ hj) hat B).mpr hhat
  rw [sdiff_self, TState.side_of_not_mem (by simp)] at hnil
  obtain ⟨P,l,k',r,S,b,ho,rfl,hBb⟩ := hnil
  have hword : X = P ++ (l ++ k' ++ r) ++ S := (TState.ofWord_word C (θ) X).symm.trans (TState.occ_word ho)
  obtain ⟨-,hbroot,hfrac,-⟩ := occAux_data _ _ _ ho
  have hcap := hX.2 b hbroot _ (show l ++ k' ++ r <:+: X from ⟨P,S,hword.symm⟩) hfrac
  have hcapQ : (((l ++ k' ++ r).length + (11*τ+6)*b.length : ℕ) : ℚ) ≤ ((n*b.length : ℕ) : ℚ) := by
    push_cast at hcap ⊢
    linarith
  have hcapN : (l ++ k' ++ r).length + (11*τ+6)*b.length ≤ n*b.length := by exact_mod_cast hcapQ
  change n*B < v.length + (l ++ k' ++ r).length + 2*τ*B at hcomp
  rw [← hBb,hb] at hcapN
  rw [hb] at hcomp
  have ar : (11*τ+6)*a.length = (9*τ+6)*a.length + 2*τ*a.length := by ring
  omega

end BurnsideOdd.LemH12X
