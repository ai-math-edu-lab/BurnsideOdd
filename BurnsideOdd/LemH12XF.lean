import BurnsideOdd.LemH12XE

namespace BurnsideOdd.LemH12X

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls Shifts12

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))
local notation "C" => RankR.ctxR T
local notation "θ" => 5 * τ + 3
local notation "outW" X => RankR.canRw T (RankR.tieCR T) X

theorem image_count {X : Wd m} {F : ℕ ≃ ℕ} {a b K : ℕ}
    (bound : ∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T X x ∧ a < F x ∧
      ∃ w, OccAt C (θ) (outW X) (F x) w ∧ F x+w.length < (outW X).length-b) → s.card ≤ K)
    (s : Finset ℕ) (hs : ∀ c ∈ s, (∃ x, CertM.LiveT T X x ∧ F x=c) ∧ a<c ∧
      ∃ w, OccAt C (θ) (outW X) c w ∧ c+w.length < (outW X).length-b) : s.card ≤ K := by
  have h := bound (s.image F.symm) (by
    intro x hx
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨x,lx,rfl⟩,left,right⟩ := hs c hc
    simpa only [Equiv.symm_apply_apply] using And.intro lx (And.intro left right))
  rwa [Finset.card_image_of_injective _ F.symm.injective] at h

set_option maxHeartbeats 2200000 in
theorem struct_of_cuts (hτ : 12 ≤ τ) (hn : 36*τ+17 ≤ n) (HF : LemmaF T) {X : Wd m}
    (hX : X ∈ S47.SCan C ((n : ℚ) - ((11*τ+6 : ℕ) : ℚ))) {F : ℕ ≃ ℕ} (hF : PosCorr T X F)
    {Pre Y Post w : Wd m} {eA eB p M : ℕ}
    (hW : (outW X) = Pre ++ GapMid.pw Y τ ++ Post) (hY : Primitive Y) (hYR : Y ∉ (C).Root)
    (hscan : (outW X) ∈ S47.SCan C ((n : ℚ)/2+3*(τ : ℚ)+1))
    (h2u : w.length < 2*Y.length) (hM1 : 1 ≤ M) (hq : Pre.length < p)
    (hpv : p ≤ Pre.length+Y.length)
    (hend : p+(M-1)*Y.length+w.length < Pre.length+τ*Y.length)
    (hex : Pre.length+τ*Y.length ≤ p+M*Y.length+w.length)
    (hocc : ∀ j, j<M → OccAt C (θ) (outW X) (p+j*Y.length) w)
    (hall : ∀ c u, OccAt C (θ) (outW X) c u → Pre.length<c →
      c+u.length < Pre.length+τ*Y.length → c%Y.length = p%Y.length)
    (hZA : p ≤ eA → ZoneSide T (outW X) Pre.length eA)
    (hZB : (outW X).length-(p+(M-1)*Y.length+w.length) ≤ eB →
      ZoneSide T (winv (C).inv (outW X)) ((outW X).length-(Pre.length+τ*Y.length)) eB)
    (hcnt : ∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T X x ∧ eA<F x ∧
      ∃ u, OccAt C (θ) (outW X) (F x) u ∧ F x+u.length < (outW X).length-eB) →
      s.card ≤ 5 ∧ (p ≤ eA → (outW X).length-(p+(M-1)*Y.length+w.length) ≤ eB → s.card ≤ 3)) :
    HStruct T (outW X) Pre.length (Pre.length+τ*Y.length) (· ∈ reverseLabels T X F)
      (NewStart T (outW X) (reverseLabels T X F)) eA eB := by
  have hC := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp C (θ) (RankR.thr n τ) RankR.mSeq (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have nd := canCfgW_nodup hC HR.self (RankR.thr n τ) RankR.mSeq (RankR.tieCR T X)
  have winners : ∀ x ∈ turnedX T X, CertM.LiveT T X x := fun x hx =>
    CertM.live_turned_tower T (by omega) (by omega) _ hX hx _
  have corr : Corresponds T X F := by simpa only [List.take_length] using hF.1
  have hv := hY.length_pos
  have Mlo := strict_count hv hM1 hpv h2u hex
  have o0 : OccAt C (θ) (outW X) p w := by simpa using hocc 0 hM1
  obtain ⟨allSh,allWord⟩ := allSh_of_mod T hC hW hv hq hpv hex o0 hall
  have live := fun (j : ℕ) (h1 : 1 ≤ j) (h2 : j+1 < M) =>
    interior_live T (by omega) hn hX hF hv hocc hq hend allSh h1 h2
  by_cases both : p ≤ eA ∧ (outW X).length-(p+(M-1)*Y.length+w.length) ≤ eB
  · refine ⟨fun c u a ho ht ha hf eL eR hl hr =>
        turned_bound T hC HR.canR corr hX nd winners ho ht ha hf hl hr,
      fun c u a ho hnew ha hf =>
        new_bound T hC HR.canR (nd.map F.injective) ho hnew ha hf,
      fun _ => hZA both.1, fun _ => hZB both.2, ?_⟩
    intro s hs
    apply image_count T (fun r hr => (hcnt r hr).2 both.1 both.2) s
    intro c hc
    obtain ⟨_,u,ho,g1,left,g2,right⟩ := hs c hc
    obtain ⟨j,hj,rfl⟩ := allSh _ _ ho g1 g2
    have eq := allWord _ _ ho g1 g2
    subst u
    have hj1 : 1 ≤ j := by
      by_contra! h
      have : j = 0 := by omega
      simp [this] at left
      omega
    have hj2 : j+1 < M := by
      by_contra! h
      have : j=M-1 := by omega
      rw [this] at right
      omega
    exact ⟨live j hj1 hj2,left,w,ho,by omega⟩
  ·
    exfalso
    refine no_family T (by omega) hτ (by omega) (by omega) HF (b₂ := 3) (by omega)
      hW hY hYR hscan h2u hM1 hq hpv hend hex hocc hall hZA hZB ?_
      (fun a b => False.elim (both ⟨a,b⟩))
    intro s t hst ht left right
    by_contra! h6
    let lo := max 1 s
    let hi := min (M-2) t
    have gap : lo+5 ≤ hi := by dsimp [lo,hi]; omega
    have inj : Function.Injective (fun j : ℕ => p+j*Y.length) := by
      intro i j h
      exact Nat.eq_of_mul_eq_mul_right hv (Nat.add_left_cancel h)
    have cnt := image_count T (fun r hr => (hcnt r hr).1)
      ((Finset.Icc lo hi).image (fun j => p+j*Y.length)) (by
        intro c hc
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨jl,jh⟩ := Finset.mem_Icc.mp hj
        dsimp [lo,hi] at jl jh
        have sl : s*Y.length ≤ j*Y.length := Nat.mul_le_mul_right _ (by omega)
        have tr : j*Y.length ≤ t*Y.length := Nat.mul_le_mul_right _ (by omega)
        exact ⟨live j (by omega) (by omega),by omega,w,hocc j (by omega),by omega⟩)
    rw [Finset.card_image_of_injective _ inj,Nat.card_Icc] at cnt
    omega

end BurnsideOdd.LemH12X
