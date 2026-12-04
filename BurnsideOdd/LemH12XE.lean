import BurnsideOdd.LemH12XD

namespace BurnsideOdd.LemH12X

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls Shifts12

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

local notation "C" => RankR.ctxR T
local notation "θ" => 5 * τ + 3
local notation "st" W => TState.ofWord C (θ) W
local notation "outW" X => RankR.canRw T (RankR.tieCR T) X

abbrev PosCorr (X : Wd m) (F : ℕ ≃ ℕ) :=
  CorrT.CorrT C (θ) X (turnedX T X) (turnedX T X).length (outW X) F (CertM.LiveT T X)

theorem live_agree (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan C ((n : ℚ) - ((11*τ+6 : ℕ) : ℚ))) {F G : ℕ ≃ ℕ}
    (hF : PosCorr T X F) (hG : PosCorr T X G) {x : ℕ} (hx : CertM.LiveT T X x) : F x = G x := by
  have hC := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR := TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := CertM.RunWordHyp.self HR
  by_cases hm : x ∈ turnedX T X
  · obtain ⟨i,hi,rfl⟩ := CertP.mem_getD hm
    obtain ⟨q,B,hA,hS,_⟩ := FloorWide.W.N37.W.CertQ.altRunExistsQ T hτ (by omega) hX
    obtain ⟨P,l,z,r,S,b,ho⟩ := CorrT.occ_turned T hC HX hi
    obtain ⟨w,_,hw,left,right,_⟩ := CorrT.img_turn T (by omega) (by omega) hX hA hS hF hi ho
    exact CorrT.eq_img_turn T (by omega) (by omega) hX hA hS hG hi ho hw left (Or.inr right)
  · have f := hF.1
    have g := hG.1
    rw [List.take_length] at f g
    have hm' := TState.mem_labels_run C (turnedX T X) (st X) hm hx.1
    obtain ⟨P,l,z,r,S,b,ho⟩ := TState.occ_exists
      (TState.invG_run hC HX.S_pos HX.S_le HX.τ_le _ _ (TState.ofWord_invG hC HX)) hm'
    exact (f.pos _ hx hm _ _ _ _ _ _ ho).trans (g.pos _ hx hm _ _ _ _ _ _ ho).symm

theorem live_of_persistent (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan C ((n : ℚ) - ((11*τ+6 : ℕ) : ℚ))) {F : ℕ ≃ ℕ}
    (hF : PosCorr T X F) {y : ℕ} (hy : Persistent C (θ) (outW X) (reverseLabels T X F) y) :
    ∃ x, CertM.LiveT T X x ∧ F x = y := by
  have hC := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp C (θ) (RankR.thr n τ) RankR.mSeq (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have cfg := SideSys.canCfg_cfg (HX.sysAx hC) (RankR.thr n τ) RankR.mSeq (RankR.tieCR T X)
  have winners := fun j (p : ℕ) (hp : p ∈ turnedX T X) =>
    CertM.live_turned_tower T (by omega) (by omega) (RankR.tieCR T) hX hp j
  obtain ⟨G,hG,cover⟩ := covers_iter (σ := turnedX T X) hC (by change 5*τ+3 ≤ 3*τ+3*τ+5; omega)
    (by change 2*(5*τ+3)+2*τ ≤ n; omega) HX cfg.1
    (canCfgW_sorted hC HX _ _ _) cfg.2 HR winners (turnedX T X).length le_rfl
  rw [List.take_length] at hG
  have hG' : PosCorr T X G := hG
  have eqL : reverseLabels T X F = reverseLabels T X G :=
    List.map_congr_left fun p hp => live_agree T hτ hn hX hF hG' (winners _ p hp)
  rw [eqL] at hy
  unfold Covers at cover
  rw [List.take_length] at cover
  obtain ⟨x,hx,he⟩ := cover y hy
  exact ⟨x,hx,(live_agree T hτ hn hX hF hG' hx).trans he⟩

def LowDuring (W : Wd m) (σ : List ℕ) (c : ℕ) : Prop :=
  c ∉ σ ∧ ∃ γ : List ℕ, γ.Nodup ∧ (∀ p ∈ γ, p ∈ σ) ∧ NewStart T W γ c

theorem interior_live (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan C ((n : ℚ) - ((11*τ+6 : ℕ) : ℚ))) {F : ℕ ≃ ℕ}
    (hF : PosCorr T X F) {q N v p M : ℕ} {u : Wd m} (hv : 0 < v)
    (hocc : ∀ j, j < M → OccAt C (θ) (outW X) (p+j*v) u) (hq : q < p)
    (hend : p+(M-1)*v+u.length < q+N*v) (hall : AllSh T (outW X) q N v p M)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j+1 < M) : ∃ x, CertM.LiveT T X x ∧ F x = p+j*v := by
  let σ := reverseLabels T X F
  have hC := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp C (θ) (RankR.thr n τ) RankR.mSeq (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HW := HR.canR
  have winners : ∀ p ∈ turnedX T X, CertM.LiveT T X p := fun p hp =>
    CertM.live_turned_tower T (by omega) (by omega) _ hX hp _
  have nd := canCfgW_nodup hC HR.self (RankR.thr n τ) RankR.mSeq (RankR.tieCR T X)
  have corr : Corresponds T X F := by simpa only [List.take_length] using hF.1
  by_cases ht : p+j*v ∈ σ
  · exact (List.mem_map.mp ht).imp fun x h => ⟨winners x h.1,h.2⟩
  have hs : HStruct T (outW X) q 0 (· ∈ σ) (LowDuring T (outW X) σ) 0 0 := by
    constructor
    · exact fun c w a hw h ha hf eL eR hl hr => turned_bound T hC HW corr hX nd winners hw h ha hf hl hr
    · intro c w a hw low ha hf
      obtain ⟨hc,γ,hnd,sub,hnew⟩ := low
      obtain ⟨_,⟨d,hd,ad⟩,bound⟩ := new_bound T hC HW hnd hw hnew ha hf
      exact ⟨hc,⟨d,sub _ hd,ad⟩,fun l r hl hr => bound l r
        (fun d ad hd => hl d ad (sub d hd)) (fun d ad hd => hr d ad (sub d hd))⟩
    · rintro ⟨c,w,d,z,b,t,_,_,_,_,_,_,_⟩
      omega
    · rintro ⟨c,w,d,z,b,t,_,_,_,_,_,_,_⟩
      omega
    · intro s hs
      have : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
        intro c hc
        obtain ⟨_,w,_,_,_,h,_⟩ := hs c hc
        omega)
      simp [this]
  have ho := hocc j (by omega)
  obtain ⟨a,ha,hf,_⟩ := ho.root
  have nl := interior_not_new T hC (by omega) hs hv hocc hq hend hall ha hf hj hj'
  apply live_of_persistent T hτ hn hX hF
  refine ⟨ho.mem_labels hC HW,?_⟩
  intro γ nd sub z b hz
  exact Nat.le_of_not_gt (fun h => nl ⟨ht,γ,nd,sub,fun hm => ht (sub _ hm),z,b,hz,h⟩)

end BurnsideOdd.LemH12X
