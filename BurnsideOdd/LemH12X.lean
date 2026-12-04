import BurnsideOdd.LemF12C3
import BurnsideOdd.Shifts12E

namespace BurnsideOdd.LemH12X

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls Shifts12

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

local notation "C" => RankR.ctxR T
local notation "θ" => 5 * τ + 3
local notation "st" W => TState.ofWord C (θ) W

theorem succ_adj {W : Wd m} (hC : (C).Axioms) (H : (C).WordHyp (θ) W) {c d : ℕ}
    (hd : succOf c (st W).labels = some d) : Adj T W c d := by
  obtain ⟨hcd, hmin⟩ := CertM.succOf_lt_le _ (TState.ofWord_sorted hC H) hd
  obtain ⟨P,u,S,hu,hP⟩ := RankR.ofWord_label_occ hC H (succOf_mem_self _ hd)
  obtain ⟨Q,v,R,hv,hQ⟩ := RankR.ofWord_label_occ hC H (succOf_mem _ hd)
  exact ⟨hcd, ⟨u,P,S,hu,hP⟩, ⟨v,Q,R,hv,hQ⟩, fun j w hj h => (hmin j (hj.mem_labels hC H) h.1).not_gt h.2⟩

private theorem occ_root_length {W : Wd m} (hC : (C).Axioms) (H : (C).WordHyp (θ) W)
    {c : ℕ} {P x z y S b : Wd m} (ho : (st W).Occ C c P x z y S b)
    {w a : Wd m} (hw : OccAt C (θ) W c w) (ha : a ∈ (C).Root) (hf : FracPower a w) :
    b.length = a.length := by
  obtain ⟨hp,hl⟩ := TState.ofWord_occ hC H ho
  have eqw := OccAt.unique (show OccAt C (θ) W c (x ++ z ++ y) from ⟨P,S,hl,hp⟩) hw
  obtain ⟨-,hb,hbF,hcore⟩ := occAux_data _ _ _ ho
  rw [← eqw] at hf
  symm
  apply hC.root_length_eq hb ha hbF hf
  simp only [List.length_append]
  omega

theorem kept_bounds {W : Wd m} (hC : (C).Axioms) (H : (C).WordHyp (θ) W)
    {σ : List ℕ} (hσ : σ.Nodup) {Tu : ℕ → Prop} (hTu : ∀ d ∈ σ, Tu d)
    {c eL eR : ℕ} (hc : c ∉ σ) {w a v : Wd m} {B : ℕ}
    (hw : OccAt C (θ) W c w) (ha : a ∈ (C).Root) (hf : FracPower a w)
    (hsd : (st W).Side C σ c v B)
    (hL : ∀ d, Adj T W d c → Allow T W Tu d a eL)
    (hR : ∀ d, Adj T W c d → Allow T W Tu d a eR) :
    B = a.length ∧ w.length ≤ v.length + (eL + eR) * a.length ∧
      v.length ≤ w.length + (eL + eR) * a.length := by
  obtain ⟨P,S,hl,hP⟩ := hw
  obtain ⟨-,x,z,y,b,ew,ho⟩ := TState.ofWord_occ_of_long hC H hl
  rw [hP] at ho
  have hab := occ_root_length T hC H ho ⟨P,S,hl,hP⟩ ha hf
  have hs := TState.ofWord_invG hC H
  have nd := TState.ofWord_nodup hC H
  obtain ⟨P',x',y',S',b',ho',hb',nx,ny,ex,ey⟩ :=
    TState.occ_run hC H.S_pos H.S_le H.τ_le hσ hc _ hs ho
  rw [TState.side_of_not_mem hc] at hsd
  obtain ⟨Q,l,z',r,R,b'',hv,rfl,rfl⟩ := hsd
  obtain ⟨-,rfl,rfl,rfl,-,hB⟩ := TState.occ_unique hC ho' hv
  have neigh : ∀ {d P₂ x₂ k₂ y₂ S₂ b₂ e}, (st W).Occ C d P₂ x₂ k₂ y₂ S₂ b₂ →
      d ∈ σ → Allow T W Tu d a e →
      (if b₂.length = b.length then τ + 1 else 2 * τ + 1) ≤ e := by
    intro d P₂ x₂ k₂ y₂ S₂ b₂ e h₂ hd he
    obtain ⟨hp₂,hl₂⟩ := TState.ofWord_occ hC H h₂
    have oh : OccAt C (θ) W d (x₂ ++ k₂ ++ y₂) := ⟨P₂,S₂,hl₂,hp₂⟩
    obtain ⟨eq,ne⟩ := he (hTu d hd) _ oh
    split
    · rename_i hh
      obtain ⟨-,hb₂,hf₂,-⟩ := occAux_data _ _ _ h₂
      exact eq ⟨b₂,hb₂,hf₂,hh.trans hab⟩
    · rename_i hh
      apply ne
      rintro ⟨a',ha',hf',heq⟩
      exact hh ((occ_root_length T hC H h₂ oh ha' hf').trans (heq.trans hab.symm))
  have leftB : x.length ≤ x'.length + eL*b.length ∧ x'.length ≤ x.length + eL*b.length := by
    by_cases hp : ∃ p ∈ σ, succOf p (st W).labels = some c
    · obtain ⟨p,hpσ,hpc⟩ := hp
      obtain ⟨P₂,x₂,k₂,y₂,S₂,b₂,h₂⟩ := TState.occ_exists hs (succOf_mem_self _ hpc)
      have he := neigh h₂ hpσ (hL _ (succ_adj T hC H hpc))
      by_cases heq : b₂.length = b.length
      · rw [if_pos heq] at he
        obtain ⟨_,xl,yl,_,_,hsing,-⟩ := TState.occ_step_total hC H.S_pos H.S_le H.τ_le
          (succOf_ne _ nd hpc).symm _ hs nd ho
        have ht := (TState.occ_step_pred_eq hC H.S_pos H.S_le H.τ_le _ hs nd hpc ho h₂ heq hsing).2.2
        have hs1 : c ∉ [p] := by simp [(succOf_ne _ nd hpc).symm]
        have hends := (TState.occ_run_ends hC H.S_pos H.S_le H.τ_le hs nd hσ
          (List.nodup_singleton p) hc hs1 ho ho' (show ((st W).run C [p]).Occ C c _ _ _ _ _ _ from hsing)).1
          (iff_of_true ⟨p,hpσ,hpc⟩ ⟨p,by simp,hpc⟩)
        have budget := Nat.mul_le_mul_right b.length he
        rw [Nat.add_mul, Nat.one_mul] at budget
        change xl.length < x.length + (τ*b.length+b.length) ∧ x.length < xl.length + (τ*b.length+b.length) at ht
        omega
      · rw [if_neg heq] at he
        have budget := Nat.mul_le_mul_right b.length he
        change x.length < x'.length + (τ*b.length+(τ+1)*b.length) ∧ _ at nx
        change _ ∧ x'.length < x.length + (τ*b.length+(τ+1)*b.length) at nx
        have ar : (2*τ+1)*b.length = τ*b.length+(τ+1)*b.length := by ring
        omega
    · have eq := ex (fun p hpσ h => hp ⟨p,hpσ,succOf_of_predOf nd h⟩)
      omega
  have rightB : y.length ≤ y'.length + eR*b.length ∧ y'.length ≤ y.length + eR*b.length := by
    by_cases hp : ∃ p ∈ σ, succOf c (st W).labels = some p
    · obtain ⟨p,hpσ,hcp⟩ := hp
      obtain ⟨P₂,x₂,k₂,y₂,S₂,b₂,h₂⟩ := TState.occ_exists hs (succOf_mem _ hcp)
      have he := neigh h₂ hpσ (hR _ (succ_adj T hC H hcp))
      by_cases heq : b₂.length = b.length
      · rw [if_pos heq] at he
        obtain ⟨_,xl,yl,_,_,hsing,-⟩ := TState.occ_step_total hC H.S_pos H.S_le H.τ_le
          (succOf_ne _ nd hcp) _ hs nd ho
        have ht := (TState.occ_step_succ_eq hC H.S_pos H.S_le H.τ_le _ hs nd hcp ho h₂ heq hsing).2.2
        have hs1 : c ∉ [p] := by simp [succOf_ne _ nd hcp]
        have hends := (TState.occ_run_ends hC H.S_pos H.S_le H.τ_le hs nd hσ
          (List.nodup_singleton p) hc hs1 ho ho' (show ((st W).run C [p]).Occ C c _ _ _ _ _ _ from hsing)).2
          (iff_of_true ⟨p,hpσ,hcp⟩ ⟨p,by simp,hcp⟩)
        have budget := Nat.mul_le_mul_right b.length he
        rw [Nat.add_mul, Nat.one_mul] at budget
        change yl.length < y.length + (τ*b.length+b.length) ∧ y.length < yl.length + (τ*b.length+b.length) at ht
        omega
      · rw [if_neg heq] at he
        have budget := Nat.mul_le_mul_right b.length he
        change y.length < y'.length + (τ*b.length+(τ+1)*b.length) ∧ y'.length < y.length + (τ*b.length+(τ+1)*b.length) at ny
        have ar : (2*τ+1)*b.length = τ*b.length+(τ+1)*b.length := by ring
        omega
    · have eq := ey (fun p hpσ h => hp ⟨p,hpσ,h⟩)
      omega
  rw [← hab, Nat.add_mul, ew]
  simp only [List.length_append]
  exact ⟨hB.trans hb', by omega, by omega⟩

end BurnsideOdd.LemH12X
