import BurnsideOdd.LemH12XG

namespace BurnsideOdd.CountEleven
open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls Shifts12 LemF12

private theorem kept_lt {α : Type*} {Y : SideSys ℕ α} (ax : Y.Ax) {l g r B : ℕ}
    (sl : succOf l Y.labels = some g) (sr : succOf g Y.labels = some r)
    (hl : SgnPair Y l g (23*B)) (hr : SgnPair Y g r (23*B)) (bpos : 0 < B)
    {γ : List ℕ} (cfg : Y.Cfg γ) (off : g ∉ γ) :
    Y.slen g γ < Y.slen g [] + 23*B := by
  have lg := succOf_ne _ ax.nodup sl
  have gr := succOf_ne _ ax.nodup sr
  have lr := ne_two ax.nodup sl sr
  have nil : Y.Cfg [] := ⟨List.nodup_nil, by simp⟩
  have left := nil.cons (succOf_mem_self _ sl) (by simp : l ∉ ([] : List ℕ))
  have right := nil.cons (succOf_mem _ sr) (by simp : r ∉ ([] : List ℕ))
  have both := left.cons (succOf_mem _ sr) (by simp [lr.symm])
  have oneL := (hl.2 [] nil (by simp)).1 (by simp)
  have oneR := (hr.1 [] nil (by simp)).1 (by simp)
  have two := (hr.1 [l] left (by simp [lr.symm])).1 (by simp [lg.symm])
  by_cases ll : l ∈ γ <;> by_cases rr : r ∈ γ
  · rw [slen3 ax sl sr cfg both (by simp [ll]) (by simp [off,gr,lg.symm]) (by simp [rr])]
    omega
  · rw [slen3 ax sl sr cfg left (by simp [ll]) (by simp [off,lg.symm]) (by simp [rr,lr.symm])]
    omega
  · rw [slen3 ax sl sr cfg right (by simp [ll,lr]) (by simp [off,gr]) (by simp [rr])]
    omega
  · rw [slen3 ax sl sr cfg nil (by simp [ll]) (by simp [off]) (by simp [rr])]
    omega

section Word
variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))
local notation "C" => RankR.ctxR T

set_option maxHeartbeats 1600000 in
theorem triple_measure (hk : 1 ≤ k) (hn : 413 ≤ n)
    {W Pre V Post u a : Wd m} {N p i : ℕ} {kind : Bool} {seq σ : List ℕ}
    (hW : W = Pre ++ GapMid.pw V N ++ Post) (hpV : Primitive V) (hnR : V ∉ (C).Root)
    (scan : W ∈ S47.SCan C ((n : ℚ)/2+34)) (H : (C).WordHyp 58 W)
    (hc : (TState.ofWord C 58 W).Cand C (RankR.thr n 11) RankR.mSeq kind seq σ)
    (left : Pre.length < p) (right : p+2*V.length+u.length < Pre.length+N*V.length)
    (o0 : OccAt C 58 W p u) (o1 : OccAt C 58 W (p+V.length) u)
    (o2 : OccAt C 58 W (p+2*V.length) u) (ha : a ∈ (C).Root) (hf : FracPower a u)
    (h0 : seq[i]? = some p) (h1 : seq[i+1]? = some (p+V.length))
    (h2 : seq[i+2]? = some (p+2*V.length)) :
    let L := RankR.thr n 11 (RankR.mSeq (i+1))
    p+V.length ∈ σ ∧ 2*(n*a.length) < 2*u.length + L*a.length + 90*a.length ∧
    L*a.length + 2*u.length < 2*(n*a.length) + 92*a.length ∧ 81*a.length < u.length := by
  dsimp only
  let Y := sysW T W
  have ax : Y.Ax := H.sysAx (RankR.hyps T (by omega) (by decide) (by omega)).1
  have hC := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have quant : Y.Quant n 23 22 := H.sysQuant hC
  have sc : Y.Cand (RankR.thr n 11) RankR.mSeq kind seq σ := TState.cand_sys_iff.mp hc
  have cfg : Y.Cfg σ := ⟨sc.common.nodup,fun x hx => sc.common.consecutive.subset (sc.common.sub x hx)⟩
  have bpos := (hC.root_primitive a ha).length_pos
  have hv := hpV.length_pos
  have s0 : succOf p Y.labels = some (p+V.length) :=
    Inert.succOf_of_cand ax.nodup hc.common h0 h1
  have s1 : succOf (p+V.length) Y.labels = some (p+2*V.length) :=
    Inert.succOf_of_cand ax.nodup hc.common h1 h2
  have lbl {g : ℕ} (o : OccAt C 58 W g u) : g ∈ Y.labels := o.mem_labels hC H
  have nil : Y.Cfg [] := ⟨List.nodup_nil,by simp⟩
  have base {g : ℕ} (o : OccAt C 58 W g u) : Y.rootOf g = a.length ∧ Y.slen g [] = u.length := by
    obtain ⟨z,B,side⟩ := ax.exists_side (lbl o) nil.1
    have keep := LemH12X.kept_bounds T hC H nil.1 (Tu := fun _ => False) (by simp) (by simp)
      o ha hf side (eL := 0) (eR := 0) (fun _ _ ht => False.elim ht) (fun _ _ ht => False.elim ht)
    rw [SideSys.root_eq ax (lbl o) nil side, SideSys.slen_eq ax (lbl o) nil side]
    simpa using And.intro keep.1 (Nat.le_antisymm (by simpa using keep.2.2) (by simpa using keep.2.1))
  have rb := (base o1).1
  have scan' : W ∈ S47.SCan C ((n : ℚ)/2+3*(11:ℚ)+1) := by convert scan using 2; ring
  have sg := signedAt_proved T hk (by omega) (by decide) (by omega)
  have sL := sgnPair_of T ax (lbl o0) (lbl o1) (base o0).1 rb
    (sg W Pre V Post u N p hW hpV hnR scan' H left (by omega) o0 o1 s0)
  have e : p+V.length+V.length = p+2*V.length := by omega
  have pair := sg W Pre V Post u N (p+V.length) hW hpV hnR scan' H (by omega) (by omega) o1
    (e ▸ o2) (e ▸ s1)
  rw [e] at pair
  have sR := sgnPair_of T ax (lbl o1) (lbl o2) rb (base o2).1 pair
  let g := p+V.length
  let r := p+2*V.length
  let L := RankR.thr n 11 (RankR.mSeq (i+1))
  have grow {γ : List ℕ} (ok : Y.Cfg γ) (off : g ∉ γ) : Y.slen g γ < u.length+23*a.length :=
    (kept_lt ax s0 s1 sL sR bpos ok off).trans_le (by rw [(base o1).2])
  have stay {γ : List ℕ} (ok : Y.Cfg γ) (off : g ∉ γ) : u.length ≤ Y.slen g γ+24*a.length := by
    obtain ⟨z,B,hz⟩ := ax.exists_side (lbl o1) ok.1
    have h := LemH12X.kept_bounds T hC H ok.1 (Tu := fun _ => True) (by simp) off o1 ha hf hz
      (eL := 12) (eR := 12) (fun d ad => by
        have eq := Adj.left_unique T ad (LemH12X.succ_adj T hC H s0)
        subst d
        exact allow_same T (fun _ ho => OccAt.unique ho o0) ha hf (by decide))
      (fun d ad => by
        have eq := Adj.right_unique T ad (LemH12X.succ_adj T hC H s1)
        subst d
        exact allow_same T (fun _ ho => OccAt.unique ho o2) ha hf (by decide))
    rw [SideSys.slen_eq ax (lbl o1) ok hz]
    exact h.2.1
  have flipped := cfg.tog (lbl o2)
  have ilen := lt_length_of_getElem? h2
  have weak : 2*Y.slen g σ ≤ L*a.length := by
    have hh := SideSys.of_ex ax (lbl o1) cfg (fun x b => 2*x ≤ L*b)
      (sc.c2 (i+1) g (by omega) (by omega) h1)
    rwa [rb] at hh
  have strict : L*a.length < 2*Y.slen g (toggle r σ) := by
    have h4 := sc.common.c4 (i+2) r g (by omega) h2 (by simpa using h1)
    simp only [show i+2-1=i+1 by omega] at h4
    have hh := SideSys.of_ex ax (lbl o1) flipped (fun x b => L*b < 2*x) h4
    rwa [rb] at hh
  have thresholds : n+114 ≤ L ∧ L+252 ≤ 2*n := by
    rcases m_mem (i+1) with h|h <;> simp [L,h,RankR.thr] <;> omega
  have low := Nat.mul_le_mul_right a.length thresholds.1
  have high := Nat.mul_le_mul_right a.length thresholds.2
  simp only [Nat.add_mul,Nat.mul_assoc] at low high
  have bounded : 2*u.length ≤ n*a.length + 68*a.length := by
    obtain ⟨P,S,hu,_⟩ := o0
    have hh := scan.2 a ha u ⟨P,S,hu.1.symm⟩ hf
    exact_mod_cast (show (2:ℚ)*u.length ≤ n*a.length+68*a.length by nlinarith [hh])
  have gr : g ≠ r := by dsimp [g,r]; omega
  have on : g ∈ σ := by
    by_contra no
    have := grow flipped (fun h => no ((mem_toggle_of_ne gr).mp h))
    dsimp only [r] at strict
    omega
  have comp {γ : List ℕ} (ok : Y.Cfg γ) (h : g ∈ γ) :
      n*a.length < Y.slen g (γ.erase g) + Y.slen g γ + 22*a.length ∧
      Y.slen g (γ.erase g) + Y.slen g γ < n*a.length+22*a.length := by
    obtain ⟨z,B,hz⟩ := ax.exists_side (lbl o1) ok.1
    obtain ⟨w,B',hw⟩ := ax.exists_side (lbl o1) (ok.1.erase g)
    have Hc := quant.compl (lbl o1) ok.1 ok.2 h hz hw
    rwa [← SideSys.slen_eq ax (lbl o1) ok hz, ← SideSys.slen_eq ax (lbl o1) (cfg_erase ok g) hw,
      ← SideSys.root_eq ax (lbl o1) ok hz,rb] at Hc
  have lc := (comp cfg on).1
  have lg := grow (cfg_erase cfg g) (by simp [cfg.1.mem_erase_iff])
  have rc := (comp flipped ((mem_toggle_of_ne gr).mpr on)).2
  have rg := stay (cfg_erase flipped g) (by simp [flipped.1.mem_erase_iff])
  dsimp only [L,r] at low high weak strict
  exact ⟨on,by omega,by omega,by omega⟩
end Word
end BurnsideOdd.CountEleven

namespace BurnsideOdd.CountEleven
open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls Shifts12 LemF12

section Zone
variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))
local notation "C" => RankR.ctxR T

end Zone
end BurnsideOdd.CountEleven

namespace BurnsideOdd.CountEleven
open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls Shifts12

section Stage
variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)
variable {A B A'' E B'' V L R : Wd m}
local notation "C" => RankR.ctxR T
local notation "W" => cZ T (RankR.tieCR T) dec A'' E B''
local notation "q" => off T (RankR.tieCR T) dec A'' E B'' + L.length
local notation "v" => V.length

end Stage
end BurnsideOdd.CountEleven
