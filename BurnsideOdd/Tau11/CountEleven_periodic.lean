import BurnsideOdd.Tau11.CountEleven_triple
import BurnsideOdd.Tau11.CertificateReserve

namespace BurnsideOdd.CountEleven
open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls Shifts12 LemF12

section Zone
variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))
local notation "C" => RankR.ctxR T

theorem first_reserve (hk : 1 ≤ k) (hn : 413 ≤ n) {W Pre V Post u a : Wd m} {N p M e : ℕ}
    (hW : W = Pre ++ GapMid.pw V N ++ Post) (hV : Primitive V) (hVR : V ∉ (C).Root)
    (scan : W ∈ S47.SCan C ((n : ℚ)/2+34))
    (hp : Pre.length < p) (hend : p+(M-1)*V.length+u.length < Pre.length+N*V.length)
    (hm : 3 ≤ M) (oc : ∀ j, j < M → OccAt C 58 W (p+j*V.length) u)
    (ha : a ∈ (C).Root) (hf : FracPower a u) (hall : AllSh T W Pre.length N V.length p M)
    (zone : ZoneSide T W Pre.length e) (ge : p+2*V.length ≤ e) : ∀ γ, (sysW T W).Cfg γ → 80*a.length < (sysW T W).slen (p+V.length) γ := by
  have hC := (RankR.hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨G,D,Rest,kind,seq,σ,eqW,hD,hG,H,hc,hf0,last⟩ := zone
  have sorted := TState.ofWord_sorted hC H
  have sub := hc.common.consecutive
  have ss := sorted.sublist sub.sublist
  have hlen := hc.common.two
  obtain ⟨w,ow⟩ := OccAt.of_label hC H (sub.subset (pt_mem (l := seq) (i := 0) (by omega)))
  have o0 : OccAt C 58 W p u := by simpa using oc 0 (by omega)
  have o1 : OccAt C 58 W (p+V.length) u := by simpa using oc 1 (by omega)
  have o2 := oc 2 (by omega)
  have first := first_le_shift T hC eqW hD (by omega) hf0 o0 ow
  have hv := hV.length_pos
  obtain ⟨i,hi,ei⟩ := exists_pt_of_between sub sorted (by omega) (o0.mem_labels hC H) first (by omega)
  obtain ⟨j,hj,ej⟩ := exists_pt_of_between sub sorted (by omega) (o2.mem_labels hC H) (by omega) (by omega)
  have ij : i < j := lt_of_pt_lt ss hi (by omega)
  have a0 : Adj T W p (p+V.length) := by
    simpa using adj_of_allSh T hC (by decide) hv oc hp hend hall (i := 0) (by omega)
  have a1 : Adj T W (p+V.length) (p+2*V.length) := by
    simpa using adj_of_allSh T hC (by decide) hv oc hp hend hall (i := 1) (by omega)
  have b0 := LemH12X.succ_adj T hC H (succ_cand hC H hc (j := i) (by omega))
  rw [ei] at b0
  have ei1 := Adj.right_unique T b0 a0
  have ij1 : i+1 < j := lt_of_pt_lt ss (by omega) (by omega)
  have b1 := LemH12X.succ_adj T hC H (succ_cand hC H hc (j := i+1) (by omega))
  rw [ei1] at b1
  have ei2 := Adj.right_unique T b1 a1
  have vm : 2*V.length ≤ (M-1)*V.length := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨on,_,_,_⟩ := triple_measure T hk hn hW hV hVR scan H hc hp (by omega) o0 o1 o2 ha hf
    ((get_pt hi).trans (congrArg some ei)) ((get_pt (by omega)).trans (congrArg some ei1))
    ((get_pt (by omega)).trans (congrArg some ei2))
  have h1 := (get_pt (by omega : i+1<seq.length)).trans (congrArg some ei1)
  have s0 := succ_cand hC H hc (j := i) (by omega)
  have s1 := succ_cand hC H hc (j := i+1) (by omega)
  rw [ei,ei1] at s0
  rw [ei1,ei2] at s1
  let Y := sysW T W
  have ax : Y.Ax := H.sysAx hC
  have cfg : Y.Cfg σ := ⟨hc.common.nodup,fun t ht => sub.subset (hc.common.sub t ht)⟩
  let g := p+V.length
  have lbl : g ∈ Y.labels := o1.mem_labels hC H
  have nil : Y.Cfg [] := ⟨List.nodup_nil,by simp⟩
  obtain ⟨z,B,side⟩ := ax.exists_side lbl nil.1
  have base := LemH12X.kept_bounds T hC H nil.1 (Tu := fun _ => False) (by simp) (by simp)
    o1 ha hf side (eL := 0) (eR := 0) (fun _ _ ht => False.elim ht) (fun _ _ ht => False.elim ht)
  have rb := (SideSys.root_eq ax lbl nil side).trans base.1
  let idx := RankR.thr n 11 (RankR.mSeq (i+1))
  have weak := SideSys.of_ex ax lbl cfg (fun x b => 2*x ≤ idx*b) (hc.c2 (i+1) g (by omega) (by omega) h1)
  rw [rb] at weak
  have maxT : idx+252 ≤ 2*n := by rcases m_mem (i+1) with h|h <;> simp [idx,h,RankR.thr] <;> omega
  have cap := Nat.mul_le_mul_right a.length maxT
  simp only [Nat.add_mul,Nat.mul_assoc] at cap
  exact Certificate.triple_reserve T hn H scan s0 s1 o0 o1 o2 ha hf cfg on (by change Y.slen g σ +126*a.length ≤ n*a.length; omega)

theorem propagate_reserve {W Pre V Post u : Wd m} {N p M b : ℕ}
    (ax : (C).Axioms) (H : (C).WordHyp 58 W) (prim : Primitive V)
    (hw : W=Pre++GapMid.pw V N++Post) (hp : Pre.length<p)
    (endp : p+(M-1)*V.length+u.length<Pre.length+N*V.length)
    (oc : ∀ j, j<M → OccAt C 58 W (p+j*V.length) u)
    (all : AllSh T W Pre.length N V.length p M)
    (zero : ∀ γ, (sysW T W).Cfg γ → 80*b < (sysW T W).slen (p+V.length) γ) :
    ∀ j, 1 ≤ j → j+1 < M → ∀ γ, (sysW T W).Cfg γ → 80*b < (sysW T W).slen (p+j*V.length) γ := by
  classical
  let Y := sysW T W
  let f (j : ℕ) := p+j*V.length
  have add (i : ℕ) : f i+V.length=f (i+1) := by dsimp [f]; ring
  have hv := prim.length_pos
  have ord : StrictMono f := fun _ _ lt => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt hv) p
  have lbl (i) (h : i<M) : f i ∈ Y.labels := (oc i h).mem_labels ax H
  have su (i) (h : i+1<M) : succOf (f i) Y.labels=some (f (i+1)) := by
    have ad := adj_of_allSh T ax (by decide) hv oc hp endp all (i := i) h
    obtain ⟨y,sy,le⟩ := LemFR.succ_le_of_lt (TState.ofWord_sorted ax H) (lbl i (by omega)) (lbl _ h) (ord (by omega : i < i+1))
    have as := LemH12X.succ_adj T ax H sy
    rwa [Adj.right_unique T as ad] at sy
  intro j lo
  induction j,lo using Nat.le_induction with
  | base => simpa using fun (_ : 1+1<M) => zero
  | succ j lo ih =>
    intro fits γ cfg
    let l := f (j-1)
    let g := f j
    let r := f (j+1)
    have lg : l<g := ord (by omega)
    have gr : g<r := ord (by omega)
    let tri := [l,g,r]
    let δ := tri.filter (fun x => x+V.length ∈ γ)
    have dcfg : Y.Cfg δ := by
      refine ⟨List.Nodup.filter _ (show tri.Nodup by simp [tri]; omega),?_⟩
      intro x hx
      have ht := (List.mem_filter.mp hx).1
      simp [tri] at ht
      rcases ht with rfl | rfl | rfl
      · exact lbl _ (by omega)
      · exact lbl _ (by omega)
      · exact lbl _ (by omega)
    have bits (x) (hm : x ∈ tri) : x ∈ δ ↔ x+V.length ∈ γ := by simp [δ,hm]
    have l' : l+V.length=g := by rw [add]; congr 1; omega
    have g' : g+V.length=r := add j
    have r' : r+V.length=f (j+1+1) := add _
    have suL : succOf l Y.labels=some g := by simpa [l,g,show j-1+1=j by omega] using su (j-1) (by omega)
    have oL := oc (j-1) (by omega)
    have oG := oc j (by omega)
    have oR := oc (j+1) (by omega)
    have oS := oc (j+1+1) fits
    have hYax : Y.Ax := H.sysAx ax
    obtain ⟨z,B,hz⟩ := hYax.exists_side (lbl j (by omega)) dcfg.1
    obtain ⟨z',B',hz'⟩ := hYax.exists_side (lbl (j+1) (by omega)) cfg.1
    have hlim := Nat.mul_le_mul_right V.length (show j+1+1 ≤ M-1 by omega)
    have eq := sideShift2_holds ax H (show (C).S ≤ (C).τ from le_rfl)
      (Pre := Pre) (X := V) (N := N) ⟨Post,hw⟩ δ γ dcfg.1 cfg.1 dcfg.2 cfg.2 l g r u u u
      suL (su j (by omega)) (by rw [l',g']; exact su j (by omega)) (by rw [g',r']; exact su _ fits)
      oL oG oR (l' ▸ oG) (g' ▸ oR) (r' ▸ oS)
      (by dsimp [l,f]; omega) (by rw [r']; dsimp [f]; omega)
      (bits l (by simp [tri])) (bits g (by simp [tri])) (bits r (by simp [tri]))
      z z' B B' hz (g' ▸ hz')
    have rb := ih (by omega) δ dcfg
    rw [SideSys.slen_eq hYax (lbl j (by omega)) dcfg hz] at rb
    rw [SideSys.slen_eq hYax (lbl (j+1) (by omega)) cfg hz']
    omega

end Zone
end BurnsideOdd.CountEleven
