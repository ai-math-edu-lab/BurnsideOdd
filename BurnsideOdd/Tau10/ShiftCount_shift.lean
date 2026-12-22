import BurnsideOdd.LemH12XG

namespace BurnsideOdd.ShiftCount

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls Shifts12 LemH12X LemF12

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

local notation "C" => RankR.ctxR T

theorem cand_reserve53 (hn : 377 ≤ n) {W u a : Wd m} (H : (C).WordHyp 53 W)
    (scan : W ∈ S47.SCan C ((n : ℚ)/2+31))
    {kind : Bool} {seq σ : List ℕ} (cand : (TState.ofWord C 53 W).Cand C (RankR.thr n 10) RankR.mSeq kind seq σ)
    {i g r : ℕ} (cg : seq[i+1]? = some g) (cr : seq[i+2]? = some r)
    (oc : OccAt C 53 W g u) (ha : a ∈ (C).Root) (hf : FracPower a u)
    {γ} (cfg : (sysW T W).Cfg γ) : 53*a.length < (sysW T W).slen g γ := by
  let Y := sysW T W
  change 53*a.length < Y.slen g γ
  have hC := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have ax : Y.Ax := H.sysAx hC
  have q : Y.Quant n 21 20 := H.sysQuant hC
  have c : Y.Cand (RankR.thr n 10) RankR.mSeq kind seq σ := TState.cand_sys_iff.mp cand
  have ok : Y.Cfg σ := ⟨c.common.nodup,fun j h => c.common.consecutive.subset (c.common.sub j h)⟩
  have lbl : g ∈ Y.labels := oc.mem_labels hC H
  have nil : Y.Cfg [] := ⟨by simp,by simp⟩
  obtain ⟨z,B,hz⟩ := ax.exists_side lbl nil.1
  have rb := (SideSys.root_eq ax lbl nil hz).trans
    (kept_bounds T hC H nil.1 (Tu:=fun _=>False) (by simp) (by simp) oc ha hf hz
      (eL:=0) (eR:=0) (fun _ _ h => False.elim h) (fun _ _ h => False.elim h)).1
  have base : 2*Y.slen g [] ≤ n*a.length+62*a.length := by
    obtain ⟨P,R,hw,hp⟩ := oc
    have h := scan.2 a ha u ⟨P,R,hw.1.symm⟩ hf
    rw [SideSys.slen_eq ax lbl nil hz]
    rw [←hp] at hz
    rw [RankCtx.side_nil_eq hC H hw hz]
    exact_mod_cast (show (2:ℚ)*u.length ≤ n*a.length+62*a.length by nlinarith [h])
  have close {d e : List ℕ} (od : Y.Cfg d) (oe : Y.Cfg e) (bit : g ∈ d ↔ g ∈ e) :
      Y.slen g d < Y.slen g e + 42*a.length := by
    obtain ⟨z,B,h⟩ := ax.exists_side lbl od.1
    obtain ⟨w,D,f⟩ := ax.exists_side lbl oe.1
    have lt := q.two lbl od.1 oe.1 od.2 oe.2 bit h f
    rw [←SideSys.slen_eq ax lbl od h,←SideSys.slen_eq ax lbl oe f,
      ←SideSys.root_eq ax lbl od h,rb] at lt
    omega
  have sum {d : List ℕ} (od : Y.Cfg d) (bit : g ∈ d) :
      n*a.length < Y.slen g d + Y.slen g (d.erase g) + 20*a.length := by
    obtain ⟨z,B,h⟩ := ax.exists_side lbl od.1
    obtain ⟨w,D,f⟩ := ax.exists_side lbl (od.1.erase g)
    have lt := (q.compl lbl od.1 od.2 bit h f).1
    rw [←SideSys.slen_eq ax lbl od h,←SideSys.slen_eq ax lbl (cfg_erase od g) f,
      ←SideSys.root_eq ax lbl od h,rb] at lt
    omega
  have nf := Nat.mul_le_mul_right a.length hn
  by_cases on : g ∈ γ
  · have lt := close (cfg_erase cfg g) nil (by simp [cfg.1.mem_erase_iff])
    have su := sum cfg on
    omega
  let L := RankR.thr n 10 (RankR.mSeq (i+1))
  have bounds : n+104 ≤ L ∧ L+230 ≤ 2*n := by
    rcases m_mem (i+1) with h|h <;> simp [L,h,RankR.thr] <;> omega
  have lb := Nat.mul_le_mul_right a.length bounds.1
  have ub := Nat.mul_le_mul_right a.length bounds.2
  simp only [Nat.add_mul,Nat.mul_assoc] at lb ub
  have size := lt_length_of_getElem? cr
  have succ := Inert.succOf_of_cand ax.nodup cand.common cg cr
  have ok' := ok.tog (succOf_mem _ succ)
  by_cases seed : g ∈ σ
  · have w := SideSys.of_ex ax lbl ok (fun x b => 2*x ≤ L*b) (c.c2 (i+1) g (by omega) (by omega) cg)
    rw [rb] at w
    have plus := cfg.cons lbl on
    have lt := close plus ok (by simp [seed])
    have su := sum plus (by simp)
    simp only [List.erase_cons_head] at su
    omega
  · have h4 := c.common.c4 (i+2) r g (by omega) cr (by simpa using cg)
    simp only [show i+2-1=i+1 by omega] at h4
    have h := SideSys.of_ex ax lbl ok' (fun x b => L*b < 2*x) h4
    rw [rb] at h
    have ne := succOf_ne _ ax.nodup succ
    have lt := close ok' cfg (by rw [mem_toggle_of_ne ne]; simp [seed,on])
    omega

theorem succ_of_adj {W : Wd m} (ax : (C).Axioms) (H : (C).WordHyp 53 W) {x y : ℕ}
    (ad : Adj T W x y) : succOf x (sysW T W).labels = some y := by
  obtain ⟨lt, ⟨wx, ox⟩, ⟨wy, oy⟩, _⟩ := id ad
  obtain ⟨z, sz, le⟩ := LemFR.succ_le_of_lt (TState.ofWord_sorted ax H) (ox.mem_labels ax H)
    (oy.mem_labels ax H) lt
  have as := LemH12X.succ_adj T ax H sz
  rwa [Adj.right_unique T as ad] at sz

theorem shift_up {W Pre V Post : Wd m} {N l g r K : ℕ} {ul ug ur : Wd m}
    (ax : (C).Axioms) (H : (C).WordHyp 53 W) (hw : W=Pre++GapMid.pw V N++Post)
    (sl : succOf l (sysW T W).labels = some g) (sr : succOf g (sysW T W).labels = some r)
    (sl' : succOf (l+V.length) (sysW T W).labels = some (g+V.length))
    (sr' : succOf (g+V.length) (sysW T W).labels = some (r+V.length))
    (oL : OccAt C 53 W l ul) (oG : OccAt C 53 W g ug) (oR : OccAt C 53 W r ur)
    (oL' : OccAt C 53 W (l+V.length) ul) (oG' : OccAt C 53 W (g+V.length) ug)
    (oR' : OccAt C 53 W (r+V.length) ur)
    (lo : Pre.length < l) (hi : r+V.length+ur.length < Pre.length+N*V.length)
    (res : ∀ δ, (sysW T W).Cfg δ → K < (sysW T W).slen g δ) :
    ∀ γ, (sysW T W).Cfg γ → K < (sysW T W).slen (g+V.length) γ := by
  classical
  intro γ cfg
  let Y := sysW T W
  have hYax : Y.Ax := H.sysAx ax
  have lg : l < g := (LemH12X.succ_adj T ax H sl).1
  have gr : g < r := (LemH12X.succ_adj T ax H sr).1
  have labL := oL.mem_labels ax H
  have labG := oG.mem_labels ax H
  have labR := oR.mem_labels ax H
  have labG' := oG'.mem_labels ax H
  let tri := [l,g,r]
  let δ := tri.filter (fun x => x+V.length ∈ γ)
  have dcfg : Y.Cfg δ := by
    refine ⟨List.Nodup.filter _ (show tri.Nodup by simp [tri]; omega),?_⟩
    intro x hx
    have ht := (List.mem_filter.mp hx).1
    simp [tri] at ht
    rcases ht with rfl | rfl | rfl
    · exact labL
    · exact labG
    · exact labR
  have bits (x) (hm : x ∈ tri) : x ∈ δ ↔ x+V.length ∈ γ := by simp [δ,hm]
  obtain ⟨z,B,hz⟩ := hYax.exists_side labG dcfg.1
  obtain ⟨z',B',hz'⟩ := hYax.exists_side labG' cfg.1
  have eq := sideShift2_holds ax H (show (C).S ≤ (C).τ from le_rfl)
    (Pre := Pre) (X := V) (N := N) ⟨Post,hw⟩ δ γ dcfg.1 cfg.1 dcfg.2 cfg.2 l g r ul ug ur
    sl sr sl' sr' oL oG oR oL' oG' oR' lo hi
    (bits l (by simp [tri])) (bits g (by simp [tri])) (bits r (by simp [tri]))
    z z' B B' hz hz'
  have rb := res δ dcfg
  rw [SideSys.slen_eq hYax labG dcfg hz] at rb
  rw [SideSys.slen_eq hYax labG' cfg hz']
  omega

set_option maxHeartbeats 1600000 in
theorem family_up {W Pre V Post : Wd m} {N r M i₀ K : ℕ} {w : Wd m}
    (ax : (C).Axioms) (H : (C).WordHyp 53 W) (hW : W=Pre++GapMid.pw V N++Post)
    (hv : 0 < V.length)
    (od : ∀ i, i < M → OccAt C 53 W (r+i*V.length) w)
    (hr : Pre.length < r) (hend : r+(M-1)*V.length+w.length < Pre.length+N*V.length)
    {l₀ : ℕ} (sl₀ : succOf l₀ (sysW T W).labels = some (r+i₀*V.length)) (lo₀ : Pre.length < l₀)
    (res₀ : ∀ γ, (sysW T W).Cfg γ → K < (sysW T W).slen (r+i₀*V.length) γ) :
    ∀ i, i₀ ≤ i → i+1 < M → ∀ γ, (sysW T W).Cfg γ → K < (sysW T W).slen (r+i*V.length) γ := by
  have hθ : (C).τ + 1 ≤ 5 * 10 + 3 := by change 11 ≤ 53; decide
  have key : ∀ i, i₀ ≤ i → i+1 < M → ∃ l, succOf l (sysW T W).labels = some (r+i*V.length) ∧
      Pre.length < l ∧ ∀ γ, (sysW T W).Cfg γ → K < (sysW T W).slen (r+i*V.length) γ := by
    intro i lo
    induction i, lo using Nat.le_induction with
    | base => exact fun _ => ⟨l₀,sl₀,lo₀,res₀⟩
    | succ i lo ih =>
      intro fits
      obtain ⟨l,sl,lol,res⟩ := ih (by omega)
      obtain ⟨g,hg⟩ : ∃ g, g = r+i*V.length := ⟨_,rfl⟩
      rw [← hg] at sl res
      have gv : g+V.length = r+(i+1)*V.length := by rw [hg]; ring
      have og : OccAt C 53 W g w := by rw [hg]; exact od i (by omega)
      have og' : OccAt C 53 W (g+V.length) w := by rw [gv]; exact od (i+1) (by omega)
      have lim := Nat.mul_le_mul_right V.length (show i+2 ≤ M-1 by omega)
      have e2 : g+V.length+V.length = r+(i+2)*V.length := by rw [hg]; ring
      have labG := og.mem_labels ax H
      have labG' := og'.mem_labels ax H
      obtain ⟨y,sy,yle⟩ := LemFR.succ_le_of_lt (TState.ofWord_sorted ax H) labG labG'
        (show g < g+V.length by omega)
      obtain ⟨uy,oy⟩ := OccAt.of_label ax H (succOf_mem _ sy)
      obtain ⟨ul,ol⟩ := OccAt.of_label ax H (succOf_mem_self _ sl)
      have adL := LemH12X.succ_adj T ax H sl
      have adR := LemH12X.succ_adj T ax H sy
      have lg : l < g := adL.1
      have gy : g < y := adR.1
      have endL := OccAt.lt_end ax hθ ol og lg
      have endY : y+uy.length ≤ g+V.length+w.length := by
        rcases Nat.lt_or_ge y (g+V.length) with h | h
        · exact (OccAt.lt_end ax hθ oy og' h).le
        · have ye : y = g+V.length := by omega
          subst ye
          rw [oy.unique og']
      have hW' : W = Pre ++ (List.replicate N V).flatten ++ Post := hW
      have endW : g+V.length+V.length+w.length < Pre.length+N*V.length := by omega
      have ol' : OccAt C 53 W (l+V.length) ul := OccAt.shift hW' ol lol (by omega) (by omega) (by omega)
        (by rw [Nat.add_mod_right])
      have oy' : OccAt C 53 W (y+V.length) uy := OccAt.shift hW' oy (by omega) (by omega) (by omega)
        (by omega) (by rw [Nat.add_mod_right])
      have noL := adL.2.2.2
      have noR := adR.2.2.2
      have sL' : succOf (l+V.length) (sysW T W).labels = some (g+V.length) := by
        refine succ_of_adj T ax H ⟨by omega,⟨ul,ol'⟩,⟨w,og'⟩,?_⟩
        have := adj_shift T ax hθ hW ol og lg noL lol (j := 1) (by simpa using og') (by simp; omega)
        simpa using this
      have sR' : succOf (g+V.length) (sysW T W).labels = some (y+V.length) := by
        refine succ_of_adj T ax H ⟨by omega,⟨w,og'⟩,⟨uy,oy'⟩,?_⟩
        have := adj_shift T ax hθ hW og oy gy noR (by omega) (j := 1) (by simpa using oy') (by simp; omega)
        simpa using this
      have up := shift_up T ax H hW sl sy sL' sR' ol og oy ol' og' oy' lol (by omega) res
      refine ⟨l+V.length,?_,by omega,?_⟩
      · rw [← gv]; exact sL'
      · intro γ cfg; rw [← gv]; exact up γ cfg
  intro i lo fits γ cfg
  obtain ⟨_,_,_,res⟩ := key i lo fits
  exact res γ cfg

set_option maxHeartbeats 3200000 in
theorem reserve_family_left (hn : 377 ≤ n) {W Pre V Post : Wd m} {e p M r Mr : ℕ} {u w b : Wd m}
    (hW : W = Pre ++ GapMid.pw V 10 ++ Post) (hv : 0 < V.length)
    (scan : W ∈ S47.SCan C ((n:ℚ)/2+31))
    (zone : ZoneSide T W Pre.length e)
    (hp : Pre.length < p) (pv : p ≤ Pre.length+V.length) (hM : 3 ≤ M)
    (oc : ∀ i, i < M → OccAt C 53 W (p+i*V.length) u)
    (hpend : p+(M-1)*V.length+u.length < Pre.length+10*V.length) (ge : p+2*V.length ≤ e)
    (hr : Pre.length < r) (rv : r ≤ Pre.length+V.length) (hMr : 3 ≤ Mr)
    (od : ∀ i, i < Mr → OccAt C 53 W (r+i*V.length) w)
    (hrend : r+(Mr-1)*V.length+w.length < Pre.length+10*V.length)
    (hb : b ∈ (C).Root) (hf : FracPower b w) :
    ∀ i, 1 ≤ i → i+1 < Mr → ∀ γ, (sysW T W).Cfg γ → 53*b.length < (sysW T W).slen (r+i*V.length) γ := by
  have hC := (RankR.hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨G,D,Rest,kind,seq,σ,eqW,hD,hG,H,hc,hf0,last⟩ := zone
  have sorted := TState.ofWord_sorted hC H
  have sub := hc.common.consecutive
  have ss := sorted.sublist sub.sublist
  have hlen := hc.common.two
  obtain ⟨w0,ow0⟩ := OccAt.of_label hC H (sub.subset (pt_mem (l := seq) (i := 0) (by omega)))
  have o0 : OccAt C 53 W p u := by simpa using oc 0 (by omega)
  have first := first_le_shift T hC eqW hD (by omega) hf0 o0 ow0

  let i₀ := if p < r then 0 else 1
  have i₀le : i₀ ≤ 1 := by dsimp [i₀]; split <;> omega
  let g := r+i₀*V.length
  have pg : p < g := by dsimp [g,i₀]; split <;> simp <;> omega
  have gp : g ≤ p+V.length := by dsimp [g,i₀]; split <;> simp <;> omega
  have og : OccAt C 53 W g w := od i₀ (by omega)
  obtain ⟨kp,kpl,ekp⟩ := exists_pt_of_between sub sorted (by omega) (o0.mem_labels hC H) first (by omega)
  obtain ⟨kk,kkl,ekk⟩ := exists_pt_of_between sub sorted (by omega) (og.mem_labels hC H) (by omega) (by omega)
  have pk : kp < kk := lt_of_pt_lt ss kpl (by rw [ekp,ekk]; exact pg)
  have klast : kk+1 < seq.length := by
    by_contra! h
    have : kk = seq.length - 1 := by omega
    subst this
    omega

  obtain ⟨i,rfl⟩ : ∃ i, kk = i+1 := ⟨kk-1,by omega⟩
  have cg : seq[i+1]? = some g := (get_pt kkl).trans (congrArg some ekk)
  have cr : seq[i+2]? = some (pt seq (i+2)) := get_pt klast
  have res₀ := fun γ (cfg : (sysW T W).Cfg γ) => cand_reserve53 T hn H scan hc cg cr og hb hf cfg

  have cl : seq[i]? = some (pt seq i) := get_pt (by omega)
  have sl₀ := Inert.succOf_of_cand (H.sysAx hC).nodup hc.common cl cg
  have lo₀ : p ≤ pt seq i := by
    rw [← ekp]; exact pt_le ss (by omega) (by omega)
  have fam := family_up T (i₀ := i₀) (K := 53*b.length) hC H hW hv od hr hrend sl₀ (by omega) res₀
  intro j j1 jM γ cfg
  exact fam j (by omega) jM γ cfg

end BurnsideOdd.ShiftCount
