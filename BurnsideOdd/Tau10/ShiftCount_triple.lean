import BurnsideOdd.LemH12XG

namespace BurnsideOdd.ShiftCount

open S71 S71b S71c S71d L510 LemF12

variable {α : Type*} {Y : SideSys ℕ α}

private theorem set_face {q g B : ℕ} (hq : q ∈ Y.labels) (hb : 0 < B)
    (edge : ∀ γ, Y.Cfg γ → Y.slen g (toggle q γ) < Y.slen g γ + 11*B)
    {γ δ : List ℕ} (ok : Y.Cfg γ) :
    ∃ γ', Y.Cfg γ' ∧ (q ∈ γ' ↔ q ∈ δ) ∧ (∀ c, c ≠ q → (c ∈ γ' ↔ c ∈ γ)) ∧
      Y.slen g γ' < Y.slen g γ + 11*B := by
  by_cases eq : q ∈ γ ↔ q ∈ δ
  · exact ⟨γ,ok,eq,fun _ _ => Iff.rfl,by omega⟩
  exact ⟨toggle q γ,ok.tog hq,by rw [mem_toggle_self ok.1]; tauto,
    fun _ h => mem_toggle_of_ne h,edge _ ok⟩

private theorem same_side_close (ax : Y.Ax) {l g r B : ℕ} (hb : 0 < B)
    (sl : succOf l Y.labels = some g) (sr : succOf g Y.labels = some r)
    (left : ∀ γ, Y.Cfg γ → Y.slen g (toggle l γ) < Y.slen g γ + 11*B)
    (right : ∀ γ, Y.Cfg γ → Y.slen g (toggle r γ) < Y.slen g γ + 11*B)
    {γ δ : List ℕ} (src : Y.Cfg γ) (dst : Y.Cfg δ) (same : g ∈ γ ↔ g ∈ δ) :
    Y.slen g δ < Y.slen g γ + 22*B := by
  have lg := succOf_ne _ ax.nodup sl
  have gr := succOf_ne _ ax.nodup sr
  have lr := ne_two ax.nodup sl sr
  obtain ⟨one,ok₁,hl,other₁,h₁⟩ := set_face (δ:=δ) (succOf_mem_self _ sl) hb left src
  obtain ⟨two,ok₂,hr,other₂,h₂⟩ := set_face (δ:=δ) (succOf_mem _ sr) hb right ok₁
  have e := slen3 ax sl sr ok₂ dst ((other₂ l lr).trans hl)
    ((other₂ g gr).trans ((other₁ g lg.symm).trans same)) hr
  omega

theorem reserve73 (ax : Y.Ax) {l g r B n : ℕ} (hn : 377 ≤ n) (hb : 0 < B)
    (sl : succOf l Y.labels = some g) (sr : succOf g Y.labels = some r)
    (root : Y.rootOf g = B) (quant : Y.Quant n 21 20)
    (left : ∀ γ, Y.Cfg γ → Y.slen g (toggle l γ) < Y.slen g γ + 11*B)
    (right : ∀ γ, Y.Cfg γ → Y.slen g (toggle r γ) < Y.slen g γ + 11*B)
    (base : 2*Y.slen g [] ≤ n*B+62*B)
    {witness : List ℕ} (ok : Y.Cfg witness) (on : g ∈ witness)
    (weak : Y.slen g witness + 115*B ≤ n*B) {γ : List ℕ} (cfg : Y.Cfg γ) :
    73*B < Y.slen g γ := by
  have lbl := succOf_mem _ sl
  have comp {δ : List ℕ} (okδ : Y.Cfg δ) (onδ : g ∈ δ) :
      n*B < Y.slen g δ+Y.slen g (δ.erase g)+20*B := by
    obtain ⟨z,b,hz⟩ := ax.exists_side lbl okδ.1
    obtain ⟨w,c,hw⟩ := ax.exists_side lbl (okδ.1.erase g)
    have h := (quant.compl lbl okδ.1 okδ.2 onδ hz hw).1
    rw [←SideSys.slen_eq ax lbl okδ hz,←SideSys.slen_eq ax lbl (cfg_erase okδ g) hw,
      ←SideSys.root_eq ax lbl okδ hz,root] at h
    omega
  by_cases bit : g ∈ γ
  · have nil : Y.Cfg [] := ⟨List.nodup_nil,by simp⟩
    have reduced := cfg_erase cfg g
    have low := same_side_close ax hb sl sr left right nil reduced
      (show g ∈ ([] : List ℕ) ↔ g ∈ γ.erase g by simp [cfg.1.mem_erase_iff])
    have c := comp cfg bit
    have floor := Nat.mul_le_mul_right B hn
    omega
  · have added := cfg.cons lbl bit
    have up := same_side_close ax hb sl sr left right ok added (by simp [on])
    have c := comp added (by simp)
    simp only [List.erase_cons_head] at c
    omega

theorem reserve_on (ax : Y.Ax) {l g r B n : ℕ} (hb : 0 < B)
    (sl : succOf l Y.labels = some g) (sr : succOf g Y.labels = some r)
    (root : Y.rootOf g = B) (quant : Y.Quant n 21 20)
    (left : ∀ γ, Y.Cfg γ → Y.slen g (toggle l γ) < Y.slen g γ + 11*B)
    (right : ∀ γ, Y.Cfg γ → Y.slen g (toggle r γ) < Y.slen g γ + 11*B)
    (base : 2*Y.slen g [] ≤ n*B+62*B) {γ : List ℕ} (cfg : Y.Cfg γ) (bit : g ∈ γ) :
    n*B < 2*Y.slen g γ + 146*B := by
  have lbl := succOf_mem _ sl
  have nil : Y.Cfg [] := ⟨List.nodup_nil,by simp⟩
  have low := same_side_close ax hb sl sr left right nil (cfg_erase cfg g)
    (show g ∈ ([] : List ℕ) ↔ g ∈ γ.erase g by simp [cfg.1.mem_erase_iff])
  obtain ⟨z,b,hz⟩ := ax.exists_side lbl cfg.1
  obtain ⟨w,c,hw⟩ := ax.exists_side lbl (cfg.1.erase g)
  have h := (quant.compl lbl cfg.1 cfg.2 bit hz hw).1
  rw [←SideSys.slen_eq ax lbl cfg hz,←SideSys.slen_eq ax lbl (cfg_erase cfg g) hw,
    ←SideSys.root_eq ax lbl cfg hz,root] at h
  omega

private theorem kept_lt {l g r B : ℕ} (ax : Y.Ax)
    (sl : succOf l Y.labels = some g) (sr : succOf g Y.labels = some r)
    (hl : SgnPair Y l g (21*B)) (hr : SgnPair Y g r (21*B)) (bpos : 0 < B)
    {γ : List ℕ} (cfg : Y.Cfg γ) (off : g ∉ γ) :
    Y.slen g γ < Y.slen g [] + 21*B := by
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

open RankCtx Ind Shifts12 RunCls

section Word

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

local notation "C" => RankR.ctxR T

theorem face_bounds (hn : 377 ≤ n) {W u a : Wd m} {l g r : ℕ} (H : (C).WordHyp 53 W)
    (sl : succOf l (sysW T W).labels = some g) (sr : succOf g (sysW T W).labels = some r)
    (ol : OccAt C 53 W l u) (og : OccAt C 53 W g u) (orr : OccAt C 53 W r u)
    (ha : a ∈ (C).Root) (hf : FracPower a u) :
    (sysW T W).rootOf g = a.length ∧
    (∀ γ, (sysW T W).Cfg γ → (sysW T W).slen g (toggle l γ) < (sysW T W).slen g γ + 11*a.length) ∧
    (∀ γ, (sysW T W).Cfg γ → (sysW T W).slen g (toggle r γ) < (sysW T W).slen g γ + 11*a.length) := by
  let s := TState.ofWord C 53 W
  have hC : (C).Axioms := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have ax : (sysW T W).Ax := H.sysAx hC
  have glab := succOf_mem _ sl
  have state := TState.ofWord_invG hC H
  have nd := TState.ofWord_nodup hC H
  obtain ⟨P,x,k',y,S,b,ho⟩ := TState.occ_exists state glab
  have len {j : ℕ} (oj : OccAt C 53 W j u) {P x k' y S b} (o : s.Occ C j P x k' y S b) :
      b.length = a.length := by
    obtain ⟨pj,occ⟩ := TState.ofWord_occ hC H o
    have e := OccAt.unique (show OccAt C 53 W j (x++k'++y) from ⟨P,S,occ,pj⟩) oj
    obtain ⟨_,hb,hfb,hkb⟩ := occAux_data _ _ _ o
    have le : ((C).τ+1)*b.length ≤ u.length := by rw [←e]; simp only [List.length_append]; omega
    exact ((hC.root_length_eq hb ha (e ▸ hfb) hf le)).symm
  have mid := len og ho
  have next : ∀ P x k' y S b', s.Occ C r P x k' y S b' → b'.length = b.length :=
    fun _ _ _ _ _ _ h => (len orr h).trans mid.symm
  have prev : ∀ P x k' y S b', s.Occ C l P x k' y S b' → b'.length = b.length :=
    fun _ _ _ _ _ _ h => (len ol h).trans mid.symm
  have nil : (sysW T W).Cfg [] := ⟨List.nodup_nil,by simp⟩
  obtain ⟨z,B,hz⟩ := ax.exists_side glab nil.1
  have rb : (sysW T W).rootOf g = a.length :=
    (SideSys.root_eq ax glab nil hz).trans ((side_B hC H nil.1 ho hz).trans mid)
  refine ⟨rb,?_,?_⟩
  · intro δ ok
    obtain ⟨w,B,h⟩ := ax.exists_side glab ok.1
    have step := ok.tog (succOf_mem_self _ sl)
    obtain ⟨v,B',h'⟩ := ax.exists_side glab step.1
    have d := (side_toggle_pred_eq hC H sl sr ok.1 ok.2 ho h h' prev).1
    rw [SideSys.slen_eq ax glab step h',SideSys.slen_eq ax glab ok h,← mid]
    change _ < _ + (10*b.length+b.length) at d
    omega
  · intro δ ok
    obtain ⟨w,B,h⟩ := ax.exists_side glab ok.1
    have step := ok.tog (succOf_mem _ sr)
    obtain ⟨v,B',h'⟩ := ax.exists_side glab step.1
    have lim := TState.ofWord_bounded hC H g glab P x k' y S b ho
    have d := (TState.side_toggle_succ_eq hC H.S_pos H.S_le H.τ_le s state nd sr ok.1 ho lim next h h').2.2.2
    rw [SideSys.slen_eq ax glab step h',SideSys.slen_eq ax glab ok h,← mid]
    change _ < _ + (10*b.length+b.length) at d
    omega

theorem base_read (hn : 377 ≤ n) {W u a : Wd m} {g : ℕ} (H : (C).WordHyp 53 W)
    (scan : W ∈ S47.SCan C ((n:ℚ)/2+31)) (og : OccAt C 53 W g u)
    (ha : a ∈ (C).Root) (hf : FracPower a u) :
    2*(sysW T W).slen g [] ≤ n*a.length+62*a.length := by
  have hC : (C).Axioms := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have ax : (sysW T W).Ax := H.sysAx hC
  have glab := og.mem_labels hC H
  have nil : (sysW T W).Cfg [] := ⟨List.nodup_nil,by simp⟩
  obtain ⟨z,B,hz⟩ := ax.exists_side glab nil.1
  obtain ⟨p,suf,long,hp⟩ := og
  have h := scan.2 a ha u ⟨p,suf,long.1.symm⟩ hf
  have e := SideSys.slen_eq ax glab nil hz
  rw [←hp] at hz
  rw [e,RankCtx.side_nil_eq hC H long hz]
  exact_mod_cast (show (2:ℚ)*u.length ≤ n*a.length+62*a.length by nlinarith [h])

theorem triple_reserve10 (hn : 377 ≤ n)
    {W u a : Wd m} {l g r : ℕ} (H : (C).WordHyp 53 W)
    (scan : W ∈ S47.SCan C ((n:ℚ)/2+31))
    (sl : succOf l (sysW T W).labels = some g) (sr : succOf g (sysW T W).labels = some r)
    (ol : OccAt C 53 W l u) (og : OccAt C 53 W g u)
    (orr : OccAt C 53 W r u) (ha : a ∈ (C).Root) (hf : FracPower a u)
    {σ : List ℕ} (cfg : (sysW T W).Cfg σ) (on : g ∈ σ)
    (weak : (sysW T W).slen g σ + 115*a.length ≤ n*a.length) :
    ∀ γ, (sysW T W).Cfg γ → 73*a.length < (sysW T W).slen g γ := by
  have hC : (C).Axioms := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have ax : (sysW T W).Ax := H.sysAx hC
  obtain ⟨rb,left,right⟩ := face_bounds T hn H sl sr ol og orr ha hf
  exact fun γ ok => reserve73 ax hn (hC.root_primitive a ha).length_pos sl sr rb (H.sysQuant hC)
    left right (base_read T hn H scan og ha hf) cfg on weak ok

set_option maxHeartbeats 1600000 in
theorem triple_measure10 (hk : 1 ≤ k) (hn : 377 ≤ n)
    {W Pre V Post u a : Wd m} {N p i : ℕ} {kind : Bool} {seq σ : List ℕ}
    (hW : W = Pre ++ GapMid.pw V N ++ Post) (hpV : Primitive V) (hnR : V ∉ (C).Root)
    (scan : W ∈ S47.SCan C ((n : ℚ)/2+31)) (H : (C).WordHyp 53 W)
    (hc : (TState.ofWord C 53 W).Cand C (RankR.thr n 10) RankR.mSeq kind seq σ)
    (left : Pre.length < p) (right : p+2*V.length+u.length < Pre.length+N*V.length)
    (o0 : OccAt C 53 W p u) (o1 : OccAt C 53 W (p+V.length) u)
    (o2 : OccAt C 53 W (p+2*V.length) u) (ha : a ∈ (C).Root) (hf : FracPower a u)
    (h0 : seq[i]? = some p) (h1 : seq[i+1]? = some (p+V.length))
    (h2 : seq[i+2]? = some (p+2*V.length)) :
    p+V.length ∈ σ ∧ 74*a.length < u.length ∧
      (sysW T W).slen (p+V.length) σ + 115*a.length ≤ n*a.length := by
  let Y := sysW T W
  have ax : Y.Ax := H.sysAx (RankR.hyps T (by omega) (by decide) (by omega)).1
  have hC := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have quant : Y.Quant n 21 20 := H.sysQuant hC
  have sc : Y.Cand (RankR.thr n 10) RankR.mSeq kind seq σ := TState.cand_sys_iff.mp hc
  have cfg : Y.Cfg σ := ⟨sc.common.nodup,fun x hx => sc.common.consecutive.subset (sc.common.sub x hx)⟩
  have bpos := (hC.root_primitive a ha).length_pos
  have hv := hpV.length_pos
  have s0 : succOf p Y.labels = some (p+V.length) :=
    Inert.succOf_of_cand ax.nodup hc.common h0 h1
  have s1 : succOf (p+V.length) Y.labels = some (p+2*V.length) :=
    Inert.succOf_of_cand ax.nodup hc.common h1 h2
  have lbl {g : ℕ} (o : OccAt C 53 W g u) : g ∈ Y.labels := o.mem_labels hC H
  have nil : Y.Cfg [] := ⟨List.nodup_nil,by simp⟩
  have base {g : ℕ} (o : OccAt C 53 W g u) : Y.rootOf g = a.length ∧ Y.slen g [] = u.length := by
    obtain ⟨z,B,side⟩ := ax.exists_side (lbl o) nil.1
    have keep := LemH12X.kept_bounds T hC H nil.1 (Tu := fun _ => False) (by simp) (by simp)
      o ha hf side (eL := 0) (eR := 0) (fun _ _ ht => False.elim ht) (fun _ _ ht => False.elim ht)
    rw [SideSys.root_eq ax (lbl o) nil side, SideSys.slen_eq ax (lbl o) nil side]
    simpa using And.intro keep.1 (Nat.le_antisymm (by simpa using keep.2.2) (by simpa using keep.2.1))
  have rb := (base o1).1
  have scan' : W ∈ S47.SCan C ((n : ℚ)/2+3*(10:ℚ)+1) := by convert scan using 2; ring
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
  let L := RankR.thr n 10 (RankR.mSeq (i+1))
  have grow {γ : List ℕ} (ok : Y.Cfg γ) (off : g ∉ γ) : Y.slen g γ < u.length+21*a.length :=
    (kept_lt ax s0 s1 sL sR bpos ok off).trans_le (by rw [(base o1).2])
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
  have thresholds : n+104 ≤ L ∧ L+230 ≤ 2*n := by
    rcases m_mem (i+1) with h|h <;> simp [L,h,RankR.thr] <;> omega
  have low := Nat.mul_le_mul_right a.length thresholds.1
  have high := Nat.mul_le_mul_right a.length thresholds.2
  simp only [Nat.add_mul,Nat.mul_assoc] at low high
  have bounded : 2*u.length ≤ n*a.length + 62*a.length := by
    obtain ⟨P,S,hu,_⟩ := o0
    have hh := scan.2 a ha u ⟨P,S,hu.1.symm⟩ hf
    exact_mod_cast (show (2:ℚ)*u.length ≤ n*a.length+62*a.length by nlinarith [hh])
  have gr : g ≠ r := by dsimp [g,r]; omega
  have on : g ∈ σ := by
    by_contra no
    have := grow flipped (fun h => no ((mem_toggle_of_ne gr).mp h))
    dsimp only [r] at strict
    omega
  have comp {γ : List ℕ} (ok : Y.Cfg γ) (h : g ∈ γ) :
      n*a.length < Y.slen g (γ.erase g) + Y.slen g γ + 20*a.length := by
    obtain ⟨z,B,hz⟩ := ax.exists_side (lbl o1) ok.1
    obtain ⟨w,B',hw⟩ := ax.exists_side (lbl o1) (ok.1.erase g)
    have Hc := quant.compl (lbl o1) ok.1 ok.2 h hz hw
    rw [← SideSys.slen_eq ax (lbl o1) ok hz, ← SideSys.slen_eq ax (lbl o1) (cfg_erase ok g) hw,
      ← SideSys.root_eq ax (lbl o1) ok hz,rb] at Hc
    exact Hc.1
  have lc := comp cfg on
  have lg := grow (cfg_erase cfg g) (by simp [cfg.1.mem_erase_iff])
  dsimp only [L,r] at low high weak strict
  exact ⟨on,by omega,by (show Y.slen g σ + 115*a.length ≤ n*a.length; omega)⟩

end Word

end BurnsideOdd.ShiftCount
