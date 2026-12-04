import BurnsideOdd.SeamOv

namespace BurnsideOdd.TSeam

open RankCtx RankR Ind S71 S71b S71c L510 GapMid L718 RunCls

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def FailedPair (Z A : Wd m) (p x y w t cut : ℕ) : Prop :=
  let C := ctxR T
  let θ := 5*τ+3
  let s := TState.ofWord C θ
  ∃ kind seq σ i v c f z,
    (s Z).Cand C (thr n τ) mSeq kind seq σ ∧ ¬ (s A).Cand C (thr n τ) mSeq kind seq σ ∧
    seq[0]? = some p ∧ seq.getLast? = some i ∧ i ∈ σ ∧
    OccAt C θ Z i v ∧ OccAt C θ A i v ∧ p < i ∧ i < x ∧
    x+y < i+v.length ∧ i+v.length < x+y+t ∧
    c ∈ C.Root ∧ FracPower c v ∧ (7*τ+4)*c.length < v.length ∧
    succOf i (s A).labels = some f ∧ OccAt C θ A f z ∧ (∀ z', ¬ OccAt C θ Z f z') ∧
    x+3*y < f ∧ f < x+3*y+w ∧ cut ≤ f+z.length ∧
    ¬ TwoPow.C5At C θ (thr n τ) mSeq A kind σ (seq.length-1) i f ∧
    ¬ TwoPowY.HatSep C ((s A).run C (σ.erase i)) i f ∧
    let gap := win A (i+v.length) (f-(i+v.length))
    C.Sep gap ∧ ¬ ∃ U J, C.Sep U ∧ C.Sep J ∧ gap = U ++ J

section Local

open Loc4 Inert Blk TwoPow TwoPowY

private theorem members_before {α : Type*} {C : RankCtx α} {θ : ℕ} {lam μ : ℕ → ℕ}
    {Y w G a Pre W R : List α} (hC : C.Axioms) (hS : C.S ≤ C.τ)
    (D : PatD C Y w G a) (frame : W = Pre ++ Pat Y w 4 ++ R) (H : C.WordHyp θ W)
    (gap : ∀ b v, OccAt C θ W b v → Pre.length < b → Pre.length + (4*Y.length+w.length) ≤ b)
    {kind : Bool} {seq σ : List ℕ} (hc : (TState.ofWord C θ W).Cand C lam μ kind seq σ)
    {p : ℕ} (start : seq[0]? = some p) (hp : p ≤ Pre.length) :
    ∀ i ∈ seq, ∃ v, OccAt C θ W i v ∧ i ≤ Pre.length ∧
      i+v.length < Pre.length+Y.length+C.τ*a.length := by
  have near : ∀ j, j < seq.length → pt seq j ≤ Pre.length := by
    intro j
    induction j with
    | zero => intro _; rw [pt_of_get start]; exact hp
    | succ j ih =>
      intro hj
      by_contra! far
      obtain ⟨v,hv⟩ := OccAt.of_label hC H (hc.common.consecutive.subset (pt_mem (by omega : j < seq.length)))
      obtain ⟨v',hv'⟩ := OccAt.of_label hC H (hc.common.consecutive.subset (pt_mem hj))
      have endv := occ_leftK hC D (by decide : 1 ≤ 4) frame hv (ih (by omega))
      have := D.t_le
      have := D.w_le
      have := gap _ _ hv' far
      apply noIso_holds hC H hS hc j hj v hv
      exact strongIso_win D (i := 2) (K := 4) (by decide) frame (by omega) (by omega) (by have := hv'.end_le; omega)
  intro i hi
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hi
  have eq' : pt seq j = i := (pt_eq hj).trans eq
  have le : i ≤ Pre.length := by rw [← eq']; exact near j hj
  obtain ⟨v,hv⟩ := OccAt.of_label hC H (hc.common.consecutive.subset hi)
  exact ⟨v,hv,le,occ_leftK hC D (by decide : 1 ≤ 4) frame hv le⟩

private theorem two_separators {α : Type*} {C : RankCtx α} {Y w G a Pre W R : List α}
    (hS : C.S ≤ C.τ) (D : PatD C Y w G a) (frame : W = Pre ++ Pat Y w 4 ++ R)
    {i p q : ℕ} (hi : i+1 ≤ 4) (hp : p ≤ Pre.length+i*Y.length)
    (hq : Pre.length+(i+1)*Y.length+w.length ≤ q) (hqW : q ≤ W.length) :
    ∃ U J, C.Sep U ∧ C.Sep J ∧ win W p (q-p) = U ++ J := by
  let j := Pre.length + (i+1)*Y.length
  have je : j = Pre.length+i*Y.length+Y.length := by simp [j,Nat.add_mul,Nat.add_assoc]
  have pj : p ≤ j := by omega
  have jq : j ≤ q := by dsimp [j]; omega
  refine ⟨win W p (j-p),win W j (q-j),?_,?_,?_⟩
  · exact sep_win hS D (i := i) (K := 4) (by omega) frame hp (by have := D.w_le; omega) (jq.trans hqW)
  · exact sep_win hS D hi frame le_rfl hq hqW
  · rw [show q-p = (j-p)+(q-j) by omega, win_add, show p+(j-p)=j by omega]

open private decision_of_isolated_successor from BurnsideOdd.RightXC in
private theorem compare_at_four (hτ : 5 ≤ τ) (hn : 36*τ+18 ≤ n)
    {Y w G a P u F R R' Pre : Wd m} (D : PatD (ctxR T) Y w G a)
    (H : (ctxR T).WordHyp (5*τ+3) (P ++ u ++ (F ++ R)))
    (H' : (ctxR T).WordHyp (5*τ+3) (P ++ u ++ (F ++ R')))
    (hu : (ctxR T).LongOcc (5*τ+3) (P ++ u ++ (F ++ R)) P u (F ++ R))
    (hu' : (ctxR T).LongOcc (5*τ+3) (P ++ u ++ (F ++ R')) P u (F ++ R'))
    (reg : Pre ++ Pat Y w 4 = P ++ u ++ F) (hp : P.length+u.length ≤ Pre.length)
    (gap : ∀ b v, OccAt (ctxR T) (5*τ+3) (P ++ u ++ (F ++ R)) b v → Pre.length ≤ b →
      Pre.length+(4*Y.length+w.length) ≤ b)
    {cut : ℕ} (back : ∀ b v, OccAt (ctxR T) (5*τ+3) (P ++ u ++ (F ++ R')) b v →
      b+v.length < cut → OccAt (ctxR T) (5*τ+3) (P ++ u ++ (F ++ R)) b v)
    (without : ¬ FailedPair T (P ++ u ++ (F ++ R)) (P ++ u ++ (F ++ R')) P.length
      Pre.length Y.length w.length (τ*a.length) cut) :
    (P.length ∈ (ctxR T).canCfgW (5*τ+3) (thr n τ) mSeq (tieCR T (P ++ u ++ (F ++ R))) (P ++ u ++ (F ++ R)) ↔
     P.length ∈ (ctxR T).canCfgW (5*τ+3) (thr n τ) mSeq (tieCR T (P ++ u ++ (F ++ R'))) (P ++ u ++ (F ++ R'))) := by
  let := fbOrd m
  let C := ctxR T
  let θ := 5*τ+3
  let Q := P ++ u ++ F
  let Z := Q ++ R
  let A := Q ++ R'
  have K := ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have hC := K.ax
  have hS : C.S ≤ C.τ := by rw [ctxR_S,ctxR_τ]
  have eqW (s : Wd m) : P ++ u ++ (F ++ s) = Q ++ s := (List.append_assoc ..).symm
  have fr (s : Wd m) : Q ++ s = Pre ++ Pat Y w 4 ++ s := by rw [reg]
  have len : Q.length = Pre.length + (4*Y.length+w.length) := by change (P ++ u ++ F).length = _; rw [← reg,List.length_append,length_pat]
  have HZ := eqW R ▸ H
  have HA := eqW R' ▸ H'
  have huA := eqW R' ▸ hu'
  rw [eqW R] at gap
  rw [eqW R,eqW R'] at without back
  have tw : C.τ*a.length ≤ w.length := D.t_le
  have twD := D.t_le
  have lenD : (P ++ u ++ F).length = Q.length := rfl
  have wy := D.w_le
  have hpos := D.ypos
  have candEnds {kind seq σ} (hc : (TState.ofWord C θ Z).Cand C (thr n τ) mSeq kind seq σ)
      (start : seq[0]? = some P.length) := members_before hC hS D (fr R) HZ
        (fun b v hv h => gap b v hv h.le) hc start (by omega)
  have farStart {q z} (zq : OccAt C θ A q z) (qx : Pre.length < q) : Pre.length+3*Y.length < q := by
    have qend : Q.length ≤ q+z.length := by
      by_contra! inside
      have := gap q z (occAt_back (R := R) zq inside) qx.le
      omega
    have bound := occ_rightK hC D (fr R') zq qx.le (len ▸ qend)
    omega
  obtain ⟨top,_,_⟩ := thr_ok (by omega : 4 ≤ τ) (by omega : 32*τ+14 ≤ n)
  have htop : C.n+2*C.S+4*(C.S+C.τ+1) ≤ thr n τ (mSeq 1) := by
    rw [ctxR_n,ctxR_S,ctxR_τ]; exact top
  apply decision_of_isolated_successor (L := []) (M := P) K hS htop
    (x := Pre.length) (E := Pre.length + Y.length + C.τ*a.length)
    (by simpa using H) (by simpa using H') (by simpa using hu) (by simpa using hu')
  all_goals simp only [List.nil_append]
  · intro kind seq σ hc start
    rw [eqW R] at hc
    rw [eqW R']
    have ends := candEnds hc start
    let i := pt seq (seq.length-1)
    have last : seq.getLast? = some i := by
      rw [List.getLast?_eq_getElem?]; exact get_pt (by have := hc.common.two; omega)
    obtain ⟨v₀,hv₀,hi,_⟩ := ends i (List.mem_of_getLast? last)
    by_contra notCand
    apply notCand
    refine cand_transfer_two hC hS HZ HA hc last (et := Pre.length+2*Y.length) ?_ (by omega) ?_ ?_
    · intro j hj
      obtain ⟨v,hv,_,hvlen⟩ := ends j hj
      exact ⟨v,hv,by omega⟩
    · exact strongIso_win D (i := 2) (K := 4) (by decide) (fr R) le_rfl (by omega)
        (List.prefix_append _ _).length_le
    · intro q succ out v vi
      obtain ⟨z,zq⟩ := OccAt.of_label hC HA (succOf_mem _ succ)
      have qx : Pre.length < q := by
        by_contra! early
        have := occ_leftK hC D (by decide : 1 ≤ 4) (fr R') zq early
        exact out (inX_of_occAt hC HA zq (by omega))
      have qlo := farStart zq qx
      have qW : q ≤ A.length := (Nat.le_add_right ..).trans zq.end_le
      have vend := occ_leftK hC D (by decide : 1 ≤ 4) (fr R') vi hi
      have sep := sep_win hS D (i := 2) (K := 4) (by decide) (fr R')
        (show i+v.length ≤ Pre.length+2*Y.length by omega) (by omega) qW
      by_cases small : ∀ c ∈ C.Root, FracPower c v → v.length ≤ (7*τ+4)*c.length
      · exact Or.inr (Or.inl ⟨sep,fun _ c hc' hf => inertOcc_ctxR T (by omega) small c hc' hf _⟩)
      by_cases mem : i ∈ σ
      · right; right
        obtain ⟨P₀,xx,kk,yy,S₀,b,eq,occ,hb,hf,lb⟩ := vi.state hC HA
        obtain ⟨_,xx',kk',yy',S',b',_,occ',_,_,_⟩ := zq.state hC HA
        have prec : i+v.length ≤ q := le_of_sep_win hC HA.S_pos sep
        have nd := TState.ofWord_nodup hC HA
        have hs := TState.ofWord_invG hC HA
        have bd := TState.ofWord_bounded hC HA
        have iq := ofWord_succOf_lt _ (TState.ofWord_sorted hC HA) succ
        have sort := (TState.ofWord_sorted hC HZ).sublist hc.common.consecutive.sublist
        have qσ : q ∉ σ := fun h => (not_lt_of_ge (le_of_getLast sort last (hc.common.sub q h))) iq
        have big : (7*τ+4)*b.length < v.length := by
          by_contra! le; apply small; intro c hc' hf'; rwa [hC.root_length_eq hb hc' hf hf' lb]
        by_contra fails
        have vZ := occAt_back (R := R) vi (by omega)
        have noHat : ¬ HatSep C ((TState.ofWord C θ A).run C (σ.erase i)) i q := by
          intro hat
          apply fails
          intro z₀ B₀ side cmp
          obtain ⟨z₁,B₁,side'⟩ := TState.side_exists hC K.S1 K.Sle K.τS hs nd bd (succOf_mem_self _ succ)
            (List.nodup_cons.mpr ⟨qσ,hc.common.nodup⟩)
          obtain ⟨ez,eb⟩ := side_succ_eq hC K.S1 K.Sle K.τS _ hs nd succ hc.common.nodup mem qσ occ
            (bd _ (succOf_mem_self _ succ) _ _ _ _ _ _ occ) hat side side'
          exact ⟨z₁,B₁,side',by rwa [ez,eb]⟩
        have isplit : ¬ ∃ U J, C.Sep U ∧ C.Sep J ∧ win A (i+v.length) (q-(i+v.length)) = U ++ J := by
          rintro ⟨U,J,hU,hJ,split⟩
          apply noHat
          have sepGap := h71_gap_split hC HA occ occ' (by rw [← eq]; exact prec)
          rw [← eq,split] at sepGap
          exact FarPre.hatSep_of_two_seps K hs nd bd succ occ occ' hU hJ sepGap
            (by rw [← eq,ctxR_S,ctxR_τ]; exact (Nat.mul_le_mul_right _ (by omega : 5*τ+2*τ+3 ≤ 7*τ+4)).trans big.le)
            (hc.common.nodup.erase i) (not_mem_erase_self hc.common.nodup i) (fun h => qσ (List.mem_of_mem_erase h))
        have enters : Pre.length+Y.length < i+v.length := by
          by_contra! short
          exact isplit (two_separators hS D (fr R') (i := 1) (by decide) (by omega) (by omega) qW)
        have early : q < Pre.length+3*Y.length+w.length := by
          by_contra! late
          exact isplit (two_separators hS D (fr R') (i := 2) (by decide) (by omega) late qW)
        have absent (z' : Wd m) (hz : OccAt C θ Z q z') := by
          have := gap q z' hz qx.le
          exact (by omega : False)
        have pi := le_of_getLast sort last (List.mem_of_getElem? start)
        have pi' : P.length < i := by
          by_contra! bad
          have eqi : i = P.length := by omega
          rw [eqi] at vi enters
          have vu := vi.unique (show OccAt C θ A P.length u from ⟨_,_,huA,rfl⟩)
          rw [vu] at enters
          omega
        have ix : i < Pre.length := by
          by_contra! late; have := gap i v vZ late; omega
        exact without ⟨kind,seq,σ,i,v,b,q,z,hc,notCand,start,last,mem,vZ,vi,pi',ix,enters,
          vend,hb,hf,big,succ,zq,absent,qlo,early,by by_contra! he; exact absent z (back q z zq he),
          fails,noHat,sep,isplit⟩
      · exact Or.inr (Or.inl ⟨sep,fun h => (mem h).elim⟩)
  · intro kind seq σ hc start j hj
    rw [eqW R] at hc ⊢
    obtain ⟨v,⟨P',S',hv,eq⟩,_,bound⟩ := candEnds hc start j hj
    exact ⟨v,S',by rwa [← eq,hv.prefix_eq],by omega⟩
  · intro q succ far
    rw [eqW R'] at succ ⊢
    obtain ⟨z,zq⟩ := OccAt.of_label hC HA (succOf_mem _ succ)
    have qlo := farStart zq far
    obtain ⟨U,J,hU,hJ,split⟩ := two_separators hS D (fr R') (i := 0) (by decide)
      (show P.length+u.length ≤ Pre.length+0*Y.length by omega)
      (by omega) (show q ≤ A.length from (Nat.le_add_right ..).trans zq.end_le)
    obtain ⟨Q',S',hq,eq⟩ := zq
    subst q
    obtain ⟨_,xx,kk,yy,b,eu,occ⟩ := TState.ofWord_occ_of_long hC HA huA
    obtain ⟨_,xx',kk',yy',b',ev,occ'⟩ := TState.ofWord_occ_of_long hC HA hq
    have sep := sep_mono hU (split.symm ▸ (List.prefix_append U J).isInfix)
    have prec := le_of_sep_win hC HA.S_pos sep
    have g := h71_gap_split hC HA occ occ' (by rw [← eu]; exact prec)
    rw [← eu,← ev,split] at g
    exact RightX.isolated_pair K (by rw [ctxR_S,ctxR_τ]; omega)
      (ctxR_can_winv T) (ctxR_tri_winv T) HA huA hq succ hU hJ g
  · omega
  · exact (show Pre.length ≤ Q.length by omega)
  · exact (show Pre.length+Y.length+C.τ*a.length ≤ Q.length by omega)
  · intro s b v hv le; exact occ_leftK hC D (by decide : 1 ≤ 4) (fr s) hv le
  · intro e he; exact Loc4H.block_after4 hS D reg.symm (by omega)
  · intro b v hv hb he
    rw [eqW R] at hv
    have := gap b v hv hb.le
    change b+v.length < Q.length at he
    omega

end Local

private theorem failedPair_of_four (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1) (hτ : 5 ≤ τ)
    (hn : 36 * τ + 18 ≤ n) {κ : ℚ} (hκ : κ + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ))
    {A L₀ M R₀ : Wd m} (hAc : A ∈ (RankR.rankData T (RankR.tieCR T) dec).Can) (hL₀A : L₀ <+: A)
    (hZ : L₀ ++ M ++ R₀ ∈ S47.SCan (RankR.ctxR T) κ) {V a₀ a₁ X₁ : Wd m} {kr mm : ℕ}
    (hV : NonRoot T V) (hR : R78Data T V a₀ a₁ X₁ kr mm) {P u S : Wd m}
    (hTu : Turned T (RankR.tieCR T) (L₀ ++ M ++ R₀) P u S) {x : ℕ}
    (hPu : P.length + u.length ≤ x)
    (hxe : x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4).length ≤ L₀.length)
    (hZx : L₀ ++ M ++ R₀ = (L₀ ++ M ++ R₀).take x ++
      GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4 ++
      (L₀ ++ M ++ R₀).drop (x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4).length))
    (gap : ∀ b v, OccAt (ctxR T) (5*τ+3) (L₀ ++ M ++ R₀) b v → x ≤ b →
      x+(4*(V.rotate kr).length+(w0 a₀ a₁ mm).length) ≤ b) :
    FailedPair T (L₀ ++ M ++ R₀) A P.length x (V.rotate kr).length (w0 a₀ a₁ mm).length
      (τ*(a₀ ++ a₁).length) L₀.length := by
  by_contra without
  obtain ⟨hl, hmem⟩ := hTu
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HZ := GapMid.wordHyp_Z T hτ hκ hZ
  have heA : x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4).length ≤
      L₀.length := hxe
  generalize hZdef : L₀ ++ M ++ R₀ = Z at hl hmem HZ hZx gap without
  obtain ⟨HA, hfix⟩ := N37.W.N37.S.GapMid.canon_data T dec hT hodd hτ hn hAc
  obtain ⟨A₁, hA₁⟩ := hL₀A
  have D := Loc4.patD_rotV T hC hV hR
  generalize hGdef : GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4 = G
    at hZx heA
  have hlZ0 := congrArg List.length hl.1
  simp only [List.length_append] at hlZ0
  have hZlen : x + G.length ≤ Z.length := by
    rw [← hZdef]; simp only [List.length_append]; omega
  obtain ⟨e, he⟩ : ∃ e, e = x + G.length := ⟨_, rfl⟩
  rw [← he] at hZx heA hZlen
  have hxZ : (Z.take x).length = x := by rw [List.length_take]; omega
  have hQ : Z.take e = Z.take x ++ G := by
    conv_lhs => rw [hZx]
    rw [List.take_left' (by rw [List.length_append, hxZ, he])]
  have hZe : Z.take e = L₀.take e := by
    rw [← hZdef, List.append_assoc, List.take_append_of_le_length heA]
  have hAe : A.take e = L₀.take e := by
    rw [← hA₁, List.take_append_of_le_length heA]
  have eZQ : Z = Z.take e ++ Z.drop e := (List.take_append_drop e _).symm
  have eAQ : A = Z.take e ++ A.drop e := by
    rw [hZe, ← hAe, List.take_append_drop]
  have hPuQ : P ++ u <+: Z.take e :=
    List.prefix_of_prefix_length_le ⟨S, hl.1.symm⟩ (List.take_prefix e _)
      (by simp only [List.length_append, List.length_take]; omega)
  obtain ⟨M', hM'⟩ := hPuQ
  have eZ : Z = P ++ u ++ (M' ++ Z.drop e) := by
    conv_lhs => rw [eZQ, ← hM']
    simp only [List.append_assoc]
  have hA2 : Z.take e ++ A.drop e = P ++ u ++ (M' ++ A.drop e) := by
    rw [← hM']; simp only [List.append_assoc]
  have hSeq : S = M' ++ Z.drop e := by
    have h2 := hl.1.symm.trans eZ
    simpa only [List.append_assoc, List.append_cancel_left_eq] using h2
  rw [hSeq] at hl
  have hlt : P.length + u.length < (Z.take e).length := by
    have hG0 : 0 < G.length := by
      rw [← hGdef, GapMid.length_pat]; have := D.ypos; omega
    simp only [List.length_take]; omega
  have hlQ : (RankR.ctxR T).LongOcc (5 * τ + 3)
      (Z.take e ++ Z.drop e) P u (M' ++ Z.drop e) := by
    rw [← eZQ]; exact hl
  obtain ⟨S', hS'⟩ := L519.longOcc_common_prefix (R' := A.drop e) hlQ hlt
  have hS'eq : S' = M' ++ A.drop e := by
    have h2 := hS'.1.symm.trans hA2
    simpa only [List.append_assoc, List.append_cancel_left_eq] using h2
  rw [hS'eq, hA2] at hS'
  have hreg : Z.take x ++ GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4 =
      [] ++ P ++ u ++ M' := by
    rw [List.nil_append, hM', hGdef]; exact hQ.symm
  have HZ' : (RankR.ctxR T).WordHyp (5 * τ + 3) ([] ++ P ++ u ++ (M' ++ Z.drop e)) := by
    rw [List.nil_append, ← eZ]; exact HZ
  have HA' : (RankR.ctxR T).WordHyp (5 * τ + 3) ([] ++ P ++ u ++ (M' ++ A.drop e)) := by
    rw [List.nil_append, ← hA2, ← eAQ]; exact HA
  have back : ∀ b v, OccAt (ctxR T) (5*τ+3) A b v → b+v.length < L₀.length →
      OccAt (ctxR T) (5*τ+3) Z b v := by
    intro b v hv he
    rw [← hA₁] at hv
    rw [← hZdef,List.append_assoc]
    exact Inert.occAt_back hv he
  have key := compare_at_four T hτ hn D (by simpa using HZ') (by simpa using HA')
    (by simpa only [← eZ] using hl) hS' (by simpa only [List.nil_append] using hreg)
    (by simpa only [hxZ] using hPu)
    (by simpa only [hxZ,← eZ] using gap)
    (by simpa only [← eZ,← hA2,← eAQ] using back)
    (by simpa only [hxZ,← eZ,← hA2,← eAQ] using without)
  rw [← eZ,← hA2,← eAQ,hfix] at key
  exact List.not_mem_nil (key.mp hmem)

end BurnsideOdd.TSeam
