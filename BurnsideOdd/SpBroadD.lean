import BurnsideOdd.SpBroad

namespace BurnsideOdd.SpBroad

open RankCtx RankR Ind S71 S71b S71c L510 GapMid L718 RunCls Loc4 Inert

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

private theorem prefix_block {α : Type*} {C : RankCtx α} {Y w G a Pre : List α}
    (hs : C.S ≤ C.τ) (D : PatD C Y w G a) {e : ℕ} (he : e ≤ Pre.length) :
    ∃ N M d Z : List α, d ∈ C.Root ∧ C.Sep N ∧ ∀ R : List α,
      ((Pre ++ Pat Y w 2) ++ R).drop e =
        (N ++ M) ++ (List.replicate C.τ d).flatten ++ (Z ++ R) := by
  obtain ⟨s,t,h⟩ := D.pow
  let pow := (List.replicate C.τ a).flatten
  have sep : C.Sep pow := ⟨pow,a,D.root,⟨C.τ,List.infix_refl _⟩,List.infix_refl _,
    by simpa [pow,length_flatten_replicate] using Nat.mul_le_mul_right a.length hs⟩
  refine ⟨(Pre.drop e ++ s) ++ pow, t ++ G ++ s, a, t ++ G ++ w,
    D.root,sep_mono sep (List.suffix_append _ _).isInfix,?_⟩
  intro R
  rw [List.append_assoc,List.drop_append_of_le_length he]
  simp only [Pat,GapMid.pw,List.replicate_succ,List.replicate_zero,List.flatten_cons,
    List.flatten_nil,List.append_nil,List.append_assoc]
  simp only [D.eq,← h,List.append_assoc,pow]

open private decision_of_isolated_successor from BurnsideOdd.RightXC in
private theorem compare_three (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n)
    {Y w G a Pre P u F X R R' : Wd m} (D : PatD (ctxR T) Y w G a)
    (frame : P ++ u ++ F = Pre ++ Pat Y w 2 ++ X) (before : P.length+u.length ≤ Pre.length)
    (H : (ctxR T).WordHyp (5*τ+3) ((P++u++F)++R))
    (H' : (ctxR T).WordHyp (5*τ+3) ((P++u++F)++R'))
    (hu : (ctxR T).LongOcc (5*τ+3) ((P++u++F)++R) P u (F++R))
    (no : ∀ i v, OccAt (ctxR T) (5*τ+3) ((P++u++F)++R) i v →
      P.length < i → i+v.length < (P++u++F).length → False)
    (isolate : ∀ (J : Wd m), J = R ∨ J = R' → ∀ f z,
      succOf P.length (TState.ofWord (ctxR T) (5*τ+3) ((P++u++F)++J)).labels = some f →
      OccAt (ctxR T) (5*τ+3) ((P++u++F)++J) f z →
      Pre.length+Y.length < f → f < Pre.length+Y.length+τ*a.length →
      (P++u++F).length ≤ f+z.length →
      ¬ (TState.ofWord (ctxR T) (5*τ+3) ((P++u++F)++J)).EssNonIso (ctxR T) P.length f)
    (pw : (List.replicate τ a).flatten <+: w) :
    P.length ∈ (ctxR T).canCfgW (5*τ+3) (thr n τ) mSeq (tieCR T ((P++u++F)++R)) ((P++u++F)++R) ↔
    P.length ∈ (ctxR T).canCfgW (5*τ+3) (thr n τ) mSeq (tieCR T ((P++u++F)++R')) ((P++u++F)++R') := by
  let := fbOrd m
  let C := ctxR T
  let θ := 5*τ+3
  let Q := P++u++F
  have K := ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have hs : C.S ≤ C.τ := by rw [ctxR_S,ctxR_τ]
  have wle := D.w_le
  have t : τ*a.length ≤ w.length := D.t_le
  have pos := D.ypos
  have len : Q.length = Pre.length + (2*Y.length+w.length) + X.length := by
    change (P++u++F).length = _; rw [frame,List.length_append,List.length_append,length_pat]
  have occ (J : Wd m) : C.LongOcc θ (Q++J) P u (F++J) := by
    obtain ⟨S',ho⟩ := L519.longOcc_common_prefix (R' := J) hu (by change _ < Q.length; omega)
    have eq : S' = F++J := List.append_cancel_left (as := P++u)
      (by simpa only [List.append_assoc,Q] using ho.1.symm)
    exact eq ▸ ho
  have iso (J : Wd m) (which : J=R ∨ J=R') (HJ : C.WordHyp θ (Q++J)) {f : ℕ}
      (sf : succOf P.length (TState.ofWord C θ (Q++J)).labels = some f) :
      ¬ (TState.ofWord C θ (Q++J)).EssNonIso C P.length f := by
    obtain ⟨z,hz⟩ := OccAt.of_label K.ax HJ (succOf_mem _ sf)
    have lt := ofWord_succOf_lt _ (TState.ofWord_sorted K.ax HJ) sf
    have reaches : Q.length ≤ f+z.length := by
      by_contra! early
      exact no _ _ (occAt_back (R := R) hz early) lt early
    have fro : Q++J = Pre ++ Pat Y w 2 ++ (X++J) := by change (P++u++F)++J = _; rw [frame,List.append_assoc]
    have fx : Pre.length < f := by
      by_contra! le
      have hh := occ_leftK K.ax D (by decide : 1 ≤ 2) fro hz le
      rw [ctxR_τ] at hh; omega
    have far := occ_rightK K.ax D fro hz fx.le (by omega)
    by_cases short : f < Pre.length+Y.length+τ*a.length
    · exact isolate J which f z sf hz (by change _ < f+Y.length+τ*a.length at far; omega) short reaches
    let mid := Pre.length+Y.length
    let p := P.length+u.length
    have fend := hz.end_le
    have s1 := sep_win hs D (i := 0) (by decide : 0 ≤ 2) fro
      (by simpa [p] using before : p ≤ _) (by dsimp [mid]; omega : _ ≤ mid) (by dsimp [mid]; omega)
    have s2 : C.Sep (win (Q++J) mid (f-mid)) := by
      have core := pat_at D.eq (i := 1) (j := 0) (by decide : 1+0 ≤ 2) fro
      simp only [Nat.one_mul,pat_zero] at core
      obtain ⟨tail,et⟩ := pw
      have ep := (GapMid.seg_split (Q++J) _ _ (by omega)
        (show Pre.length+Y.length+w.length ≤ (Q++J).length by
          rw [fro]; simp only [List.length_append,length_pat]; omega) (core.trans et.symm)).1
      rw [length_flatten_replicate] at ep
      have sep : C.Sep (List.replicate τ a).flatten := ⟨_,a,D.root,⟨τ,List.infix_refl _⟩,List.infix_refl _,by rw [length_flatten_replicate,ctxR_S]⟩
      apply sep_mono sep
      rw [← ep,seg_eq_win]
      change win (Q++J) mid (mid+τ*a.length-mid) <:+: _
      apply win_sub _ le_rfl <;> dsimp only [mid] <;> omega
    obtain ⟨Pf,Sf,ofr,rfl⟩ := hz
    obtain ⟨_,x,k,y,b,eu,ou⟩ := TState.ofWord_occ_of_long K.ax HJ (occ J)
    obtain ⟨_,x',k',y',b',ez,oz⟩ := TState.ofWord_occ_of_long K.ax HJ ofr
    have gap := h71_gap_split K.ax HJ ou oz (by rw [← eu]; omega)
    rw [← eu,← ez] at gap
    have eq : win (Q++J) p (Pf.length-p) = win (Q++J) p (mid-p) ++ win (Q++J) mid (Pf.length-mid) := by
      rw [show Pf.length-p = (mid-p)+(Pf.length-mid) by dsimp [mid,p]; omega,win_add,
        show p+(mid-p)=mid by dsimp [mid,p]; omega]
    apply RightX.isolated_pair K (by rw [ctxR_S,ctxR_τ]; omega) (ctxR_can_winv T)
      (ctxR_tri_winv T) HJ (occ J) ofr sf s1 s2
    change F++J = win (Q++J) p (Pf.length-p) ++ (z++Sf) at gap
    rw [eq] at gap
    exact gap
  have impossible {kind seq σ} (hc : (TState.ofWord C θ (Q++R)).Cand C (thr n τ) mSeq kind seq σ)
      (start : seq[0]? = some P.length) : False := by
    have two := hc.common.two
    have h1 := get_pt (l := seq) (by omega : 1 < seq.length)
    exact iso R (Or.inl rfl) H (succOf_of_infix hc.common.consecutive (TState.ofWord_nodup K.ax H) start h1)
      (hc.common.c1 _ _ start h1)
  obtain ⟨top,_,_⟩ := thr_ok (by omega : 4 ≤ τ) (by omega : 32*τ+14 ≤ n)
  have eqJ (J : Wd m) : P++u++(F++J) = Q++J := (List.append_assoc ..).symm
  change P.length ∈ C.canCfgW θ _ _ (C.tieC θ _ _ (Q++R)) (Q++R) ↔
    P.length ∈ C.canCfgW θ _ _ (C.tieC θ _ _ (Q++R')) (Q++R')
  have len' : (P++u++F).length = Pre.length + (2*Y.length+w.length) + X.length := len
  rw [← eqJ R,← eqJ R']
  apply decision_of_isolated_successor (L := []) (M := P) K hs
    (x := P.length) (E := P.length+u.length+1)
    (by rw [ctxR_n,ctxR_S,ctxR_τ]; exact top)
    (by simpa only [List.nil_append,eqJ] using H) (by simpa only [List.nil_append,eqJ] using H')
    (by simpa only [List.nil_append,eqJ] using hu) (by simpa only [List.nil_append,eqJ] using occ R')
  all_goals simp only [List.nil_append,eqJ]
  · intro _ _ _ hc h0; exact (impossible hc h0).elim
  · intro _ _ _ hc h0; exact (impossible hc h0).elim
  · intro f sf _; exact iso R' (Or.inr rfl) H' sf
  · omega
  · omega
  · omega
  · intro J b v hv le
    obtain ⟨U,S,hv,hb⟩ := hv
    have := end_mono hv (occ J) (by omega)
    omega
  · intro e he
    obtain ⟨N,M,d,Z,hd,hN,ends⟩ := prefix_block hs D (Pre := Pre) (by omega : e ≤ Pre.length)
    refine ⟨N,M,d,Z++X,hd,hN,fun J => ?_⟩
    change ((P++u++F)++J).drop e = _
    simpa only [frame,List.append_assoc] using ends (X++J)
  · exact no

private theorem shift_win {α : Type*} {A Y : List α} {p e j t : ℕ}
    (period : FracPower Y (S71d.seg A p e)) (ea : e ≤ A.length)
    (lo : p ≤ j) (hi : j+Y.length+t ≤ e) :
    win A j t = win A (j+Y.length) t := by
  rw [seg_eq_win] at period
  apply List.ext_getElem?
  intro i
  by_cases lt : i < t
  · rw [win_get lt,win_get lt]
    have h := period.period (j+i-p) (by rw [win_length (by omega)]; omega)
    rw [win_get (by omega),win_get (by omega)] at h
    convert h using 2 <;> omega
  · rw [List.getElem?_eq_none (by rw [win_length (by omega)]; omega),
      List.getElem?_eq_none (by rw [win_length (by omega)]; omega)]

private theorem isolate_same (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n)
    {A P u S z Y a : Wd m} {pp f e : ℕ}
    (ha : a ∈ (ctxR T).Root) (same : FracPower a z)
    (H : (ctxR T).WordHyp (5*τ+3) A) (near : (ctxR T).LongOcc (5*τ+3) A P u S)
    (far : OccAt (ctxR T) (5*τ+3) A f z)
    (sf : succOf P.length (TState.ofWord (ctxR T) (5*τ+3) A).labels = some f)
    (period : FracPower Y (S71d.seg A pp e)) (ea : e ≤ A.length)
    (pe : P.length+u.length ≤ pp) (room : pp+2*(τ*a.length) ≤ f)
    (ty : τ*a.length ≤ Y.length) (hi : f+2*Y.length ≤ e+τ*a.length)
    (reach : e ≤ f+z.length) : ¬ (TState.ofWord (ctxR T) (5*τ+3) A).EssNonIso (ctxR T) P.length f := by
  let t := τ*a.length
  let p := P.length+u.length
  let i := f-2*t
  let j := f-t
  change pp+2*t ≤ f at room
  change t ≤ Y.length at ty
  change f+2*Y.length ≤ e+t at hi
  have pi : pp ≤ i := by dsimp [i]; omega
  have ij : i+t=j := by dsimp [i,j]; omega
  have jf : j+t=f := by dsimp [j]; omega
  have sep {l : ℕ} (lb : f ≤ l) (ub : l+t ≤ e) : (ctxR T).Sep (win A l t) := by
    refine ⟨_,a,ha,S71.fracPower_infix same ?_,List.infix_refl _,?_⟩
    · rw [← far.win]; exact win_sub A lb (by omega) far.end_le
    · rw [win_length (by omega),ctxR_S]
  have sepI : (ctxR T).Sep (win A i t) := by
    rw [shift_win period ea pi (by omega),shift_win period ea (by omega : pp ≤ i+Y.length) (by omega)]
    exact sep (by omega) (by omega)
  have sepJ : (ctxR T).Sep (win A j t) := by
    rw [shift_win period ea (by omega : pp ≤ j) (by omega)]
    exact sep (by omega) (by omega)
  let K := ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  obtain ⟨Q,R,ofr,rfl⟩ := far
  obtain ⟨_,x,k₀,y,b,eu,ou⟩ := TState.ofWord_occ_of_long K.ax H near
  obtain ⟨_,x',k',y',b',ez,oz⟩ := TState.ofWord_occ_of_long K.ax H ofr
  have gap := h71_gap_split K.ax H ou oz (by rw [← eu]; omega)
  rw [← eu,← ez] at gap
  refine RightX.isolated_pair K (by rw [ctxR_S,ctxR_τ]; omega) (ctxR_can_winv T)
    (ctxR_tri_winv T) H near ofr sf (G := win A p (j-p)) (J := win A j t) ?_ sepJ ?_
  · apply sep_mono sepI (win_sub A (by dsimp [p]; omega) (by dsimp [p]; omega) (by dsimp [p]; omega))
  · change S = win A p (Q.length-p) ++ (z++R) at gap
    rw [show Q.length-p=(j-p)+t by dsimp [p]; omega,win_add,show p+(j-p)=j by dsimp [p]; omega] at gap
    exact gap

open private no_left_tail from BurnsideOdd.SeamOv in
private theorem far_tails (ax : (ctxR T).Axioms) (hτ : 5 ≤ τ)
    {Z A L U W V a₀ a₁ G z : Wd m} {kr f : ℕ}
    (nr : NonRoot T V) (data : R78Data T V a₀ a₁ G kr τ) (lz : L <+: Z) (la : L <+: A)
    (spell : Z = U ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 2 ++ W)
    (entry : f < U.length+(w0 a₀ a₁ τ).length)
    (cut : U.length+2*(V.rotate kr).length < L.length)
    (reach : L.length ≤ f+z.length) (occ : OccAt (ctxR T) (5*τ+3) A f z) :
    U.length+(w0 a₀ a₁ τ).length < f+2*(a₀++a₁).length ∧
    L.length < U.length+2*(V.rotate kr).length+2*(a₀++a₁).length := by
  let a := a₀++a₁
  let b := a₁++a₀
  let Y := V.rotate kr
  let w := w0 a₀ a₁ τ
  have rot : Y = w++G := data.2.2.2.1
  have ylen : Y.length = w.length+G.length := by simpa only [List.length_append] using congrArg List.length rot
  have ba : b.length = a.length := by simp [a,b,Nat.add_comm]
  have display : Z = U ++ w ++ G ++ w ++ G ++ w ++ W := by
    change Z = U ++ Pat Y w 2 ++ W at spell
    simpa [Pat,GapMid.pw,List.replicate_succ,rot,List.append_assoc] using spell
  obtain ⟨c,hc,fc,_⟩ := occ.root
  obtain ⟨P,S,ofr,ef⟩ := occ
  have get {P' H J : Wd m} (eq : Z = P'++H++J) (lo : f ≤ P'.length)
      (hi : P'.length+H.length ≤ L.length) : H <:+: z := by
    rw [← GapMid.seg_eq eq,← seg_pre_eq la lz hi]
    rw [← S71d.seg_eq ofr.1 ef.symm (by rw [ef] : f+z.length=P.length+z.length)]
    exact S71d.seg_sub A lo (hi.trans reach)
  let rest := w0 a₀ a₁ (τ-2)
  have back : w = rest++b++b := by
    dsimp only [w,rest,w0,b,GapMid.pw]
    rw [pow_append_comm,pow_append_comm,show τ=(τ-2)+2 by omega,flatten_replicate_add]
    simp [List.append_assoc]
  have front : w = (a++a) ++ (GapMid.pw a (τ-2) ++ a₀) := by
    change GapMid.pw a τ ++ a₀ = _
    conv_lhs => rw [show τ=2+(τ-2) by omega,GapMid.pw_add]
    simp [GapMid.pw,List.append_assoc]
  have wl := congrArg List.length back
  simp only [List.length_append,ba] at wl
  change f < U.length+w.length at entry
  change U.length+2*Y.length < L.length at cut
  change U.length+w.length < f+2*a.length ∧ L.length < U.length+2*Y.length+2*a.length
  constructor <;> by_contra! bad
  · apply no_left_tail ax (by omega) nr.1 data hc fc
    apply get (P' := U++rest) (J := G++w++W)
    · change Z = (U++rest) ++ (b++b++G++w) ++ (G++w++W)
      calc Z = U ++ (rest++b++b) ++ G ++ w ++ G ++ w ++ W := by rw [← back]; exact display
           _ = _ := by simp only [List.append_assoc]
    · simp only [List.length_append]; omega
    · change (U++rest).length+(b++b++G++w).length ≤ _
      simp only [List.length_append,ba]; omega
  · have hit : w++G++(a++a) <:+: z := by
      apply get (P' := U++w++G) (J := (GapMid.pw a (τ-2) ++ a₀)++W)
      · calc Z = U++w++G++w++G++((a++a)++(GapMid.pw a (τ-2) ++ a₀))++W := by rw [← front]; exact display
             _ = _ := by simp only [List.append_assoc]
      · simp only [List.length_append]; omega
      · simp only [List.length_append]; omega
    have prim := ax.root_primitive _ data.1
    have len : a₀.length < a.length := by
      have := List.length_pos_of_ne_nil data.2.1; simp only [a,List.length_append]; omega
    have py := S71.primitive_rotate nr.1 kr
    change Primitive Y at py
    rw [rot] at py
    have h46 (j : ℕ) := ax.cor_4_6 _ data.1 _ (ax.root_rotate _ hc j)
    by_cases nil : G=[]
    · subst G
      simp only [List.append_nil] at py hit
      exact tail_right prim (List.prefix_append _ _) len py (by omega : 4 ≤ τ) le_rfl
        (ax.root_primitive _ hc) h46 fc (by simpa only [w,a,w0,GapMid.pw,List.append_assoc] using hit)
    · exact lemma_7_6_2_list prim (List.prefix_append _ _) len (by omega : 2 ≤ τ) le_rfl nil
        (data.2.2.2.2.resolve_left nil) py h46 fc (by simpa only [w,a,w0,GapMid.pw,List.append_assoc] using hit)

end BurnsideOdd.SpBroad
