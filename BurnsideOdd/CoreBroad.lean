import BurnsideOdd.SpBroaderB
import BurnsideOdd.RightXD

namespace BurnsideOdd.CoreBroad

open RankCtx RankR Ind S71 S71b S71c L510 GapMid L718 RunCls Loc4 Inert

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem no_earlier {V Z P u S E : Wd m} {x e kr : ℕ}
    (ax : (ctxR T).Axioms) (nr : NonRoot T V) (ht : Tight T V)
    (occ : (ctxR T).LongOcc (5*τ+3) Z P u S)
    (side : SideBit T E) (old : S71d.seg Z e P.length = E)
    (period : FracPower (V.rotate kr) (S71d.seg Z x e))
    {i : ℕ} {v : Wd m} (vi : OccAt (ctxR T) (5*τ+3) Z i v)
    (xi : x ≤ i) (endv : i+v.length < P.length+u.length) : False := by
  obtain ⟨c,hc,fc,big⟩ := vi.root
  have hi := vi.end_le
  have pocc : OccAt (ctxR T) (5*τ+3) Z P.length u := ⟨_,_,occ,rfl⟩
  have vi' := vi
  obtain ⟨Q,R,vq,hq⟩ := vi
  rcases Nat.lt_or_ge i P.length with ip | pi
  swap
  · have := end_mono occ vq (by omega)
    omega
  obtain ⟨a,ha,fa,_⟩ := pocc.root
  have ov := vi'.overlap ax pocc ip hc fc ha fa
  have lim := Nat.mul_le_mul_left (τ+1) (Nat.min_le_left c.length a.length)
  rw [ctxR_τ] at ov
  have eq := S71d.seg_eq (L := Z) vq.1 hq.symm (by rw [hq] : i+v.length = Q.length+v.length)
  have head : (S71d.seg Z i (min e (i+v.length))).length < (τ+2)*c.length := by
    by_contra! large
    exact not_tight_of_frac T ax nr.1 (fun h => nr.2.2.2 ((mem_root T).1 h)) kr hc
      (S71.fracPower_infix period (S71d.seg_sub Z xi (Nat.min_le_left _ _)))
      (S71.fracPower_infix fc (by
        have h := S71d.seg_sub Z (le_refl i) (Nat.min_le_right e (i+v.length))
        rwa [eq] at h))
      large ht
  have mid : (S71d.seg Z (max i e) (min P.length (i+v.length))).length ≤ τ*c.length := by
    have sub : S71d.seg Z (max i e) (min P.length (i+v.length)) <:+: E :=
      old ▸ S71d.seg_sub Z (Nat.le_max_right _ _) (Nat.min_le_left _ _)
    have fr : FracPower c (S71d.seg Z (max i e) (min P.length (i+v.length))) :=
      S71.fracPower_infix fc (by
        have h := S71d.seg_sub Z (Nat.le_max_left i e) (Nat.min_le_right P.length (i+v.length))
        rwa [eq] at h)
    rcases side with rfl | ⟨D,hD,hED⟩
    · have := sub.length_le
      simp only [List.length_nil] at this
      omega
    · have := CanAlt.frac_in_side ax hD hc fr (sub.trans hED)
      rw [ctxR_S] at this
      omega
  rw [S71d.length_seg _ ((Nat.min_le_right _ _).trans hi)] at head mid
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at ov lim big head
  omega

private theorem cBroad_prefix_block {α : Type*} {C : RankCtx α} {Y w G a Pre : List α}
    (hs : C.S ≤ C.τ) (D : PatD C Y w G a) {e : ℕ} (he : e ≤ Pre.length) :
    ∃ N M d Z : List α, d ∈ C.Root ∧ C.Sep N ∧ ∀ R : List α,
      ((Pre ++ Pat Y w 3) ++ R).drop e =
        (N ++ M) ++ (List.replicate C.τ d).flatten ++ (Z ++ R) := by
  obtain ⟨s,t,h⟩ := D.pow
  let pow := (List.replicate C.τ a).flatten
  have sep : C.Sep pow := ⟨pow,a,D.root,⟨C.τ,List.infix_refl _⟩,List.infix_refl _,
    by simpa [pow,length_flatten_replicate] using Nat.mul_le_mul_right a.length hs⟩
  refine ⟨(Pre.drop e ++ s) ++ pow, t ++ G ++ s, a, t ++ G ++ Y ++ w,
    D.root,sep_mono sep (List.suffix_append _ _).isInfix,?_⟩
  intro R
  rw [List.append_assoc,List.drop_append_of_le_length he]
  simp only [Pat,GapMid.pw,List.replicate_succ,List.replicate_zero,List.flatten_cons,
    List.flatten_nil,List.append_nil,List.append_assoc]
  simp only [D.eq,← h,List.append_assoc,pow]

open private decision_of_isolated_successor from BurnsideOdd.RightXC in
theorem compare_fourBroad (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n)
    {Y w G a Pre P u F R R' : Wd m} (D : PatD (ctxR T) Y w G a)
    (frame : P ++ u ++ F = Pre ++ Pat Y w 3) (before : P.length+u.length ≤ Pre.length)
    (H : (ctxR T).WordHyp (5*τ+3) ((P++u++F)++R))
    (H' : (ctxR T).WordHyp (5*τ+3) ((P++u++F)++R'))
    (hu : (ctxR T).LongOcc (5*τ+3) ((P++u++F)++R) P u (F++R))
    (no : ∀ i v, OccAt (ctxR T) (5*τ+3) ((P++u++F)++R) i v →
      P.length < i → i+v.length < (P++u++F).length → False) :
    P.length ∈ (ctxR T).canCfgW (5*τ+3) (thr n τ) mSeq (tieCR T ((P++u++F)++R)) ((P++u++F)++R) ↔
    P.length ∈ (ctxR T).canCfgW (5*τ+3) (thr n τ) mSeq (tieCR T ((P++u++F)++R')) ((P++u++F)++R') := by
  let := fbOrd m
  let C := ctxR T
  let θ := 5*τ+3
  let Q := P++u++F
  have K := ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have hs : C.S ≤ C.τ := by rw [ctxR_S,ctxR_τ]
  have wle := D.w_le
  have t := D.t_le
  have pos := D.ypos
  have len : Q.length = Pre.length + (3*Y.length+w.length) := by
    change (P++u++F).length = _; rw [frame,List.length_append,length_pat]
  have occ (J : Wd m) : C.LongOcc θ (Q++J) P u (F++J) := by
    obtain ⟨S',ho⟩ := L519.longOcc_common_prefix (R' := J) hu (by change _ < Q.length; omega)
    have eq : S' = F++J := List.append_cancel_left (as := P++u)
      (by simpa only [List.append_assoc,Q] using ho.1.symm)
    exact eq ▸ ho
  have iso (J : Wd m) (HJ : C.WordHyp θ (Q++J)) {f : ℕ}
      (sf : succOf P.length (TState.ofWord C θ (Q++J)).labels = some f) :
      ¬ (TState.ofWord C θ (Q++J)).EssNonIso C P.length f := by
    obtain ⟨z,hz⟩ := OccAt.of_label K.ax HJ (succOf_mem _ sf)
    have lt := ofWord_succOf_lt _ (TState.ofWord_sorted K.ax HJ) sf
    have reaches : Q.length ≤ f+z.length := by
      by_contra! early
      exact no _ _ (occAt_back (R := R) hz early) lt early
    have fro : Q++J = Pre ++ Pat Y w 3 ++ J := by rw [← frame]
    have fx : Pre.length < f := by
      by_contra! le
      have := occ_leftK K.ax D (by decide : 1 ≤ 3) fro hz le
      omega
    have far := occ_rightK K.ax D fro hz fx.le (len ▸ reaches)
    let mid := Pre.length+Y.length
    let p := P.length+u.length
    have fend := hz.end_le
    have s1 := sep_win hs D (i := 0) (by decide : 0 ≤ 3) fro
      (by simpa [p] using before : p ≤ _) (by dsimp [mid]; omega : _ ≤ mid) (by dsimp [mid]; omega)
    have s2 := sep_win hs D (i := 1) (by decide : 1 ≤ 3) fro (lo := mid) (by dsimp [mid]; omega)
      (by omega : _ ≤ f) (by omega)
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
    exact iso R H (succOf_of_infix hc.common.consecutive (TState.ofWord_nodup K.ax H) start h1)
      (hc.common.c1 _ _ start h1)
  obtain ⟨top,_,_⟩ := thr_ok (by omega : 4 ≤ τ) (by omega : 32*τ+14 ≤ n)
  have eqJ (J : Wd m) : P++u++(F++J) = Q++J := (List.append_assoc ..).symm
  change P.length ∈ C.canCfgW θ _ _ (C.tieC θ _ _ (Q++R)) (Q++R) ↔
    P.length ∈ C.canCfgW θ _ _ (C.tieC θ _ _ (Q++R')) (Q++R')
  have len' : (P++u++F).length = Pre.length + (3*Y.length+w.length) := len
  rw [← eqJ R,← eqJ R']
  apply decision_of_isolated_successor (L := []) (M := P) K hs
    (x := P.length) (E := P.length+u.length+1)
    (by rw [ctxR_n,ctxR_S,ctxR_τ]; exact top)
    (by simpa only [List.nil_append,eqJ] using H) (by simpa only [List.nil_append,eqJ] using H')
    (by simpa only [List.nil_append,eqJ] using hu) (by simpa only [List.nil_append,eqJ] using occ R')
  all_goals simp only [List.nil_append,eqJ]
  · intro _ _ _ hc h0; exact (impossible hc h0).elim
  · intro _ _ _ hc h0; exact (impossible hc h0).elim
  · intro f sf _; exact iso R' H' sf
  · omega
  · omega
  · omega
  · intro J b v hv le
    obtain ⟨U,S,hv,hb⟩ := hv
    have := end_mono hv (occ J) (by omega)
    omega
  · intro e he; rw [frame]; exact cBroad_prefix_block hs D (by omega)
  · exact no

theorem exclude_four_right (dec : Wd m → Wd m → Dec10 m) (hT : T.toTower.RelSpecUpTo k)
    (hodd : n%2=1) (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {d : ℕ} (hd : 7*τ+4 ≤ d)
    {B Z R V a₀ a₁ G P u S E : Wd m} {kr x e : ℕ}
    (can : B ∈ (rankData T (tieCR T) dec).Can) (rz : R <:+ Z) (rb : R <:+ B)
    (scan : Z ∈ S47.SCan (ctxR T) ((n : ℚ)-d))
    (nr : NonRoot T V) (ht : Tight T V) (data : R78Data T V a₀ a₁ G kr τ)
    (turn : Turned T (tieCR T) Z P u S) (side : SideBit T E)
    (old : S71d.seg Z e P.length = E) (eP : e ≤ P.length)
    (inside : Z.length ≤ x + R.length)
    (xe : x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length ≤ e)
    (spell : S71d.seg Z x (x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length) =
      Pat (V.rotate kr) (w0 a₀ a₁ τ) 3)
    (period : FracPower (V.rotate kr) (S71d.seg Z x e)) : False := by
  let := fbOrd m
  have K := ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have ax := K.ax
  let D := Loc4.patD_rotV T ax nr data
  let Y := V.rotate kr
  let w := w0 a₀ a₁ τ
  let Pt := Pat Y w 3
  let Pt' := Pat (winv (ctxR T).inv (G ++ w)) (winv (ctxR T).inv w) 3
  have Di := Loc4.patD_inv T ax D
  have eqY : Y = w ++ G := D.eq
  have lenZ : Z.length = P.length + u.length + S.length := by
    have := congrArg List.length turn.1.1; simpa only [List.length_append] using this
  have ypos : 0 < Y.length := D.ypos
  have hPt : Pt.length = 3*Y.length + w.length := length_pat Y w 3
  change x + Pt.length ≤ e at xe
  change S71d.seg Z x (x+Pt.length) = Pt at spell
  have full := eq_of_seg spell (by omega)
  let X₀ := Z.take x
  let F₀ := S71d.seg Z (x+Pt.length) P.length
  have hX₀ : X₀.length = x := by simp only [X₀, List.length_take]; omega
  have dropP : Z.drop P.length = u ++ S := by
    rw [turn.1.1, List.append_assoc, List.drop_left]
  have e1 : Z.drop (x+Pt.length) = F₀ ++ Z.drop P.length := by
    conv_lhs => rw [← List.take_append_drop P.length Z]
    rw [List.drop_append_of_le_length (by rw [List.length_take]; omega)]
    rfl
  have split : Z = X₀ ++ Pt ++ F₀ ++ (u ++ S) := by
    calc Z = Z.take x ++ Pt ++ Z.drop (x+Pt.length) := full
    _ = _ := by rw [e1, dropP]; simp only [X₀, List.append_assoc]
  have hP : P = X₀ ++ Pt ++ F₀ := by
    apply List.append_cancel_right (bs := u ++ S)
    calc P ++ (u ++ S) = P ++ u ++ S := (List.append_assoc ..).symm
    _ = Z := turn.1.1.symm
    _ = _ := split
  have hQ : Z.drop x = Pt ++ F₀ ++ (u ++ S) := by
    conv_lhs => rw [split]
    rw [List.append_assoc, List.append_assoc, List.drop_left' hX₀, ← List.append_assoc]
  obtain ⟨R₀,hR₀⟩ := rz
  have hR₀l : R₀.length + R.length = Z.length := by
    have := congrArg List.length hR₀; simpa only [List.length_append] using this
  have qsuf : Z.drop x <:+ R := by
    have e2 : Z.drop x = R.drop (x - R₀.length) := by
      rw [← hR₀, List.drop_append, List.drop_eq_nil_of_le (by omega),
        List.nil_append]
    rw [e2]; exact List.drop_suffix _ _
  obtain ⟨B₀,hB₀⟩ := qsuf.trans rb
  have hPt' : winv (ctxR T).inv Pt = Pt' := by
    have h1 := Loc4.winv_pat (ctxR T).inv ax.inv_inv w G 3
    change winv (ctxR T).inv (Pat Y w 3) = _
    rw [eqY, ← h1, winv_winv ax.inv_inv]
  have winvZ : winv (ctxR T).inv Z =
      (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ (winv (ctxR T).inv F₀ ++ Pt')) ++
        winv (ctxR T).inv X₀ := by
    conv_lhs => rw [split]
    simp only [winv_append, hPt', List.append_assoc]
  have winvB : winv (ctxR T).inv B =
      (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ (winv (ctxR T).inv F₀ ++ Pt')) ++
        winv (ctxR T).inv B₀ := by
    rw [← hB₀, hQ]
    simp only [winv_append, hPt', List.append_assoc]
  have hκ : ((n : ℚ)-d)+((7*τ+4 : ℕ) : ℚ) ≤ n := by
    have : ((7*τ+4 : ℕ) : ℚ) ≤ d := by exact_mod_cast hd
    linarith
  have HZ := GapMid.wordHyp_Z T hτ hκ scan
  obtain ⟨HB,fix⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T dec hT hodd hτ hn can
  have HZi := L510.wordHyp_winv ax (ctxR_can_winv T) HZ
  have HBi := L510.wordHyp_winv ax (ctxR_can_winv T) HB
  rw [winvZ] at HZi
  rw [winvB] at HBi
  have hu : (ctxR T).LongOcc (5*τ+3)
      ((winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ (winv (ctxR T).inv F₀ ++ Pt')) ++
        winv (ctxR T).inv X₀)
      (winv (ctxR T).inv S) (winv (ctxR T).inv u)
      ((winv (ctxR T).inv F₀ ++ Pt') ++ winv (ctxR T).inv X₀) := by
    have h := RankR.longOcc_winv ax turn.1
    rw [winvZ] at h
    have ep : winv (ctxR T).inv P = (winv (ctxR T).inv F₀ ++ Pt') ++ winv (ctxR T).inv X₀ := by
      rw [hP, winv_append, winv_append, hPt', List.append_assoc]
    rw [ep] at h
    exact h
  have key := compare_fourBroad T hτ hn Di
    (Pre := winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F₀)
    (by simp only [List.append_assoc]; rfl) (by simp only [List.length_append]; omega)
    HZi HBi hu (by
      intro i v hv hlo hhi
      have hve := hv.end_le
      rw [← winvZ] at hv hve
      have h0 := occAt_of_winv ax hv
      have lPt' : Pt'.length = Pt.length := by rw [← hPt', winv_length]
      have lF : F₀.length = P.length - (x+Pt.length) := S71d.length_seg Z (by omega)
      have lwZ : (winv (ctxR T).inv Z).length = Z.length := winv_length _ _
      rw [lwZ] at hve
      simp only [List.length_append, winv_length, lPt', lF] at hlo hhi
      apply no_earlier T ax nr ht turn.1 side old period h0
      · omega
      · rw [winv_length]; omega)
  have h2n : 2 ≤ (ctxR T).n := by rw [ctxR_n]; omega
  have m₁ := Thin.canCfgW_winv (lam := thr n τ) (m := mSeq) K (ctxR_can_winv T)
    (ctxR_tri_winv T) h2n HZ turn.1
  have hlZ : (ctxR T).LongOcc (5*τ+3) (X₀ ++ Z.drop x) P u S := by
    rw [List.take_append_drop]; exact turn.1
  obtain ⟨PB,hPB,_⟩ := L510.longOcc_common_suffix (L' := B₀) ax hlZ (by rw [hX₀]; omega)
  rw [hB₀] at hPB
  have m₂ := Thin.canCfgW_winv (lam := thr n τ) (m := mSeq) K (ctxR_can_winv T)
    (ctxR_tri_winv T) h2n HB hPB
  rw [winvZ] at m₁
  rw [winvB] at m₂
  have h1 := m₁.mp turn.2
  rw [← winv_length (ctxR T).inv S] at h1
  have h2 := key.mp h1
  rw [winv_length] at h2
  have h3 := m₂.mpr h2
  change PB.length ∈ (ctxR T).canCfgW (5*τ+3) (thr n τ) mSeq (tieCR T B) B at h3
  rw [fix] at h3
  exact List.not_mem_nil h3

end BurnsideOdd.CoreBroad
