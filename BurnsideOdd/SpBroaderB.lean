import BurnsideOdd.Sp718D
import BurnsideOdd.SideQD

namespace BurnsideOdd.SpBroader

open RankCtx RankR Ind S71 S71b S71c L510 GapMid L718 RunCls Loc4 Inert

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

private theorem no_later {V Z P u S E : Wd m} {pp cut kr : ℕ}
    (ax : (ctxR T).Axioms) (nr : NonRoot T V) (ht : Tight T V)
    (occ : (ctxR T).LongOcc (5*τ+3) Z P u S)
    (side : (ctxR T).Side E) (old : S71d.seg Z (P.length+u.length) pp = E)
    (pc : pp ≤ Z.length) (period : FracPower (V.rotate kr) (S71d.seg Z pp cut))
    {i : ℕ} {v : Wd m} (vi : OccAt (ctxR T) (5*τ+3) Z i v)
    (pi : P.length < i) (endv : i+v.length ≤ cut) : False := by
  obtain ⟨c,hc,fc,big⟩ := vi.root
  have hi := vi.end_le
  have pocc : OccAt (ctxR T) (5*τ+3) Z P.length u := ⟨_,_,occ,rfl⟩
  obtain ⟨a,ha,fa,_⟩ := pocc.root
  have ov := pocc.overlap ax vi pi ha fa hc fc
  have lim := Nat.mul_le_mul_left (τ+1) (Nat.min_le_right a.length c.length)
  rw [ctxR_τ] at ov
  obtain ⟨Q,R,vq,hq⟩ := vi
  have eq := S71d.seg_eq (L := Z) vq.1 hq.symm (by rw [hq] : i+v.length = Q.length+v.length)
  have sd := CanAlt.frac_in_side ax side hc
    (S71.fracPower_infix fc (eq ▸ S71d.seg_sub Z (Nat.le_max_left i (P.length+u.length))
      (Nat.min_le_right pp (i+v.length))))
    (old ▸ S71d.seg_sub Z (Nat.le_max_right i (P.length+u.length)) (Nat.min_le_left pp (i+v.length)))
  have tailFrac : FracPower c (S71d.seg Z (max i pp) (i+v.length)) := by
    apply S71.fracPower_infix fc
    conv_rhs => rw [← eq]
    exact S71d.seg_sub Z (Nat.le_max_left i pp) le_rfl
  have tail : (S71d.seg Z (max i pp) (i+v.length)).length < (τ+2)*c.length := by
    by_contra! large
    exact not_tight_of_frac T ax nr.1 (fun h => nr.2.2.2 ((mem_root T).1 h)) kr hc
      (S71.fracPower_infix period (S71d.seg_sub Z (Nat.le_max_right i pp) endv))
      tailFrac large ht
  rw [S71d.length_seg _ ((Nat.min_le_left ..).trans pc),ctxR_S] at sd
  rw [S71d.length_seg _ hi] at tail
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at ov lim big tail
  omega

private theorem prefix_block {α : Type*} {C : RankCtx α} {Y w G a Pre : List α}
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
private theorem compare_four (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n)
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
  · intro e he; rw [frame]; exact prefix_block hs D (by omega)
  · exact no

private theorem exclude_four (dec : Wd m → Wd m → Dec10 m) (hT : T.toTower.RelSpecUpTo k)
    (hodd : n%2=1) (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {d : ℕ} (hd : 7*τ+4 ≤ d)
    {A Z L V a₀ a₁ G P u S E : Wd m} {kr x pp : ℕ}
    (can : A ∈ (rankData T (tieCR T) dec).Can) (lz : L <+: Z) (la : L <+: A)
    (scan : Z ∈ S47.SCan (ctxR T) ((n : ℚ)-d))
    (nr : NonRoot T V) (ht : Tight T V) (data : R78Data T V a₀ a₁ G kr τ)
    (turn : Turned T (tieCR T) Z P u S) (side : (ctxR T).Side E)
    (old : S71d.seg Z (P.length+u.length) pp = E)
    (pu : P.length+u.length ≤ pp) (px : pp ≤ x)
    (inside : x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length ≤ L.length)
    (spell : S71d.seg Z x (x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length) =
      Pat (V.rotate kr) (w0 a₀ a₁ τ) 3)
    (period : FracPower (V.rotate kr)
      (S71d.seg Z pp (x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length))) : False := by
  let D := Loc4.patD_rotV T (ctxR_std T (by omega) (by omega)).ax nr data
  let Y := V.rotate kr
  let w := w0 a₀ a₁ τ
  let e := x+(Pat Y w 3).length
  have lenZ := lz.length_le
  have lenA := la.length_le
  change e ≤ L.length at inside
  have xe : x < e := by dsimp [e]; rw [length_pat]; have := D.ypos; change 0 < Y.length at this; omega
  have Qz : (Z.take e).length = e := by rw [List.length_take]; omega
  have preX : (Z.take x).length = x := by rw [List.length_take]; omega
  have full := eq_of_seg spell (inside.trans lenZ)
  have word : Z.take e = Z.take x ++ Pat Y w 3 := by
    conv_lhs => rw [full]
    apply List.take_left'; rw [List.length_append,preX]
  have za : Z.take e = A.take e := by
    obtain ⟨Rz,eqz⟩ := lz
    obtain ⟨Ra,eqa⟩ := la
    rw [← eqz,← eqa,List.take_append_of_le_length inside,List.take_append_of_le_length inside]
  have pref : P++u <+: Z.take e := List.prefix_of_prefix_length_le ⟨S,turn.1.1.symm⟩
    (List.take_prefix _ _) (by rw [Qz,List.length_append]; omega)
  obtain ⟨F,eqF⟩ := pref
  have ez : (P++u++F) ++ Z.drop e = Z := by rw [eqF,List.take_append_drop]
  have ea : (P++u++F) ++ A.drop e = A := by rw [eqF,za,List.take_append_drop]
  have es : F++Z.drop e = S := List.append_cancel_left (as := P++u)
    (by simpa only [List.append_assoc] using ez.trans turn.1.1)
  have hκ : ((n : ℚ)-d)+((7*τ+4 : ℕ) : ℚ) ≤ n := by
    have : ((7*τ+4 : ℕ) : ℚ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨HA,fix⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T dec hT hodd hτ hn can
  have key := compare_four T hτ hn D (eqF.trans word) (by rw [preX]; omega)
    (ez.symm ▸ GapMid.wordHyp_Z T hτ hκ scan) (ea.symm ▸ HA)
    (by rw [ez,es]; exact turn.1)
    (by
      intro i v vi later ends
      rw [eqF,Qz] at ends
      rw [ez] at vi
      exact no_later T (ctxR_std T (by omega) (by omega)).ax nr ht turn.1 side old
        (by omega) period vi later ends.le)
  rw [ez,ea,fix] at key
  exact List.not_mem_nil (key.mp turn.2)

end BurnsideOdd.SpBroader
