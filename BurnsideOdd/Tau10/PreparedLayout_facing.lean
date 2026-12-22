import BurnsideOdd.Tau10.PreparedLayout_shortarms
import BurnsideOdd.Sp12AOMirror
import BurnsideOdd.Sp12AOLeft

namespace BurnsideOdd.PreparedLayout

open RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C RunCls

open L510 Thin Blk Align CanAlt Sp12U Sp12AO

open Sp12X (seg_concat CellCap)

theorem shared_one2 {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 377 ≤ n)
    {X U F d R R' P u S : Wd m} (eq : X=U++F++GapMid.pw d 10)
    (hd : d ∈ (ctxR T).Root)
    (H : (ctxR T).WordHyp 53 (X++R)) (H' : (ctxR T).WordHyp 53 (X++R'))
    (hl : (ctxR T).LongOcc 53 (X++R) P u S) (hu : P.length+u.length ≤ U.length)
    {cm : ℕ} (spell : SpellRef2 (ctxR T) u ((U.drop (P.length+u.length) ++ F) ++ GapMid.pw d 10 ++ R)
      (U.length-(P.length+u.length)) cm)
    (hcm : U.length-(P.length+u.length) + F.length + 10 * d.length ≤ cm) :
    ∃ W J J', SharedEnd ((TState.ofWord (ctxR T) 53 (X++R)).sys (ctxR T))
      ((TState.ofWord (ctxR T) 53 (X++R')).sys (ctxR T)) W J J' P.length := by
  classical
  let C := ctxR T
  have K := ctxR_std T (by decide) (by omega)
  have fl : U.length<X.length := by
    have pos := (K.ax.root_primitive d hd).length_pos
    rw [eq]; simp only [List.length_append,GapMid.length_pw]; omega
  let z := P.length
  have hguard : OccAt C 53 (X++R) z u := ⟨P,S,hl,rfl⟩
  have zm := hguard.mem_labels K.ax H
  have ez : EndIn C 53 (X++R) X z := by
    refine ⟨u,S,?_,lt_of_le_of_lt hu fl⟩
    have e : (X++R).take z=P := by rw [hl.1,List.append_assoc,List.take_left]
    rwa [e]
  obtain ⟨V,A,B,l₁,l₂,inV⟩ := longStarts_split (R':=R') ez
  let W := V++[z]
  have e₁ : (TState.ofWord C 53 (X++R)).labels=W++A := by
    rw [TState.ofWord_labels K.ax H,l₁]; simp [W]
  have e₂ : (TState.ofWord C 53 (X++R')).labels=W++B := by
    rw [TState.ofWord_labels K.ax H',l₂]; simp [W]
  have zW : z ∈ W := by simp [W]
  have bounds (i) (hi : i ∈ W) : i ≤ z ∧ EndIn C 53 (X++R) X i ∧ EndIn C 53 (X++R') X i := by
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨lt,a,b⟩ := inV _ hi; exact ⟨lt.le,a,b⟩
    · obtain rfl := List.mem_singleton.mp hi; exact ⟨le_rfl,ez,ez.transfer⟩
  have ord₁ := TState.ofWord_sorted K.ax H
  have ord₂ := TState.ofWord_sorted K.ax H'
  have side : SideEqOn ((TState.ofWord C 53 (X++R)).sys C) ((TState.ofWord C 53 (X++R')).sys C) (· ∈ W) := by
    have sim := psim_ofWord K.ax H H'
    have sim' := psim_ofWord K.ax H' H
    have D₁ (i) (hi : i ∈ W) := inX_of_endIn K.ax H (bounds _ hi).2.1
    have D₂ (i) (hi : i ∈ W) := inX_of_endIn K.ax H' (bounds _ hi).2.2
    obtain ⟨P₀,x,k₀,y,S₀,b₀,o⟩ := TState.occ_exists (TState.ofWord_invG K.ax H) zm
    obtain ⟨_,x',k',y',S₁,b',o',eu⟩ := sim.occ z (D₁ _ zW) P₀ x k₀ y S₀ b₀ o
    obtain ⟨pz,long⟩ := TState.ofWord_occ K.ax H o
    obtain ⟨_,long'⟩ := TState.ofWord_occ K.ax H' o'
    have ov : OccAt C 53 (X++R) z (x++k₀++y) := ⟨P₀,S₀,long,pz⟩
    have uu : x++k₀++y = u := ov.unique hguard
    have hle : z+(x++k₀++y).length ≤ U.length := by rw [uu];exact hu
    let endz := z+(x++k₀++y).length
    have endz_eq : endz = P.length+u.length := by simp only [endz, z, uu]
    let N := U.drop endz ++ F
    have rest (J : Wd m) : (X++J).drop endz=(N++[])++GapMid.pw d 10++J := by
      rw [eq]; simp only [List.append_assoc,List.append_nil,N]
      rw [List.drop_append_of_le_length (show endz ≤ U.length from hle)]
    have ss {J S₂ t : Wd m} (hw : X++J=P₀++t++S₂) (et : t=x++k₀++y) :
        S₂=N++(List.replicate C.τ d).flatten++J := by
      have e : (P₀++t).length=endz := by simp [endz,et,pz]
      have := rest J; rw [hw,← e,List.drop_left] at this
      rw [this, List.append_nil]; rfl
    have sb₁ := ss long.1 rfl
    have sb₂ := ss long'.1 eu.symm
    obtain ⟨hM₀,hcr₀,hfc₀,hkc₀⟩ := occAux_data _ _ _ o
    have spell' : SpellRef2 C u (N++(List.replicate C.τ d).flatten++R) (U.length-endz) cm := by
      rw [show N = U.drop (P.length+u.length) ++ F by simp only [N, endz_eq], endz_eq]; exact spell
    have hlim : U.length-endz ≤ N.length := by
      simp only [N,List.length_append,List.length_drop]; omega
    have hcm' : N.length + C.τ * d.length ≤ cm := by
      simp only [N,List.length_append,List.length_drop]; rw [ctxR_τ]; omega
    obtain ⟨Kc,hKc,hKl,ref⟩ := refAt_of_spell2 K.ax spell' hlim hcm' uu.symm hcr₀ (uu ▸ hfc₀) hkc₀
    obtain ⟨hM₁,hcr₁,hfc₁,hkc₁⟩ := occAux_data _ _ _ o'
    obtain ⟨Kc',hKc',hKl',ref'⟩ := refAt_of_spell2 K.ax spell' hlim hcm' (uu.symm.trans eu) hcr₁ ((uu.symm.trans eu) ▸ hfc₁) hkc₁
    have bef {J : Wd m} {tail : List ℕ} (ord : (TState.ofWord C 53 (X++J)).labels.Pairwise (· < ·))
        (l : (TState.ofWord C 53 (X++J)).labels=W++tail) (i) (hi : i∈W) (ne : i≠z) :
        Before i z (TState.ofWord C 53 (X++J)).labels :=
      (before_iff_lt _ ord (l ▸ List.mem_append_left _ hi) (l ▸ List.mem_append_left _ zW)).mpr
        (lt_of_le_of_ne (bounds _ hi).1 ne)
    intro ρ nd sub i hi v₀ b
    constructor
    · exact side_dir_mixed K rfl (TState.ofWord_invG K.ax H) (TState.ofWord_nodup K.ax H)
        (TState.ofWord_invG K.ax H') (TState.ofWord_nodup K.ax H') (TState.ofWord_bounded K.ax H)
        (TState.ofWord_bounded K.ax H') sim D₁ zW (bef ord₁ e₁) o o' hd sb₁ sb₂ hKc hKl ref
        nd sub hi
    · exact side_dir_mixed K rfl (TState.ofWord_invG K.ax H') (TState.ofWord_nodup K.ax H')
        (TState.ofWord_invG K.ax H) (TState.ofWord_nodup K.ax H) (TState.ofWord_bounded K.ax H')
        (TState.ofWord_bounded K.ax H) sim' D₂ zW (bef ord₂ e₂) o' o hd sb₂ sb₁ hKc' hKl' ref'
        nd sub hi
  refine ⟨W,A,B,H.sysAx K.ax,H'.sysAx K.ax,e₁,e₂,side,zW,?_⟩
  cases hs : succOf z W with
  | none => rfl
  | some q =>
    rw [e₁] at ord₁
    have lt := ofWord_succOf_lt _ (List.pairwise_append.mp ord₁).1 hs
    have le := (bounds q (succOf_mem _ hs)).1
    omega

theorem leftSp_edit {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 377 ≤ n) {X : Wd m}
    (H : (ctxR T).WordHyp (5 * 10 + 3) X) {lbl : ℕ} {b : Blk (Fin m × Bool)}
    (hlab : lbl ∈ (ctxR T).canCfgW (5 * 10 + 3) (thr n 10) mSeq (tieCR T X) X)
    (hb : BlkOK (ctxR T) (5 * 10 + 3) X lbl b) {pp : ℕ} (hp : b.p = pp) :
    ∃ P u S, Turned T (tieCR T) X P u S ∧ P.length + u.length ≤ pp ∧ pp ≤ X.length ∧
      (ctxR T).Side (seg X (P.length + u.length) pp) ∧
      S = seg X (P.length + u.length) pp ++ X.drop pp ∧ GuardEdit (ctxR T) X P u S pp := by
  have hC := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨a, P0, x0, k, y, S, b0, P, x, vv, L', D₁, D₂, E₁, E₂, R', h0, ha, hab, hv, hτ, hlt, T2,
    n1, n2, hD, hE, hf, -, -, -, hpR, -, -⟩ := hb
  obtain ⟨tr, -⟩ := GapMid.turned_of_occ T (tieCR T) hC H hlab h0
  have hw := TState.occ_word h0
  rw [TState.ofWord_word] at hw
  have hSX : S <:+ X := ⟨P0 ++ (x0 ++ k ++ y), hw.symm⟩
  have hRd : X.drop pp = R' := by
    rw [← hp, ← hpR]; exact drop_of_suffix (List.IsSuffix.trans (⟨E₂, T2.hR.symm⟩ : R' <:+ S) hSX)
  have hppX : pp ≤ X.length := by rw [← hp, ← hpR]; omega
  have hS : S = E₂ ++ X.drop pp := by rw [hRd]; exact T2.hR
  have hX : X = (P0 ++ (x0 ++ k ++ y)) ++ E₂ ++ X.drop pp := by
    have hw' := hw
    rw [hS] at hw'
    simpa only [List.append_assoc] using hw'
  have hl := congrArg List.length hX
  simp only [List.length_append, List.length_drop] at hl
  have hseg : seg X (P0.length + (x0 ++ k ++ y).length) pp = E₂ := by
    have := GapMid.seg_eq hX
    simp only [List.length_append] at this ⊢
    rw [show P0.length + (x0.length + k.length + y.length) + E₂.length = pp by omega] at this
    exact this
  obtain ⟨-, hb0, hfb, hkc⟩ := occAux_data _ _ _ h0
  have hbd := TState.ofWord_bounded hC H lbl (occAux_mem _ _ _ h0) P0 x0 k y S b0 h0
  have hdrop : (x0 ++ k ++ y).drop x0.length = k ++ y := by
    rw [List.append_assoc, List.drop_left]
  refine ⟨P0, x0 ++ k ++ y, S, tr, by simp only [List.length_append]; omega, hppX,
    by rw [hseg]; exact ⟨E₁, E₂, b.E, T2.triE, Or.inr (Or.inl rfl)⟩, by rw [hseg]; exact hS,
    x0.length, x, a, vv, P, L', D₁, D₂, b.D, b.v, E₁, E₂, b.E, ha, ?_, ?_, ?_, ?_, ?_, hseg.symm⟩
  · rw [hdrop, hab]; simp only [List.length_append]; omega
  · rw [hdrop, ← List.append_assoc]; exact hv
  · exact n1
  · rw [hab]; exact hbd
  · rw [hRd]; exact T2

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

def Facing (X G raw : Wd m) : Prop :=
  ∃ P u S D, Turned T (tieCR T) X P u S ∧ G=P++u++D ∧
    S47.Short (ctxR T) 10 D ∧ SpellRef2 (ctxR T) u S D.length (D.length+raw.length)

theorem left_facing {X L G : Wd m} {pp qq : ℕ} (hn : 377≤n)
    (H : (ctxR T).WordHyp 53 X) (edit : LeftSp T (tieCR T) X L pp qq)
    (pre : G <+: X) (gl : G.length=pp) (live : pp<L.length) (pos : pp<qq)
    (stop : qq≤X.length) : Facing T X G (seg X pp qq) := by
  obtain ⟨lbl,b,mem,ok,cut⟩ := edit live pos
  obtain ⟨P,u,S,tr,bf,_,sd,suf,ed⟩ := leftSp_edit T hn H mem ok cut
  let D := seg X (P.length+u.length) pp
  have dl : D.length=pp-(P.length+u.length) := length_seg X bf (by omega)
  have ss : S=D++X.drop pp := suf
  have st : X=P++u++D++X.drop pp := by
    calc X = P++u++S := tr.1.1
         _ = _ := by rw [ss];simp only [List.append_assoc]
  have gf : P++u++D <+: X := ⟨_,st.symm⟩
  have gg : G=P++u++D := (List.prefix_iff_eq_take.mp pre).trans (by
    rw [show G.length=(P++u++D).length by simp only [List.length_append];omega,←List.prefix_iff_eq_take.mp gf])
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨j,x,a,v,K,K',D₁,D₂,D₃,v',E₁,E₂,E₃,R,ha,bd,cmp,sz,ty,lim⟩ :=
    spell_of_edit ax rfl ed (by omega) (le_of_eq dl.symm)
  refine ⟨P,u,S,D,tr,gg,FinWide.sideBit_short ax (by change 1≤10;decide) le_rfl
    (Or.inr ⟨D,sd,List.infix_refl _⟩),j,x,a,v,K,K',D₁,D₂,D₃,v',E₁,E₂,E₃,R,S,ha,bd,cmp,sz,ty,lim,?_,rfl⟩
  rw [ss,List.length_append,List.length_drop,GapMid.length_seg X pos.le stop];omega

theorem right_facing {X L M G Y : Wd m} {pp qq : ℕ} (hn : 377≤n)
    (H : (ctxR T).WordHyp 53 X) (edit : RightSp T (tieCR T) X L M pp qq)
    (pre : G <+: winv (ctxR T).inv X) (gl : G.length=X.length-qq)
    (live : L.length+M.length<qq) (pos : pp<qq)
    (pass : WindowBranches.Passes (ctxR T) Y) (cell : Y <:+: seg X pp qq) :
    Facing T (winv (ctxR T).inv X) G (winv (ctxR T).inv (seg X pp qq)) := by
  rcases edit with ⟨P,u,S,tr,side,whereP,sp⟩ | empty | early
  rotate_left
  · omega
  · omega
  have before : pp<P.length := by
    by_contra! le
    rcases whereP with le' | ⟨_,_,c,hc,per⟩
    · omega
    · exact pass.2 c hc (S47.frac_sub per (cell.trans (seg_sub X le le_rfl)))
  obtain ⟨after,sdb⟩ := side before
  obtain ⟨e,A,a,v,L',D₁,D₂,D₃,v',E₁,E₂,E₃,R',ep,ha,hv,ty,same⟩ := sp before
  have eqD := same.resolve_right (by omega)
  let inv := (ctxR T).inv
  let D := seg X qq P.length
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have hx := tr.1.1
  have size := congrArg List.length hx
  simp only [List.length_append] at size
  have dl : D.length=P.length-qq := length_seg X after (by omega)
  have tr' : Turned T (tieCR T) (winv inv X) (winv inv S) (winv inv u) (winv inv P) :=
    ⟨longOcc_winv ax tr.1,by rw [winv_length];exact (GapMid.turned_winv T (by decide) (by omega) H tr.1).mp tr.2⟩
  have tail := GapMid.split3 X after (by omega : P.length≤X.length)
  have drop : X.drop P.length=u++S := by conv_lhs => rw [hx,List.append_assoc,List.drop_left]
  rw [drop] at tail
  have gf : winv inv S ++ winv inv u ++ winv inv D <+: winv inv X := ⟨winv inv (X.take qq),by
    conv_rhs => rw [tail]
    simp only [D,winv_append,List.append_assoc]⟩
  have arith (N a b c len cut : ℕ) (sz : N=a+b+c) (cut_le : cut≤a)
      (dlen : len=a-cut) : N-cut=c+b+len := by omega
  have eqSize := arith _ _ _ _ _ _ size after dl
  have gg : G=winv inv S++winv inv u++winv inv D :=
    (List.prefix_iff_eq_take.mp pre).trans (by
      rw [show G.length=(winv inv S++winv inv u++winv inv D).length by simpa only [List.length_append,winv_length,gl] using eqSize,←List.prefix_iff_eq_take.mp gf])
  obtain ⟨_,hM,b,hb,fb,big⟩ := tr.1
  have bl := ax.root_length_eq hb ha fb (RankCtx.IsCompl.fracPower hv) (by rw [ctxR_τ];omega)
  have bound := H.semi' P u S b hx hM hb fb big
  rw [ctxR_S,ctxR_τ] at bound
  refine ⟨_,_,_,_,tr',gg,LayLarge.short_winv T ax (FinWide.sideBit_short ax (by change 1≤10;decide) le_rfl sdb),?_⟩
  apply spell2_of_right ax (ctxR_can_winv T) (ctxR_tri_winv T) hx ha hv ty eqD (by omega) after
  · rw [ctxR_τ,bl];omega
  · rw [ctxR_S,ctxR_τ,bl];omega
  · rw [winv_length,dl]
  · rw [winv_length,winv_length,dl,GapMid.length_seg X pos.le (by omega)];omega

end BurnsideOdd.PreparedLayout
