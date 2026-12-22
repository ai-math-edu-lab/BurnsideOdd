import BurnsideOdd.Tau10.RowConstruction_guards

namespace BurnsideOdd.TenRows.RowConstruction

open RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C RunCls L510 Thin Blk Align CanAlt Sp12U Sp12AO

variable {α : Type*} {C : RankCtx α}

def ExactRef (C : RankCtx α) (u S : List α) (lim cm : ℕ) : Prop :=
  ∃ (j : ℕ) (x₀ a₀ vv L₀ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R Sr : List α), a₀ ∈ C.Root ∧
    (C.τ + 1) * a₀.length ≤ (u.drop j).length ∧ C.IsCompl a₀ (x₀ ++ u.drop j) vv ∧
    (x₀ ++ u.drop j).length + (2 * C.S + C.τ + 1) * a₀.length ≤ C.n * a₀.length ∧
    C.Type2 L₀ Sr vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ R ∧ E₂.length = lim ∧
    cm ≤ Sr.length ∧ Sr.take cm = S.take cm

theorem ExactRef.spell {α : Type*} {C : RankCtx α} {u S : List α} {lim cm : ℕ}
    (sp : ExactRef C u S lim cm) : SpellRef2 C u S lim cm := by
  obtain ⟨j,x,a,v,L,L',D₁,D₂,D₃,v',E₁,E₂,E₃,R,Sr,ha,hl,hv,big,T,e,sz,same⟩ := sp
  exact ⟨j,x,a,v,L,L',D₁,D₂,D₃,v',E₁,E₂,E₃,R,Sr,ha,hl,hv,big,T,e.le,sz,same⟩

private theorem exact_of_right (hC : C.Axioms)
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    {X P u S A a vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α} {e qq lim cm : ℕ}
    (hX : X = P ++ u ++ S) (ha : a ∈ C.Root) (hv : C.IsCompl a u vv)
    (T : C.Type2 (A ++ S71d.seg X e P.length) S vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hD : D₁ = S71d.seg X qq P.length) (he : e ≤ P.length) (hqq : qq ≤ P.length)
    (hk : (C.τ + 1) * a.length ≤ u.length)
    (hbd : u.length + (2 * C.S + C.τ + 1) * a.length ≤ C.n * a.length)
    (hlim : P.length - qq = lim) (hcm : cm ≤ P.length - e) :
    ExactRef C (winv C.inv u) (winv C.inv P) lim cm := by
  have hal := (hC.root_primitive a ha).length_pos
  obtain ⟨w₀, -, hwv⟩ := RankCtx.IsCompl.rotate_pow hv hal
  have T' := RankCtx.Type2.winv' hcan htri T
  have hPX : P.length ≤ X.length := by rw [hX]; simp only [List.length_append]; omega
  have hsegP : S71d.seg X e P.length = P.drop e := by
    unfold S71d.seg
    rw [hX, List.append_assoc, List.take_left' rfl]
  have hPs : P = P.take e ++ S71d.seg X e P.length := by rw [hsegP, List.take_append_drop]
  have hl : (winv C.inv (S71d.seg X e P.length)).length = P.length - e := by
    rw [winv_length, S71d.length_seg X hPX]
  refine ⟨0, [], winv C.inv (a.rotate u.length), winv C.inv vv, winv C.inv S, winv C.inv R',
    winv C.inv E₂, winv C.inv E₁, winv C.inv E₃, winv C.inv v', winv C.inv D₂, winv C.inv D₁,
    winv C.inv D₃, winv C.inv L', winv C.inv (A ++ S71d.seg X e P.length),
    hC.root_inv _ (hC.root_rotate a ha _), ?_, ⟨vv, by simpa using hwv, rfl⟩, ?_, T', ?_, ?_, ?_⟩
  · simp only [List.drop_zero, winv_length, List.length_rotate]; exact hk
  · simp only [List.drop_zero, List.nil_append, winv_length, List.length_rotate]; exact hbd
  · rw [winv_length, hD, S71d.length_seg X hPX]; omega
  · rw [winv_append, List.length_append, hl]; omega
  · conv_rhs => rw [hPs]
    rw [winv_append, winv_append, List.take_append_of_le_length (by omega),
      List.take_append_of_le_length (by omega)]

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

def ExactFacing (X G raw : Wd m) : Prop :=
  ∃ P u S D, Turned T (tieCR T) X P u S ∧ G=P++u++D ∧
    S47.Short (ctxR T) 10 D ∧ ExactRef (ctxR T) u S D.length (D.length+raw.length)

theorem exact_left {X L G : Wd m} {pp qq : ℕ} (hn : 377≤n)
    (H : (ctxR T).WordHyp 53 X) (edit : LeftSp T (tieCR T) X L pp qq)
    (pre : G <+: X) (gl : G.length=pp) (live : pp<L.length) (pos : pp<qq)
    (stop : qq≤X.length) : ExactFacing T X G (seg X pp qq) := by
  obtain ⟨lbl,b,mem,ok,cut⟩ := edit live pos
  obtain ⟨P,u,S,tr,bf,_,sd,suf,ed⟩ := PreparedLayout.leftSp_edit T hn H mem ok cut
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
  obtain ⟨j,x,b,v,K,K',D₁,D₂,D₃,v',E₁,E₂,E₃,hb,bd,cmp,xl,cap,ty,eqD⟩ := ed
  have bp := (ax.root_primitive _ hb).length_pos
  have short : (x++u.drop j).length+31*b.length ≤ n*b.length := by
    simp only [List.length_append,List.length_drop,ctxR_S,ctxR_τ,ctxR_n] at bd xl cap ⊢
    omega
  refine ⟨P,u,S,D,tr,gg,S47.side_short ax sd,j,x,b,v,K,K',D₁,D₂,D₃,v',E₁,E₂,E₃,X.drop pp,S,hb,bd,cmp,short,ty,?_,?_,rfl⟩
  · rw [eqD]
  · rw [ss,List.length_append,List.length_drop,GapMid.length_seg X pos.le stop]; omega

theorem exact_right {X L M G : Wd m} {pp qq : ℕ} (hn : 377≤n)
    (H : (ctxR T).WordHyp 53 X) (edit : RightSp T (tieCR T) X L M pp qq)
    (pre : G <+: winv (ctxR T).inv X) (gl : G.length=X.length-qq)
    (live : L.length+M.length<qq) (pos : pp<qq)
    (non : ¬(ctxR T).IsFrac (seg X pp qq)) :
    ExactFacing T (winv (ctxR T).inv X) G (winv (ctxR T).inv (seg X pp qq)) := by
  rcases edit with ⟨P,u,S,tr,side,whereP,sp⟩ | empty | early
  rotate_left
  · omega
  · omega
  have before : pp<P.length := by
    by_contra! le
    rcases whereP with le' | ⟨_,_,c,hc,per⟩
    · omega
    · exact non ⟨c,hc,S47.frac_sub per (seg_sub X le le_rfl)⟩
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
  apply exact_of_right ax (ctxR_can_winv T) (ctxR_tri_winv T) hx ha hv ty eqD (by omega) after
  · rw [ctxR_τ,bl];omega
  · rw [ctxR_S,ctxR_τ,bl];omega
  · rw [winv_length,dl]
  · rw [winv_length,winv_length,dl,GapMid.length_seg X pos.le (by omega)];omega

end BurnsideOdd.TenRows.RowConstruction
