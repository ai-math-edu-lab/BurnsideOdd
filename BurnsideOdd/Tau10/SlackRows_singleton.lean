import BurnsideOdd.Tau10.SlackRows_facing

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls CanAlt Sp12C Sp12D Thin Blk Loc4

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)}

theorem block_singleton (floor : 377≤n) {X d K Z : Wd m} {pp lbl : ℕ} {b : Blk (Fin m × Bool)}
    (H : (ctxR s.val).WordHyp 53 X) (mem : lbl∈(ctxR s.val).canCfgW 53 (thr n 10) mSeq (tieCR s.val X) X)
    (good : BlkOK (ctxR s.val) 53 X lbl b) (cut : b.p=pp) (root : d∈(ctxR s.val).Root)
    (tail : X.drop pp=K++GapMid.pw d 10++Z) (restore : GapMid.pw d 10 <:+: b.E++K) :
    ∃ P u S a v E M B hat V, Turned s.val (tieCR s.val) X P u S ∧
      P.length=lbl ∧ a∈(ctxR s.val).Root ∧ (ctxR s.val).IsCompl a u v ∧
      S=E++X.drop pp ∧ P.length+u.length+E.length=pp ∧
      (ctxR s.val).can (P++v++S)=M++GapMid.pw d 10++Z ∧
      (ctxR s.val).HatOcc P u S B hat V ∧ M++GapMid.pw d 10++Z=B++hat++V ∧
      B.length+hat.length<M.length ∧ (ctxR s.val).Side E := by
  let C := ctxR s.val
  have std := ctxR_std s.val (by decide) (by omega)
  have ax := std.ax
  obtain ⟨a₀,P,x₀,k₀,y,S,b₀,Lr,x,vv,L₀,D₁,D₂,E₁,E₂,R,oc,ha₀,bl,hv₀,_,_,ty,
    near,_,_,_,_,_,_,_,hpR,_,_⟩ := good
  obtain ⟨on,label⟩ := GapMid.turned_of_occ s.val (tieCR s.val) ax H mem oc
  have word := on.1.1
  have rEq : X.drop pp=R := by
    rw [←cut,←hpR]
    exact drop_of_suffix (List.IsSuffix.trans (⟨E₂,ty.hR.symm⟩ : R <:+ S) (⟨_,word.symm⟩ : S <:+ X))
  have sr : S=E₂++X.drop pp := rEq ▸ ty.hR
  have ppX : pp≤X.length := by rw [←cut,←hpR];omega
  have lengths := congrArg List.length word
  rw [sr] at lengths
  simp only [List.length_append,List.length_drop] at lengths
  obtain ⟨hm,hb₀,frac,core⟩ := occAux_data _ _ _ oc
  have hbd := TState.ofWord_bounded ax H _ (occAux_mem _ _ _ oc) _ _ _ _ _ _ oc
  have invg := TState.ofWord_invG ax H
  obtain ⟨_,yp,cl,high⟩ := invg
  obtain ⟨c,coreG⟩ := occAux_coreG ax _ [] _ yp cl high oc
  have old : (P++x₀)++k₀++(y++S)∈C.Can := by
    simpa only [word,List.append_assoc] using H.can
  obtain ⟨P',S',a,v,L,D₁',D₂',D₃',v',E₁',E₂',E₃',R',ep,es,_,_,ha,hv,h1,h2,T,_,_,_,_,_⟩ :=
    ax.turnG std.τS old coreG
  have pEq : P'=P := (List.append_cancel_right ep).symm
  have sEq : S'=S := (List.append_cancel_left es).symm
  rw [pEq,sEq] at T
  let u := x₀++k₀++y
  let Q := E₂++K
  let pow := GapMid.pw d 10
  have suf : S=Q++pow++Z := by rw [sr,tail];simp only [Q,pow,List.append_assoc]
  have hA : P++u++(Q++pow++Z)∈C.Can := suf ▸ word ▸ H.can
  have price : (x++(k₀++y)).length+(2*C.S+C.τ+1)*b₀.length≤C.n*b₀.length := by
    change (x++(k₀++y)).length+31*b₀.length≤n*b₀.length
    simp only [List.length_append,ctxR_τ,ctxR_S,ctxR_n] at hbd near ⊢
    omega
  have ref : C.Type2 Lr (Q++pow++Z) vv L₀ D₁ D₂ b.D b.v E₁ E₂ b.E R := suf ▸ ty
  obtain ⟨K',vm,eq,mix,deep⟩ := Sp12AZ.mixed_spell ax rfl root hA hb₀ frac
    (by simp only [u,List.length_append,ctxR_τ] at core ⊢;omega)
    (by simp only [u,List.length_append,ctxR_S,ctxR_τ,ctxR_n] at hbd ⊢;omega)
    (show u=x₀++(k₀++y) by simp only [u,List.append_assoc])
    (by simp only [List.length_append,ctxR_τ] at core ⊢;omega)
    ha₀ (by simpa only [List.append_assoc] using hv₀) price ref (by simp [Q])
    ha hv (suf ▸ T)
  have same : K'=K := (List.append_cancel_left eq).symm
  subst K'
  have turn : C.Type2 P S v L D₁' D₂' D₃' vm E₁ E₂ b.E (K++pow++Z) := suf ▸ mix
  let M := L++D₃'++vm++b.E++K
  have single : C.can (P++v++S)=M++pow++Z := by rw [turn.hres];simp only [M,List.append_assoc]
  have fvm : C.IsFrac vm := ⟨_,ax.root_inv _ ha,S47.frac_sub
    (show FracPower (winv C.inv a) v from ⟨n,(show v <+: _ from ⟨_,hv.append_winv⟩).isInfix⟩)
    ⟨D₂',E₁,turn.hv.symm⟩⟩
  obtain ⟨B,bx,fy,V,be,fe,mx⟩ := C.exists_maxOcc fvm (L++D₃') (b.E++(K++pow++Z))
  let hat := bx++vm++fy
  have pre : fy <+: b.E++(K++pow++Z) := ⟨V,fe.symm⟩
  have hl : C.HatOcc P u S B hat V := ⟨a,v,L,D₁',D₂',D₃',vm,E₁,E₂,b.E,_,bx,fy,ha,hv,turn,be,fe,rfl,mx⟩
  have stop : fy.length<(b.E++K).length := by
    by_contra! reach
    have cutpow := List.prefix_of_prefix_length_le
      (show b.E++K <+: b.E++(K++pow++Z) from ⟨pow++Z,by simp only [List.append_assoc]⟩) pre reach
    obtain ⟨side,hs,sub⟩ := Blk.prolong_right_side ax ha (word ▸ H.can) hm hv h1 h2 turn deep pre
      (isFrac_infix mx.1 (show vm++fy <:+: hat from ⟨bx,[],by simp [hat,List.append_assoc]⟩))
    exact ax.side_runs _ hs _ root ((restore.trans cutpow.isInfix).trans sub)
  have hb := congrArg List.length be
  simp only [List.length_append] at hb stop
  refine ⟨P,u,S,a,v,E₂,M,B,hat,V,on,?_,ha,hv,sr,?_,single,hl,?_,?_,Blk.side_E₂ ty⟩
  · first | exact label | exact label.symm
  · change P.length+(x₀++k₀++y).length+E₂.length=pp;simp only [List.length_append];omega
  · change (L++D₃'++vm++b.E++K)++pow++Z=B++(bx++vm++fy)++V
    rw [be];simp only [List.append_assoc] at fe ⊢;rw [fe]
  · simp only [hat,M,List.length_append];omega

end BurnsideOdd.TenRows.SlackRows
