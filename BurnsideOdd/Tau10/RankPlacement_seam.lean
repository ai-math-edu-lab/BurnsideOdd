import BurnsideOdd.Tau10.RankPlacement_blocker

namespace BurnsideOdd.RankPlacement

open RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C RunCls Sp12X Sp12Y S47h

variable {m n : ℕ} {s : Final5.Stage3 m n 10 1}

def Supported (s : Final5.Stage3 m n 10 1) (V L F : Wd m) : Prop :=
  P719a.Lr F ∨ ∃ b ∈ (ctxR s.val).Root, FracPower b F ∧
    (V.length<F.length → F.length<11*b.length → BlockedFactor s L)

private theorem joined_left {P L : Wd m} {c d : Fin m × Bool} {j k : ℕ}
    (eq : P=L++List.replicate j c) :
    ∃ B D loss, P=B++loss ∧ P719a.Lr loss ∧ P719a.Lr D ∧ L++signedJoin n c j d k=B++D := by
  by_cases e : c=d
  · exact ⟨L,_,_,eq,P719a.lr_rep _ _,by rw [signedJoin,if_pos e]; split <;> exact P719a.lr_rep _ _,rfl⟩
  · exact ⟨P,_,[],by simp,P719a.lr_nil,P719a.lr_rep k d,by rw [signedJoin,if_neg e,eq,List.append_assoc]⟩

private theorem joined_right {P R : Wd m} {c d : Fin m × Bool} {j k : ℕ}
    (eq : P=List.replicate k d++R) :
    ∃ B D, B <:+ P ∧ P719a.Lr D ∧ signedJoin n c j d k++R=D++B := by
  by_cases e : c=d
  · exact ⟨R,_,⟨_,eq.symm⟩,by rw [signedJoin,if_pos e];split <;> exact P719a.lr_rep _ _,rfl⟩
  · exact ⟨P,_,List.suffix_refl _,P719a.lr_rep j c,by rw [signedJoin,if_neg e,eq,List.append_assoc]⟩

theorem seam (odd : n%2=1) (hn : 377≤n) (w : WindowBranches.Window s) (g : WindowBranches.ProductCuts w) :
    ∃ L D F E R : Wd m, g.X=L++(D++F++E)++R ∧ L <+: w.left ∧ R <:+ w.right ∧
      P719a.Lr D ∧ Supported s w.V L F ∧ P719a.Lr E := by
  by_cases prep : w.prepared
  swap
  · obtain ⟨A,B,ha,hb,_,sel,_⟩ := g.win.1.2.1
    have i2 := Final.comp_ih2 s.val (s.val.dec 1) (by decide) (by omega)
    have thin := s.property.2.1.2 rfl A B (i2 ha) (i2 hb)
    rw [sel] at thin
    obtain ⟨fw,_⟩ := g.win.1.2.2.2.1
    obtain ⟨eq,_,_,anc⟩ := fw.2.2.2.2.2.1
    rcases anc with ⟨_,l,mid,r⟩ | ⟨impossible,_⟩
    · exact ⟨w.left,w.side,[],[],w.right,by simpa [l,mid,r] using eq,List.prefix_refl _,
        List.suffix_refl _,thin.2.2,Or.inl P719a.lr_nil,P719a.lr_nil⟩
    · exact (prep impossible).elim
  obtain ⟨A,B,P,x,t,W,S,y,u,a,v,Y,Q,can,_,_,_,_,subA,_,_,turn,left,right,_,_,ha,fw,_,eqW,qshort,_,_,yl,_⟩ :=
    g.win.2.2.2 prep
  have ax := (RankR.hyps s.val (by omega) (by decide) (by omega)).1
  have ap := S47.root_pos ax ha
  have xp : x <+: W := by rw [eqW];exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  have pl : P <+: w.left := by rw [left];exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  have sr : S <:+ w.right := by rw [right];exact List.suffix_append _ _
  have forBlock {L loss : Wd m} (e : P=L++loss) (lr : P719a.Lr loss)
      (long : n*a.length < W.length+13*a.length) : BlockedFactor s L := by
    have subQ : Q <:+: W := ⟨x,y,eqW.symm⟩
    have qs := qshort a ha Q (List.infix_refl _) (S47.frac_sub fw subQ)
    change Q.length < 40*a.length at qs
    have ww := congrArg List.length eqW
    simp only [List.length_append] at ww
    have xl : 11*a.length≤x.length := by
      have e1 : (n:ℚ)*a.length < W.length+13*(a.length:ℚ) := by exact_mod_cast long
      have e2 : (Q.length:ℚ) < 40*a.length := by exact_mod_cast qs
      have e3 : (W.length:ℚ)=x.length+Q.length+y.length := by exact_mod_cast ww
      have e4 : (377:ℚ)≤n := by exact_mod_cast hn
      change (y.length:ℚ) ≤ ((n:ℚ)/2+3*10+1)*a.length at yl
      have addpos := mul_le_mul_of_nonneg_right e4 (Nat.cast_nonneg a.length)
      exact_mod_cast (show (11:ℚ)*a.length ≤ x.length by nlinarith)
    obtain ⟨t',eA⟩ := subA
    have word : A=P++x++(t++t') := by rw [←eA,left];simp only [List.append_assoc]
    refine ⟨A,can,(show L <+: P from ⟨loss,e.symm⟩).trans (pl.trans ⟨t',eA⟩),?_⟩
    intro i v c iL occ hc fc
    exact blocked_end hn word turn.max ha fw xp xl e lr iL occ hc fc
  have normal : Low.NF n (P++W++S) :=
    (Rank2.mem_Can_ctxR1 s.val (s.property.2.2 rfl) odd (by omega)).1 (turn.hA ▸ turn.can)
  have np := normal.infix (show P <:+: P++W++S from
    (List.prefix_append P W).isInfix.trans List.infix_append_left)
  have ns := normal.infix (show S <:+: P++W++S from List.infix_append_right)
  have generic {b : Wd m} (hb : b∈(ctxR s.val).Root) (fb : FracPower b v) (nv : Low.NF n v)
      (small : v.length < 10 ∨ P719a.Lr v) :
      ∃ L D F E R : Wd m, g.X=L++(D++F++E)++R ∧ L <+: w.left ∧ R <:+ w.right ∧
        P719a.Lr D ∧ Supported s w.V L F ∧ P719a.Lr E := by
    obtain ⟨L,D,F,E,R,eq,hL,hR,d,ff,e⟩ := Letter6.can1_three' s.val s.property.1 (s.property.2.2 rfl)
      odd (by omega) np nv ns
    have axeq := turn.hB.trans (Rank2.can_ctxR1 s.val (s.property.2.2 rfl) _)
    refine ⟨L,D,F,E,R,by simpa only [List.append_assoc] using axeq.trans eq,hL.trans pl,hR.trans sr,d,?_,e⟩
    rcases ff with lr | sub
    · exact Or.inl lr
    rcases small with short | lr
    · refine Or.inr ⟨b,hb,S47.frac_sub fb sub,?_⟩
      intro contradiction
      have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
      have len := pat.pow.length_le
      have mark := pat.w_le
      rw [length_flatten_replicate] at len
      rw [List.length_rotate] at mark
      have pos := S47.root_pos ax w.pre.2.2.1.1
      have := sub.length_le
      change 10*(w.a₀++w.a₁).length ≤ _ at len
      omega
    · exact Or.inl (P719a.lr_infix lr sub)
  rcases turn.compl with cv | ex
  · have nv := Rank2.compl_nf s.val s.property.1 odd (by omega) (by omega) (by decide) ha cv
    have bv := ax.root_inv a ha
    let b := winv (ctxR s.val).inv a
    have bl : b.length=a.length := winv_length _ _
    have fb : FracPower b v := ⟨n,(show v <+: (List.replicate n b).flatten from ⟨_,cv.append_winv⟩).isInfix⟩
    by_cases room : 10≤v.length
    swap
    · exact generic bv fb nv (Or.inl (by omega))
    have total := cv.length
    change W.length+v.length=n*a.length at total
    obtain ⟨L₀,F,R₀,c,c₁,d₁,d,j,k,h,j',hp,hv,hs,_,_,_,_,kf,hf,out,_⟩ :=
      signed_turn10 s odd hn ha normal turn.max cv (by omega) room
    obtain ⟨L,D,loss,lp,lr,ld,lout⟩ := joined_left (n:=n) (k:=k) (d:=c₁) hp
    obtain ⟨R,E,rs,er,rout⟩ := joined_right (n:=n) (j:=h) (c:=d₁) hs
    have xword := turn.hB.trans out
    rw [lout] at xword
    have out' : g.X=L++(D++F++E)++R := by
      rw [xword,←List.append_assoc, List.append_assoc (L++D++F),rout];simp only [List.append_assoc]
    refine ⟨L,D,F,E,R,out',(show L <+: P from ⟨_,lp.symm⟩).trans pl,rs.trans sr,ld,
      Or.inr ⟨b,bv,S47.frac_sub fb ⟨_,_,hv.symm⟩,?_⟩,er⟩
    intro _ sh
    rw [bl] at sh
    have vlen := congrArg List.length hv
    simp only [List.length_append,List.length_replicate] at vlen
    exact forBlock lp lr (by omega)
  · have suf : v <:+ W := ⟨_,ex.1.symm⟩
    have vl := suf.length_le
    obtain ⟨N,pv⟩ := ex.2
    obtain ⟨K,pw'⟩ := ex.prefix
    have pref := S44b.prefix_pow_comparable pv pw' vl
    have mid := normal.infix (show W <:+: P++W++S from ⟨_,_,rfl⟩)
    have nv := mid.infix suf.isInfix
    rcases Rank2.adj_or_rep v nv.1 with ⟨l,r,c,d,ev,diff⟩ | unary
    swap
    · exact generic ha ex.fracPower_v nv (Or.inr unary)
    have h1 : Low.NF n (P++v) := normal.infix ((List.prefix_append_right_inj P).mpr pref |>.trans
      (List.prefix_append _ _)).isInfix
    have h2 : Low.NF n (v++S) := by
      obtain ⟨rem,ea⟩ := suf
      apply normal.infix
      exact ⟨P++rem,[],by rw [←ea];simp only [List.append_nil,List.append_assoc]⟩
    have nf := Low.NF.glue h1 h2 (show [c,d] <:+: v from ⟨l,r,ev.symm⟩) diff
    have exlen := ex.length
    change W.length=n*a.length+v.length at exlen
    have word := turn.hB.trans ((Rank2.can_ctxR1 s.val (s.property.2.2 rfl) _).trans (Rank2.can1_nf odd nf))
    exact ⟨P,[],v,[],S,by simpa using word,pl,sr,P719a.lr_nil,
      Or.inr ⟨a,ha,ex.fracPower_v,fun _ _ => forBlock (loss:=[]) (by simp) P719a.lr_nil (by omega)⟩,
      P719a.lr_nil⟩

end BurnsideOdd.RankPlacement
