import BurnsideOdd.Tau10.ExtendedRealization_anchor
import BurnsideOdd.Tau10.RowConstruction_layout
import BurnsideOdd.Tau10.ExtendedRealization_history

namespace BurnsideOdd.TenRows.ExtendedRealization

open RowConstruction

open WindowBranches RankCtx RankR Ind S71 S71c S71d GapMid RunCls Sp12C Sp12E S47h

private theorem loss_base {m n τ k : ℕ} {T : TowerFull m n τ 0 (k : ℕ∞)}
    {a u P S l e r : Wd m} (h : UnpreparedAndEmpty.ExactPiece4 (setData T (D0 T)) k a u P S l e r) :
    UnpreparedAndEmpty.ExactPiece4 T k a u P S l e r := by
  obtain ⟨ep,d₁,d₂,d₃,e₁,e₂,td,te,left,branch⟩ := h
  rw [(setData_extends T (D0 T)).tri_eq (by omega)] at td te
  exact ⟨ep,d₁,d₂,d₃,e₁,e₂,td,te,left,branch⟩

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

open private first_base from BurnsideOdd.Tau10.RowConstruction_layout in
theorem spell_preparedX (floor : 377 ≤ n) (g : ProductCuts w)
    (chosen : SelectedSeamX s.val w.left w.side w.right g.X g.left g.middle g.right) :
    ∃ (o : Operands w) (p : Spelling m) (flag : Bool), (flag = true → Empty4Loss g o p) ∧ PreparedSpelling g o p flag ∧
      g.X = p.words.flatten ∧ p.near <+: o.A ∧ p.far <:+ o.B := by
  classical
  obtain ⟨A,B,P,x,t,u,S,y,z,a,v,Y,Q,seam,deep,phase,kind⟩ := chosen
  have keep := seam
  obtain ⟨ca,cb,al,as',ar,ap,bs,X,turn,le,re,lp,rs,_⟩ := seam
  let o : Operands w := ⟨A,B,ca,cb,al,as',ar⟩
  let h : PrepInput g o := ⟨P,x,t,u,S,y,z,a,v,Y,Q,keep,deep,phase⟩
  have Psub : P <+: A := ((List.prefix_append P x).trans (List.prefix_append _ t)).trans
    (le ▸ ap : P++x++t <+: A)
  have Ssub : S <:+ B := (List.suffix_append (z++y) S).trans (re ▸ bs : z++y++S <:+ B)
  have anchorL := lp.trans Psub
  have anchorR := rs.trans Ssub
  rcases kind with ⟨l,mid,r,big,_⟩ |
    ⟨d₁,d₂,d₃,rem,e₁,e₂,e₃,T,mid,⟨v₀,Y',first⟩,below⟩ |
    ⟨pre,d,e,ρ,left,mid,_,suf,last,frac,small,piece,rtc,big,fwd,loss⟩
  · let p : Spelling m := ⟨P,[],v,[],[],S⟩
    refine ⟨o,p,false,(by simp),⟨h,Or.inl ⟨rfl,l,r,mid,rfl,?_⟩⟩,?_,Psub,Ssub⟩
    · change (n+10)*a.length ≤ u.length at big
      change n*a.length ≤ u.length
      rw [Nat.add_mul] at big; omega
    · simpa [p,Spelling.words,l,r,mid,List.append_assoc] using X
  · let bare : Spelling m := ⟨g.left,d₃,rem,e₃,[],g.right⟩
    let recut : Spelling m := ⟨g.left ++ P719.lcp d₃ d₁,P719.dM d₃ d₁ d₂,
      P719.dQ d₃ d₁ d₂ ++ rem ++ P719.lcp e₃ e₁,P719.dM e₃ e₁ e₂,[],P719.dQ e₃ e₁ e₂ ++ g.right⟩
    let p := if twoOriginal g then recut else bare
    refine ⟨o,p,false,(by simp),⟨h,Or.inr (Or.inl ⟨d₁,d₂,d₃,rem,e₁,e₂,e₃,v₀,Y',rfl,
      first_base first,T,mid,below,?_⟩)⟩,?_⟩
    · change if twoOriginal g then p=recut else p=bare
      by_cases orig : twoOriginal g <;> simp [p,orig]
    by_cases orig : twoOriginal g
    · have ax := (hyps s.val (by omega) (by decide) (by omega)).1
      have hv : ∃ b ∈ (ctxR s.val).Root, FracPower b v := by
        rcases turn.compl with low | high
        · exact ⟨_,ax.root_inv a turn.root,⟨n,(show v <+: (List.replicate n (winv (ctxR s.val).inv a)).flatten
            from ⟨_,low.append_winv⟩).isInfix⟩⟩
        · exact ⟨_,turn.root,(show FracPower a v from
              let ⟨_,N,pref⟩ := high; ⟨N,pref.isInfix⟩)⟩
      obtain ⟨b,hb,fb⟩ := hv
      rw [T.hv] at fb
      obtain ⟨lostL,lostR,ll,rr,_,_,_,spell⟩ := CLPREP.type2_strip_both'
        (L:=g.left) (R:=g.right) fb (S47.side_short ax ⟨_,_,_,T.triD,Or.inl rfl⟩)
        (S47.side_short ax ⟨_,_,_,T.triE,Or.inr (Or.inl rfl)⟩)
      have l : recut.near <+: P := ⟨lostL,ll.symm.trans T.hL.symm⟩
      have r : recut.far <:+ S := ⟨lostR,rr.symm.trans T.hR.symm⟩
      refine ⟨?_,by simpa [p,orig] using l.trans Psub,by simpa [p,orig] using r.trans Ssub⟩
      calc
        g.X = g.left ++ d₃ ++ rem ++ e₃ ++ g.right := by rw [X,mid]; simp [List.append_assoc]
        _ = p.words.flatten := by simpa [p,orig,recut,Spelling.words,List.append_assoc] using spell
    · exact ⟨by simpa [p,bare,orig,Spelling.words,mid,List.append_assoc] using X,
        by simpa [p,bare,orig] using anchorL,by simpa [p,bare,orig] using anchorR⟩
  · let p : Spelling m := ⟨g.left,d,[],e,ρ,g.right⟩
    let flag := decide (d=[] ∧ ρ=[])
    have kept : flag = true → Empty4Loss g o p := by
      intro yes
      obtain ⟨hd,hr⟩ : d = [] ∧ ρ = [] := by simpa [flag] using yes
      have same : g.middle = e := by simpa only [hd,hr,List.nil_append,List.append_nil] using mid
      refine ⟨h,by simp [p,hd,hr,same],big,?_⟩
      rw [same]
      exact loss_base (loss hr hd)
    refine ⟨o,p,flag,kept,⟨h,Or.inr (Or.inr ⟨pre,d,e,ρ,left,mid,rfl,last,frac,suf,big,small,
      piece,by simp [flag],rtc,?_⟩)⟩,?_,anchorL,anchorR⟩
    · intro ne nd
      obtain ⟨d₂,d₃,v₀,Y',e₁,e₂,K,tail,first,tri,eq,dd,te,red⟩ := fwd ne nd
      exact ⟨d₂,d₃,v₀,Y',e₁,e₂,K,tail,first_base first,tri,eq,dd,te,red⟩
    · simpa [p,Spelling.words,mid,List.append_assoc] using X

theorem layout_existsX (odd : n%2=1) (floor : 377 ≤ n) (given : ProductCuts w) (p : Bool)
    (hp : w.prepared ↔ p=true) :
    ∃ l : Layout w, SelectedNext l.edits ∧
      (if p then ∃ f, (f = true → Empty4Loss l.cuts l.ops l.p) ∧ PreparedSpelling l.cuts l.ops l.p f
                        else UnpreparedSpelling l.cuts l.ops l.p) := by
  cases p with
  | false =>
    obtain ⟨g,_,edits,next⟩ := history_existsX floor given
    obtain ⟨o,p,sp,eq,l,r⟩ := unprepared floor g (by simp at hp; exact hp)
    obtain ⟨copy,side⟩ := copy_cuts g
    exact ⟨⟨g,o,edits,p,eq,l,r,copy,side⟩,next,sp⟩
  | true =>
    obtain ⟨X,l,v,r,scan,can,anc,chosen⟩ := prepared_anchorX s.val _ (by decide) floor odd
      s.property.1 w.pre.1 (hp.mpr rfl)
    have seam : SeamE s.val w.left w.side w.right X l v r := by
      obtain ⟨A,B,P,x,t,u,S,y,z,a,v',Y,Q,old,_⟩ := chosen
      exact ⟨A,B,P,x,t,u,S,y,z,a,v',Y,Q,old⟩
    obtain ⟨g,eq,edits,next⟩ := select_historyX floor given scan anc can (fun _ => seam)
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
    obtain ⟨o,p,flag,loss,sp,eq,l,r⟩ := spell_preparedX floor g chosen
    obtain ⟨copy,side⟩ := copy_cuts g
    exact ⟨⟨g,o,edits,p,eq,l,r,copy,side⟩,next,flag,loss,sp⟩

end BurnsideOdd.TenRows.ExtendedRealization
