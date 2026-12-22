import BurnsideOdd.Tau10.RowAssembly_rowX
import BurnsideOdd.Tau10.UnpreparedAndEmpty_priced

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E WindowBranches S47h

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem counted_host (odd : n%2=1) (floor : 377≤n) (row : RealizedRowX w true) (e : ℕ)
    (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e)) :
    let C := ctxR s.val
    ∃ h : PrepInput row.a.cuts row.a.ops, ∃ ep d₁ d₂ d₃ e₁ e₂,
      C.Tri d₁ d₂ d₃ ∧ C.Tri e₁ e₂ row.a.cuts.middle ∧ h.P=row.a.cuts.left++(ep++d₁) ∧
      (∃ K r b j, let P := prepFront row.a.cuts e₁ e₂ (!r)
        ep=e₁++K ∧ row.a.p=⟨row.a.cuts.left,[],[],row.a.cuts.middle,[],row.a.cuts.right⟩ ∧
        (∀ o, prepFront row.a.cuts e₁ e₂ o++K <+: row.a.operand o) ∧ Incident row.a r b ∧
        9*(w.a₀++w.a₁).length+w.a₀.length<b.length ∧ b.length<10*(w.a₀++w.a₁).length ∧ j≤K.length ∧ 3*j>104*b.length ∧
        IncidentRead row.a r b (if r then FreeGroup.invRev e₂ else e₁) K j ∧
        ∃ c ∈ C.Root, ∃ m d U v, c.length=b.length ∧ 31≤m ∧ d <+: c ∧ d.length<c.length ∧
          j≤(GapMid.pw c m++d).length ∧ row.a.operand (!r)=P++(GapMid.pw c m++d)++U ∧
          C.MaxOcc P (GapMid.pw c m++d) U ∧
          TurnG C (P++(GapMid.pw c 80++d)++U) (C.can (P++v++U)) P (GapMid.pw c 80++d) U c v) := by
  have kind := (Prod.mk.inj key).1
  have loss : Empty4Loss row.a.cuts row.a.ops row.a.p := by
    rcases row with ⟨base,_,loss⟩
    cases base
    dsimp at kind
    subst_vars
    exact loss
  obtain ⟨h,slots,near,ep,d₁,d₂,d₃,e₁,e₂,td,te,leftLoss,branch⟩ := loss
  rw [←ctxR_Tri s.val] at td te
  have L : h.P=row.a.cuts.left++(ep++d₁) := by simpa only [List.append_assoc] using leftLoss
  have le : h.P=row.a.p.near++(ep++d₁) := by rw [slots];exact L
  have far : row.a.p.far=row.a.cuts.right := by rw [slots]
  refine ⟨h,ep,d₁,d₂,d₃,e₁,e₂,td,te,L,?_⟩
  rcases branch with ⟨small,rightLoss⟩ | ⟨t,rem,join,suf,back,len,diff⟩
  · exact False.elim (short_piece odd floor row.toRealizedRow e key h near td te le small (Or.inl (far ▸ rightLoss)))
  by_cases small : ep <+: e₁
  · exact False.elim (short_piece odd floor row.toRealizedRow e key h near td te le small (Or.inr ⟨t,rem,join,
      by simpa only [far,ctxR_winv] using back,far ▸ h.seam.2.2.2.2.2.2.2.2.2.2.2.2.1⟩))
  rcases List.append_eq_append_iff.mp join with ⟨p,l,_⟩ | ⟨K,l,dk⟩
  · exact False.elim (small ⟨p,l.symm⟩)
  have par : h.P=row.a.cuts.left++(e₁++K)++d₁ := by simp only [L,l,List.append_assoc]
  have right : rem++h.S=FreeGroup.invRev (K++d₃)++e₂++row.a.cuts.right := by simpa only [ctxR_winv,dk] using back
  obtain ⟨r,b,loc,low,up⟩ := incident_period odd floor row.toRealizedRow e key
  obtain ⟨V,z,j,before,room,big,frac,debit⟩ := prepared_incident_read floor row.toRealizedRow e key r loc (by omega) h td te slots par right suf len
  have ⟨left,right'⟩ := long_common floor h par right suf len
  have fr : prepFront row.a.cuts e₁ e₂ r=V++[z] := by
    cases r <;> simpa only [prepFront,armPrefix,slots,FreeGroup.invRev_append,ite_true,ite_false,Bool.false_eq_true] using before
  have shared : prepFront row.a.cuts e₁ e₂ (!r)++K <+: row.a.operand (!r) := by
    cases r
    · change FreeGroup.invRev (e₂++row.a.cuts.right)++K <+: FreeGroup.invRev row.a.ops.B
      rwa [FreeGroup.invRev_append]
    · exact left
  have hb : b∈(ctxR s.val).Root := by obtain ⟨_,_,_,_,_,_,hb,_⟩ := loc;exact hb
  have different : ∀ V W z, row.a.cuts.left++e₁=V++[z] →
      e₂++row.a.cuts.right=(ctxR s.val).inv z::W → False := by
    intro V W z lft rgt
    have red := FreeGroup.isReduced_iff_reduce_eq.mpr diff
    rw [lft,rgt] at red
    exact Tower.not_isReduced_cancel (c:=z) (x:=V) (y:=W) (by simpa [FreeGroup.invRev,List.append_assoc,ctxR_inv,TowerGlue.linv] using red)
  have both (o : Bool) : prepFront row.a.cuts e₁ e₂ o++K <+: row.a.operand o := by
    cases o
    · exact left
    · change FreeGroup.invRev (e₂++row.a.cuts.right)++K <+: FreeGroup.invRev row.a.ops.B
      rwa [FreeGroup.invRev_append]
  exact ⟨K,r,b,j,l,slots,both,loc,low,up,room,big,debit,host_at_common_line odd floor row.toRealizedRow r hb room
    (by omega) ⟨V,z,fr,frac⟩ shared different⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
