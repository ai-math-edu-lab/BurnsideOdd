import BurnsideOdd.Tau10.UnpreparedAndEmpty_prepared
import BurnsideOdd.Tau10.UnpreparedAndEmpty_incident

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def IncidentRead (a : Layout w) (r : Bool) (b D K : Wd m) (j : ℕ) : Prop :=
  ∃ last∈(a.arm r).marks w, ∃ P u S, (ctxR s.val).LongOcc 53 (a.operand r) P u S ∧
    b∈(ctxR s.val).Root ∧ FracPower b u ∧
    P.length≤(readerMark a r last).lo ∧ a.armOrigin r+(a.arm r).size≤P.length+u.length ∧
    (∃ i∈(a.arm r).marks w, (if r then i=last+1 else last=i+1) ∧
      (readerMark a r i).lo<P.length ∧ P.length<(readerMark a r i).hi ∧
      ∀ z∈(a.arm r).marks w, if r then last≤z else z≤last) ∧
    j=min ((armPrefix a r).length+D.length+K.length) (P.length+u.length)-((armPrefix a r).length+D.length) ∧
    (armPrefix a r).length+D.length-P.length<22*b.length

theorem prepared_incident_read (floor : 377≤n) (row : RealizedRow w true) (e : ℕ)
    (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e)) (r : Bool)
    {b : Wd m} (loc : Incident row.a r b) (per : 9*(w.a₀++w.a₁).length<b.length)
    (h : PrepInput row.a.cuts row.a.ops) {d₁ d₂ d₃ e₁ e₂ K rem : Wd m}
    (td : (ctxR s.val).Tri d₁ d₂ d₃) (te : (ctxR s.val).Tri e₁ e₂ row.a.cuts.middle)
    (slots : row.a.p=⟨row.a.cuts.left,[],[],row.a.cuts.middle,[],row.a.cuts.right⟩)
    (parent : h.P=row.a.cuts.left++(e₁++K)++d₁)
    (right : rem++h.S=FreeGroup.invRev (K++d₃)++e₂++row.a.cuts.right)
    (suffix : rem <:+ h.u) (bound : rem.length+n*h.a.length<h.u.length+10*h.a.length) :
    let D := if r then FreeGroup.invRev e₂ else e₁
    ∃ U l j, armPrefix row.a r++D=U++[l] ∧ j≤K.length ∧
      3*j>104*b.length ∧ FracPower b ([l]++K.take j) ∧ IncidentRead row.a r b D K j := by
  have ⟨lp,rp⟩ := long_common_sides floor h parent right suffix bound
  have ⟨a,ha,al,tf⟩ := donor_tenth floor row e key r loc.located
  have low : 9*a.length<b.length := al ▸ per
  obtain ⟨i,mi,F,v,S,oc,hb,fr,big,beg,reach,origin,prior⟩ := loc
  let A := row.a
  change F.length≤(readerMark A r i).lo at beg
  have ar := congrArg (fun z : Tuple => z.2.2.1) row.counts
  rw [(Prod.mk.inj key).2] at ar
  have live := live_pair A (show arms A=2 from ar.symm)
  have edge := arm_edge A live r
  have co := mark_coords A r mi
  have mp := mark_pos w
  have sl : F.length<(armPrefix A r).length := by omega
  let z := F.length+v.length
  have za : z≤(A.operand r).length := by rw [oc.1];simp [z]
  have rd : FracPower b (seg (A.operand r) F.length z) := by rw [GapMid.seg_eq oc.1];exact fr
  have stream : S47.Short (ctxR s.val) 12 (seg (A.operand r) F.length (armPrefix A r).length) :=
    S47.Short.infix (band_twelve A floor row.hypotheses.1 r true (live r)) (seg_sub _ origin edge.le)
  have price : 53*b.length≤z-F.length := by simpa [z] using big
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have ⟨lx,ly⟩ := ends_eleven floor h (by omega)
  obtain ⟨_,_,_,_,_,ap,bp,_,_,aw,bw,_,rs,hr,fw,mx,uw,_⟩ := h.seam
  obtain ⟨T,atop⟩ := ap
  obtain ⟨V,btop⟩ := bp
  have ef : (ctxR s.val).Side e₁ := ⟨_,_,_,te,Or.inl rfl⟩
  have eg : (ctxR s.val).Side e₂ := ⟨_,_,_,te,Or.inr (Or.inl rfl)⟩
  have df : (ctxR s.val).Side d₁ := ⟨_,_,_,td,Or.inl rfl⟩
  have dg : (ctxR s.val).Side d₃ := ⟨_,_,_,td,Or.inr (Or.inr rfl)⟩
  cases r
  · have L : armPrefix A false=row.a.cuts.left := by change A.p.near=_;rw [slots]
    rw [←L] at lp parent
    have word : A.operand false=h.P++h.x++(h.t++T) := by
      change row.a.ops.A=_;rw [←atop,aw];simp only [List.append_assoc]
    have len := congrArg List.length parent
    simp only [List.length_append] at len
    simp only [Bool.false_eq_true,ite_false]
    obtain ⟨U,z₀,j,cut,fitK,lb,frac,idx,debit⟩ := long_read_at (L:=armPrefix A false) (F:=e₁) ax rfl rfl lp ef df word ⟨h.core++h.y,by simp only [uw,List.append_assoc]⟩
      mx hr fw lx (by omega) (by omega) ha hb tf low sl za rd price stream
    exact ⟨U,z₀,j,cut,fitK,lb,frac,i,mi,F,v,S,oc,hb,fr,beg,reach,prior,idx,debit⟩
  · have L : armPrefix A true=FreeGroup.invRev row.a.cuts.right := by change FreeGroup.invRev A.p.far=_;rw [slots]
    rw [←L] at rp
    have word : A.operand true=FreeGroup.invRev h.S++FreeGroup.invRev h.y++(FreeGroup.invRev h.z++FreeGroup.invRev V) := by
      change FreeGroup.invRev row.a.ops.B=_;rw [←btop,bw];simp only [FreeGroup.invRev_append,List.append_assoc]
    have pre : FreeGroup.invRev h.y <+: FreeGroup.invRev h.u :=
      ⟨_,by rw [uw,FreeGroup.invRev_append]⟩
    have mr := ax.maxOcc_winv mx
    simp only [ctxR_winv] at mr
    have rt := ax.root_inv _ hr
    simp only [ctxR_winv] at rt
    have leR : (armPrefix A true).length≤(FreeGroup.invRev h.S).length := by
      rw [L];simpa only [FreeGroup.invRev_length] using rs.length_le
    have sz := congrArg List.length right
    simp only [List.length_append,FreeGroup.invRev_length] at sz
    have hi : (FreeGroup.invRev h.S).length≤(armPrefix A true).length+(FreeGroup.invRev e₂).length+K.length+d₃.length := by
      rw [L];simp only [FreeGroup.invRev_length];omega
    obtain ⟨U,z₀,j,cut,fitK,lb,frac,idx,debit⟩ := long_read_at (F:=FreeGroup.invRev e₂) ax rfl rfl rp (by simpa only [ctxR_winv] using CorrT.side_winv s.val eg) dg
      word pre mr rt (fracPower_invRev fw) (by simpa only [FreeGroup.invRev_length] using ly)
      leR hi ha hb tf low sl za rd price stream
    exact ⟨U,z₀,j,cut,fitK,lb,frac,i,mi,F,v,S,oc,hb,fr,beg,reach,prior,idx,debit⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
