import BurnsideOdd.Tau10.UnpreparedAndEmpty_mixedraw
import BurnsideOdd.Tau10.UnpreparedAndEmpty_successor

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem prepared_starts (floor : 377≤n) (row : RealizedRow w true) (o : Bool)
    (alive : arms row.a=2) {e₁ e₂ c d U Q u R : Wd m} {l : ℕ}
    (slots : row.a.p=⟨row.a.cuts.left,[],[],row.a.cuts.middle,[],row.a.cuts.right⟩)
    (tri : (ctxR s.val).Tri e₁ e₂ row.a.cuts.middle) (hc : c∈(ctxR s.val).Root)
    (many : 31≤l) (pd : d <+: c)
    (word : row.a.operand o=prepFront row.a.cuts e₁ e₂ o++(GapMid.pw c l++d)++U)
    (mx : (ctxR s.val).MaxOcc (prepFront row.a.cuts e₁ e₂ o) (GapMid.pw c l++d) U)
    (oc : (ctxR s.val).LongOcc 53 (row.a.operand o) Q u R)
    (after : row.a.armOrigin o≤Q.length) :
    let P := prepFront row.a.cuts e₁ e₂ o
    Q.length=P.length ∨ P.length+20*c.length<Q.length := by
  let P := prepFront row.a.cuts e₁ e₂ o
  let W := row.a.operand o
  let L := armPrefix row.a o
  let D := prepSide e₁ e₂ o
  let b := GapMid.pw c l++d
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have part : P=L++D := by cases o <;> simp [P,L,D,prepFront,prepSide,armPrefix,slots,FreeGroup.invRev_append]
  have sh : S47.Short (ctxR s.val) 10 D := by
    cases o
    · exact S47.side_short ax ⟨_,_,_,tri,Or.inl rfl⟩
    · simpa only [D,prepSide,ite_true,ctxR_S,ctxR_winv] using
        LayLarge.short_winv s.val ax (S47.side_short ax ⟨_,_,_,tri,Or.inr (Or.inl rfl)⟩)
  have edge := arm_edge row.a (live_pair row.a alive) o
  have band := band_twelve row.a floor row.hypotheses.1 o true (live_pair row.a alive o)
  change S47.Short _ 12 (seg W (row.a.armOrigin o) _) at band
  rw [←edge] at band
  change W=P++b++U at word
  have f : FracPower c b := fracPower_block l pd
  have sz := Nat.mul_le_mul_right c.length many
  have room : 31*c.length≤b.length := by simp only [b,List.length_append,GapMid.length_pw];omega
  obtain ⟨t,ht,ft,big⟩ := oc.2.2
  rcases lt_trichotomy Q.length P.length with early|eq|late
  · have dseg : seg W L.length P.length=D := by
      simpa only [part,List.length_append] using GapMid.seg_eq (show W=L++D++(b++U) by rw [word,part];simp only [List.append_assoc])
    have lim : P.length≤W.length := word ▸ (List.prefix_append _ _ |>.trans (List.prefix_append _ _)).length_le
    have cost : S47.Short (ctxR s.val) 22 (seg W Q.length P.length) := by
      apply S47.Short.infix (X:=seg W (row.a.armOrigin o) P.length)
      · change S47.Short _ (12+10) _
        rw [←GapMid.seg_append W (by change _≤(armPrefix row.a o).length;omega)
          (by rw [part,List.length_append];omega : L.length≤P.length) lim,dseg]
        exact band.append sh
      · exact seg_sub W after le_rfl
    have ff : FracPower t (seg W Q.length (Q.length+u.length)) := by rw [GapMid.seg_eq oc.1];exact ft
    have cap := piece ax ht ff rfl cost le_rfl lim
    have stop := stop10 ax rfl word (List.prefix_refl b) mx hc f (by omega) ht early ff
    omega
  · exact Or.inl eq
  · have ff : FracPower c (seg W P.length (P.length+b.length)) := by rw [GapMid.seg_eq word];exact f
    have bound := stop10 ax rfl oc.1 (List.prefix_refl u) oc.2.1 ht ft (by omega) hc late ff
    exact Or.inr (by change P.length+20*c.length<Q.length;omega)

private theorem exterior {p} (row : RealizedRow w p) {o : Bool} (cl : row.a.clipped o)
    (f : Bool) {P u S : Wd m}
    (oc : (ctxR s.val).LongOcc 53 (if f then row.a.operand o else row.a.rawWord o) P u S)
    (early : P.length<row.a.armOrigin o) {z} (clear : row.a.armOrigin o+row.trims.outer o≤z)
    (inside : z<row.a.armOrigin o+(row.a.arm o).size) : P.length+u.length≤z := by
  by_contra! passed
  let l := min (row.a.armOrigin o+(row.a.arm o).size) (P.length+u.length)-row.a.armOrigin o
  have ev : row.a.entry o false l := by
    refine ⟨f,P,u,S,oc,⟨by omega,by omega⟩,?_,?_⟩
    · dsimp [l];rw [max_eq_left (a:=row.a.armOrigin o) (b:=P.length) (by omega)]
    · dsimp [l];omega
  have cap := (row.trims.maxOuter o cl).2 l ev
  dsimp [l] at cap
  omega

def ClipMarkAt (row : RealizedRowX w true) (r : Bool) (e₁ e₂ : Wd m) : Prop :=
  let P := prepFront row.a.cuts e₁ e₂ (!r)
      ∃ c ∈ (ctxR s.val).Root, ∃ l d U i, 31≤l ∧ d <+: c ∧ i∈(row.a.arm (!r)).marks w ∧ untouched row.a (!r) i ∧
        row.a.operand (!r)=P++(GapMid.pw c l++d)++U ∧
        ∀ Q u R, (ctxR s.val).LongOcc 53 (row.a.operand (!r)) Q u R → row.a.armOrigin (!r)≤Q.length →
            Q.length=P.length ∨ P.length+20*c.length<Q.length

theorem clip_mark_at (floor : 377≤n) (row : RealizedRowX w true) (e : ℕ)
    (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e))
    (r : Bool) (e₁ e₂ : Wd m) (tri : (ctxR s.val).Tri e₁ e₂ row.a.cuts.middle)
    (slots : row.a.p=⟨row.a.cuts.left,[],[],row.a.cuts.middle,[],row.a.cuts.right⟩)
    (protectedH : ProtectedE row.a r (prepFront row.a.cuts e₁ e₂ (!r))) (clip : row.a.clipped (!r))
    (enough : 2≤net row.trims (!r)) (donors : 1<((row.a.arm r).marks w).card) :
    ClipMarkAt row r e₁ e₂ := by
  obtain ⟨_,_,_,c,hc,l,d,U,_,_,_,_,_,_,_,_,_,many,pd,mx,word,_⟩ := protectedH false (by simp)
  let o := !r
  have ar := (congrArg (fun q : Tuple => q.2.2.1) row.counts).symm.trans (congrArg (fun q : Key => q.2.2.2.1) key)
  obtain ⟨i,mi,cut⟩ := EqualityRows.untouched row.toRealizedRow o clip enough
  have ci := mark_coords row.a o mi
  have edge := arm_edge row.a (live_pair row.a ar) o
  have starts {Q u R : Wd m} := prepared_starts (Q:=Q) (u:=u) (R:=R) floor row.toRealizedRow o ar slots tri hc many pd word mx
  have pos := mark_pos w
  have before : (readerMark row.a o i).hi≤(prepFront row.a.cuts e₁ e₂ o).length := by
    have pre : prepFront row.a.cuts e₁ e₂ o=armPrefix row.a o++prepSide e₁ e₂ o := by
      cases o <;> simp [prepFront,prepSide,armPrefix,slots,FreeGroup.invRev_append]
    rw [pre,List.length_append];omega
  have clear : row.a.armOrigin o+row.trims.outer o≤(readerMark row.a o i).lo := by
    rw [ci.1]
    cases ho : o <;> simp only [offset,ho,ite_true,ite_false,Bool.false_eq_true] at cut ⊢ <;> omega
  refine ⟨c,hc,l,d,U,i,many,pd,mi,?_,word,fun Q u R => starts (Q:=Q) (u:=u) (R:=R)⟩
  change untouched row.a o i
  intro f Q u R oc
  by_cases early : Q.length<row.a.armOrigin o
  · exact Or.inl (exterior (o:=o) row.toRealizedRow clip f oc early clear (by omega))
  by_cases later : (readerMark row.a o i).hi≤Q.length
  · exact Or.inr later
  cases f
  · by_cases other : row.a.clipped (!o)
    · have both (z : Bool) : row.a.clipped z := by cases z <;> cases r <;> first | exact clip | exact other
      have bound := raw_opposite row.a floor row.hypotheses.1 both o oc (by omega) (by omega)
      have back : (!o)=r := by simp [o]
      rw [back] at bound
      omega
    · exact False.elim (mixed_raw_central floor row.toRealizedRow e key slots o clip other mi oc (by omega) (by omega))
  · have alt := starts oc (by omega)
    rcases alt with h|h <;> omega

theorem counted_two_clip_mark (odd : n%2=1) (floor : 377≤n) (row : RealizedRowX w true)
    (key : (row.kind,Budget.tuple row.b)=(.E,0,2,2,1,0,6)) :
    ∃ r e₁ e₂, let P := prepFront row.a.cuts e₁ e₂ (!r)
      ProtectedE row.a r P ∧ row.a.p=⟨row.a.cuts.left,[],[],row.a.cuts.middle,[],row.a.cuts.right⟩ ∧
      (ctxR s.val).Tri e₁ e₂ row.a.cuts.middle ∧
      ∃ c ∈ (ctxR s.val).Root, ∃ l d U i, 31≤l ∧ d <+: c ∧ i∈(row.a.arm (!r)).marks w ∧ untouched row.a (!r) i ∧
        row.a.operand (!r)=P++(GapMid.pw c l++d)++U ∧
        ∀ Q u R, (ctxR s.val).LongOcc 53 (row.a.operand (!r)) Q u R → row.a.armOrigin (!r)≤Q.length →
            Q.length=P.length ∨ P.length+20*c.length<Q.length := by
  obtain ⟨r,e₁,e₂,tri,slots,protectedH⟩ := counted_protection odd floor row 2 key
  have cs := row.counts
  rw [(Prod.mk.inj key).2] at cs
  simp only [Prod.mk.injEq] at cs
  obtain ⟨_,cl,ar,_,_,sum⟩ := cs
  have both (z : Bool) : row.a.clipped z := by
    cases z <;> unfold bit at cl <;> split_ifs at cl <;> first | assumption | omega
  have lc := row.armCap false
  have rc := row.armCap true
  simp only [both,ite_true] at lc rc
  have enough (z : Bool) : 2≤net row.trims z := by cases z <;> omega
  have card := net_add_debit row.a row.trims r
  have en := enough r
  exact ⟨r,e₁,e₂,protectedH,slots,tri,clip_mark_at floor row 2 key r e₁ e₂ tri slots protectedH (both _) (enough _) (by omega)⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
