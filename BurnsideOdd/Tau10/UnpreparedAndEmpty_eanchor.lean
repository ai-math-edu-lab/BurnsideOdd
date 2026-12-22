import BurnsideOdd.Tau10.UnpreparedAndEmpty_ehats

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RankR RankCtx Ind GapMid S71 S71d EqualityRows WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem counted_full (row : RealizedRow w true) (e : ℕ)
    (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e)) : Full row.b ∧ row.b.flanks+row.b.clips=2 := by
  simp only [Budget.tuple,Prod.mk.injEq] at key
  obtain ⟨_,fl,cl,ar,side,pe,mk⟩ := key
  have ends := row.b.ends
  unfold Full
  omega

theorem prepared_anchor_site (floor : 377≤n) (row : RealizedRow w true) (e : ℕ)
    (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e))
    (slots : row.a.p=⟨row.a.cuts.left,[],[],row.a.cuts.middle,[],row.a.cuts.right⟩) (o : Bool)
    (anch : ¬row.a.clipped o) {i : ℕ} (gi : i∈grid w)
    (split : start w i<(if o then row.a.bd 5 else row.a.bd 1) ∧
      (if o then row.a.bd 5 else row.a.bd 1)<start w i+w.mark.length)
    (pos : o=true → row.a.cuts.qq≤(labels row.a.cuts).getD row.a.edits.gap 0) :
    ∃ h, h≤(readerMark row.a o i).hi ∧ SlackRows.GuardAt s (row.a.rawWord o) (RowConstruction.outsideCut row.a o) h := by
  let a := row.a
  let g := a.cuts
  obtain ⟨all,ends⟩ := counted_full row e key
  have live := RowConstruction.live_pair a ((congrArg (fun q : Tuple => q.2.2.1) row.counts).symm.trans (congrArg (fun q : Key => q.2.2.2.1) key)) o
  obtain ⟨l,lg,t,tg,lt,⟨ll,lh⟩,⟨tl,th⟩,lo,hi,lp,rp⟩ := empty_central row e key slots
  have sep := mark_spacing w lt
  have lower : w.q≤start w i := by unfold start;omega
  have upper := (Finset.mem_filter.mp gi).2
  have cross {j cutNo : ℕ} (hit : j∈grid w) (p : start w j<a.bd cutNo ∧ a.bd cutNo<start w j+w.mark.length) :
      Cross w (cut a cutNo) j := by
    have q : w.q≤start w j := by unfold start;omega
    have upper := (Finset.mem_filter.mp hit).2
    have vis : cut a cutNo=a.bd cutNo := by unfold cut visible;omega
    rw [vis];exact ⟨hit,p⟩
  cases o
  · change start w i<a.bd 1 ∧ a.bd 1<start w i+w.mark.length at split
    have eq := split_unique split ⟨ll,lh⟩
    subst l
    have b := And.intro lp (cross gi split)
    obtain ⟨P,u,c,v,N,T,M,B,z,V,tr,hc,comp,can,hat,form,edge,place,bf,short⟩ :=
      Anchor.left_singleton_at row floor all ends anch live b.1 b.2 (by omega)
    let H := GapMid.pw (w.a₀++w.a₁) 10
    let h := ((P++u++N)++H).length
    refine ⟨h,?_,P,u,c,v,N,_,T,M,B,z,V,w.pre.2.2.1.1,hc,comp,tr,can,hat,form,edge,rfl,bf,short⟩
    have size : w.mark=H++w.a₀ := by change GapMid.pw _ w.mm++_= _;rw [row.ten]
    have small : H.length≤w.mark.length := (show H <+: w.mark from ⟨w.a₀,size.symm⟩).length_le
    change _≤EqualityRows.rawPos a (start w i)+w.mark.length
    change ((P++u++N)++H).length≤EqualityRows.rawPos row.a (start w i)+w.mark.length
    rw [List.length_append,place];omega
  · change start w i<a.bd 5 ∧ a.bd 5<start w i+w.mark.length at split
    have eq := split_unique split ⟨tl,th⟩
    subst t
    have b := And.intro rp (cross gi split)
    have ri := Anchor.right_restores row all ends anch live b.1 b.2 (by omega)
    have rest := Loc4.winv_inf (ctxR s.val).inv ri.2
    rw [winv_append _ _ g.sR] at rest
    have guard := Anchor.right_singleton_at row floor gi (by omega) ri.1
      ((live_edits row all).2 anch).2 (pos rfl) rest
    refine ⟨_,le_rfl,?_⟩
    simpa only [inverseWord,ctxR_winv,Layout.rawWord,readerMark,RowConstruction.outsideCut,ite_true,EqualityRows.rawPos] using guard

end BurnsideOdd.TenRows.UnpreparedAndEmpty
