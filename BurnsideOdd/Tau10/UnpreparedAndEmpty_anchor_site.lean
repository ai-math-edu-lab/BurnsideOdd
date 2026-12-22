import BurnsideOdd.Tau10.UnpreparedAndEmpty_rightanchor
import BurnsideOdd.Tau10.UnpreparedAndEmpty_selected
import BurnsideOdd.Tau10.UnpreparedAndEmpty_visible
import BurnsideOdd.Tau10.UnpreparedAndEmpty_protection

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RankR RankCtx Ind GapMid S71 S71d EqualityRows WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem u_full (row : RealizedRow w false) : Full row.b := by
  obtain ⟨ends,arms,side,per,marks,_⟩ := unprepared_tally row
  unfold Full
  omega

theorem anchor_site (floor : 377≤n) (row : RealizedRow w false) (o : Bool)
    (anch : ¬row.a.clipped o) {i : ℕ} (gi : i∈grid w)
    (split : start w i<(if o then row.a.bd 5 else row.a.bd 1) ∧
      (if o then row.a.bd 5 else row.a.bd 1)<start w i+w.mark.length)
    (pos : o=true → row.a.cuts.qq≤(labels row.a.cuts).getD row.a.edits.gap 0) :
    ∃ h, h≤(readerMark row.a o i).hi ∧ SlackRows.GuardAt s (row.a.rawWord o) (RowConstruction.outsideCut row.a o) h := by
  let a := row.a
  let g := a.cuts
  have all := u_full row
  have ends := (unprepared_tally row).1
  have ar := congrArg (fun q : Tuple => q.2.2.1) row.counts
  have live := RowConstruction.live_pair a (ar.symm.trans (unprepared_tally row).2.1) o
  obtain ⟨l,lg,t,tg,lt,ll,lh,tl,th⟩ := central_labels row
  have ⟨lo,hi⟩ := central_raw row lg tg ⟨ll,lh⟩ ⟨tl,th⟩
  have sep := mark_spacing w lt
  have lower : w.q≤start w i := by unfold start;omega
  have upper := (Finset.mem_filter.mp gi).2
  have cutInfo (j : ℕ) (cr : start w i < a.bd j ∧ a.bd j < start w i+w.mark.length)
      (paid : a.bd j∈chargeable a) : chosenCut a i=cut a j ∧ Cross w (cut a j) i := by
    obtain ⟨i',_,hit,cr'⟩ := cut_has_mark row paid
    have e := split_unique cr cr'
    have vis : cut a j=a.bd j := by unfold cut visible;omega
    rw [vis]
    change a.firstSplit i'=some (a.bd j) at hit
    exact ⟨by simp only [chosenCut,e,hit,Option.getD_some],gi,cr⟩
  cases o
  · change start w i<a.bd 1 ∧ a.bd 1<start w i+w.mark.length at split
    have eq := split_unique split ⟨ll,lh⟩
    subst l
    have b := cutInfo 1 split (by simp [chargeable])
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
    have b := cutInfo 5 split (by simp [chargeable])
    have ri := Anchor.right_restores row all ends anch live b.1 b.2 (by omega)
    have rest := Loc4.winv_inf (ctxR s.val).inv ri.2
    rw [winv_append _ _ g.sR] at rest
    have guard := Anchor.right_singleton_at row floor gi (by omega) ri.1
      ((live_edits row all).2 anch).2 (pos rfl) rest
    refine ⟨_,le_rfl,?_⟩
    simpa only [inverseWord,ctxR_winv,Layout.rawWord,readerMark,RowConstruction.outsideCut,ite_true,EqualityRows.rawPos] using guard

end BurnsideOdd.TenRows.UnpreparedAndEmpty
