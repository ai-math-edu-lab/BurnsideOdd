import BurnsideOdd.Tau10.UnpreparedAndEmpty_ecentral

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches S47h

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def ProtectedE (a : Layout w) (r : Bool) (P : Wd m) : Prop :=
  let C := ctxR s.val
      ∀ actual : Bool, (actual=true → P.length∈(TState.ofWord C 53 (a.operand (!r))).labels) →
    ∃ i ∈ grid w,
      (start w i < (if r then a.bd 1 else a.bd 5) ∧
        (if r then a.bd 1 else a.bd 5)<start w i+w.mark.length) ∧
      ∃ c ∈ C.Root, ∃ m d U v pre h post b back J tail rest,
        let hit := C.can (P++v++U)
        let H := P++(GapMid.pw c (if actual then m else 80)++d)++U
        let M := if !r then FreeGroup.invRev w.mark else w.mark
        31≤m ∧ d <+: c ∧ C.MaxOcc P (GapMid.pw c m++d) U ∧ a.operand (!r)=P++(GapMid.pw c m++d)++U ∧
        TurnG C H hit P (GapMid.pw c (if actual then m else 80)++d) U c v ∧ TurnG C hit H pre h post b back ∧
        C.HatOcc P (GapMid.pw c (if actual then m else 80)++d) U pre h post ∧ b.length=c.length ∧ (if actual then 54 else n-101)*c.length<h.length ∧ h.length<(n-(if actual then 33 else 60))*c.length ∧
        a.rawWord (!r)=J++M++tail ∧ pre=J++M++rest ∧ J.length=(readerMark a (!r) i).lo

open private after_pair housed_pair from BurnsideOdd.Tau10.UnpreparedAndEmpty_clearance in
open private retained from BurnsideOdd.Tau10.UnpreparedAndEmpty_protection in
theorem counted_protection_at (odd : n%2=1) (floor : 377≤n) (row : RealizedRowX w true) (e : ℕ)
    (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e))
    (r : Bool) (e₁ e₂ : Wd m) (slots : row.a.p=⟨row.a.cuts.left,[],[],row.a.cuts.middle,[],row.a.cuts.right⟩)
    (sets : EPrefixFor row r e₁ e₂) : ProtectedE row.a r (prepFront row.a.cuts e₁ e₂ (!r)) := by
  obtain ⟨l,lg,t,tg,lt,left,right,rawL,rawR,_,_⟩ := empty_central row.toRealizedRow e key slots
  dsimp only [ProtectedE]
  intro actual label
  obtain ⟨j,mj,c,hc,m,d,U,v,pre,h,post,b,back,many,pd,mx,word,turn,cp,reach,ret,hat,bl,low,high⟩ := sets actual label
  have ⟨ll,lh⟩ := left
  have ⟨tl,th⟩ := right
  have clear : RowConstruction.rawPos row.a (!r) (if r then start w t else start w l+w.mark.length)<pre.length := by
    have ⟨jg,jlo,jhi⟩ := Finset.mem_filter.mp mj
    have jt := (Finset.mem_filter.mp jg).2
    have lh' := (Finset.mem_filter.mp lg).2
    have th' := (Finset.mem_filter.mp tg).2
    have gap := mark_spacing w lt
    have ql (i : ℕ) : w.q≤start w i := by unfold start;omega
    have pq := row.a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
    have qe := row.a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
    have b1 := bd_mono row.a (by decide : 0≤1)
    have b5 := bd_mono row.a (by decide : 5≤6)
    obtain ⟨b0,b6⟩ := bd_ends row.a
    rw [b0] at b1;rw [b6] at b5
    have pos := mark_pos w
    have rawE : row.a.cuts.rawEnd=row.a.cuts.raw+(row.a.cuts.qq-row.a.cuts.pp) := rfl
    cases r
    · let I : Span := ⟨start w j,start w l+w.mark.length⟩
      change visible w (row.a.bd 0) ≤ start w j at jlo
      change start w j+w.mark.length ≤ visible w (row.a.bd 1) at jhi
      rw [b0] at jlo
      unfold visible at jlo jhi
      have first := ql j;have mid := ql l
      have edge : start w j+w.mark.length≤row.a.bd 1 := by omega
      have ne : j≠l := by rintro rfl;omega
      have order : j<l := by
        by_contra! bad;have := mark_spacing w (show l<j by omega);omega
      have sep := mark_spacing w order
      have rawj : row.a.cuts.raw≤start w j := by omega
      apply after_pair floor true ret.hA ret.max.1 (I:=I) ⟨first,lh'⟩
        ⟨rawj,by dsimp [I];omega,by dsimp [I];omega⟩
        (housed_pair ne (Finset.mem_filter.mpr ⟨jg,le_rfl,by dsimp [I];omega⟩)
          (Finset.mem_filter.mpr ⟨lg,by dsimp [I];omega,le_rfl⟩)) cp (Nat.sub_le ..) reach
      simp [inSpan,rawPos,I,Layout.rawWord,readerMark]
    · let I : Span := ⟨start w t,start w j+w.mark.length⟩
      change visible w (row.a.bd 5) ≤ start w j at jlo
      change start w j+w.mark.length ≤ visible w (row.a.bd 6) at jhi
      rw [b6] at jhi;unfold visible at jlo jhi
      have first := ql j;have mid := ql t
      have edge : row.a.bd 5≤start w j := by omega
      have ne : t≠j := by rintro rfl;omega
      have order : t<j := by
        by_contra! bad;have := mark_spacing w (show j<t by omega);omega
      have sep := mark_spacing w order
      have rawj : start w j+w.mark.length≤row.a.cuts.rawEnd := by omega
      apply after_pair floor false ret.hA ret.max.1 (I:=I) ⟨mid,jt⟩
        ⟨by dsimp [I];omega,by dsimp [I];omega,rawj⟩
        (housed_pair ne (Finset.mem_filter.mpr ⟨tg,le_rfl,by dsimp [I];omega⟩)
          (Finset.mem_filter.mpr ⟨jg,by dsimp [I];omega,le_rfl⟩)) cp (Nat.sub_le ..) reach
      simp only [inSpan,rawPos,I,Layout.rawWord,readerMark,Bool.not_true,ite_true,Bool.false_eq_true,ite_false]
      omega
  have gap := mark_spacing w lt
  have pos := mark_pos w
  have ⟨_,jl,jh⟩ := Finset.mem_filter.mp mj
  obtain ⟨eq0,eq6⟩ := bd_ends row.a
  have pq := row.a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
  have qe := row.a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
  have rawE : row.a.cuts.rawEnd=row.a.cuts.raw+(row.a.cuts.qq-row.a.cuts.pp) := rfl
  have q (j : ℕ) : w.q≤start w j := by unfold start;omega
  have e := (Finset.mem_filter.mp (Finset.mem_filter.mp mj).1).2
  cases r
  · refine ⟨t,tg,right,c,hc,m,d,U,v,pre,h,post,b,back,?_⟩
    have read := UnpreparedAndEmpty.raw_read row.toRealizedRow tg (by omega) rawR true
    change visible w (row.a.bd 0)≤_ at jl
    change _≤visible w (row.a.bd 1) at jh
    rw [eq0] at jl;unfold visible at jl jh
    have first := q j
    simp only [Bool.not_false,Bool.false_eq_true,ite_false] at cp clear
    obtain ⟨J,tail,rest,z,p,ind⟩ := retained cp (Nat.sub_le ..) (by change _≤_;simp only [readerMark,ite_true,Bool.false_eq_true,ite_false] <;> omega)
      (by simp only [readerMark,Layout.rawWord,FreeGroup.invRev_length,ite_true,ite_false,Bool.false_eq_true] <;> omega) ret.hA
      (by simp only [readerMark,rawPos,ite_true,Bool.false_eq_true,ite_false] at clear ⊢ <;> omega) read
    exact ⟨J,tail,rest,many,pd,mx,word,turn,ret,hat,bl,low,high,z,p,ind⟩
  · refine ⟨l,lg,left,c,hc,m,d,U,v,pre,h,post,b,back,?_⟩
    have read := UnpreparedAndEmpty.raw_read row.toRealizedRow lg rawL (by omega) false
    change visible w (row.a.bd 5)≤_ at jl
    change _≤visible w (row.a.bd 6) at jh
    rw [eq6] at jh;unfold visible at jl jh
    have first := q j
    simp only [Bool.not_true,ite_true] at cp clear
    obtain ⟨J,tail,rest,z,p,ind⟩ := retained cp (Nat.sub_le ..) (by simp only [readerMark,ite_true,Bool.false_eq_true,ite_false] <;> omega)
      (by simp only [readerMark,Layout.rawWord,FreeGroup.invRev_length,ite_true,ite_false,Bool.false_eq_true] <;> omega) ret.hA
      (by simp only [readerMark,rawPos,ite_true,Bool.false_eq_true,ite_false] at clear ⊢ <;> omega) read
    exact ⟨J,tail,rest,many,pd,mx,word,turn,ret,hat,bl,low,high,z,p,ind⟩

theorem counted_protection (odd : n%2=1) (floor : 377≤n) (row : RealizedRowX w true) (e : ℕ)
    (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e)) :
    let C := ctxR s.val
    ∃ r e₁ e₂, C.Tri e₁ e₂ row.a.cuts.middle ∧
      row.a.p=⟨row.a.cuts.left,[],[],row.a.cuts.middle,[],row.a.cuts.right⟩ ∧
      ProtectedE row.a r (prepFront row.a.cuts e₁ e₂ (!r)) := by
  obtain ⟨r,e₁,e₂,tri,slots,sets⟩ := counted_prefix odd floor row e key
  exact ⟨r,e₁,e₂,tri,slots,counted_protection_at odd floor row e key r e₁ e₂ slots sets⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
