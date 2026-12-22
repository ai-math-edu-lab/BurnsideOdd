import BurnsideOdd.Tau10.UnpreparedAndEmpty_ehats

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Sp12X WindowBranches L510

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

open private oriented_mark from BurnsideOdd.Tau10.UnpreparedAndEmpty_ray in
open private facing_tenth from BurnsideOdd.Tau10.UnpreparedAndEmpty_prefix in
open private pair_across from BurnsideOdd.Sp12XTwoSep in
theorem prepared_later (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w true) (e : ℕ)
    (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e)) {e₁ e₂ : Wd m}
    (slots : row.a.p=⟨row.a.cuts.left,[],[],row.a.cuts.middle,[],row.a.cuts.right⟩) (r : Bool)
    {i : ℕ} (mi : i∈(row.a.arm (!r)).marks w)
    {L z S c d U : Wd m} {m : ℕ} (hc : c∈(ctxR s.val).Root) (many : 31≤m)
    (word : row.a.operand (!r)=prepFront row.a.cuts e₁ e₂ (!r)++(GapMid.pw c m++d)++U)
    (guard : (ctxR s.val).LongOcc 53 (row.a.operand (!r)) L z S)
    (before : L.length+z.length≤(readerMark row.a (!r) i).lo) {q : ℕ}
    (succ : succOf L.length (TState.ofWord (ctxR s.val) 53 (row.a.operand (!r))).labels=some q)
    (later : (prepFront row.a.cuts e₁ e₂ (!r)).length+10*c.length≤q) :
    ¬(TState.ofWord (ctxR s.val) 53 (row.a.operand (!r))).EssNonIso (ctxR s.val) L.length q := by
  let C := ctxR s.val
  let o := !r
  let W := row.a.operand o
  let B := prepFront row.a.cuts e₁ e₂ o
  let I := readerMark row.a o i
  let F := seg W (L.length+z.length) B.length
  have part : B=armPrefix row.a o++prepSide e₁ e₂ o := by
    cases r <;> simp [B,o,prepFront,armPrefix,prepSide,slots,FreeGroup.invRev_append]
  have edge := arm_edge row.a (live_pair row.a ((congrArg (fun q : Tuple => q.2.2.1) row.counts).symm.trans (congrArg (fun q : Key => q.2.2.2.1) key))) o
  have ci := mark_coords row.a o mi
  have blen := congrArg List.length part
  rw [List.length_append] at blen
  have fits : I.hi≤B.length := by change (readerMark row.a o i).hi≤_;omega
  have mark := oriented_mark row mi
  have ⟨a,ha,Q,eq⟩ := facing_tenth row floor r
  have fm : seg W I.lo I.hi =Q++GapMid.pw a 10 := by
    rw [show seg W I.lo I.hi = (if !r then FreeGroup.invRev w.mark else w.mark) from mark]
    cases r <;> simpa using eq
  have sep : C.Sep F := ⟨GapMid.pw a 10,a,ha,⟨10,List.infix_refl _⟩,
    ((fm ▸ (List.suffix_append Q _).isInfix).trans (seg_sub W before fits)),by rw [GapMid.length_pw];rfl⟩
  have sep₂ : C.Sep (GapMid.pw c 10) := ⟨_,c,hc,⟨10,List.infix_refl _⟩,List.infix_refl _,by rw [GapMid.length_pw];rfl⟩
  have Acan : W∈(rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can := by
    cases r
    · exact inverse_fixed row.a odd floor
    · exact row.a.ops.fixedA
  obtain ⟨hyp,_⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val _ s.property.1 odd (by decide) floor Acan
  have fit : B.length≤W.length := by change B.length≤(row.a.operand (!r)).length;rw [word];simp [B,o]
  have ord : L.length+z.length≤B.length := by dsimp only [I,o] at fits;have := ci.2.1;change _≤(readerMark row.a o i).lo at before;omega
  have cut : B=(L++z)++F := by
    have inW : B <+: W := by rw [show W=B++(GapMid.pw c m++d)++U from word];exact (List.prefix_append _ _).trans (List.prefix_append _ _)
    have p : W.take (L.length+z.length)=L++z := by change (row.a.operand (!r)).take _=_;rw [guard.1,←List.length_append,List.take_left]
    calc B = W.take B.length := List.prefix_iff_eq_take.mp inW
         _ = (L++z)++F := by simpa only [p,F] using (take_seg W ord).symm
  have pow : GapMid.pw c m=GapMid.pw c 10++GapMid.pw c (m-10) := by
    rw [←GapMid.pw_add,show 10+(m-10)=m by omega]
  have wx : W=(B++GapMid.pw c 10)++(GapMid.pw c (m-10)++d++U) := by
    change row.a.operand (!r)=_;rw [word,pow];simp only [B,o,List.append_assoc]
  obtain ⟨v,ov⟩ := OccAt.of_label (ctxR_std s.val (by decide) (by omega)).ax hyp (succOf_mem _ succ)
  exact pair_across (ctxR_std s.val (by decide) (by omega)) (by change 52≤53;decide)
    (ctxR_can_winv s.val) (ctxR_tri_winv s.val) wx (congrArg (·++GapMid.pw c 10) cut)
    sep sep₂ hyp ⟨L,S,guard,rfl⟩ ov (by simp) (by simpa only [List.length_append,GapMid.length_pw] using later) succ

end BurnsideOdd.TenRows.UnpreparedAndEmpty
