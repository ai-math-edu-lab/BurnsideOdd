import BurnsideOdd.Tau10.UnpreparedAndEmpty_read
import BurnsideOdd.Tau10.UnpreparedAndEmpty_short

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E WindowBranches S47h

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def prepFront (g : ProductCuts w) (e₁ e₂ : Wd m) (r : Bool) : Wd m :=
  if r then FreeGroup.invRev (e₂++g.right) else g.left++e₁

theorem host_at_common_line (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w true) (r : Bool)
    {K b e₁ e₂ : Wd m} (hb : b∈(ctxR s.val).Root) {j : ℕ}
    (room : j≤K.length) (long : 31*b.length<j)
    (rd : ∃ V l, prepFront row.a.cuts e₁ e₂ r=V++[l] ∧ FracPower b ([l]++K.take j))
    (pre : prepFront row.a.cuts e₁ e₂ (!r)++K <+: row.a.operand (!r))
    (diff : ∀ U W l, row.a.cuts.left++e₁=U++[l] →
      e₂++row.a.cuts.right=(ctxR s.val).inv l::W → False) :
    let C := ctxR s.val
    let P := prepFront row.a.cuts e₁ e₂ (!r)
    ∃ c ∈ C.Root, ∃ m d U v, c.length=b.length ∧ 31≤m ∧ d <+: c ∧ d.length<c.length ∧
      j≤(GapMid.pw c m++d).length ∧ row.a.operand (!r)=P++(GapMid.pw c m++d)++U ∧
      C.MaxOcc P (GapMid.pw c m++d) U ∧
      TurnG C (P++(GapMid.pw c 80++d)++U) (C.can (P++v++U)) P (GapMid.pw c 80++d) U c v := by
  let C := ctxR s.val
  let front := prepFront row.a.cuts e₁ e₂
  obtain ⟨Z,eq⟩ := pre
  let T := K++Z
  have fit : j≤T.length := by simp only [T,List.length_append];omega
  have take : T.take j=K.take j := List.take_append_of_le_length room
  obtain ⟨V,l,last,frac⟩ := rd
  have src : Reads31 C (front r) T := ⟨b,hb,l,V,j,last,fit,long,by rw [take];exact frac⟩
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have denied : ¬Reads31 C (front (!r)) T := by
    intro other
    obtain ⟨z,P,Q,lq,rq⟩ := same_predecessor ax rfl src other
    have clash {A B : Wd m} (lo : front false=A++[z]) (hi : front true=B++[z]) : False := by
      have back := congrArg FreeGroup.invRev hi
      change FreeGroup.invRev (FreeGroup.invRev (e₂++row.a.cuts.right))=_ at back
      rw [FreeGroup.invRev_invRev,FreeGroup.invRev_append] at back
      exact diff A (FreeGroup.invRev B) z lo back
    cases r
    · exact clash lq rq
    · exact clash rq lq
  obtain ⟨c,hc,m,d,U,sz,many,pd,proper,keep,word,mx⟩ :=
    receiver_line ax rfl denied hb fit long (take ▸ S47.frac_sub frac (List.suffix_append _ _).isInfix)
  have op : row.a.operand (!r)=front (!r)++(GapMid.pw c m++d)++U := by
    rw [←eq];change (front (!r)++K)++Z=_
    simpa only [T,List.append_assoc] using congrArg (fun t => front (!r)++t) word
  obtain ⟨v,tr,_⟩ := receiver_turn ax rfl floor hc many pd proper (op ▸ operand_old row.a odd floor (!r)) mx
  exact ⟨c,hc,m,d,U,v,sz,many,pd,proper,keep,op,mx,tr⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
