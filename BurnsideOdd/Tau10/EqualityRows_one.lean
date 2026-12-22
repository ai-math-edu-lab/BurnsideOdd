import BurnsideOdd.Tau10.EqualityRows_anchor
import BurnsideOdd.Tau10.EqualityRows_prepared
import BurnsideOdd.Tau10.EqualityRows_suffix

namespace BurnsideOdd.TenRows.EqualityRows

open Classical WindowBranches RankR Ind S71 S71c S71d GapMid Sp12E RunCls

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem periodic_factor (r : RealizedRow w true) (floor : 377≤n) (kind : r.kind=.F)
    (one : r.b.arms=1) (per : r.b.periodic=1) (full : Full r.b) {d : Bool}
    (outside : ¬r.a.clipped (!d)) (view : ArmView r.a d) : FactorBarrier r.a d := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have src := r.source
  rw [kind] at src
  obtain ⟨_,_,empty,h,spelling⟩ := src
  have tg := h.seam.2.2.2.2.2.2.2.2.1
  have pos := S47.root_pos ax tg.root
  rcases spelling with lit|ord|forward
  · obtain ⟨_,_,_,_,sp,lap⟩ := lit
    have reserve := type3_reserve h floor (by omega)
    exact factor_of_losses r floor d h (pre:=[]) (loss:=[]) (by simp [sp]) (by simp [sp])
      (fun _ => S47.short_nil ax (by decide)) (fun _ => S47.short_nil ax (by decide)) reserve.1 reserve.2
  · obtain ⟨a,b,c,f,e,z,g,v,Y,_,_,ty,_,_,sp⟩ := ord
    have bare : r.a.p=⟨r.a.cuts.left,c,f,g,[],r.a.cuts.right⟩ := by
      split at sp
      · rename_i two
        exact (one_unstripped r one (by rw [sp]) (by rw [sp]) two).elim
      · exact sp
    have housed := periodic_housed r full per 2 4 (Or.inl ⟨rfl,rfl⟩) (by simp [bare,Spelling.words])
    obtain ⟨bound,broot,hroot,eq,fr⟩ := ordinary_low ax tg ty
    have rem := remainder_bound r floor full outside view housed hroot (by simpa [bare] using fr)
    change _ < 33*broot.length at rem
    rw [bare] at rem
    change f.length < 33*broot.length at rem
    rw [eq] at rem
    have reserve := reserve53 h floor (by omega)
    have sl := S47.side_short ax (show (ctxR s.val).Side a from ⟨_,_,_,ty.triD,Or.inl rfl⟩)
    have sr := S47.side_short ax (show (ctxR s.val).Side z from ⟨_,_,_,ty.triE,Or.inr (Or.inl rfl)⟩)
    exact factor_of_losses r floor d h (by simpa [bare] using ty.hL) (by simpa [bare] using ty.hR)
      (fun _ => sl.mono (by change 10≤20;decide)) (fun _ => sr.mono (by change 10≤20;decide)) reserve.1 reserve.2
  · obtain ⟨pre,D,E,ρ,left,mid,sp,tail,_,right,low,_,_⟩ := forward
    have house := periodic_housed r full per 4 2 (Or.inr ⟨rfl,rfl⟩) (by simp [sp,Spelling.words])
    obtain ⟨i,hi⟩ := house
    obtain ⟨gi,lo,le⟩ := Finset.mem_filter.mp hi
    have mpos := mark_positive (w:=w)
    have read := r.reads i gi
    have sub := parent_read r.a ⟨by unfold start;omega,(Finset.mem_filter.mp gi).2,by omega⟩ lo le
    rw [read] at sub
    let B := (r.a.cuts.left++D++E)
    have orig : r.a.cuts.X = B++ρ++r.a.cuts.right := by
      have eq : r.a.cuts.X=r.a.cuts.left++r.a.cuts.middle++r.a.cuts.right := h.seam.2.2.2.2.2.2.2.1
      simpa [B,mid,List.append_assoc] using eq
    have hit : w.mark <:+: ρ := by
      have ss := GapMid.seg_eq orig
      change w.mark <:+: seg r.a.cuts.X (parentStart r.a 4) (parentStart r.a 5) at sub
      have a : parentStart r.a 4=B.length := by simp [parentStart,B,sp,Spelling.words,Nat.add_assoc]
      have b : parentStart r.a 5=B.length+ρ.length := by simp [parentStart,B,sp,Spelling.words,Nat.add_assoc]
      rwa [a,b,ss] at sub
    have nz : ρ≠[] := fun z => by have l := hit.length_le;rw [z,List.length_nil] at l;omega
    have same := right.resolve_left nz
    have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
    have big := Nat.mul_le_mul_right h.a.length (show 10 ≤ n-115 by omega)
    have deep := h.deep
    obtain ⟨_,lit,suff⟩ := marked_forward_suffix s.val floor tg (by omega)
      (same ▸ orig) tail pat.root (pat.pow.trans hit)
    have reserve := type3_reserve h floor low
    have ok : h.S=[]++r.a.p.far := by simpa [sp] using same.symm
    apply factor_of_losses r floor d h (by simpa [sp] using left) ok _ (fun _ => S47.short_nil ax (by decide))
      reserve.1 reserve.2
    rintro rfl
    have plen := congrArg List.length lit
    have olen := congrArg List.length orig
    have ssl := suff.length_le
    rw [same] at olen
    simp only [List.length_append] at plen olen
    have sl : h.P.length ≤ B.length := by omega
    have inRaw := (housed_parent r.a ⟨i,hi⟩).1
    have bound : B.length < r.a.cuts.qq := by simpa [parentStart,sp,Spelling.words,B,Nat.add_assoc] using inRaw
    have eq := GapMid.seg_eq (show r.a.cuts.X=r.a.p.near++pre++(h.v++h.S) by
      calc _=h.P++h.v++h.S := lit
           _=_ := by rw [left,sp];simp [List.append_assoc])
    have size : r.a.p.near.length+pre.length=h.P.length := by simp [left,sp]
    rw [size] at eq
    have org := view.endAt
    change r.a.armOrigin false+_=r.a.p.near.length at org
    apply S47.Short.mono (k:=12) _ (by decide)
    rw [←eq]
    apply view.stream.infix
    apply seg_sub _ (by omega)
    change h.P.length≤r.a.cuts.qq;omega

end

end BurnsideOdd.TenRows.EqualityRows
