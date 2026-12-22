import BurnsideOdd.Tau10.EqualityRows_forwardF
import BurnsideOdd.Tau10.EqualityRows_p6P

namespace BurnsideOdd.TenRows.EqualityRows

open RankCtx Classical WindowBranches RankR Ind S71 S71c S71d GapMid Sp12E RunCls

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem positive_sides_preclude_literal {p} (r : RealizedRow w p) (side : 0<r.b.sides)
    {P v S : Wd m} (lit : r.a.p=⟨P,[],v,[],[],S⟩) : False := by
  have ct := r.counts
  simp only [Budget.tuple,Prod.mk.injEq] at ct
  have l := slot_nil r.a (i:=1) (by simp [lit,Spelling.words])
  have q := slot_nil r.a (i:=3) (by simp [lit,Spelling.words])
  have eq := ct.2.2.2.1
  omega

theorem F_below (r : RealizedRow w true) (floor : 377≤n) (full : Full r.b)
    (kind : r.kind=.F) (one : r.b.arms=1) (sides : r.b.sides=2) (per : r.b.periodic=1) :
    ∃ c : Ordinary r.a.cuts r.a.ops.A r.a.ops.B,
      r.a.p=⟨r.a.cuts.left,c.D₃,c.P₀,c.E₃,[],r.a.cuts.right⟩ ∧ ((r.a.slot 2).marks w).Nonempty := by
  have src := r.source
  rw [kind] at src
  obtain ⟨_,_,empty,h,lit|ord|forward⟩ := src
  · obtain ⟨_,_,_,_,sp,_⟩ := lit
    exact (positive_sides_preclude_literal r (by omega) sp).elim
  · obtain ⟨a,b,c₃,d,e,f,g,v,Y,_,_,ty,mid,below,sp⟩ := ord
    let c : Ordinary r.a.cuts r.a.ops.A r.a.ops.B :=
      ⟨h.P,h.x,h.t,h.u,h.S,h.y,h.z,h.a,h.v,h.Y,h.core,a,b,c₃,d,e,f,g,h.seam,below,ty,mid⟩
    have bare : r.a.p=⟨r.a.cuts.left,c₃,d,g,[],r.a.cuts.right⟩ := by
      split at sp
      · rename_i two
        exact (one_unstripped r one (by rw [sp]) (by rw [sp]) two).elim
      · exact sp
    exact ⟨c,bare,periodic_housed r full per 2 4 (Or.inl ⟨rfl,rfl⟩) (by simp [bare,Spelling.words])⟩
  · obtain ⟨pre,d,e,ρ,left,mid,spell,tail,_,right,_,_,piece,_⟩ := forward
    exact (exclude_two_side_forward r floor full sides per h left mid spell tail right piece).elim

open private bd0 bd6 from BurnsideOdd.Tau10.EqualityRows_edges in
theorem P_alternatives (r : RealizedRow w true) (odd : n%2=1) (floor : 377≤n) (full : Full r.b)
    (kind : r.kind=.P) (sides : 0<r.b.sides) (per : r.b.periodic=1) :
    (∃ c : Ordinary r.a.cuts r.a.ops.A r.a.ops.B, Ordinary.OnRow r.a c ∧ twoOriginal r.a.cuts ∧
      c.Positioned ∧ ∃ (f : FactorTurn s r.a.ops.A c.P c.x c.b)
        (f' : FactorTurn s (inverseWord s r.a.ops.B) (inverseWord s c.S) (inverseWord s c.y) c.reflectedRoot),
        commonL c <+: f.W ∧ commonR c <+: f'.W) ∨
    (∃ h : PrepInput r.a.cuts r.a.ops, r.a.cuts.X=h.P++h.v++h.S ∧
      r.a.cuts.right=h.S ∧ r.a.p.forward <:+ h.v ∧ w.mark <:+: r.a.p.forward) := by
  have src := r.source
  rw [kind] at src
  obtain ⟨_,arms,_,h,lit|ord|forward⟩ := src
  · obtain ⟨_,_,_,_,sp,_⟩ := lit
    exact (positive_sides_preclude_literal r sides sp).elim
  · obtain ⟨a,b,c₃,d,e,f,g,v,Y,_,_,ty,mid,below,sp⟩ := ord
    let c : Ordinary r.a.cuts r.a.ops.A r.a.ops.B :=
      ⟨h.P,h.x,h.t,h.u,h.S,h.y,h.z,h.a,h.v,h.Y,h.core,a,b,c₃,d,e,f,g,h.seam,below,ty,mid⟩
    have ct := r.counts
    simp only [Budget.tuple,Prod.mk.injEq] at ct
    have ar := ct.2.2.1
    change _=(if cut r.a 0<cut r.a 1 then 1 else 0)+(if cut r.a 5<cut r.a 6 then 1 else 0) at ar
    have ⟨left,right⟩ : cut r.a 0<cut r.a 1 ∧ cut r.a 5<cut r.a 6 := by
      split at ar <;> split at ar <;> first | exact ⟨by assumption,by assumption⟩ | omega
    have orig : twoOriginal r.a.cuts := by
      split at sp
      · assumption
      · constructor
        · rw [cut,cut,bd0] at left
          simpa [Layout.bd,Spelling.words,sp] using left
        · rw [cut,cut,bd6] at right
          simpa [Layout.bd,Spelling.words,sp,mid,Nat.add_assoc] using right
    rw [if_pos orig] at sp
    have on : Ordinary.OnRow r.a c := sp
    obtain ⟨i,hi⟩ := periodic_housed r full per 2 4 (Or.inl ⟨rfl,rfl⟩) (by simp [sp,Spelling.words])
    obtain ⟨hg,lo,up⟩ := Finset.mem_filter.mp hi
    have mw := mark_positive (w:=w)
    have text := parent_read r.a ⟨by unfold start;omega,(Finset.mem_filter.mp hg).2,by omega⟩ lo up
    rw [r.reads _ hg] at text
    have pos : c.Positioned := by
      refine ⟨?_,Ordinary.center_short r on floor left right⟩
      rw [←c.center_eq]
      change r.a.p=_ at on
      simpa [Spelling.words,on,Ordinary.d,Ordinary.p,Ordinary.l,Nat.add_assoc] using text
    have tight := r.hypotheses.1
    obtain ⟨⟨fl⟩,⟨fr⟩⟩ := c.both_factor_turns odd floor tight pos
    obtain ⟨_,le⟩ := left_common c odd floor tight pos fl
    obtain ⟨_,ri⟩ := right_common c odd floor tight pos fr
    exact Or.inl ⟨c,on,orig,pos,fl,fr,⟨_,le.symm⟩,⟨_,ri.symm⟩⟩
  · obtain ⟨pre,D,E,ρ,left,mid,sp,tail,_,right,_⟩ := forward
    have ax := (hyps s.val (by omega) (by decide) (by omega)).1
    have tg := h.seam.2.2.2.2.2.2.2.2.1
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
    exact Or.inr ⟨h,lit,same,by simpa [sp] using suff,by simpa [sp] using hit⟩

end

end BurnsideOdd.TenRows.EqualityRows
