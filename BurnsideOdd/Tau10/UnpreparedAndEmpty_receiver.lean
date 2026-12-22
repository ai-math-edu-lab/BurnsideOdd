import BurnsideOdd.Tau10.UnpreparedAndEmpty_guard
import BurnsideOdd.Tau10.RowConstruction_donor

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open RankCtx RankR Ind GapMid S71 WindowBranches S47h

variable {α : Type*} {C : RankCtx α}

theorem receiver_line (ax : C.Axioms) (tau : C.τ = 10) {P T : List α}
    (blocked : ¬ RowConstruction.Reads31 C P T) {b : List α} (hb : b ∈ C.Root) {j : ℕ}
    (room : j ≤ T.length) (long : 31*b.length < j) (read : FracPower b (T.take j)) :
    ∃ c ∈ C.Root, ∃ m d U, c.length = b.length ∧ 31 ≤ m ∧ d <+: c ∧
      d.length < c.length ∧ j ≤ (GapMid.pw c m ++ d).length ∧
      T = (GapMid.pw c m ++ d) ++ U ∧ C.MaxOcc P (GapMid.pw c m ++ d) U := by
  let t := T.take j
  have tl : t.length = j := by simp [t,room]
  obtain ⟨P₀,x,y,U,left,right,mx⟩ := C.exists_maxOcc ⟨_,hb,read⟩ P (T.drop j)
  obtain ⟨b',hb',f⟩ := mx.1
  have len := ax.root_length_eq hb hb' read (S47.frac_sub f ⟨x,y,rfl⟩)
      (by rw [tau,show (T.take j).length=j from tl]; omega)
  have nil : x = [] := by
    by_contra ne
    let z := x.getLast ne
    have xx : x = x.dropLast ++ [z] := (List.dropLast_append_getLast ne).symm
    apply blocked
    refine ⟨b',hb',z,P₀++x.dropLast,j,?_,room,by omega,?_⟩
    · conv_lhs => rw [left,xx]
      simp only [List.append_assoc]
    · apply S47.frac_sub f
      exact ⟨x.dropLast,y,by
        conv_rhs => rw [xx]
        simp only [List.append_assoc]⟩
  subst x
  simp only [List.append_nil,List.nil_append] at left mx f
  subst P₀
  let u := t ++ y
  have ul : j ≤ u.length := by simp [u,tl]
  have pos := (ax.root_primitive _ hb').length_pos
  obtain ⟨phase,letters⟩ := f.letters
  let c := b'.rotate phase
  have cl : c.length = b'.length := List.length_rotate _ _
  let l := u.length / c.length
  let d := c.take (u.length % c.length)
  have literal : u = GapMid.pw c l ++ d := S71.block_of_reads (by omega) fun i hi =>
    (letters i hi).trans (BurnsideOdd.pw_rotate pos phase i).symm
  have word : T = u ++ U := by simp only [u,t,List.append_assoc,←right,List.take_append_drop]
  refine ⟨c,ax.root_rotate _ hb' _,l,d,U,cl.trans len,?_,List.take_prefix _ _,?_,?_,?_,?_⟩
  · apply (Nat.le_div_iff_mul_le (by omega : 0 < c.length)).2
    omega
  · have := Nat.mod_lt u.length (by omega : 0 < c.length)
    simp only [d,List.length_take]; omega
  · rwa [←literal]
  · rwa [←literal]
  · rwa [←literal]

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem operand_old (a : Layout w) (odd : n%2=1) (floor : 377 ≤ n) (r : Bool) :
    a.operand r ∈ (ctxR s.val).Can := by
  have old {X : Wd m} (can : X ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can) :
      X ∈ (ctxR s.val).Can :=
    ((N37.S.S71c.memCan_iff_H s.val (tieCR s.val) (s.val.dec (k+1))
      (N37.hyp_tieCRB s.val (by decide) (by omega) odd s.property.1)
      (by decide) (by omega) s.property.1).mp can).1.1
  cases r
  · exact old a.ops.fixedA
  · have can := old a.ops.fixedB
    rw [ctxR_Can] at can ⊢
    exact s.val.toTower.invRev_mem_can s.val.h7 le_rfl can

end BurnsideOdd.TenRows.UnpreparedAndEmpty
