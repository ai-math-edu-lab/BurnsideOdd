import BurnsideOdd.Tau10.RowConstruction_seam
import BurnsideOdd.Tau10.RowConstruction_donor

namespace BurnsideOdd.TenRows.RowConstruction

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E S47h WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} (a : Layout w)

theorem reader_tail {α : Type*} {C : RankCtx α} (ax : C.Axioms)
    {W U D tail : List α} (eq : W=U++D++tail) (short : S47.Short C 10 D)
    (read : Reader C W U) : Reads31 C (U++D) tail := by
  obtain ⟨b,hb,st,z,before,endp,fr,big,stream⟩ := read
  let L := U++D
  have bound : W.length=U.length+D.length+tail.length := by rw [eq]; simp only [List.length_append]
  have d : seg W U.length (U.length+D.length)=D := GapMid.seg_eq eq
  have uCost := piece ax hb fr (lo:=st) (hi:=U.length) rfl stream le_rfl (by omega)
  have dCost := piece ax hb fr d short before.le (by omega)
  have ll : L.length=U.length+D.length := List.length_append
  let h := z-L.length
  have long : 31*b.length < h := by dsimp only [h]; omega
  have room : h ≤ tail.length := by dsimp only [h]; omega
  have ne : L≠[] := fun e => by have := congrArg List.length e; simp only [List.length_nil] at this; omega
  let c := L.getLast ne
  have head : L = L.dropLast ++ [c] := (List.dropLast_append_getLast ne).symm
  have llen := congrArg List.length head
  simp only [List.length_append,List.length_singleton] at llen
  have output : W=L.dropLast++([c]++tail.take h)++tail.drop h := by
    change W=L++tail at eq
    rw [eq]; conv_lhs => rw [head]
    simp only [List.append_assoc,List.take_append_drop]
  have word := GapMid.seg_eq output
  have sz : ([c]++tail.take h).length=1+h := by simp only [List.length_append,List.length_singleton,List.length_take,min_eq_left room]
  rw [sz] at word
  refine ⟨b,hb,c,_,h,head,room,long,?_⟩
  rw [← word]
  exact S47.frac_sub fr (seg_sub _ (by omega) (by dsimp only [h]; omega))

def armPrefix (a : Layout w) (r : Bool) := if r then FreeGroup.invRev a.p.far else a.p.near

theorem u_reader_tail (floor : 377 ≤ n) (sp : UnpreparedSpelling a.cuts a.ops a.p) (r : Bool)
    (reader : Reader (ctxR s.val) (a.operand r) (armPrefix a r)) :
    Reads31 (ctxR s.val) (beforeTail a r) (s.val.dec (k+1) a.ops.A a.ops.B).X := by
  let d := s.val.dec (k+1) a.ops.A a.ops.B
  obtain ⟨ps,_,ae,be,tri,_⟩ := sp
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  cases r
  · change Reader _ _ a.p.near at reader; rw [ps] at reader
    exact reader_tail ax ae (S47.side_short ax ⟨_,_,_,tri,Or.inl rfl⟩) reader
  · change Reader _ _ (FreeGroup.invRev a.p.far) at reader; rw [ps] at reader
    have eq : FreeGroup.invRev a.ops.B=FreeGroup.invRev w.right++FreeGroup.invRev d.D₂++d.X :=
      (congrArg FreeGroup.invRev be).trans (by simp only [d,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc])
    change Reads31 _ (FreeGroup.invRev (d.D₂++w.right)) d.X
    rw [FreeGroup.invRev_append]
    apply reader_tail ax eq _ reader
    simpa only [d,ctxR_winv,ctxR_S] using LayLarge.short_winv s.val ax (S47.side_short ax ⟨_,_,_,tri,Or.inr (Or.inl rfl)⟩)

theorem u_readers_incompatible (floor : 377 ≤ n) (sp : UnpreparedSpelling a.cuts a.ops a.p) :
    ¬ (Reader (ctxR s.val) (a.operand false) (armPrefix a false) ∧
       Reader (ctxR s.val) (a.operand true) (armPrefix a true)) :=
  fun ⟨l,r⟩ => fixed_suffix a floor sp ⟨u_reader_tail a floor sp false l,u_reader_tail a floor sp true r⟩

end BurnsideOdd.TenRows.RowConstruction
