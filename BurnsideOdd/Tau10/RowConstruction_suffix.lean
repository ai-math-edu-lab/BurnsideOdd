import BurnsideOdd.Tau10.RowConstruction_layout

namespace BurnsideOdd.TenRows.RowConstruction

open RankCtx RankR Ind S71 GapMid Sp12C WindowBranches

def Reads31 {α : Type*} (C : RankCtx α) (U tail : List α) : Prop :=
  ∃ c ∈ C.Root, ∃ z Q j, U = Q ++ [z] ∧ j ≤ tail.length ∧ 31*c.length < j ∧
    FracPower c ([z] ++ tail.take j)

theorem same_predecessor {α : Type*} {C : RankCtx α} (ax : C.Axioms) (tau : C.τ = 10)
    {U W tail : List α} (hu : Reads31 C U tail) (hw : Reads31 C W tail) :
    ∃ z P Q, U = P ++ [z] ∧ W = Q ++ [z] := by
  obtain ⟨c,hc,z,P,h,up,hl,big,fc⟩ := hu
  obtain ⟨d,hd,y,Q,j,wq,jl,large,fd⟩ := hw
  let l := min h j
  have restrict {a : List α} {x : α} {s : ℕ}
      (f : FracPower a ([x] ++ tail.take s)) (le : l ≤ s) :
      FracPower a ([x] ++ tail.take l) := by
    have sub : tail.take l <+: tail.take s := List.take_prefix_take_left le
    exact S47.frac_sub f ((List.prefix_append_right_inj [x]).mpr sub).isInfix
  have f := restrict fc (Nat.min_le_left h j)
  have g := restrict fd (Nat.min_le_right h j)
  have c₁ := S47.frac_sub f (List.suffix_append _ _).isInfix
  have c₂ := S47.frac_sub g (List.suffix_append _ _).isInfix
  have len : (tail.take l).length = l := by rw [List.length_take]; dsimp [l]; omega
  have eq : c.length = d.length := by
    by_cases le : h ≤ j
    · exact (ax.root_length_eq hc hd c₁ c₂ (by rw [tau,len]; dsimp [l]; omega)).symm
    · exact ax.root_length_eq hd hc c₂ c₁ (by rw [tau,len]; dsimp [l]; omega)
  have suf := TurnProp.period_suffix f g eq (ax.root_primitive c hc).length_pos
    (by rw [len]; dsimp [l]; omega) le_rfl
  have same : z = y := by simpa using suf.eq_of_length rfl
  exact ⟨z,P,Q,up,same ▸ wq⟩

theorem fixed_suffix {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
    (a : Layout w) (floor : 377 ≤ n) (sp : UnpreparedSpelling a.cuts a.ops a.p) :
    let d := s.val.dec (k+1) a.ops.A a.ops.B
    ¬ (Reads31 (ctxR s.val) (w.left++d.D₁) d.X ∧
       Reads31 (ctxR s.val) (FreeGroup.invRev (d.D₂++w.right)) d.X) := by
  dsimp only
  let d := s.val.dec (k+1) a.ops.A a.ops.B
  obtain ⟨_,_,_,_,_,rd⟩ := sp
  intro ⟨l,r⟩
  obtain ⟨z,P,Q,up,vq⟩ := same_predecessor (hyps s.val (by omega) (by decide) (by omega)).1 rfl l r
  have red : FreeGroup.IsReduced ((w.left++d.D₁) ++ FreeGroup.invRev
      (FreeGroup.invRev (d.D₂++w.right))) := by
    rw [FreeGroup.invRev_invRev,←rd]
    exact FreeGroup.isReduced_iff_reduce_eq.mpr FreeGroup.reduce.idem
  rw [up,vq,FreeGroup.invRev_append] at red
  exact Tower.not_isReduced_cancel (c:=z) (x:=P) (y:=FreeGroup.invRev Q)
    (by simpa only [List.append_assoc] using red)

end BurnsideOdd.TenRows.RowConstruction
