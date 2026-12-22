import BurnsideOdd.Tau10.EqualityRows_four_scans

namespace BurnsideOdd.TenRows.EqualityRows

open RankR RankCtx Ind S71 S71c S71d GapMid WindowBranches S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

open private take_seg from BurnsideOdd.Tau10.EqualityRows_common in
theorem guard_band {X W Co T T' P M root : Wd m} (floor : 377≤n)
    (ex : X=Co++T) (ew : W=Co++T') (rt : root∈(ctxR s.val).Root)
    (mark : GapMid.pw root 10 <:+: M) {Q U B E v : ℕ} (before : P.length≤Q)
    (width : 0<M.length) (qu : Q≤U) (ub : U+M.length≤B) (reserve : B+M.length+2*v≤E)
    (ce : E≤Co.length) (hU : seg X U (U+M.length)=M) (hB : seg X B (B+M.length)=M)
    (sh : ∀ a b, Q≤a → a≤b → b≤E → S47.Short (ctxR s.val) 12 (seg X a b))
    (nf : ∀ a b, Q≤a → a+2*v≤b → b≤E → ¬(ctxR s.val).IsFrac (seg X a b))
    (outer : ∀ i u, OccAt (ctxR s.val) 53 X i u → i<Q → i+u.length≤U) :
    ClipRest s X W Co P := by
  have xx : Co.length≤X.length := by rw [ex,List.length_append];omega
  obtain ⟨l,r,sp⟩ := mark
  have sz := congrArg List.length sp
  simp only [List.length_append] at sz
  have dec := GapMid.seg_split X l (GapMid.pw root 10++r) (by omega : B≤B+M.length) (by omega) (by
    rw [hB,←sp,List.append_assoc])
  have mid := GapMid.seg_split X (GapMid.pw root 10) r (by omega : B+l.length≤B+M.length) (by omega) dec.2
  let Z := X.take U++seg X U (B+l.length)++GapMid.pw root 10
  have e : Z=X.take (B+l.length+(GapMid.pw root 10).length) := by
    dsimp [Z];rw [←mid.1,take_seg _ (by omega) (by omega),take_seg _ (by omega) (by omega),mid.1]
  have len : Z.length=B+l.length+(GapMid.pw root 10).length := by
    rw [e,List.length_take,min_eq_left (by omega)]
  have ulen : (X.take U).length=U := by simp [List.length_take,min_eq_left (by omega : U≤X.length)]
  have sep : (ctxR s.val).Sep (seg X U (B+l.length)) := by
    refine ⟨GapMid.pw root 10,root,rt,⟨10,List.infix_refl _⟩,?_,by rw [length_pw];exact le_rfl⟩
    exact (sp ▸ (show GapMid.pw root 10 <:+: l++GapMid.pw root 10++r from ⟨l,r,rfl⟩)).trans
      (hU ▸ (show seg X U (U+M.length) <:+: seg X U (B+l.length) from seg_sub _ le_rfl (by omega)))
  refine ⟨X.take U,seg X U (B+l.length),root,?_,sep,rt,?_,?_⟩
  · change Z <+: Co
    apply List.prefix_of_prefix_length_le (e ▸ List.take_prefix _ _) (show Co <+: X from ⟨T,ex.symm⟩)
    omega
  · change P.length<Z.length;omega
  · letI := fbOrd m
    apply clip_core (C:=ctxR s.val) (θ:=53) (by decide) ex ew (Q:=Q) (E:=E) (E':=E) (v:=v)
      (U:=X.take U) (Z:=Z) ce le_rfl (by omega) (by omega) sh nf
    intro i u o hi _
    rw [ulen];exact outer i u o hi

end BurnsideOdd.TenRows.EqualityRows
