import BurnsideOdd.LayLargeK

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.LayLarge

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide
  BurnsideOdd.FinWide

section Words

variable {α : Type*}

theorem frame_tail {C X Rest U W V Y w : List α} {N r : ℕ}
    (whole : C = X ++ GapMid.pw V (N+1) ++ Rest) (frame : C = U ++ GapMid.pw Y N ++ W)
    (hU : U.length = X.length + r) (hr : r < V.length) (pre : V.drop r <+: Y)
    (hw : w <+: Y) (lY : Y.length = V.length) (room : r + w.length ≤ V.length) :
    ∃ S, C = U ++ GapMid.pw Y N ++ w ++ S := by
  have e1 : C.drop (U ++ GapMid.pw Y N).length = W := by
    rw [frame]; exact List.drop_left
  have e2 : C.drop (U ++ GapMid.pw Y N).length = V.drop r ++ Rest := by
    have l : (U ++ GapMid.pw Y N).length = X.length + ((GapMid.pw V N).length + r) := by
      rw [List.length_append, GapMid.length_pw, GapMid.length_pw, hU, lY]; ring
    have pv : GapMid.pw V (N+1) = GapMid.pw V N ++ V := by
      rw [GapMid.pw_add]; simp [GapMid.pw]
    have eC : C = (X ++ GapMid.pw V N) ++ (V ++ Rest) := by
      rw [whole, pv]; simp only [List.append_assoc]
    have l2 : X.length + ((GapMid.pw V N).length + r) = (X ++ GapMid.pw V N).length + r := by
      rw [List.length_append]; ring
    rw [l, l2, ← List.drop_drop, eC, List.drop_left, List.drop_append_of_le_length hr.le]
  obtain ⟨t, ht⟩ := List.prefix_of_prefix_length_le hw pre (by rw [List.length_drop]; omega)
  refine ⟨t ++ Rest, ?_⟩
  have hW : W = w ++ t ++ Rest := by rw [← e1, e2, ← ht]
  rw [frame, hW]; simp only [List.append_assoc]

end Words

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

end BurnsideOdd.LayLarge
