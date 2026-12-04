import BurnsideOdd.Sp12AZAnch
import BurnsideOdd.Sp12WFinal2
import BurnsideOdd.Sp12VMatched

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AZ

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12U

variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))

theorem keep_after_core (hn : 449 ≤ n) {A Pre Y w G a P u S' : Wd m} {q : ℕ}
    (D : PatD (ctxR T) Y w G a) (H : (ctxR T).WordHyp 63 A) (frame : Pre++w <+: A)
    (og : (ctxR T).LongOcc 63 A P u S') (bf : P.length+u.length ≤ Pre.length)
    (succ : succOf P.length (TState.ofWord (ctxR T) 63 A).labels = some q)
    (after : Pre.length+w.length ≤ q) : Keep (ctxR T) A P.length q := by
  have K := ctxR_std T (by decide) (by omega)
  obtain ⟨R,hR⟩ := frame
  have e0 : Pat Y w 0 = w := by
    simp only [GapMid.Pat, GapMid.pw, List.replicate_zero, List.flatten_nil, List.nil_append]
  have hW : A = Pre++Pat Y w 0++R := by rw [e0]; exact hR.symm
  obtain ⟨v,ov⟩ := OccAt.of_label K.ax H (succOf_mem _ succ)
  have qe := ov.end_le
  have sep' := sep_win (show (ctxR T).S≤(ctxR T).τ from le_rfl) D (K:=0) (i:=0) le_rfl hW
    (lo:=P.length+u.length) (by omega) (hi':=q) (by omega) (by omega)
  obtain ⟨Q,Sq,oq,rfl⟩ := ov
  obtain ⟨_,x,k₀,y₀,b,eu,ou⟩ := TState.ofWord_occ_of_long K.ax H og
  obtain ⟨_,x',k',y',b',ev,ov⟩ := TState.ofWord_occ_of_long K.ax H oq
  rw [eu] at sep'
  exact (TState.sep_inert_kept K.ax K.S1 K.Sle K.τS (TState.ofWord_invG K.ax H)
    (TState.ofWord_nodup K.ax H) succ ou ov sep' (h71_gap_split K.ax H ou ov (by rw [←eu];omega))).1

end BurnsideOdd.Sp12AZ
