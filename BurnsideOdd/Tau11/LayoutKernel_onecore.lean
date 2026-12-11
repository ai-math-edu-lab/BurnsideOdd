import BurnsideOdd.Tau11.LayoutKernel_shared
import BurnsideOdd.Tau11.LayoutKernel_ten

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLK7

open L510 RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X Sp12U
open CLPREP.Sp11 (PWin)
open CLPREP.Sp11.PWin

section Win
variable {m n r : ℕ}

theorem left_guard0 (d : PWin m n r) (hn : 413 ≤ n) {p : ℕ} (lo : d.pp≤p)
    (hi : p+d.w.length ≤ min d.qq d.l₀.length) (wp : 0 < d.w.length) :
    ∃ P u S, Turned d.T (tieCR d.T) d.X P u S ∧ P.length+u.length ≤ d.pp ∧
      S47.Short (ctxR d.T) 11 (seg d.X (P.length+u.length) d.pp) := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨P,u,S,D,tr,side,eq⟩ := d.stretch.2 (by omega) (by omega)
  have h := congrArg List.length tr.1.1
  rw [eq] at h
  simp only [List.length_append,List.length_drop] at h
  have qe := d.stretch.1.2.2.2.1
  have pq := d.stretch.1.2.2.1
  have stop : P.length+u.length+D.length=d.pp := by omega
  have old : seg d.X (P.length+u.length) d.pp=D := by
    apply S71d.seg_eq (P:=P++u) (Q:=d.X.drop d.pp)
    · simpa only [List.append_assoc,eq] using tr.1.1
    · exact List.length_append.symm
    · simpa only [List.length_append] using stop.symm
  exact ⟨P,u,S,tr,by omega,old ▸ FinWide.sideBit_short ax (by change 1≤11;decide) le_rfl (Or.inr ⟨D,side,List.infix_refl _⟩)⟩

theorem w_pos (d : PWin m n r) (hn : 413 ≤ n) : 0 < d.w.length := by
  have D := d.patData hn
  have := ((hyps d.T (by omega) (by decide) (by omega)).1.root_primitive _ D.root).length_pos
  have ht := D.t_le
  rw [ctxR_τ] at ht
  omega

end Win

end BurnsideOdd.CLK7
