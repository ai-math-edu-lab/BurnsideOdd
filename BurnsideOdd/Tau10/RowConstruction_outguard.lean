import BurnsideOdd.Tau10.RowConstruction_oneframe

namespace BurnsideOdd.TenRows.RowConstruction

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} (a : Layout w)

theorem left_outguard (floor : 377≤n) (outside : w.q<a.cuts.raw) :
    ∃ P u S, (ctxR s.val).LongOcc 53 a.cuts.X P u S ∧ P.length+u.length≤a.cuts.pp ∧
      S47.Short (ctxR s.val) 10 (seg a.cuts.X (P.length+u.length) a.cuts.pp) := by
  have g : ∃ P u S E₂, Turned s.val (tieCR s.val) a.cuts.X P u S ∧ (ctxR s.val).Side E₂ ∧
      S=E₂++a.cuts.X.drop a.cuts.pp := by
    rcases a.edits.leftLanding with gd|land
    · exact gd
    · rcases a.cuts.guards.1.1.2 with gd | q
      · exact gd
      · change a.cuts.s₀≤w.q at q
        unfold ProductCuts.raw at outside;rw [land.1,List.length_nil] at outside;omega
  obtain ⟨P,u,S,D,tr,side,eq⟩ := g
  have qe := a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
  have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
  have sz := congrArg List.length tr.1.1
  rw [eq] at sz
  simp only [List.length_append,List.length_drop] at sz
  have rd : seg a.cuts.X (P.length+u.length) a.cuts.pp=D := by
    apply S71d.seg_eq (P:=P++u) (Q:=a.cuts.X.drop a.cuts.pp)
    · simpa only [List.append_assoc,eq] using tr.1.1
    · exact List.length_append.symm
    · simp only [List.length_append];omega
  exact ⟨P,u,S,tr.1,by omega,rd ▸ S47.side_short (hyps s.val (by omega) (by decide) (by omega)).1 side⟩

theorem right_outguard (floor : 377≤n) (outside : a.cuts.rawEnd<stop w) :
    ∃ P u S, (ctxR s.val).LongOcc 53 a.cuts.X P u S ∧ a.cuts.qq≤P.length ∧
      S47.Short (ctxR s.val) 10 (seg a.cuts.X a.cuts.qq P.length) := by
  have g : ∃ P u S, Turned s.val (tieCR s.val) a.cuts.X P u S ∧
      (a.cuts.pp<P.length → a.cuts.qq≤P.length ∧ SideBit s.val (seg a.cuts.X a.cuts.qq P.length)) ∧
      (a.cuts.qq≤P.length ∨ (P.length≤a.cuts.qq ∧ a.cuts.qq≤P.length+u.length ∧
        ∃ c ∈ (ctxR s.val).Root, FracPower c (seg a.cuts.X P.length a.cuts.qq))) := by
    rcases a.edits.rightLanding with gd|land
    · exact gd
    · rcases a.cuts.guards.1.1.1 with gd|endp
      · exact gd
      · change stop w≤a.cuts.s₃ at endp
        have sz := a.endSide;rw [land.1,List.length_nil] at sz;omega
  obtain ⟨P,u,S,tr,side,loc⟩ := g
  have before : a.cuts.pp<P.length := by
    by_contra! h
    rcases loc with le|⟨_,_,c,hc,fr⟩
    · have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
      have qe := a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
      have nil := GapMid.length_seg a.cuts.X pq qe
      have e : seg a.cuts.X a.cuts.pp a.cuts.qq=[] := List.length_eq_zero_iff.mp (by omega)
      apply copy_not_frac a floor;rw [e]; exact ⟨_,(pattern (w:=w) floor).root,0,List.nil_infix⟩
    · exact copy_not_frac a floor ⟨c,hc,S47.frac_sub fr (seg_sub _ h le_rfl)⟩
  obtain ⟨le,sd⟩ := side before
  exact ⟨P,u,S,tr.1,le,FinWide.sideBit_short (hyps s.val (by omega) (by decide) (by omega)).1 (by decide : 1≤10) le_rfl sd⟩

end BurnsideOdd.TenRows.RowConstruction
