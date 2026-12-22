import BurnsideOdd.Tau10.RowConstruction_patterns

namespace BurnsideOdd.TenRows.RowConstruction

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  (a : Layout w)

def Original (a : Layout w) := twoOriginal a.cuts ∨
  a.p.near=a.cuts.left ∧ a.p.far=a.cuts.right

theorem original_u (sp : UnpreparedSpelling a.cuts a.ops a.p) : Original a := by
  obtain ⟨p,eq,_⟩ := sp
  simp only [Prod.mk.injEq] at eq
  rw [Original,p]
  exact Or.inr ⟨eq.1.symm,eq.2.2.symm⟩

theorem original_p {flag} (sp : PreparedSpelling a.cuts a.ops a.p flag) : Original a := by
  obtain ⟨h,b⟩ := sp
  rcases b with ⟨_,l,r,_,p,_⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,eq⟩ |
    ⟨_,_,_,_,_,_,p,_⟩
  · exact Or.inr (p ▸ ⟨l.symm,r.symm⟩)
  · split at eq
    next orig => exact Or.inl orig
    next => exact Or.inr (eq ▸ ⟨rfl,rfl⟩)
  · exact Or.inr (p ▸ ⟨rfl,rfl⟩)

theorem original_positive (old : Original a) (r : Bool) (pos : (a.arm r).lo < (a.arm r).hi) :
    if r then a.cuts.left.length+a.cuts.middle.length < a.cuts.qq
      else a.cuts.pp < a.cuts.left.length := by
  have endSide := a.endSide
  obtain ⟨fw,st,_⟩ := a.cuts.win.1.2.2.2.1
  have X := fw.2.2.2.2.2.1.1
  have Xlen := congrArg List.length X
  simp only [List.length_append] at Xlen
  have eq := congrArg List.length a.spell
  simp only [Spelling.words,List.flatten_cons,List.flatten_nil,List.length_append,List.length_nil] at eq
  obtain ⟨b0,b6⟩ := bd_ends a
  have b1 : a.bd 1=project a.cuts a.p.near.length := by simp [Layout.bd,Spelling.words]
  have b5 : a.bd 5=project a.cuts (a.cuts.X.length-a.p.far.length) := by
    unfold Layout.bd; congr 1; simp [Spelling.words]; omega
  have vm := fun {l r : ℕ} (h : visible w l < visible w r) => (show l < r by unfold visible at h; omega)
  cases r
  · change a.cuts.pp < a.cuts.left.length
    change visible w (a.bd 0) < visible w (a.bd 1) at pos
    rw [b0,b1] at pos
    rcases old with ⟨ol,_⟩ | ⟨l,_⟩
    · have := vm ol; unfold project at this; omega
    · have := vm pos; rw [l] at this; unfold project at this; omega
  · change a.cuts.left.length+a.cuts.middle.length < a.cuts.qq
    change visible w (a.bd 5) < visible w (a.bd 6) at pos
    rw [b5,b6] at pos
    rcases old with ⟨_,orr⟩ | ⟨_,r⟩
    · have := vm orr; unfold project ProductCuts.rawEnd at this; omega
    · have := vm pos; rw [r] at this; unfold project ProductCuts.rawEnd at this; omega

theorem copy_not_frac (floor : 377 ≤ n) :
    ¬ (ctxR s.val).IsFrac (seg a.cuts.X a.cuts.pp a.cuts.qq) := by
  rintro ⟨b,hb,fr⟩
  obtain ⟨i,early,l,r⟩ := raw_four w floor a.cuts
  have gridmem (j : ℕ) (h : j≤8) : j ∈ grid w := by
    rw [grid_eq,Finset.mem_range]; omega
  let y := start w (i+3)+w.mark.length
  have low : w.q ≤ start w i := by unfold start; omega
  have bound := (Finset.mem_filter.mp (gridmem (i+3) early)).2
  have f : (ctxR s.val).IsFrac (seg (output w) (start w i) y) :=
    ⟨b,hb,S47.frac_sub fr (a.copy ▸ seg_sub _ l r)⟩
  have cap := fraction_housing floor low bound f
  let H := housed w (start w i) y
  have mono := start_mono w (show i ≤ i+3 by omega)
  have h0 : i ∈ H := Finset.mem_filter.mpr ⟨gridmem i (by omega),le_rfl,by dsimp [y]; omega⟩
  have h3 : i+3 ∈ H := Finset.mem_filter.mpr ⟨gridmem _ early,mono,le_rfl⟩
  exact (show i ≠ i+3 by omega) (Finset.card_le_one.mp cap _ h0 _ h3)

theorem guards (floor : 377 ≤ n) (old : Original a) (r : Bool)
    (live : (a.arm r).lo < (a.arm r).hi) :
    if r then ∃ P u S, Turned s.val (tieCR s.val) a.cuts.X P u S ∧ a.cuts.qq ≤ P.length ∧
      S47.Short (ctxR s.val) 10 (seg a.cuts.X a.cuts.qq P.length)
    else ∃ P u S, Turned s.val (tieCR s.val) a.cuts.X P u S ∧ P.length+u.length ≤ a.cuts.pp ∧
      S47.Short (ctxR s.val) 10 (seg a.cuts.X (P.length+u.length) a.cuts.pp) := by
  obtain ⟨_,st,rightS,_⟩ := a.cuts.win.1.2.2.2.1
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have ord := st.1.2.2.1
  have qe := st.1.2.2.2.1
  have pos : a.cuts.pp<a.cuts.qq := by
    obtain ⟨i,_,low,hi⟩ := raw_four w floor a.cuts
    have mono := start_mono w (show i ≤ i+3 by omega)
    have := mark_pos w
    unfold ProductCuts.rawEnd at hi; omega
  have original := original_positive a old r live
  cases r
  · obtain ⟨P,u,S,D,tr,side,eq⟩ := st.2 original pos
    have len := congrArg List.length tr.1.1
    rw [eq] at len
    simp only [List.length_append,List.length_drop] at len
    have old : seg a.cuts.X (P.length+u.length) a.cuts.pp = D := by
      apply S71d.seg_eq (P:=P++u) (Q:=a.cuts.X.drop a.cuts.pp)
      · simpa only [List.append_assoc,eq] using tr.1.1
      · exact List.length_append.symm
      · simp only [List.length_append]; omega
    exact ⟨P,u,S,tr,by omega,old ▸ S47.side_short ax side⟩
  · rcases rightS with ⟨P,u,S,tr,side,hpos⟩ | empty | early
    · have before : a.cuts.pp < P.length := by
        rcases hpos with q | ⟨_,_,c,hc,fc⟩
        · omega
        · by_contra! h
          exact copy_not_frac a floor ⟨c,hc,S47.frac_sub fc (seg_sub _ h le_rfl)⟩
      obtain ⟨after,sd⟩ := side before
      exact ⟨P,u,S,tr,after,FinWide.sideBit_short ax (by decide : 1≤10) le_rfl sd⟩
    · omega
    · change a.cuts.left.length+a.cuts.middle.length < a.cuts.qq at original; omega

end BurnsideOdd.TenRows.RowConstruction
