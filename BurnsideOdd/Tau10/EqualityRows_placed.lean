import BurnsideOdd.Tau10.EqualityRows_reserves

namespace BurnsideOdd.TenRows.EqualityRows

open WindowBranches RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {A B : Wd m}

theorem projected_interior (g : ProductCuts w) {l e t : ℕ} (le : l≤t) (te : t≤e)
    (left : visible w g.raw < visible w (project g l))
    (right : visible w (project g e) < visible w g.rawEnd) :
    g.pp<l ∧ e<g.qq ∧ visible w (project g t) = rawCut g t := by
  dsimp [visible,project,ProductCuts.rawEnd,rawCut] at *;omega

open private bd0 bd6 from BurnsideOdd.Tau10.EqualityRows_edges in
theorem placed_five (r : RealizedRow w true) (floor : 377≤n) (full : Full r.b)
    (kind : r.kind=.P) (sides : r.b.sides=2) (per : r.b.periodic=1)
    {c : Ordinary r.a.cuts r.a.ops.A r.a.ops.B} (on : Ordinary.OnRow r.a c) :
    c.Positioned ∧ ∃ j, PosAt c j ∧ r.a.cuts.raw ≤ start w j ∧
      start w (j+4)+w.mark.length ≤ r.a.cuts.rawEnd := by
  have src := r.source
  rw [kind] at src
  obtain ⟨a,_,_,b⟩ := active_middle r src.2.1 sides
  change cut r.a 0 < cut r.a 1 at a
  change cut r.a 5 < cut r.a 6 at b
  have short := Ordinary.center_short r on floor a b
  change r.a.p=_ at on
  let g := r.a.cuts
  rw [cut,cut,bd0] at a
  rw [cut,cut,bd6] at b
  have cuts {t} (lo : c.l≤t) (hi : t≤c.e) :=
    projected_interior g lo hi
      (show visible w g.raw < visible w (project g c.l) by simpa [Layout.bd,Spelling.words,on,Ordinary.l] using a)
      (show visible w (project g c.e) < visible w g.rawEnd by
        simpa [Layout.bd,Spelling.words,on,Ordinary.e,Ordinary.p,Ordinary.d,Ordinary.l,Nat.add_assoc] using b)
  obtain ⟨ld,dp,pe,_⟩ := c.recut_lengths
  obtain ⟨pp,qq,zl⟩ := cuts (t:=c.l) le_rfl (by omega)
  have edge : cut r.a 1 = rawCut g c.l ∧ cut r.a 2 = rawCut g c.d ∧
      cut r.a 3 = rawCut g c.p ∧ cut r.a 4 = rawCut g c.e := by
    simpa [cut,Layout.bd,Spelling.words,on,Ordinary.e,Ordinary.p,Ordinary.d,Ordinary.l,Nat.add_assoc] using
      (show visible w (project g c.l)=_ ∧ visible w (project g c.d)=_ ∧
        visible w (project g c.p)=_ ∧ visible w (project g c.e)=_ from
        ⟨zl,(cuts ld (by omega)).2.2,(cuts (by omega) pe).2.2,(cuts (by omega) le_rfl).2.2⟩)
  obtain ⟨j,sl,sd,house,sp,se,rawL,rawR⟩ := ordinary_five r floor full kind sides per
  obtain ⟨hg,hi,he⟩ := Finset.mem_filter.mp house
  change cut r.a 2≤start w (j+2) at hi
  change start w (j+2)+w.mark.length≤cut r.a 3 at he
  have mark := mark_positive (w:=w)
  have text := parent_read r.a ⟨by unfold start;omega,(Finset.mem_filter.mp hg).2,by omega⟩ hi he
  rw [r.reads _ hg] at text
  have sub : w.mark <:+: c.center := by
    rw [←c.center_eq]
    simpa [Spelling.words,on,Ordinary.d,Ordinary.p,Ordinary.l,Nat.add_assoc] using text
  obtain ⟨g₁,sl⟩ := sl
  obtain ⟨_,sd⟩ := sd
  obtain ⟨_,sp⟩ := sp
  obtain ⟨g₄,se⟩ := se
  rw [edge.1] at sl
  rw [edge.2.1] at sd hi
  rw [edge.2.2.1] at sp he
  rw [edge.2.2.2] at se
  exact ⟨⟨sub,short⟩,j,⟨pp,qq,by unfold start;omega,(Finset.mem_filter.mp g₄).2,sl,sd,hi,he,sp,se⟩,rawL,rawR⟩

end BurnsideOdd.TenRows.EqualityRows
