import BurnsideOdd.Tau10.EqualityRows_recut
import BurnsideOdd.Tau10.EqualityRows_equalityF
import BurnsideOdd.Tau10.SlackRows_signed
import BurnsideOdd.Tau10.SlackRows_inverse

namespace BurnsideOdd.TenRows.EqualityRows

open Classical RankR RankCtx Ind GapMid S71d WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem equality_ordinary (r : RealizedRow w true) (odd : n%2=1) (floor : 377≤n)
    (full : Full r.b) (kind : r.kind=.P) (sides : 0<r.b.sides) (per : r.b.periodic=1) :
    ∃ c : Ordinary r.a.cuts r.a.ops.A r.a.ops.B, Ordinary.OnRow r.a c ∧ c.Positioned := by
  rcases P_alternatives r odd floor full kind sides per with ⟨c,on,_,pos,_⟩ | ⟨h,lit,same,_,hit⟩
  · exact ⟨c,on,pos⟩
  · exact (no_equality_literal r odd floor kind h lit same hit).elim

theorem incident_marks (r : RealizedRow w true) (full : Full r.b) (kind : r.kind=.P)
    {v} (hv : v∈(r.a.slot 2).marks w) (nil : r.a.p.forward=[]) :
    ∃ a i t b, Cross w (cut r.a 1) a ∧ Cross w (cut r.a 2) i ∧
      Cross w (cut r.a 3) t ∧ Cross w (cut r.a 5) b ∧
      a ≤ i ∧ i<v ∧ v<t ∧ t ≤ b ∧
      (cut r.a 1<cut r.a 2 → a < i) ∧ (cut r.a 3<cut r.a 4 → t < b) ∧
      r.a.cuts.raw≤start w a ∧ start w b+w.mark.length≤r.a.cuts.rawEnd := by
  have hl := p_live r kind false
  have hr := p_live r kind true
  change cut r.a 0<cut r.a 1 at hl
  change cut r.a 5<cut r.a 6 at hr
  have eq : cut r.a 4=cut r.a 5 := by simp [cut,Layout.bd,Spelling.words,nil]
  obtain ⟨_,lo,hi⟩ := Finset.mem_filter.mp hv
  change cut r.a 2≤start w v at lo
  change start w v+w.mark.length≤cut r.a 3 at hi
  have mw := mark_positive (w:=w)
  have lm := cut_mono r.a (show 1≤2 by decide)
  have rm := cut_mono r.a (show 3≤4 by decide)
  have stop6 : cut r.a 6≤stop w := max_le (Nat.le_add_right ..) (min_le_right ..)
  obtain ⟨a,ea,xa⟩ := cut_cross r full 0 (by decide) hl (by change cut r.a 1<_;omega)
  obtain ⟨t,et,xt⟩ := cut_cross r full 2 (by decide) (by change cut r.a 2<cut r.a 3;omega)
    (by change cut r.a 3<_;omega)
  change chosenCut r.a a=cut r.a 1 at ea
  change Cross w (cut r.a 1) a at xa
  change chosenCut r.a t=cut r.a 3 at et
  change Cross w (cut r.a 3) t at xt
  obtain ⟨i,ei,xi⟩ : ∃ i, chosenCut r.a i=cut r.a 2 ∧ Cross w (cut r.a 2) i := by
    rcases lm.eq_or_lt with q|q
    · exact ⟨a,q ▸ ea,q ▸ xa⟩
    · exact cut_cross r full 1 (by decide) q (by change cut r.a 2<_;omega)
  obtain ⟨b,eb,xb⟩ : ∃ b, chosenCut r.a b=cut r.a 4 ∧ Cross w (cut r.a 4) b := by
    rcases rm.eq_or_lt with q|q
    · exact ⟨t,q ▸ et,q ▸ xt⟩
    · exact cut_cross r full 3 (by decide) q (by change cut r.a 4<_;omega)
  have mono {x y : ℕ} (h : x≤y) : start w x≤start w y := by
    unfold start; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  have sepL (q : cut r.a 1<cut r.a 2) := cross_order xa xi q (by rintro rfl;omega)
  have sepR (q : cut r.a 3<cut r.a 4) := cross_order xt xb q (by rintro rfl;omega)
  have raw := outer_marks_raw r full ea xa (eb.trans eq) (eq ▸ xb) hl hr
  have ai : a ≤ i := by
    by_contra! lt
    have := marks_order (w:=w) lt
    have := xa.2.1
    have := xi.2.2
    omega
  have tb : t ≤ b := by
    by_contra! lt
    have := marks_order (w:=w) lt
    have := xt.2.1
    have := xb.2.2
    omega
  exact ⟨a,i,t,b,xa,xi,xt,eq ▸ xb,ai,
    by by_contra! h;have := mono h;have := xi.2.1;omega,
    by by_contra! h;have := mono h;have := xt.2.2;omega,
    tb,sepL,sepR,raw⟩

open private bd0 bd6 from BurnsideOdd.Tau10.EqualityRows_edges in
theorem ordinary_coordinates (r : RealizedRow w true) (kind : r.kind=.P)
    {c : Ordinary r.a.cuts r.a.ops.A r.a.ops.B} (on : Ordinary.OnRow r.a c) :
    r.a.cuts.pp<c.l ∧ c.e<r.a.cuts.qq ∧ cut r.a 2=rawCut r.a.cuts c.d ∧
    cut r.a 3=rawCut r.a.cuts c.p := by
  have a := p_live r kind false
  have b := p_live r kind true
  change cut r.a 0<cut r.a 1 at a
  change cut r.a 5<cut r.a 6 at b
  rw [cut,cut,bd0] at a
  rw [cut,cut,bd6] at b
  change r.a.p=_ at on
  have cuts {t : ℕ} (lo : c.l≤t) (hi : t≤c.e) := projected_interior r.a.cuts lo hi
    (show visible w r.a.cuts.raw<visible w (project r.a.cuts c.l) by simpa [Layout.bd,Spelling.words,on,Ordinary.l] using a)
    (show visible w (project r.a.cuts c.e)<visible w r.a.cuts.rawEnd by
      simpa [Layout.bd,Spelling.words,on,Ordinary.e,Ordinary.p,Ordinary.d,Ordinary.l,Nat.add_assoc] using b)
  obtain ⟨ld,dp,pe,_⟩ := c.recut_lengths
  have dl := cuts ld (dp.trans pe)
  have pr := cuts (ld.trans dp) pe
  refine ⟨dl.1,dl.2.1,?_,?_⟩
  · simpa [cut,Layout.bd,Spelling.words,on,Ordinary.d,Ordinary.l,Nat.add_assoc] using dl.2.2
  · simpa [cut,Layout.bd,Spelling.words,on,Ordinary.p,Ordinary.d,Ordinary.l,Nat.add_assoc] using pr.2.2

end BurnsideOdd.TenRows.EqualityRows
