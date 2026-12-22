import BurnsideOdd.Tau10.EqualityRows_positions

namespace BurnsideOdd.TenRows.EqualityRows

open Classical WindowBranches S71d

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem marked_between {i j u c d} (x : Cross w c i) (y : Cross w d j)
    (lt : i<u) (gt : u<j) : u ∈ housed w c d := by
  have lo := marks_order (w:=w) lt
  have hi := marks_order (w:=w) gt
  have ⟨_,_,b⟩ := x
  have ⟨hg,e,_⟩ := y
  obtain ⟨g,bnd⟩ := Finset.mem_filter.mp hg
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (gt.trans (Finset.mem_range.mp g)),
    by omega⟩,by omega,by omega⟩

private theorem chosen_order {a : Layout w} {i j c d}
    (x : chosenCut a i=c) (y : chosenCut a j=d) (p : Cross w c i) (q : Cross w d j)
    (h : c<d) : i<j := cross_order p q h (by rintro rfl; omega)

open private bd0 bd6 from BurnsideOdd.Tau10.EqualityRows_edges in
theorem outer_marks_raw {p} (r : RealizedRow w p) (full : Full r.b)
    {i j : ℕ} (xi : chosenCut r.a i=cut r.a 1) (x : Cross w (cut r.a 1) i)
    (yj : chosenCut r.a j=cut r.a 5) (y : Cross w (cut r.a 5) j)
    (armL : cut r.a 0 < cut r.a 1) (armR : cut r.a 5 < cut r.a 6) :
    r.a.cuts.raw ≤ start w i ∧ start w j+w.mark.length ≤ r.a.cuts.rawEnd := by
  have cap (t : ℕ) : cut r.a t ≤ stop w := max_le (Nat.le_add_right ..) (min_le_right ..)
  have base (t : ℕ) : w.q ≤ cut r.a t := le_max_left ..
  constructor
  · by_cases h : r.a.cuts.raw ≤ w.q
    · unfold start; omega
    have nc : ¬r.a.clipped false := by simpa [Layout.clipped] using
          (show ¬ (r.a.cuts.raw < w.q ∧ w.q < r.a.bd 1) by omega)
    have eq := (facing_equality r full).1 false
    have live : (facing r.a false).lo < (facing r.a false).hi := by
      by_contra hn
      simp [Span.live,bit,nc,hn] at eq
    have b : (facing r.a false).hi=cut r.a 0 := by simp [facing,Layout.span,cut,bd0]
    have mem : facing r.a false ∈ r.a.pieces := by simp [Layout.pieces,facing]
    obtain ⟨t,⟨ht,et⟩,_⟩ := boundary_label r full (List.mem_filter.mpr ⟨mem,decide_eq_true live⟩)
      (b ▸ armL.trans_le (cap 1))
    rw [b] at et
    have spec := chosen_spec r.a ht
    have xx : Cross w (cut r.a 0) t :=
      ⟨(Finset.mem_filter.mp ht).1,et ▸ spec.2.1,et ▸ spec.2.2.1⟩
    have before := chosen_order et xi xx x armL
    have := marks_order (w:=w) before
    have lt := xx.2.2
    simp only [cut,bd0,visible] at armL lt
    have := cap 1
    change max w.q (min r.a.cuts.raw (stop w)) < cut r.a 1 at armL
    omega
  · by_cases h : stop w ≤ r.a.cuts.rawEnd
    · exact ((Finset.mem_filter.mp y.1).2).trans h
    have six : cut r.a 6 = max w.q (min r.a.cuts.rawEnd (stop w)) := by simp [cut,bd6,visible]
    have q := base 5
    have ⟨t,et,xx⟩ := cut_cross r full 5 (by decide) armR (by change cut r.a 6 < _;omega)
    have after := chosen_order yj et y xx armR
    have := marks_order (w:=w) after
    have : start w t < cut r.a 6 := xx.2.1
    omega

theorem ordinary_five (r : RealizedRow w true) (floor : 377≤n) (full : Full r.b)
    (kind : r.kind=.P) (sides : r.b.sides=2) (per : r.b.periodic=1) :
    ∃ i, Cross w (cut r.a 1) i ∧ Cross w (cut r.a 2) (i+1) ∧
      i+2 ∈ (r.a.slot 2).marks w ∧ Cross w (cut r.a 3) (i+3) ∧
      Cross w (cut r.a 4) (i+4) ∧ r.a.cuts.raw ≤ start w i ∧
      start w (i+4)+w.mark.length ≤ r.a.cuts.rawEnd := by
  have src := r.source
  rw [kind] at src
  have ⟨hl,hs,ht,hr⟩ := active_middle r src.2.1 sides
  change cut r.a 0 < cut r.a 1 at hl
  change cut r.a 1 < cut r.a 2 at hs
  change cut r.a 3 < cut r.a 4 at ht
  change cut r.a 5 < cut r.a 6 at hr
  have ⟨nil,nL,nR⟩ := ordinary_sides r floor full kind sides per
  have eq : cut r.a 4 = cut r.a 5 := by simp [cut,Layout.bd,Spelling.words,nil]
  have empty : (r.a.slot 4).marks w = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have b := (Finset.mem_filter.mp hi).2
    change cut r.a 4 ≤ start w i ∧ start w i+w.mark.length ≤ cut r.a 5 at b
    have := mark_positive (w:=w)
    omega
  have count := (saturated r full).2.1.trans per
  unfold Layout.middleHousing at count
  rw [empty,Finset.union_empty] at count
  obtain ⟨v,only⟩ := Finset.card_eq_one.mp count
  have hv : v ∈ (r.a.slot 2).marks w := by simp [only]
  have ⟨_,lo,hi⟩ := Finset.mem_filter.mp hv
  change cut r.a 2 ≤ start w v at lo
  change start w v+w.mark.length ≤ cut r.a 3 at hi
  have mark := mark_positive (w:=w)
  have mid : cut r.a 2 < cut r.a 3 := by omega
  have end6 : cut r.a 6 ≤ stop w := max_le (Nat.le_add_right ..) (min_le_right ..)
  obtain ⟨a,ea,xa⟩ := cut_cross r full 0 (by decide) hl (by change cut r.a 1 < _;omega)
  obtain ⟨b,eb,xb⟩ := cut_cross r full 1 (by decide) hs (by change cut r.a 2 < _;omega)
  obtain ⟨c,ec,xc⟩ := cut_cross r full 2 (by decide) mid (by change cut r.a 3 < _;omega)
  obtain ⟨d,ed,xd⟩ := cut_cross r full 3 (by decide) ht (by change cut r.a 4 < _;omega)
  have ab := side_adjacent r (Or.inl rfl) xa xb (chosen_order ea eb xa xb hs) (by simpa using nL)
  have cd := side_adjacent r (Or.inr rfl) xc xd (chosen_order ec ed xc xd ht) (by simpa using nR)
  have bv : b<v := by
    by_contra! ge
    have : start w b < cut r.a 2 := xb.2.1
    rcases ge.eq_or_lt with e|lt
    · subst e;omega
    · have := marks_order (w:=w) lt;omega
  have vc : v<c := by
    by_contra! ge
    have : cut r.a 3 < start w c+w.mark.length := xc.2.2
    rcases ge.eq_or_lt with e|lt
    · subst e;omega
    · have := marks_order (w:=w) lt;omega
  have unique (u) (lt : b<u) (gt : u<c) : u=v := by
    have h : u ∈ (r.a.slot 2).marks w := marked_between xb xc lt gt
    simpa [only] using h
  have u1 := unique (b+1) (by omega) (by omega)
  have u2 := unique (c-1) (by omega) (by omega)
  have raw := outer_marks_raw r full ea xa (ed.trans eq) (eq ▸ xd) hl hr
  have ev : v=a+2 := by omega
  have e3 : c=a+3 := by omega
  have e4 : d=a+4 := by omega
  exact ⟨a,xa,ab ▸ xb,ev ▸ hv,e3 ▸ xc,e4 ▸ xd,raw.1,e4 ▸ raw.2⟩

end

end BurnsideOdd.TenRows.EqualityRows
