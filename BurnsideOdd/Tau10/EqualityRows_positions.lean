import BurnsideOdd.Tau10.EqualityRows_forward

namespace BurnsideOdd.TenRows.EqualityRows

open Classical WindowBranches RankR Ind S71 S71d GapMid Sp12E

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def cut (a : Layout w) (i : ℕ) := visible w (a.bd i)

def Cross (w : WindowBranches.Window s) (c i : ℕ) :=
  i ∈ grid w ∧ start w i < c ∧ c < start w i+w.mark.length

theorem cut_cross {p} (r : RealizedRow w p) (full : Full r.b) (j : ℕ)
    (lt : j<6) (live : cut r.a j < cut r.a (j+1)) (bound : cut r.a (j+1) < stop w) :
    ∃ i, chosenCut r.a i=cut r.a (j+1) ∧ Cross w (cut r.a (j+1)) i := by
  have mem : r.a.slot j ∈ r.a.pieces := List.mem_append_left _
    (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr lt)))
  obtain ⟨i,⟨hi,eq⟩,_⟩ := boundary_label r full (List.mem_filter.mpr ⟨mem,decide_eq_true live⟩) bound
  have h := chosen_spec _ hi
  change chosenCut r.a i=cut r.a (j+1) at eq
  exact ⟨i,eq,(Finset.mem_filter.mp hi).1,eq ▸ h.2.1,eq ▸ h.2.2.1⟩

theorem ordinary_sides (r : RealizedRow w true) (floor : 377≤n) (full : Full r.b)
    (kind : r.kind=.P) (sides : r.b.sides=2) (per : r.b.periodic=1) :
    r.a.p.forward=[] ∧ ¬w.mark <:+: r.a.p.side₁ ∧ ¬w.mark <:+: r.a.p.side₂ := by
  obtain ⟨h,a,b,c,d,e,f,g,v,Y,first,ty,_,_,sp⟩ := ordinary_only r floor full kind sides per
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have hD : (ctxR s.val).Side c := ⟨_,_,_,ty.triD,Or.inr (Or.inr rfl)⟩
  have hE : (ctxR s.val).Side g := ⟨_,_,_,ty.triE,Or.inr (Or.inr rfl)⟩
  have no {u v' : Wd m} (side : (ctxR s.val).Side u) (sub : v' <:+: u)
      (hit : w.mark <:+: v') : False :=
    GapMid.side_noPow s.val ax side sub pat.root (pat.pow.trans hit)
  have sub (u l t : Wd m) : P719.dM u l t <:+: u :=
    ⟨_,_,(by simpa only [List.append_assoc] using (P719.decomp u l t).symm)⟩
  split at sp <;> rw [sp]
  · exact ⟨rfl,no hD (sub ..),no hE (sub ..)⟩
  · exact ⟨rfl,no hD (List.infix_refl _),no hE (List.infix_refl _)⟩

theorem side_read {p} (r : RealizedRow w p) {i j : ℕ} (which : j=1 ∨ j=3)
    (inSlot : i ∈ (r.a.slot j).marks w) :
    w.mark <:+: (if j=1 then r.a.p.side₁ else r.a.p.side₂) := by
  let a := r.a
  have ⟨hg,lo,hi⟩ := Finset.mem_filter.mp inSlot
  have read := r.reads i hg
  have pos := mark_positive (w:=w)
  have sub := parent_read a ⟨by unfold start;omega,(Finset.mem_filter.mp hg).2,by omega⟩ lo hi
  rw [read] at sub
  have take1 : seg a.cuts.X (a.p.words.take 1).flatten.length (a.p.words.take 2).flatten.length =
      a.p.side₁ := by
    have spell : a.cuts.X = a.p.near ++ a.p.side₁ ++ (a.p.ordinary++a.p.side₂++a.p.forward++a.p.far) := by
      simpa [Spelling.words,List.append_assoc] using a.spell
    simpa [Spelling.words] using GapMid.seg_eq spell
  have take3 : seg a.cuts.X (a.p.words.take 3).flatten.length (a.p.words.take 4).flatten.length =
      a.p.side₂ := by
    have spell : a.cuts.X = (a.p.near++a.p.side₁++a.p.ordinary) ++ a.p.side₂ ++ (a.p.forward++a.p.far) := by
      simpa [Spelling.words,List.append_assoc] using a.spell
    simpa [Spelling.words,Nat.add_assoc] using GapMid.seg_eq spell
  rcases which with rfl|rfl
  · exact take1 ▸ sub
  · exact take3 ▸ sub

theorem cross_order {i j c d} (x : Cross w c i) (y : Cross w d j) (cd : c<d)
    (ne : i≠j) : i<j := by
  by_contra! ge
  have h := marks_order (w:=w) (lt_of_le_of_ne ge (Ne.symm ne))
  obtain ⟨_,l,_⟩ := x
  obtain ⟨_,_,t⟩ := y
  omega

theorem side_adjacent {p} (r : RealizedRow w p) {i j t : ℕ} (side : t=1 ∨ t=3)
    (first : Cross w (cut r.a t) i) (next : Cross w (cut r.a (t+1)) j)
    (inc : i<j) (free : ¬w.mark <:+: (if t=1 then r.a.p.side₁ else r.a.p.side₂)) :
    j=i+1 := by
  by_contra bad
  have ij : i+1<j := by omega
  have x := marks_order (w:=w) (show i < i+1 by omega)
  have y := marks_order (w:=w) ij
  have pos := mark_positive (w:=w)
  obtain ⟨hg,lo,hi⟩ := next
  obtain ⟨_,lo',hi'⟩ := first
  obtain ⟨jlt,endj⟩ := Finset.mem_filter.mp hg
  have jlt' := Finset.mem_range.mp jlt
  apply free (side_read r (i:=i+1) side _)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩,?_,?_⟩
  · change cut r.a t ≤ _; omega
  · change _ ≤ cut r.a (t+1); omega

end

end BurnsideOdd.TenRows.EqualityRows
