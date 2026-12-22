import BurnsideOdd.Tau10.RowConstruction_parents
import BurnsideOdd.Tau10.RowConstruction_price

namespace BurnsideOdd.TenRows.RowConstruction

open WindowBranches RankCtx RankR Ind S71 S71c S71d GapMid RunCls Sp12C Sp12E

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  (a : Layout w)

theorem slot_read (i : ℕ) (ok : i < a.p.words.length) {x y : ℕ} (pos : x < y)
    (lo : (a.slot i).lo ≤ x) (hi : y ≤ (a.slot i).hi) :
    seg (output w) x y <:+: a.p.words[i] := by
  let pre := (a.p.words.take i).flatten
  let post := (a.p.words.drop (i+1)).flatten
  let tile := a.p.words[i]
  have step : (a.p.words.take (i+1)).flatten = pre ++ tile := by
    simpa only [pre,tile,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil] using
      (congrArg List.flatten (List.take_concat_get' _ i ok)).symm
  have eq : a.cuts.X = pre ++ tile ++ post := by
    rw [← step,a.spell]; exact (List.flatten_append.symm.trans (congrArg List.flatten
      (List.take_append_drop (i+1) a.p.words))).symm
  have parent := GapMid.seg_eq eq
  have bp : a.bd i = project a.cuts pre.length := rfl
  have be : a.bd (i+1) = project a.cuts (pre.length+tile.length) := by
    unfold Layout.bd; rw [step,List.length_append]
  change visible w (a.bd i) ≤ x at lo
  change y ≤ visible w (a.bd (i+1)) at hi
  rw [bp] at lo
  rw [be] at hi
  unfold visible project at lo hi
  obtain ⟨_,st,_⟩ := a.cuts.win.1.2.2.2.1
  have pq := st.1.2.2.1
  have endp : a.cuts.rawEnd = a.cuts.raw+(a.cuts.qq-a.cuts.pp) := rfl
  change seg (output w) x y <:+: tile
  rw [raw_read a (by omega) pos.le (by omega),← parent]
  exact seg_sub _ (by omega) (by omega)

theorem no_side_mark (floor : 377 ≤ n) {D : Wd m} (side : SideBit s.val D)
    {I : Span} (read : ∀ i ∈ I.marks w, w.mark <:+: D) :
    I.marks w = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have sub := read i hi
  rcases side with rfl | ⟨E,hE,DE⟩
  · have := sub.length_le; have := mark_pos w; simp only [List.length_nil] at *; omega
  · have pow := GapMid.pw_infix_of_le (w.a₀++w.a₁) (show 10 ≤ w.mm from w.pre.2.2.1.2.2.1) w.a₀
    exact side_noPow s.val (hyps s.val (by omega) (by decide) (by omega)).1 hE DE w.pre.2.2.1.1
      (pow.trans sub)

theorem side_slot (floor : 377 ≤ n) (i : ℕ) (ok : i < a.p.words.length)
    (side : SideBit s.val a.p.words[i]) : (a.slot i).marks w = ∅ := by
  apply no_side_mark floor side
  intro j hj
  obtain ⟨gj,left,right⟩ := Finset.mem_filter.mp hj
  have len := mark_pos w
  exact grid_reads w j gj ▸ slot_read a i ok (by omega) left right

theorem facing_empty (floor : 377 ≤ n) :
    (Layout.span (w:=w) a.cuts.s₀ a.cuts.raw).marks w = ∅ ∧
    (Layout.span (w:=w) a.cuts.rawEnd a.cuts.s₃).marks w = ∅ := by
  obtain ⟨_,st,_⟩ := a.cuts.win.1.2.2.2.1
  obtain ⟨ord,bound,pq,last,eq,sl,sr,_⟩ := st.1
  have len := length_seg a.cuts.X pq last
  rw [List.append_assoc] at eq
  obtain ⟨left,right⟩ := seg_split _ _ _ ord bound eq
  have endSide := a.endSide
  obtain ⟨_,right⟩ := seg_split _ _ _ (by unfold ProductCuts.rawEnd ProductCuts.raw at endSide; omega) bound right
  change seg (output w) a.cuts.s₀ a.cuts.raw = _ at left
  change seg (output w) (a.cuts.raw+(seg a.cuts.X a.cuts.pp a.cuts.qq).length) a.cuts.s₃ = _ at right
  rw [len] at right
  have go (l e : ℕ) (D : Wd m) (side : SideBit s.val D) (rd : seg (output w) l e = D) :
      (Layout.span (w:=w) l e).marks w = ∅ := by
    apply no_side_mark floor side
    intro i hi
    obtain ⟨gi,lo,up⟩ := Finset.mem_filter.mp hi
    have pos := mark_pos w
    change visible w l ≤ start w i at lo
    change start w i+w.mark.length ≤ visible w e at up
    unfold visible at lo up
    rw [← grid_reads w i gi,← rd]
    exact seg_sub _ (by omega) (by omega)
  exact ⟨go _ _ _ sl left,go _ _ _ sr right⟩

theorem frac_slot (floor : 377 ≤ n) (i : ℕ) (ok : i < a.p.words.length)
    (frac : (ctxR s.val).IsFrac a.p.words[i]) : ((a.slot i).marks w).card ≤ (a.slot i).live := by
  let I := a.slot i
  by_cases live : I.lo < I.hi
  · obtain ⟨b,root,fr⟩ := frac
    have trueLive : (a.slot i).live=1 := ite_eq_left live
    rw [trueLive]
    apply fraction_housing floor (Nat.le_max_left _ _) _ ⟨b,root,S47.frac_sub fr (slot_read a i ok live le_rfl le_rfl)⟩
    change visible w _ ≤ stop w
    unfold visible stop; omega
  · have empty : I.marks w = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have le := (Finset.mem_filter.mp hj).2
      have pos := mark_pos w
      omega
    change (I.marks w).card ≤ _
    rw [empty]; simp

theorem slot_dead (i : ℕ) (ok : i < a.p.words.length) (nil : a.p.words[i]=[]) :
    (a.slot i).live=0 := by
  have eq := congrArg List.flatten (List.take_concat_get' _ i ok)
  simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,nil] at eq
  have cuts : a.bd i = a.bd (i+1) := congrArg (fun z => project a.cuts (List.length z)) eq
  simp [Layout.slot,Layout.span,Span.live,bit,cuts]

end BurnsideOdd.TenRows.RowConstruction
