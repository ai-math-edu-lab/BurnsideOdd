import BurnsideOdd.Tau10.RowConstruction_selection
import BurnsideOdd.Tau10.RowConstruction_charges

namespace BurnsideOdd.TenRows.RowConstruction

open WindowBranches RankCtx RankR Ind S71 S71c S71d GapMid RunCls Sp12C Sp12E

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  (a : Layout w)

theorem bd_mono : Monotone a.bd := by
  intro i j ij
  have h := (List.take_prefix_take_left (l:=a.p.words) ij).flatten.length_le
  unfold Layout.bd project
  omega

theorem bd_ends : a.bd 0 = a.cuts.raw ∧ a.bd 6 = a.cuts.rawEnd := by
  obtain ⟨_,st,_⟩ := a.cuts.win.1.2.2.2.1
  have last := st.1.2.2.2.1
  constructor
  · simp [Layout.bd,project]
  · change project a.cuts ((a.p.words.take 6).flatten.length) = _
    rw [List.take_of_length_le (by simp [Spelling.words]),← a.spell]
    unfold project ProductCuts.rawEnd; omega

inductive Partition : ℕ → List Span → ℕ → Prop
  | nil (x) : Partition x [] x
  | cons {l r e ss} : l ≤ r → Partition r ss e → Partition l (⟨l,r⟩::ss) e

theorem partition (a : Layout w) : Partition w.q a.pieces (stop w) := by
  have vm : Monotone (visible w) := by intro i j ij; unfold visible; omega
  have lq : visible w w.q = w.q := by unfold visible; omega
  have hq : w.q ≤ stop w := by unfold stop; omega
  have rq : visible w (stop w) = stop w := by unfold visible; omega
  have e : visible w a.cuts.s₃ ≤ stop w := by unfold visible; omega
  have b := bd_ends a
  have endSide := a.endSide
  have b0 : a.cuts.s₀ ≤ a.cuts.raw := by unfold ProductCuts.raw; omega
  have first : w.q ≤ visible w a.cuts.s₀ := Nat.le_max_left _ _
  have mono (i : ℕ) := vm (bd_mono a (Nat.le_succ i))
  change Partition _ [⟨visible w w.q,visible w a.cuts.s₀⟩,⟨visible w a.cuts.s₀,visible w a.cuts.raw⟩,
    ⟨visible w (a.bd 0),visible w (a.bd 1)⟩,⟨visible w (a.bd 1),visible w (a.bd 2)⟩,
    ⟨visible w (a.bd 2),visible w (a.bd 3)⟩,⟨visible w (a.bd 3),visible w (a.bd 4)⟩,
    ⟨visible w (a.bd 4),visible w (a.bd 5)⟩,⟨visible w (a.bd 5),visible w (a.bd 6)⟩,
    ⟨visible w a.cuts.rawEnd,visible w a.cuts.s₃⟩,⟨visible w a.cuts.s₃,visible w (stop w)⟩] _
  rw [lq,rq,← b.1,← b.2]
  exact .cons first (.cons (vm (b.1 ▸ b0)) (.cons (mono 0) (.cons (mono 1) (.cons (mono 2)
    (.cons (mono 3) (.cons (mono 4) (.cons (mono 5) (.cons (vm (by omega)) (.cons e (.nil _))))))))))

theorem Partition.bounds {l r : ℕ} {ss : List Span} (h : Partition l ss r) :
    ∀ I ∈ ss, l ≤ I.lo ∧ I.lo ≤ I.hi ∧ I.hi ≤ r := by
  have lr {x y : ℕ} {ps : List Span} (p : Partition x ps y) : x ≤ y := by
    induction p with
    | nil => exact le_rfl
    | cons le _ ih => exact le.trans ih
  induction h with
  | nil => simp
  | cons le tail ih =>
    intro I mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨le_rfl,le,lr tail⟩
    · obtain ⟨a,b,c⟩ := ih I rest
      exact ⟨le.trans a,b,c⟩

private theorem partition_label {l r x y : ℕ} {ss : List Span} (h : Partition l ss r)
    (lo : l ≤ x) (pos : x < y) (hi : y ≤ r) :
    (ss.map (fun I => bit (I.lo ≤ x ∧ y ≤ I.hi))).sum +
      bit (∃ I ∈ ss, I.lo < I.hi ∧ x < I.hi ∧ I.hi < y) = 1 := by
  classical
  induction h with
  | nil => omega
  | @cons l b e ss lb tail ih =>
    have after := tail.bounds
    by_cases bx : b ≤ x
    · have rest := ih bx hi
      have a : ¬ (l ≤ x ∧ y ≤ b) := by omega
      have c : ¬ (l < b ∧ x < b ∧ b < y) := by omega
      simpa [List.map_cons,List.sum_cons,bit,a,c] using rest
    · have no : ∀ I ∈ ss, ¬ (I.lo ≤ x ∧ y ≤ I.hi) := fun I hI => by
        have := (after I hI).1; omega
      have zero : (ss.map (fun I => bit (I.lo ≤ x ∧ y ≤ I.hi))).sum = 0 := by
        apply List.sum_eq_zero
        intro n hn
        obtain ⟨I,hI,rfl⟩ := List.mem_map.mp hn
        simp [bit,no I hI]
      by_cases yb : y ≤ b
      · have miss : ¬ ∃ I ∈ (⟨l,b⟩::ss : List Span), I.lo < I.hi ∧ x < I.hi ∧ I.hi < y := by
          rintro ⟨I,hi,_,_,early⟩
          rcases List.mem_cons.mp hi with rfl | later
          · exact (not_lt_of_ge yb) early
          · have := after I later; omega
        simp only [List.map_cons,List.sum_cons,zero,miss]
        simp [bit,lo,yb]
      · have hit : ∃ I ∈ (⟨l,b⟩::ss : List Span), I.lo < I.hi ∧ x < I.hi ∧ I.hi < y :=
          ⟨⟨l,b⟩,List.mem_cons_self,by dsimp; omega,by dsimp; omega,by dsimp; omega⟩
        simp only [List.map_cons,List.sum_cons,zero,hit]
        simp [bit,yb]

theorem split_iff (i : ℕ) : (a.firstSplit i).isSome ↔
    ∃ I ∈ a.pieces, I.lo < I.hi ∧ start w i < I.hi ∧ I.hi < start w i + w.mark.length := by
  simp only [Layout.firstSplit,List.find?_isSome,List.mem_map,decide_eq_true_eq,Layout.ordered,
    List.mem_filter]
  constructor
  · rintro ⟨c,⟨I,⟨inP,live⟩,rfl⟩,cut⟩
    exact ⟨I,inP,live,cut⟩
  · rintro ⟨I,inP,live,cut⟩
    exact ⟨I.hi,⟨I,⟨inP,live⟩,rfl⟩,cut⟩

theorem whole_partition :
    9 + delta w = (a.pieces.map (fun I => (I.marks w).card)).sum + a.splits.card := by
  classical
  let f := fun (I : Span) (i : ℕ) => bit (I.lo ≤ start w i ∧ start w i+w.mark.length ≤ I.hi)
  have piece (I : Span) : (I.marks w).card = ∑ i ∈ grid w, f I i := by
    simp [Span.marks,housed,Finset.card_filter,f,bit]
  have commute (ss : List Span) :
      (ss.map (fun I => (I.marks w).card)).sum = ∑ i ∈ grid w, (ss.map (fun I => f I i)).sum := by
    induction ss with
    | nil => simp
    | cons h t ih => simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih,piece h]
  have splitCard : a.splits.card = ∑ i ∈ grid w, bit (a.firstSplit i).isSome := by
    simp [Layout.splits,Finset.card_filter,bit]
  rw [commute,splitCard,← Finset.sum_add_distrib,← grid_card w,Finset.card_eq_sum_ones]
  apply Finset.sum_congr rfl
  intro i h
  have bounds := (Finset.mem_filter.mp h).2
  have p := mark_pos w
  have one := partition_label (partition a) (x:=start w i) (y:=start w i+w.mark.length)
    (by unfold start; omega) (by omega) bounds
  simpa only [f,← split_iff a i] using one.symm

end BurnsideOdd.TenRows.RowConstruction
