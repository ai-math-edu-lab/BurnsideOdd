import BurnsideOdd.Tau10.SlackRows_splits

namespace BurnsideOdd.TenRows.SlackRows

open Classical WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem grid_gap {i j : ℕ} (lt : i<j) : start w i+w.mark.length ≤ start w j := by
  have len := congrArg List.length w.pre.2.2.1.2.2.2.1
  simp only [List.length_rotate,List.length_append] at len
  have mul := Nat.mul_le_mul_right w.V.length (show i+1≤j by omega)
  simp only [Nat.add_mul,Nat.one_mul] at mul
  unfold start
  change _ + (GapMid.pw (w.a₀++w.a₁) w.mm ++ w.a₀).length ≤ _
  simp only [List.length_append]
  omega

private theorem monotone_bd (a : Layout w) : Monotone a.bd := by
  intro i j le
  have inc := List.take_prefix_take_left (l:=a.p.words) le
  obtain ⟨tail,eq⟩ := inc
  have sizes := congrArg (fun l : List (Wd m) => l.flatten.length) eq
  simp only [List.flatten_append,List.length_append] at sizes
  unfold Layout.bd project
  omega

private theorem monotone_visible : Monotone (visible w) := by intro i j h; unfold visible; omega

theorem split_order {a : Layout w} {i j l u : ℕ}
    (x : a.firstSplit i=some l) (y : a.firstSplit j=some u)
    (lt : l<u) : i<j ∧ start w i+w.mark.length ≤ start w j := by
  have lx : start w i < l ∧ l < start w i+w.mark.length := by
    simpa using List.find?_some (show (a.ordered.map Span.hi).find? _ = some l from x)
  have ly : start w j < u ∧ u < start w j+w.mark.length := by
    simpa using List.find?_some (show (a.ordered.map Span.hi).find? _ = some u from y)
  have ij : i<j := by
    rcases lt_trichotomy i j with ij|eq|ji
    · exact ij
    · subst j; rw [x] at y; simp at y; omega
    · have := grid_gap (w:=w) ji; omega
  exact ⟨ij,grid_gap ij⟩

theorem vacant_raw_marks (r : RealizedRow w true)
    (key : (r.kind,Budget.tuple r.b) ∈ ledger .p8Slack) (vacant : r.a.middleHousing=0) :
    ∀ c ∈ innerCuts r.a, ∃ i ∈ grid w, r.a.firstSplit i=some c ∧
      r.a.cuts.raw ≤ start w i ∧ start w i+w.mark.length ≤ r.a.cuts.rawEnd := by
  let a := r.a
  have ends := both_arms r key
  have b₀ : a.bd 0 = a.cuts.raw := by simp [Layout.bd,project]
  have b₆ : a.bd 6 = a.cuts.rawEnd := by
    have bound := a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
    change a.cuts.qq ≤ a.cuts.X.length at bound
    rw [a.spell] at bound
    have all : a.p.words.take 6 = a.p.words := by simp [Spelling.words,List.take]
    simp only [Layout.bd,all,project,ProductCuts.rawEnd,Nat.min_eq_right bound]
  change visible w (a.bd 0) < visible w (a.bd 1) ∧ visible w (a.bd 5) < visible w (a.bd 6) at ends
  rw [b₀,b₆] at ends
  have vmono : Monotone (fun j => visible w (a.bd j)) := monotone_visible.comp (monotone_bd a)
  have all := (vacant_cuts r key vacant).2
  intro c hc
  have bounds : visible w (a.bd 1) ≤ c ∧ c ≤ visible w (a.bd 5) := by
    change c ∈ innerCuts a at hc
    unfold innerCuts at hc
    split at hc <;> simp at hc <;> rcases hc with h|h|h|h <;> subst c <;>
      exact ⟨vmono (by decide),vmono (by decide)⟩
  obtain ⟨i,ig,fc,_,_⟩ := all c (by simp [nominal,hc])
  refine ⟨i,ig,fc,?_,?_⟩
  · by_cases l : a.cuts.raw ≤ w.q
    · change a.cuts.raw ≤ start w i
      unfold start; omega
    have nc : ¬a.clipped false := by change ¬(_ ∧ _); omega
    obtain ⟨i₀,_,f₀,_,_⟩ := all (visible w a.cuts.raw) (by change _ ∈ nominal a; simp [nominal,nc])
    have ord := split_order f₀ fc (by omega)
    have cut : visible w a.cuts.raw < start w i₀+w.mark.length := by
      exact (by simpa using List.find?_some (show (a.ordered.map Span.hi).find? _ = some _ from f₀) :
        start w i₀<visible w a.cuts.raw ∧ visible w a.cuts.raw<start w i₀+w.mark.length).2
    have er := ends.1
    change a.cuts.raw ≤ start w i
    unfold visible at er cut
    omega
  · have inside := (Finset.mem_filter.mp ig).2
    by_cases ri : stop w ≤ a.cuts.rawEnd
    · exact inside.trans ri
    have nc : ¬a.clipped true := by change ¬(_ ∧ _); omega
    obtain ⟨i₁,_,f₁,l₁,_⟩ := all (visible w a.cuts.rawEnd) (by change _ ∈ nominal a; simp [nominal,nc])
    have ord := split_order fc f₁ (by omega)
    have er := ends.2
    change start w i + w.mark.length ≤ a.cuts.rawEnd
    unfold visible at er l₁
    omega

end BurnsideOdd.TenRows.SlackRows
