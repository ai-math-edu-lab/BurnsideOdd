import BurnsideOdd.Tau10.RowAssembly_row

namespace BurnsideOdd.TenRows.RowConstruction

open WindowBranches RankCtx RankR Ind S71 S71c S71d GapMid RunCls Sp12C Sp12E

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} (w : WindowBranches.Window s)

theorem lap_length : w.mark.length + w.G.length = w.V.length := by
  have h : w.V.rotate w.kr = w.mark ++ w.G := w.pre.2.2.1.2.2.2.1
  simpa only [List.length_rotate,List.length_append] using (congrArg List.length h).symm

theorem mark_pos : 0 < w.mark.length := by
  have data := w.pre.2.2.1
  have h₁ := List.length_pos_iff.mpr data.2.1
  have hm : 10 ≤ w.mm := data.2.2.1
  have hp : 1 ≤ (w.a₀ ++ w.a₁).length := by rw [List.length_append]; omega
  have le := Nat.mul_le_mul (show 1 ≤ w.mm by omega) hp
  change 0 < (w0 _ _ _).length
  rw [Sp12D.w0_length]
  omega

theorem grid_eq : grid w = Finset.range (9 + delta w) := by
  apply Finset.ext
  intro i
  have lap := lap_length w
  have phase := Nat.mod_lt w.kr w.pre.2.1.1.length_pos
  change (i ∈ (Finset.range 10).filter _) ↔ i ∈ Finset.range _
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
  change (i < 10 ∧ w.q + w.kr % w.V.length + i*w.V.length + w.mark.length ≤ w.q+10*w.V.length) ↔ i < 9 + (if w.kr % w.V.length ≤ w.G.length then 1 else 0)
  by_cases hi : i ≤ 8
  · have le := Nat.mul_le_mul_right w.V.length hi
    split <;> omega
  by_cases last : i = 9
  · subst i; split <;> omega
  split <;> omega

theorem grid_card : (grid w).card = 9 + delta w := by rw [grid_eq,Finset.card_range]

theorem window_segment :
    seg (output w) w.q (stop w) = GapMid.pw w.V 10 ∧ stop w ≤ (output w).length := by
  have dec := P719.decomp (output w) w.left w.right
  have word : P719.dM (output w) w.left w.right = w.L ++ GapMid.pw w.V 10 ++ w.R :=
    w.pre.2.2.2.1
  rw [word] at dec
  have eq : output w = (P719.lcp (output w) w.left ++ w.L) ++ GapMid.pw w.V 10 ++
      (w.R ++ P719.dQ (output w) w.left w.right) := by simpa only [List.append_assoc] using dec
  have pos : (P719.lcp (output w) w.left ++ w.L).length = w.q := List.length_append
  have read := GapMid.seg_eq eq
  rw [pos, length_pw] at read
  refine ⟨read,?_⟩
  have size := congrArg List.length eq
  simp only [List.length_append,length_pw] at size pos
  unfold stop
  omega

theorem grid_reads (i : ℕ) (hi : i ∈ grid w) :
    seg (output w) (start w i) (start w i + w.mark.length) = w.mark := by
  have hv := w.pre.2.1.1.length_pos
  have rot : w.V.rotate w.kr = w.mark ++ w.G := w.pre.2.2.1.2.2.2.1
  obtain ⟨U,W,frame,offset⟩ := CoreWide.block_of_midWide s.val _ (N:=9) w.kr hv w.pre.2.2.2.1
  change U.length = w.q + w.kr % w.V.length at offset
  obtain ⟨lt,fit⟩ := Finset.mem_filter.mp hi
  have ilt := Finset.mem_range.mp lt
  by_cases early : i < 9
  · obtain ⟨S,word,pos⟩ := CoreWide.core_word frame rot (j:=i) (K:=0) (by omega)
    have read := GapMid.seg_eq word
    rw [pos,List.length_rotate,GapMid.pat_zero,offset] at read
    exact read
  have last : i = 9 := by omega
  subst i
  have len : w.mark.length ≤ (w.V.drop (w.kr % w.V.length)).length := by
    unfold start stop at fit
    rw [List.length_drop]
    omega
  have both : w.mark <+: w.V.rotate w.kr := by rw [rot]; exact List.prefix_append _ _
  have part : w.V.drop (w.kr % w.V.length) <+: w.V.rotate w.kr := by
    rw [List.rotate_eq_drop_append_take_mod]; exact List.prefix_append _ _
  obtain ⟨rest,hr⟩ := List.prefix_of_prefix_length_le both part len
  have eq : output w = (U ++ GapMid.pw (w.V.rotate w.kr) 9) ++ w.mark ++ (rest ++ W) := by
    rw [← hr] at frame; simpa only [List.append_assoc] using frame
  have read := GapMid.seg_eq eq
  rw [List.length_append,length_pw,List.length_rotate,offset] at read
  exact read

theorem raw_four (floor : 377 ≤ n) (g : ProductCuts w) :
    ∃ i, i+3 ≤ 8 ∧ g.raw ≤ start w i ∧ start w (i+3) + w.mark.length ≤ g.rawEnd :=
  WindowLayout.raw_four s.val _ floor g.win.1.2.2.2.1

theorem tight_ten {p : Bool} (h : TightCase w p) : w.mm = 10 :=
  tight_mm s.val h.1 w.pre.2.2.1

end BurnsideOdd.TenRows.RowConstruction
