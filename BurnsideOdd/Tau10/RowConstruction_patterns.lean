import BurnsideOdd.Tau10.RowConstruction_budget

namespace BurnsideOdd.TenRows.RowConstruction

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  (a : Layout w)

theorem start_step (w : WindowBranches.Window s) (i : ℕ) : start w (i+1)=start w i+w.V.length := by
  simp only [start,Nat.add_mul,Nat.one_mul,Nat.add_assoc]

theorem start_mono (w : WindowBranches.Window s) : Monotone (start w) :=
  fun _ _ h => z_mono (start_step w) h

theorem pattern (floor : 377 ≤ n) :
    PatD (ctxR s.val) (w.V.rotate w.kr) w.mark w.G (w.a₀++w.a₁) :=
  patD_rotV s.val (hyps s.val (by omega) (by decide) (by omega)).1 w.pre.2.1 w.pre.2.2.1

theorem grid_run (i K : ℕ) (last : i+K ∈ grid w) :
    seg (output w) (start w i) (start w (i+K)+w.mark.length) = Pat (w.V.rotate w.kr) w.mark K := by
  have lt := Finset.mem_range.mp (Finset.mem_filter.mp last).1
  have fit := (Finset.mem_filter.mp last).2
  have endp := (window_segment w).2
  induction K generalizing i with
  | zero => simpa only [Nat.add_zero,GapMid.pat_zero] using grid_reads w i last
  | succ K ih =>
    have ij : i+1+K=i+(K+1) := by omega
    have rest := ih (i+1) (ij ▸ last) (by omega) (by rwa [ij])
    obtain ⟨U,W,frame,offset⟩ := CoreWide.block_of_midWide s.val _ (N:=9) w.kr w.pre.2.1.1.length_pos w.pre.2.2.2.1
    obtain ⟨S,word,pos⟩ := CoreWide.core_word frame (show w.V.rotate w.kr = w.V.rotate w.kr ++ [] by simp)
      (j:=i) (K:=0) (by omega)
    have lap := GapMid.seg_eq word
    change U.length=w.q+w.kr%w.V.length at offset
    simp only [Pat,GapMid.pw,List.replicate_zero,List.flatten_nil,List.nil_append,Nat.zero_add,
      List.length_rotate,pos,offset] at lap
    have join := seg_append (output w) (i:=start w i) (j:=start w (i+1))
      (k:=start w (i+(K+1))+w.mark.length) (start_mono w (by omega))
      (by have := start_mono w (show i + 1 ≤ i + (K+1) by omega); omega) (fit.trans endp)
    rw [← join,← ij,rest,start_step]
    change seg _ _ _ ++ _ = _
    have step : seg (output w) (start w i) (start w i+w.V.length) = w.V.rotate w.kr := lap
    rw [step]
    simp [Pat,GapMid.pw,List.replicate_succ,List.append_assoc]

theorem mark_span (I : Span) (K : ℕ) (many : K < (I.marks w).card) :
    ∃ i, i+K ∈ grid w ∧ I.lo ≤ start w i ∧ start w (i+K)+w.mark.length ≤ I.hi := by
  have target : I.marks w = inside (start w) w.mark.length 9 I.lo (min (stop w) I.hi) := by
    ext j
    change j ∈ (grid w).filter _ ↔ j ∈ (Finset.range (9+1)).filter _
    rw [Finset.mem_filter,Finset.mem_filter]
    change (j ∈ (Finset.range 10).filter _ ∧ _) ↔ _
    rw [Finset.mem_filter]; simp only [Finset.mem_range]; omega
  rw [target] at many
  by_contra! miss
  apply (Nat.not_le_of_lt many) (inside_card_le (start_step w) ?_)
  intro j hj l r
  have gi : j+K ∈ grid w := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩
  exact (miss j gi l).not_ge (by omega)

theorem visible_short (floor : 377 ≤ n) (tight : Tight s.val w.V) {x y : ℕ}
    (left : w.q ≤ x) (right : y ≤ stop w) : S47.Short (ctxR s.val) 12 (seg (output w) x y) := by
  have fr : FracPower w.V (seg (output w) x y) := ⟨10,by
    change _ <:+: GapMid.pw w.V 10
    rw [← (window_segment w).1]; exact seg_sub _ left right⟩
  have nr : w.V ∉ (ctxR s.val).Root := fun r => w.pre.2.1.2.2.2 ((mem_root _).1 r)
  exact LayoutReduction.tight_band12 (hyps s.val (by omega) (by decide) (by omega)).1 w.pre.2.1.1 nr tight _ fr

end BurnsideOdd.TenRows.RowConstruction
