import BurnsideOdd.Tau10.RowConstruction_clipped

namespace BurnsideOdd.TenRows.RowConstruction

open Classical WindowBranches RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12E

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} (a : Layout w)

theorem coarse_cap (odd : n%2=1) (floor : 377 ≤ n) (tight : Tight s.val w.V) (old : Original a)
    (t : Trims a) : net t false+net t true ≤ 2*arms a+2*clips a := by
  have cap := (arm_caps a odd floor tight old t).1
  have per (r : Bool) : net t r ≤ 2*(a.arm r).live+2*bit (a.clipped r) := by
    by_cases empty : ((a.arm r).marks w).card=0
    · simp [net,empty]
    · obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
      rw [live_of_mark hi]
      have h := cap r
      by_cases cl : a.clipped r <;> simp only [cl,bit,ite_true,ite_false] at h ⊢ <;> omega
  have l := per false
  have r := per true
  unfold arms clips; omega

theorem u_counts (sp : UnpreparedSpelling a.cuts a.ops a.p) : sides a ≤ 1 ∧ periodic a=0 := by
  have eq := sp.1
  have nil1 := slot_dead a 3 (by simp [Spelling.words]) (by simp [eq,Spelling.words])
  have nil2 := slot_dead a 2 (by simp [Spelling.words]) (by simp [eq,Spelling.words])
  have nil3 := slot_dead a 4 (by simp [Spelling.words]) (by simp [eq,Spelling.words])
  simp only [sides,periodic,nil1,nil2,nil3,Nat.add_zero]
  exact ⟨by unfold Span.live bit;split <;> omega,trivial⟩

theorem empty4_counts (sp : PreparedSpelling a.cuts a.ops a.p true) : sides a ≤ 1 ∧ periodic a=0 := by
  obtain ⟨_,br⟩ := sp
  rcases br with ⟨bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
    ⟨_,d,e,ρ,_,_,eq,_,_,_,_,_,_,flag,_⟩
  · contradiction
  · contradiction
  obtain ⟨rfl,rfl⟩ := flag.mp rfl
  have nil1 := slot_dead a 1 (by simp [Spelling.words]) (by simp [eq,Spelling.words])
  have nil2 := slot_dead a 2 (by simp [Spelling.words]) (by simp [eq,Spelling.words])
  have nil3 := slot_dead a 4 (by simp [Spelling.words]) (by simp [eq,Spelling.words])
  simp only [sides,periodic,nil1,nil2,nil3,Nat.zero_add]
  exact ⟨by unfold Span.live bit;split <;> omega,trivial⟩

theorem u_saturation (floor : 377 ≤ n) (sp : UnpreparedSpelling a.cuts a.ops a.p) (t : Trims a)
    (cap : net t false+net t true ≤ 2+2*clips a) :
    flanks a+clips a=2 ∧ arms a=2 ∧ sides a=1 ∧ net t false+net t true=2+2*clips a := by
  let b := budget a floor (parents_u sp) t
  have demand := b.demand
  change 8+clips a ≤ net t false+net t true+flanks a+arms a+sides a+2*periodic a+min 1 (flanks a+clips a) at demand
  obtain ⟨side,per⟩ := u_counts a sp
  rw [per] at demand
  exact WindowLayout.unprepared_residue (counts_basic a).1 (counts_basic a).2.2.1 side cap (by omega)

end BurnsideOdd.TenRows.RowConstruction
