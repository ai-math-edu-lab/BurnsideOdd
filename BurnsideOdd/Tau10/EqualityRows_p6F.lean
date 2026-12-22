import BurnsideOdd.Tau10.EqualityRows_one

namespace BurnsideOdd.TenRows.EqualityRows

open Classical WindowBranches

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem two_on_one (r : RealizedRow w true) (one : r.b.arms=1) (total : r.b.marks=2) :
    ∃ d, 1<((r.a.arm d).marks w).card := by
  have c := r.counts
  simp only [Budget.tuple,Prod.mk.injEq] at c
  have marks := c.2.2.2.2.2
  by_contra! small
  have dead (d : Bool) (off : ¬(r.a.arm d).lo < (r.a.arm d).hi) : net r.trims d=0 := by
    have emp : ((r.a.arm d).marks w)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr;intro i hi
      have b := (Finset.mem_filter.mp hi).2
      change (r.a.arm d).lo ≤ start w i ∧ start w i+w.mark.length ≤ (r.a.arm d).hi at b
      have := mark_positive (w:=w);omega
    simp [net,emp]
  have lim (d) : net r.trims d≤1 := (Nat.sub_le ..).trans (small d)
  have ct := c.2.2.1
  unfold Span.live bit at ct
  split at ct <;> split at ct <;>
    first | omega | rename_i _ h;have := dead true h;have := lim false;omega
          | rename_i h _;have := dead false h;have := lim true;omega

private theorem periodic_clip (r : RealizedRow w true) (floor : 377≤n) (kind : r.kind=.F)
    (full : Full r.b) (one : r.b.arms=1) (per : r.b.periodic=1) (cl : r.b.clips=1)
    (four : r.b.marks=4) : False := by
  obtain ⟨d,clip,other,many,witness⟩ := inner_witness r one cl four
  have view := separated_clip r floor full (periodic_separates r per) clip other many
  obtain ⟨fixed,P,u,S,h,t,_,_⟩ := witness
  simp only [ite_true,view.endAt] at t
  cases fixed
  · exact raw_entrant_false r floor full other view h t
  · exact fixed_entrant_false view (periodic_factor r floor kind one per full other view) h t

private theorem periodic_anchor (r : RealizedRow w true) (odd : n%2=1) (floor : 377≤n) (kind : r.kind=.F)
    (full : Full r.b) (one : r.b.arms=1) (per : r.b.periodic=1) (cl : r.b.clips=0)
    (two : r.b.marks=2) : False := by
  obtain ⟨d,many⟩ := two_on_one r one two
  have c := r.counts
  simp only [Budget.tuple,Prod.mk.injEq] at c
  have nc (e) : ¬r.a.clipped e := by
    intro yes;have eq := c.2.1;cases e <;> simp [cl,bit,yes] at eq <;> omega
  obtain ⟨view,org,pow⟩ := separated_anchor r floor full cl (periodic_separates r per) many
  exact anchored_protection r odd floor full (nc d) (nc (!d)) (periodic_factor r floor kind one per full
    (nc (!d)) view) view org pow

theorem clip_one_side (floor : 377≤n) : PLeaf10 m n (.F,0,1,1,1,1,4) := by
  intro k s w r key
  have full := full_of_group r (Or.inl (by rw [key];decide))
  simp only [Budget.tuple,Prod.mk.injEq] at key
  exact periodic_clip r floor key.1 full key.2.2.2.1 key.2.2.2.2.2.1 key.2.2.1 key.2.2.2.2.2.2

theorem anchor_one_side (odd : n%2=1) (floor : 377≤n) : PLeaf10 m n (.F,1,0,1,1,1,2) := by
  intro k s w r key
  have full := full_of_group r (Or.inl (by rw [key];decide))
  simp only [Budget.tuple,Prod.mk.injEq] at key
  exact periodic_anchor r odd floor key.1 full key.2.2.2.1 key.2.2.2.2.2.1 key.2.2.1 key.2.2.2.2.2.2

theorem clip_fraction (floor : 377≤n) : PLeaf10 m n (.F,1,1,1,0,1,4) := by
  intro k s w r key
  have full := full_of_group r (Or.inl (by rw [key];decide))
  simp only [Budget.tuple,Prod.mk.injEq] at key
  exact periodic_clip r floor key.1 full key.2.2.2.1 key.2.2.2.2.2.1 key.2.2.1 key.2.2.2.2.2.2

theorem anchor_fraction (odd : n%2=1) (floor : 377≤n) : PLeaf10 m n (.F,2,0,1,0,1,2) := by
  intro k s w r key
  have full := full_of_group r (Or.inl (by rw [key];decide))
  simp only [Budget.tuple,Prod.mk.injEq] at key
  exact periodic_anchor r odd floor key.1 full key.2.2.2.1 key.2.2.2.2.2.1 key.2.2.1 key.2.2.2.2.2.2

theorem p6F (odd : n%2=1) (floor : 377≤n) : PGroup10 m n .p6F := by
  intro key member
  simp only [ledger,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact clip_one_side floor
  · exact anchor_one_side odd floor
  · exact clip_fraction floor
  · exact clip_two_sides floor
  · exact anchor_fraction odd floor
  · exact anchor_two_sides odd floor

end

end BurnsideOdd.TenRows.EqualityRows
