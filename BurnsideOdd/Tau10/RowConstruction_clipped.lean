import BurnsideOdd.Tau10.RowConstruction_block

namespace BurnsideOdd.TenRows.RowConstruction

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  (a : Layout w)

theorem clipped_pair (odd : n%2=1) (floor : 377 ≤ n) (r : Bool) (cl : a.clipped r) (t : Trims a)
    {K j : ℕ} (B : ArmBlock a r K) (jp : 1 ≤ j) (jk : j+1 ≤ K)
    (outer : j=2 ∨ (debit t r).card=0) (inner : K=j+3 ∨ t.inner r=0) : False := by
  have hit := LayoutReduction.prefix_pair_hit10 s.val s.property.1 odd floor B.pat jk B.zpre B.apre
    B.scan B.fixed B.turn (B.before.trans (Nat.le_add_right ..))
  obtain ⟨W,mem,b,v,oc,lo,hi⟩ := hit
  obtain ⟨f,eq⟩ : ∃ f : Bool, W=if f then a.operand r else a.rawWord r := by
    rcases List.mem_cons.mp mem with e | e
    · exact ⟨false,e⟩
    · exact ⟨true,List.mem_singleton.mp e⟩
  obtain ⟨R,spell⟩ : B.H++Pat B.Y B.M K <+: W := by rw [eq]; cases f; exact B.zpre; exact B.apre
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have mw := B.pat.w_le
  have pow := B.pat.t_le
  have mp := mark_pos w; rw [← B.markLen] at mp
  have jpY := Nat.mul_le_mul_right B.Y.length jp
  simp only [Nat.one_mul] at jpY
  have jkY := Nat.mul_le_mul_right B.Y.length jk
  simp only [Nat.add_mul,Nat.one_mul] at jkY lo
  have near := B.nearEnd
  have far := B.farEnd
  let O := a.armOrigin r
  let E := O+(a.arm r).size
  change O ≤ B.H.length at near
  change _ ≤ E at far
  have egt : O<E := by omega
  have be : b<E := by omega
  have pos : O<b+v.length := by omega
  have early (sb : b ≤ B.H.length) := Loc4.occ_leftK ax B.pat (by omega : 1≤K) spell.symm oc sb
  obtain ⟨P,S,high,loc⟩ := oc
  have occ : OccAt (ctxR s.val) 53 W b v := ⟨P,S,high,loc⟩
  have fixedHigh := eq ▸ high
  by_cases before : b ≤ O
  · rcases outer with two | zero
    · rw [two] at hi
      have := early (before.trans near); omega
    · let d := min E (b+v.length)-max O b
      have entry : a.entry r false d := ⟨f,P,v,S,fixedHigh,by change P.length ≤ O ∧ O < P.length+v.length; omega,
        by change d=min E _-max O _; rw [loc],by dsimp [d]; omega⟩
      have maxO := (t.maxOuter r cl).2 d entry
      have cover : B.H.length+B.M.length ≤ O+t.outer r := by dsimp only [d] at maxO; omega
      have nonempty := Finset.card_pos.mpr (B.debitFirst t cl cover); omega
  by_cases endp : b+v.length ≤ E
  · obtain ⟨c,hc,fr,big⟩ := high.2.2
    have sub : v <:+: seg W O E := by
      rw [← GapMid.seg_eq high.1]; exact seg_sub _ (by omega) (by omega)
    have sh := B.band f
    rw [← eq] at sh
    exact (Nat.not_lt_of_ge big) (sh c hc v sub fr)
  rcases inner with enough | zero
  · subst K
    rw [Nat.add_mul] at far
    by_cases sb : b ≤ B.H.length
    · have := early sb; omega
    · have after := Inert.occ_rightK ax B.pat spell.symm occ (by omega) (by rw [Nat.add_mul]; omega)
      rw [Nat.add_mul] at after; omega
  · let d := min E (b+v.length)-max O b
    have entry : a.entry r true d := ⟨f,P,v,S,fixedHigh,by change P.length < E ∧ E ≤ P.length+v.length; omega,
      by change d=min E _-max O _; rw [loc],by dsimp [d]; omega⟩
    have maxI := (t.maxInner r cl).2 d entry
    dsimp only [d] at maxI; omega

theorem clipped_caps (odd : n%2=1) (floor : 377 ≤ n) (tight : Tight s.val w.V) (old : Original a)
    (r : Bool) (cl : a.clipped r) (t : Trims a) :
    net t r ≤ 4 ∧ (t.inner r=0 → net t r ≤ 2) := by
  have eq := net_add_debit a t r
  have block := arm_block a odd floor tight old r
  have impossible {K j : ℕ} (many : K<((a.arm r).marks w).card) (jp : 1≤j) (jk : j+1≤K)
      (o : j=2 ∨ (debit t r).card=0) (i : K=j+3 ∨ t.inner r=0) :=
    clipped_pair a odd floor r cl t (block K many).some jp jk o i
  by_cases z : (debit t r).card=0
  · constructor
    · by_contra! bad
      exact impossible (K:=4) (j:=1) (by omega) (by decide) (by decide) (Or.inr z) (Or.inl rfl)
    · intro nil
      by_contra! bad
      exact impossible (K:=2) (j:=1) (by omega) (by decide) (by decide) (Or.inr z) (Or.inr nil)
  · constructor
    · by_contra! bad
      exact impossible (K:=5) (j:=2) (by omega) (by decide) (by decide) (Or.inl rfl) (Or.inl rfl)
    · intro nil
      by_contra! bad
      exact impossible (K:=3) (j:=2) (by omega) (by decide) (by decide) (Or.inl rfl) (Or.inr nil)

theorem arm_caps (odd : n%2=1) (floor : 377 ≤ n) (tight : Tight s.val w.V) (old : Original a)
    (t : Trims a) :
    (∀ r, net t r ≤ if a.clipped r then 4 else 2) ∧
    (∀ r, a.clipped r → t.inner r=0 → net t r ≤ 2) := by
  constructor
  · intro r
    split
    next cl => exact (clipped_caps a odd floor tight old r cl t).1
    next anch => exact (Nat.sub_le ..).trans (anchored_cap a odd floor tight old r anch)
  · intro r cl
    exact (clipped_caps a odd floor tight old r cl t).2

end BurnsideOdd.TenRows.RowConstruction
