import BurnsideOdd.Tau10.RowConstruction_udonors
import BurnsideOdd.Tau10.RowConstruction_wordend
import BurnsideOdd.Tau10.RowConstruction_ffactors
import BurnsideOdd.Tau10.RowAssembly_rowX

namespace BurnsideOdd.TenRows.ExtendedRealization

open RowConstruction

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private def ComparisonsFor (kind : Family) (p : Bool) (a : Layout w) (t : Trims a) (b : Budget) : Prop :=
  (∀ r, net t r ≤ if a.clipped r then 4 else 2) ∧
  (∀ r, a.clipped r → t.inner r = 0 → net t r ≤ 2) ∧ Caps p b ∧
  match kind with
    | .U => p = false ∧ UPlacement a t ∧ UnpreparedSpelling a.cuts a.ops a.p
    | .F => p = true ∧ b.arms ≤ 1 ∧ ∃ flag, PreparedSpelling a.cuts a.ops a.p flag
    | .P => p = true ∧ b.arms = 2 ∧ b.marks ≤ 2*b.clips ∧ PreparedSpelling a.cuts a.ops a.p false
    | .E => p = true ∧ b.arms = 2 ∧ b.sides ≤ 1 ∧ b.periodic = 0 ∧
      b.marks ≤ 2+2*b.clips ∧ PreparedSpelling a.cuts a.ops a.p true

private theorem row_for {kind : Family} (floor : 377 ≤ n) {p : Bool} (hp : TightCase w p)
    (a : Layout w) (parents : Parents w a.p) (t : Trims a)
    (cmp : ComparisonsFor kind p a t (budget a floor parents t)) : ∃ row : RealizedRow w p, row.a = a ∧ row.kind = kind := by
  obtain ⟨ac,no,cap,src⟩ := cmp
  refine ⟨⟨a,t,budget a floor parents t,kind,hp,?_,grid_card w,grid_reads w,raw_four w floor a.cuts,
    actual_arms a floor parents t,?_,terminal_one a floor t (terminal_read a floor t),
    terminal_read a floor t,price a floor t,split_bound a,(middle_counts a floor parents).2.1,
    tally a floor parents t,ac,no,cap,src⟩,rfl,rfl⟩
  · exact tight_ten w hp
  · rfl

variable (a : Layout w)

theorem f_regularX (odd : n%2=1) (floor : 377 ≤ n) (hp : TightCase w true) {flag}
    (sp : PreparedSpelling a.cuts a.ops a.p flag) (t : Trims a) (one : arms a ≤ 1)
    (regular : arms a = 0 ∨ ((flanks a+clips a≠2 ∨ periodic a=0 ∨ sides a=0) ∧
      (sides a≠2 ∨ periodic a≠1))) : ∃ row : RealizedRow w true, row.a = a ∧ row.kind = .F := by
  let p := parents_p floor sp
  let b := budget a floor p t
  have old := original_p a sp
  have ⟨ac,nc⟩ := arm_caps a odd floor hp.1 old t
  have coarse := coarse_cap a odd floor hp.1 old t
  apply row_for floor hp a p t
  refine ⟨ac,nc,?_,rfl,one,flag,sp⟩
  change Caps true b
  have ob : b.arms≤1 := one
  simp only [Caps,ite_true,ob]
  change _ ≤ _ ∧ (flanks a+clips a=2 → 0<periodic a → 0<sides a →
    net t false+net t true ≤ 2*clips a) ∧
    (sides a=2 → periodic a=1 → net t false+net t true ≤ 2*clips a)
  exact ⟨coarse,by omega,by omega⟩

theorem u_two_clipsX (odd : n%2=1) (floor : 377 ≤ n) (hp : TightCase w false)
    (sp : UnpreparedSpelling a.cuts a.ops a.p) (both : ∀ r, a.clipped r) (t : Trims a) :
    ∃ row : RealizedRow w false, row.a = a ∧ row.kind = .U := by
  have old := original_u a sp
  obtain ⟨ac,nc⟩ := arm_caps a odd floor hp.1 old t
  have cap := two_clip_six a odd floor hp.1 old both t (u_readers_incompatible a floor sp)
  have clipsEq : clips a=2 := by simp [clips,bit,both]
  have norm := u_counts a sp
  obtain ⟨r,high,low,nil,clear⟩ := u_two_clip_sites a odd floor hp sp both t
  have site : UPlacement a t := by
    refine ⟨fun i ne => False.elim (ne (both i)),?_,?_,r,Or.inr ⟨both r,high,Or.inr ⟨both (!r),low⟩⟩⟩
    · intro i _ hi
      have same : i=r := by cases i <;> cases r <;> simp_all
      subst i
      have count := net_add_debit a t (!r)
      exact u_clip_donor a odd floor hp.1 sp both t r high (by omega)
    · intro i _ two
      have same : i=(!r) := by cases i <;> cases r <;> simp_all
      exact same ▸ clear
  let par := parents_u sp
  apply row_for floor hp a par t
  refine ⟨ac,nc,?_,rfl,site,sp⟩
  change sides a≤1 ∧ periodic a=0 ∧ net t false+net t true≤2+2*clips a
  exact ⟨norm.1,norm.2,by omega⟩

theorem p_two_clips_of_blockedX (odd : n%2=1) (floor : 377 ≤ n) (hp : TightCase w true)
    (sp : PreparedSpelling a.cuts a.ops a.p false) (both : ∀ r, a.clipped r) (t : Trims a)
    (blocked : ∀ r, ¬Reader (ctxR s.val) (a.operand r) (armPrefix a r)) :
    ∃ row : RealizedRow w true, row.a = a ∧ row.kind = .P := by
  have co := two_clip_four a odd floor hp.1 (original_p a sp) both t blocked
  have ce : clips a=2 := by simp [clips,bit,both]
  have ar : arms a=2 := by have := (counts_basic a).2; omega
  have ⟨ac,nc⟩ := arm_caps a odd floor hp.1 (original_p a sp) t
  let par := parents_p floor sp
  let b := budget a floor par t
  have cost : b.marks≤2*b.clips := by change net t false+net t true≤2*clips a; omega
  apply row_for floor hp a par t
  refine ⟨ac,nc,?_,rfl,ar,cost,sp⟩
  change Caps true b
  have armsTwo : b.arms=2 := ar
  simp only [Caps,ite_true,armsTwo,show ¬(2:ℕ)≤1 by decide,ite_false]
  exact Or.inl cost

theorem empty4_pairX (odd : n%2=1) (floor : 377≤n) (hp : TightCase w true)
    (sp : PreparedSpelling a.cuts a.ops a.p true) (t : Trims a) (two : arms a=2) :
    ∃ row : RealizedRow w true, row.a = a ∧ row.kind = .E := by
  have old := original_p a sp
  have co := pair_cap a odd floor hp.1 old two t (empty4_readers floor sp)
  obtain ⟨side,per⟩ := empty4_counts a sp
  obtain ⟨ac,nc⟩ := arm_caps a odd floor hp.1 old t
  let par := parents_p floor sp
  let b := budget a floor par t
  have cost : b.marks≤2+2*b.clips := co
  apply row_for floor hp a par t
  refine ⟨ac,nc,?_,rfl,two,side,per,cost,sp⟩
  change Caps true b
  have ar : b.arms=2 := two
  simp only [Caps,ite_true,ar,show ¬(2:ℕ)≤1 by decide,ite_false]
  exact Or.inr ⟨side,per,cost⟩

theorem p_pairX (odd : n%2=1) (floor : 377≤n) (hp : TightCase w true)
    (sp : PreparedSpelling a.cuts a.ops a.p false) (t : Trims a) (two : arms a=2) :
    ∃ row : RealizedRow w true, row.a = a ∧ row.kind = .P := by
  have old := original_p a sp
  have no := p_factors floor sp (ordinary_visible floor hp.1 (live_pair a two))
  by_cases both : ∀ r,a.clipped r
  · exact p_two_clips_of_blockedX a odd floor hp sp both t no
  obtain ⟨ac,nc⟩ := arm_caps a odd floor hp.1 old t
  have endcap (r : Bool) : net t r≤2*bit (a.clipped r) := by
    by_cases cl : a.clipped r
    · have other : ¬a.clipped (!r) := by intro opp; apply both; intro i;cases i <;> cases r <;> simp_all
      by_cases many : 1<net t r
      · simpa [bit,cl] using nc r cl (clip_nil a floor hp.1 old two t r cl other many (no r))
      · simp [bit,cl];omega
    · simp [bit,cl];by_contra! pos
      exact no r (positive_reader a odd floor hp.1 old two t r cl (by omega))
  have co : net t false+net t true≤2*clips a := by
    have l := endcap false;have h := endcap true;unfold clips;omega
  let par := parents_p floor sp
  let b := budget a floor par t
  have cost : b.marks≤2*b.clips := co
  apply row_for floor hp a par t
  refine ⟨ac,nc,?_,rfl,two,cost,sp⟩
  change Caps true b
  have ar : b.arms=2 := two
  simp only [Caps,ite_true,ar,show ¬(2:ℕ)≤1 by decide,ite_false]
  exact Or.inl cost

theorem u_completeX (odd : n%2=1) (floor : 377≤n) (hp : TightCase w false)
    (sp : UnpreparedSpelling a.cuts a.ops a.p) (t : Trims a) : ∃ row : RealizedRow w false, row.a = a ∧ row.kind = .U := by
  by_cases both : ∀ r,a.clipped r
  · exact u_two_clipsX a odd floor hp sp both t
  have old := original_u a sp
  have block := u_readers_incompatible a floor sp
  have two : arms a=2 := by
    have coarse := coarse_cap a odd floor hp.1 old t
    have maxA := (counts_basic a).2.2.1
    by_contra! bad
    exact bad (u_saturation a floor sp t (by omega)).2.1
  have alive := live_pair a two
  have cap := pair_cap a odd floor hp.1 old two t block
  have sat := (u_saturation a floor sp t cap).2.2.2
  have ⟨ac,nc⟩ := arm_caps a odd floor hp.1 old t
  have other (r : Bool) (cl : a.clipped r) : ¬a.clipped (!r) := by
    intro opp;apply both;intro i;cases i <;> cases r <;> simp_all
  have clear (r : Bool) (cl : a.clipped r) (v : net t r=2) : t.inner r=0 := by
    have opp := other r cl
    have pos : 0<net t (!r) := by
      cases r <;> simp only [Bool.not_false,Bool.not_true] at * <;> simp_all only [clips,bit,ite_true,ite_false] <;> omega
    have caps := other_cap a odd floor hp.1 old two t (!r) opp pos block
    simp only [Bool.not_not,cl,ite_true] at caps
    exact caps.2 v
  have placement : UPlacement a t := by
    refine ⟨fun r anch v => anchor_donor a odd floor hp.1 sp t r anch (arm_edge a alive r) v,
      fun r cl v => clip_mixed_donor a odd floor hp.1 sp t r cl (other r cl) alive v,
      fun r cl v => innermost_clear a floor hp.1 t r cl (clear r cl v) v.ge,?_⟩
    push_neg at both
    obtain ⟨r,anch⟩ := both
    have h := ac r
    simp only [anch,ite_false] at h
    have mirror : net t r+net t (!r)=net t false+net t true := by cases r <;> simp [Nat.add_comm]
    by_cases cc : a.clipped (!r)
    · have clipsEq : clips a=1 := by cases r <;> simp_all [clips,bit]
      by_cases pos : 0<net t r
      · have cap' := other_cap a odd floor hp.1 old two t r anch pos block
        simp only [cc,ite_true] at cap'
        exact ⟨r,Or.inl ⟨anch,by omega,Or.inr ⟨cc,by omega⟩⟩⟩
      · exact ⟨!r,Or.inr ⟨cc,by omega,Or.inl ⟨by simpa,by simpa using (show net t r=0 by omega)⟩⟩⟩
    · have clipsEq : clips a=0 := by cases r <;> simp_all [clips,bit]
      by_cases pos : 0<net t r
      · have cap' := other_cap a odd floor hp.1 old two t r anch pos block
        simp only [cc,ite_false] at cap'
        exact ⟨r,Or.inl ⟨anch,by omega,Or.inl ⟨cc,cap'⟩⟩⟩
      · exact ⟨!r,Or.inl ⟨cc,by omega,Or.inl ⟨by simpa,by simpa using (show net t r=0 by omega)⟩⟩⟩
  obtain ⟨side,per⟩ := u_counts a sp
  apply row_for floor hp a (parents_u sp) t
  exact ⟨ac,nc,⟨side,per,cap⟩,rfl,placement,sp⟩

theorem f_completeX (odd : n%2=1) (floor : 377≤n) (hp : TightCase w true) {flag : Bool}
    (sp : PreparedSpelling a.cuts a.ops a.p flag) (t : Trims a) (one : arms a≤1) :
    ∃ row : RealizedRow w true, row.a = a ∧ row.kind = .F := by
  by_cases hard : HardF a
  swap
  · apply f_regularX a odd floor hp sp t one
    unfold HardF at hard
    omega
  have old := original_p a sp
  have pos : 0<sides a ∧ 0<periodic a := by rcases hard with h|h <;> omega
  have no : ∀ r, ¬Reader (ctxR s.val) (a.operand r) (armPrefix a r) := by
    cases flag
    · exact f_factors a floor hp.1 hard sp
    · have := (empty4_counts a sp).2;omega
  have mid : ∃ i, 1≤ i ∧ i≤4 ∧ (a.slot i).lo<(a.slot i).hi := by
    by_cases sl : (a.slot 1).lo<(a.slot 1).hi
    · exact ⟨1,by decide,by decide,sl⟩
    refine ⟨3,by decide,by decide,?_⟩
    unfold sides Span.live bit at pos;split_ifs at pos <;> omega
  have ⟨ac,nc⟩ := arm_caps a odd floor hp.1 old t
  have per (r : Bool) : net t r≤2*bit (a.clipped r) := by
    by_cases positive : 0<net t r
    swap
    · omega
    obtain ⟨i,mem⟩ := Finset.card_pos.mp (lt_of_lt_of_le positive (Nat.sub_le ..))
    have live : (a.arm r).lo<(a.arm r).hi := by
      have := (Finset.mem_filter.mp mem).2;have := mark_pos w;omega
    have edge := one_edge a r live mid
    by_cases cl : a.clipped r
    · simp only [bit,ite_eq_left cl,Nat.mul_one]
      by_cases many : 2<net t r
      swap
      · omega
      have cnt := net_add_debit a t r
      have zero : t.inner r=0 := by
        by_contra nz
        exact no r (entry_reader a floor hp.1 r (by omega) edge
          (fun _ _ _ => clip_no_raw a odd floor hp.1 old t r cl mid)
          ((t.maxInner r cl).1.resolve_left nz))
      exact nc r cl zero
    · exact False.elim (no r (anchor_reader a odd floor hp.1 old r cl edge mem))
  have cost : net t false+net t true≤2*clips a := by
    have l := per false;have h := per true;unfold clips;omega
  let par := parents_p floor sp
  let b := budget a floor par t
  apply row_for floor hp a par t
  refine ⟨ac,nc,?_,rfl,one,flag,sp⟩
  change Caps true b
  have ob : b.arms≤1 := one
  simp only [Caps,ite_true,ob]
  exact ⟨coarse_cap a odd floor hp.1 old t,fun _ _ _ => cost,fun _ _ => cost⟩

end BurnsideOdd.TenRows.ExtendedRealization
