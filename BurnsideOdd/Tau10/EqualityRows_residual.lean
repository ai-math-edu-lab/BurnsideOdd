import BurnsideOdd.Tau10.EqualityRows_left_rows

namespace BurnsideOdd.TenRows.EqualityRows

open Classical RankR WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def rightKeys : List Key := [(.F,2,0,1,2,1,0),(.P,2,0,2,1,1,0),(.P,1,1,2,1,1,2),(.P,1,1,2,2,1,1)]

def IncidentRight (r : RealizedRow w true) : Prop :=
  cut r.a 5<cut r.a 6 ∧ cut r.a 3<cut r.a 4 ∧ ¬r.a.clipped true ∧
    r.a.edits.gap<(labels r.a.cuts).length

theorem remaining_right (r : RealizedRow w true) (odd : n%2=1) (floor : 377≤n)
    (key : (r.kind,Budget.tuple r.b)∈rightKeys) : IncidentRight r := by
  have all : (r.kind,Budget.tuple r.b)∈ledger .p7Equality := by
    simp only [rightKeys,List.mem_cons,List.not_mem_nil,or_false] at key
    rcases key with h|h|h|h <;> simp [ledger,h]
  have full := full_of_group r (Or.inr (Or.inr all))
  have ct := r.counts
  simp only [Budget.tuple,Prod.mk.injEq] at ct
  have ac := ct.2.2.1
  have sc := ct.2.2.2.1
  have cc := ct.2.1
  change r.b.arms=(if cut r.a 0<cut r.a 1 then 1 else 0)+(if cut r.a 5<cut r.a 6 then 1 else 0) at ac
  change r.b.sides=(if cut r.a 1<cut r.a 2 then 1 else 0)+(if cut r.a 3<cut r.a 4 then 1 else 0) at sc
  have finish (a : cut r.a 5<cut r.a 6) (b : cut r.a 3<cut r.a 4) (nc : ¬r.a.clipped true) : IncidentRight r :=
    ⟨a,b,nc,((live_edits r full).2 nc).2⟩
  have one (kind : r.kind=.P) (ar : r.b.arms=2) (side : r.b.sides=1) (per : r.b.periodic=1)
      (ends : r.b.flanks+r.b.clips=2) (price : r.b.marks=2*r.b.clips) : IncidentRight r := by
    have noL (l : cut r.a 1<cut r.a 2) : False := by
      by_cases cl : r.a.clipped false
      · exact incident_clip r odd floor full kind (by omega) per price (Or.inl ⟨l,cl⟩)
      · exact equality_left_P r odd floor full ends kind (by omega) per cl l
    have right : cut r.a 3<cut r.a 4 := by split_ifs at sc <;> first | assumption | contradiction | omega
    exact finish (p_live r kind true) right
      (fun cl => incident_clip r odd floor full kind (by omega) per price (Or.inr ⟨right,cl⟩))
  simp only [rightKeys,List.mem_cons,List.not_mem_nil,or_false] at key
  rcases key with f|a|b|c
  · have noL := equality_left_F r odd floor f
    simp only [Budget.tuple,Prod.mk.injEq] at f
    obtain ⟨_,_,zero,arm,side,_⟩ := f
    apply finish
    · split_ifs at ac <;> first | contradiction | assumption | omega
    · exact (sides_live r side).2
    · intro cl
      simp [bit,cl,zero] at cc
  · simp only [Budget.tuple,Prod.mk.injEq] at a
    exact one a.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 (by omega) (by omega)
  · simp only [Budget.tuple,Prod.mk.injEq] at b
    exact one b.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2.1 (by omega) (by omega)
  · simp only [Budget.tuple,Prod.mk.injEq] at c
    obtain ⟨kind,f,e,ar,side,per,num⟩ := c
    obtain ⟨l,ri⟩ := sides_live r side
    apply finish (p_live r kind true) ri
    intro clip
    have other : ¬r.a.clipped false := by intro h;simp [bit,e,clip,h] at cc
    exact equality_left_P r odd floor full (by omega) kind (by omega) per other l

end BurnsideOdd.TenRows.EqualityRows
