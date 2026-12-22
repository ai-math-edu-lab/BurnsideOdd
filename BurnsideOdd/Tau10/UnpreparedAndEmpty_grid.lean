import BurnsideOdd.Tau10.UnpreparedAndEmpty_row

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical WindowBranches RankCtx RankR S71d GapMid RunCls

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

variable {p : Bool}

theorem mark_spacing (w : WindowBranches.Window s) {i j : ℕ} (lt : i < j) :
    start w i + w.mark.length ≤ start w j := by
  have len := congrArg List.length w.pre.2.2.1.2.2.2.1
  change (w.V.rotate w.kr).length = (w.mark ++ w.G).length at len
  rw [List.length_rotate,List.length_append] at len
  have h := Nat.mul_le_mul_right w.V.length (show i+1 ≤ j by omega)
  rw [Nat.add_mul,Nat.one_mul] at h
  unfold start
  omega

theorem split_unique {i j c : ℕ}
    (a : start w i < c ∧ c < start w i+w.mark.length)
    (b : start w j < c ∧ c < start w j+w.mark.length) : i = j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · have := mark_spacing w lt; omega
  · exact eq
  · have := mark_spacing w gt; omega

theorem raw_read (r : RealizedRow w p) {i : ℕ} (mem : i ∈ grid w)
    (lo : r.a.cuts.raw ≤ start w i)
    (hi : start w i+w.mark.length ≤ r.a.cuts.rawEnd) (side : Bool) :
    let I := readerMark r.a side i
    seg (r.a.rawWord side) I.lo I.hi = if side then FreeGroup.invRev w.mark else w.mark := by
  let g := r.a.cuts
  obtain ⟨_,bound,pq,inX,_⟩ := g.win.1.2.2.2.1.2.1.1
  have last := r.a.endSide
  change g.s₃ ≤ (output w).length at bound
  change g.rawEnd + g.sR.length = g.s₃ at last
  change g.raw ≤ start w i at lo
  change start w i+w.mark.length ≤ g.rawEnd at hi
  have eq : g.pp + (g.rawEnd-g.raw) = g.qq := by unfold ProductCuts.rawEnd; omega
  have shifted := L718.seg_aligned (g:=g.pp) (show g.rawEnd ≤ (output w).length by omega)
    (show g.raw ≤ g.rawEnd by unfold ProductCuts.rawEnd; omega)
    (by rw [eq];exact inX) (by rw [eq];exact r.a.copy) lo hi
  have word := shifted.symm.trans (r.reads i mem)
  let x := g.pp + (start w i-g.raw)
  have fits : x+w.mark.length ≤ g.X.length := by dsimp [x]; omega
  cases side
  · exact word
  · change seg (FreeGroup.invRev g.X) (g.X.length-(x+w.mark.length)) (g.X.length-x) =
        FreeGroup.invRev w.mark
    rw [← ctxR_winv s.val g.X,LayLarge.seg_winv _ _ (by omega) (by omega),
      show g.X.length - (g.X.length-x) = x by omega,
      show g.X.length - (g.X.length-(x+w.mark.length)) = x+w.mark.length by omega,
      word,ctxR_winv]

theorem split_injective (a : Layout w) :
    Set.InjOn a.firstSplit (a.splits : Set ℕ) := by
  intro i hi j hj eq
  obtain ⟨_,isSome⟩ := Finset.mem_filter.mp hi
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp isSome
  have h' : a.firstSplit j = some c := eq ▸ hc
  apply split_unique (c:=c)
  · have cut := List.find?_some (show _ = some c from hc)
    simpa using cut
  · have cut := List.find?_some (show _ = some c from h')
    simpa using cut

def sixCuts (a : Layout w) : Finset ℕ :=
  {a.cuts.s₀,a.cuts.raw,a.bd 1,a.bd 5,a.cuts.rawEnd,a.cuts.s₃}

private theorem u_split_mem (r : RealizedRow w false) {i c : ℕ}
    (mem : i ∈ grid w) (eq : r.a.firstSplit i = some c) : c ∈ sixCuts r.a := by
  classical
  have inList := List.mem_of_find?_eq_some eq
  have str := List.find?_some eq
  change ((r.a.ordered.map Span.hi).find? _) = some c at eq
  change c ∈ r.a.ordered.map Span.hi at inList
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp inList
  have part := (List.mem_filter.mp hI).1
  have lt : start w i < I.hi ∧ I.hi < start w i+w.mark.length := by simpa using str
  have last := (Finset.mem_filter.mp mem).2
  have first : w.q ≤ start w i := by unfold start; omega
  have unproject {x : ℕ} (same : I.hi = visible w x) : I.hi = x := by
    unfold visible at same; omega
  have slots := (unprepared_data r).2.1
  have flat := r.a.spell
  have bd_eq : r.a.bd 2 = r.a.bd 5 ∧ r.a.bd 3 = r.a.bd 5 ∧ r.a.bd 4 = r.a.bd 5 := by
    simp [Layout.bd,slots,Spelling.words]
  have fin : r.a.bd 6 = r.a.cuts.rawEnd := by
    obtain ⟨_,_,_,endX,_⟩ := r.a.cuts.win.1.2.2.2.1.2.1.1
    have all : r.a.p.words.take 6 = r.a.p.words := by simp [Spelling.words]
    simp only [Layout.bd,all,← flat,project,Nat.min_eq_right endX,ProductCuts.rawEnd]
  simp only [Layout.pieces,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map] at part
  rcases part with ((a | b) | ⟨j,hj,hit⟩) | c | d
  · subst I
    rw [unproject (x:=r.a.cuts.s₀) rfl]; simp [sixCuts]
  · subst I
    simp [sixCuts,unproject (x:=r.a.cuts.raw) rfl]
  · subst I
    have hj' : j < 6 := List.mem_range.mp hj
    rw [unproject (x:=r.a.bd (j+1)) rfl]
    have casesJ : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
    rcases casesJ with h|h|h|h|h|h <;> subst j <;>
      simp [sixCuts,bd_eq.1,bd_eq.2.1,bd_eq.2.2,fin]
  · subst I
    simp [sixCuts,unproject (x:=r.a.cuts.s₃) rfl]
  · subst I
    change _ < visible w (stop w) ∧ visible w (stop w) < _ at lt
    unfold visible at lt; omega

def chargeable (a : Layout w) : Finset ℕ :=
  (if a.clipped false then ∅ else {a.cuts.s₀,a.cuts.raw}) ∪
    ({a.bd 1,a.bd 5} ∪ (if a.clipped true then ∅ else {a.cuts.rawEnd,a.cuts.s₃}))

private theorem paid_mem (r : RealizedRow w false) {i c : ℕ}
    (mem : i ∈ grid w) (eq : r.a.firstSplit i = some c) : c ∈ chargeable r.a := by
  have raw := u_split_mem r mem eq
  have str := List.find?_some eq
  have strict : start w i < c ∧ c < start w i+w.mark.length := by simpa using str
  have endMark := (Finset.mem_filter.mp mem).2
  have beginMark : w.q ≤ start w i := by unfold start; omega
  have mid := r.a.endSide
  have startCopy : r.a.cuts.s₀ ≤ r.a.cuts.raw := by unfold ProductCuts.raw; omega
  simp only [sixCuts,Finset.mem_insert,Finset.mem_singleton] at raw
  by_cases l : r.a.clipped false <;> by_cases rt : r.a.clipped true
  all_goals
    simp [chargeable,l,rt]
    try change r.a.cuts.raw < w.q ∧ _ at l
    try change _ ∧ stop w < r.a.cuts.rawEnd at rt
    omega

theorem charged_cuts (r : RealizedRow w false) :
    r.a.splits.image r.a.firstSplit = (chargeable r.a).image some := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro co mem
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨gridMem,hs⟩ := Finset.mem_filter.mp hi
    obtain ⟨c,eq⟩ := Option.isSome_iff_exists.mp hs
    exact Finset.mem_image.mpr ⟨c,paid_mem r gridMem eq,eq.symm⟩
  · rw [Finset.card_image_of_injOn (split_injective r.a)]
    apply (Finset.card_image_le).trans
    have sat := (unprepared_tally r).2.2.2.2.2.2.1
    have cl := congrArg (fun t : Tuple => t.2.1) r.counts
    change r.b.clips = bit (r.a.clipped false) + bit (r.a.clipped true) at cl
    have c₁ : ({r.a.cuts.s₀,r.a.cuts.raw} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    have c₂ : ({r.a.bd 1,r.a.bd 5} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    have c₃ : ({r.a.cuts.rawEnd,r.a.cuts.s₃} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    let l : Finset ℕ := if r.a.clipped false then ∅ else {r.a.cuts.s₀,r.a.cuts.raw}
    let t : Finset ℕ := if r.a.clipped true then ∅ else {r.a.cuts.rawEnd,r.a.cuts.s₃}
    let midCuts : Finset ℕ := {r.a.bd 1,r.a.bd 5}
    have lm := Finset.card_union_le l (midCuts ∪ t)
    have mt := Finset.card_union_le midCuts t
    change (l ∪ (midCuts ∪ t)).card ≤ r.a.splits.card
    have lcap : l.card + 2*bit (r.a.clipped false) ≤ 2 := by
      by_cases a : r.a.clipped false <;> simp [l,bit,a,c₁]
    have tcap : t.card + 2*bit (r.a.clipped true) ≤ 2 := by
      by_cases a : r.a.clipped true <;> simp [t,bit,a,c₃]
    change midCuts.card ≤ 2 at c₂
    omega

theorem cut_has_mark (r : RealizedRow w false) {c : ℕ} (cut : c ∈ chargeable r.a) :
    ∃ i ∈ grid w, r.a.firstSplit i = some c ∧
      start w i < c ∧ c < start w i + w.mark.length := by
  have mem : some c ∈ (chargeable r.a).image some := Finset.mem_image.mpr ⟨_,cut,rfl⟩
  rw [←charged_cuts r] at mem
  obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp mem
  exact ⟨i,(Finset.mem_filter.mp hi).1,eq,by simpa using List.find?_some eq⟩

end

end BurnsideOdd.TenRows.UnpreparedAndEmpty
