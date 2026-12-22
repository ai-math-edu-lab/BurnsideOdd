import BurnsideOdd.Tau10.EqualityRows_factor
import BurnsideOdd.Tau10.EqualityRows_seam

namespace BurnsideOdd.TenRows.EqualityRows

open Classical WindowBranches RankR Ind S71 S71c S71d GapMid Sp12E RunCls

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem periodic_housed {p} (r : RealizedRow w p) (full : Full r.b) (per : r.b.periodic=1)
    (i j : ℕ) (pair : (i=2 ∧ j=4) ∨ (i=4 ∧ j=2)) (nil : r.a.p.words[j]?=some []) :
    ((r.a.slot i).marks w).Nonempty := by
  have cap := (saturated r full).2.1.trans per
  have dead := slot_nil r.a nil
  have empty : (r.a.slot j).marks w=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    have q := (Finset.mem_filter.mp ht).2
    change (r.a.slot j).lo≤start w t ∧ start w t+w.mark.length≤(r.a.slot j).hi at q
    have := mark_positive (w:=w)
    have live : (r.a.slot j).lo<(r.a.slot j).hi := by omega
    simp [Span.live,bit,live] at dead
  unfold Layout.middleHousing at cap
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [empty] at cap <;>
    exact Finset.card_pos.mp (by omega)

theorem periodic_separates {p} (r : RealizedRow w p) (per : r.b.periodic=1) : cut r.a 1 < cut r.a 5 := by
  have c := r.counts
  simp only [Budget.tuple,Prod.mk.injEq] at c
  have eq := c.2.2.2.2.1
  change _=(if cut r.a 2<cut r.a 3 then 1 else 0)+(if cut r.a 4<cut r.a 5 then 1 else 0) at eq
  have le₁ := cut_mono r.a (show 1≤2 by decide)
  have le₂ := cut_mono r.a (show 3≤5 by decide)
  have le₃ := cut_mono r.a (show 1≤4 by decide)
  split at eq <;> split at eq <;> omega

def parentStart (a : Layout w) (i : ℕ) := (a.p.words.take i).flatten.length

theorem housed_parent (a : Layout w) {i : ℕ} (inside : ((a.slot i).marks w).Nonempty) :
    parentStart a i < a.cuts.qq ∧ a.cuts.pp < parentStart a (i+1) := by
  obtain ⟨j,h⟩ := inside
  have b := (Finset.mem_filter.mp h).2
  change cut a i≤start w j ∧ start w j+w.mark.length≤cut a (i+1) at b
  have := mark_positive (w:=w)
  change max w.q (min (a.cuts.raw+(min (parentStart a i) a.cuts.qq-a.cuts.pp)) (stop w)) ≤ _ ∧
    _ ≤ max w.q (min (a.cuts.raw+(min (parentStart a (i+1)) a.cuts.qq-a.cuts.pp)) (stop w)) at b
  omega

open private bd0 bd6 from BurnsideOdd.Tau10.EqualityRows_edges in
theorem one_unstripped {p} (r : RealizedRow w p) (one : r.b.arms=1) {ltail rhead : Wd m}
    (left : r.a.p.near=r.a.cuts.left++ltail) (right : r.a.p.far=rhead++r.a.cuts.right) :
    ¬twoOriginal r.a.cuts := by
  let a := r.a
  let g := a.cuts
  intro ⟨l,h⟩
  have c := r.counts
  simp only [Budget.tuple,Prod.mk.injEq] at c
  have ct := c.2.2.1
  change _=(if cut a 0 < cut a 1 then 1 else 0)+(if cut a 5 < cut a 6 then 1 else 0) at ct
  have mono : Monotone (fun x => visible w (project g x)) := by
    intro x y xy;dsimp [visible,project];omega
  have armL : cut a 0 < cut a 1 := by
    rw [cut,bd0]; apply lt_of_lt_of_le l (mono _)
    change g.left.length ≤ parentStart a 1
    simp [parentStart,Spelling.words,a,left,g]
  have len := congrArg List.length a.spell
  simp [Spelling.words] at len
  have orig : g.X=g.left++g.middle++g.right := g.win.1.2.2.2.1.1.2.2.2.2.2.1.1
  have lens := congrArg List.length orig
  have fr := congrArg List.length right
  change a.p.far.length = (rhead++g.right).length at fr
  simp only [List.length_append] at lens fr
  have armR : cut a 5 < cut a 6 := by
    change _ < visible w (a.bd 6);rw [bd6]
    apply lt_of_le_of_lt (mono _) h
    change parentStart a 5 ≤ g.left.length+g.middle.length
    simp [parentStart,Spelling.words];change g.X.length=_ at len;omega
  simp [armL,armR,one] at ct

theorem remainder_bound {p} (r : RealizedRow w p) (floor : 377≤n) (full : Full r.b)
    {d : Bool} (other : ¬r.a.clipped (!d)) (view : ArmView r.a d)
    (inside : ((r.a.slot 2).marks w).Nonempty) {b : Wd m}
    (root : b ∈ (ctxR s.val).Root) (frac : FracPower b r.a.p.ordinary) :
    r.a.p.ordinary.length < 33*b.length := by
  let a := r.a
  let g := a.cuts
  let L := a.p.near++a.p.side₁
  let Q := a.p.ordinary
  let R := a.p.side₂++a.p.forward++a.p.far
  have spell : g.X=L++Q++R := by simpa [L,Q,R,Spelling.words,List.append_assoc,g] using a.spell
  have hb := housed_parent a inside
  change parentStart a 2 < g.qq ∧ g.pp < parentStart a 3 at hb
  have pos : L.length < g.qq ∧ g.pp < L.length+Q.length := by
    simpa [parentStart,L,Q,Spelling.words,Nat.add_assoc] using hb
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have read {Z C V X T : Wd m} {far lo} (W : Z=X++V++T) (root : C∈(ctxR s.val).Root)
      (fv : FracPower C V) (low : lo≤X.length) (high : X.length < far)
      (short : S47.Short (ctxR s.val) 12 (seg Z lo far))
      (guard : ∃ j u, OccAt (ctxR s.val) 53 Z j u ∧ far≤j ∧ S47.Short (ctxR s.val) 10 (seg Z far j)) :
      V.length < 33*C.length := by
    obtain ⟨j,u,⟨P,S,h,rfl⟩,later,gap⟩ := guard
    have word := GapMid.seg_eq W
    have total := congrArg List.length W
    simp only [List.length_append] at total
    rw [←word] at fv
    let end' := X.length+V.length
    have fr := S47.frac_sub fv (seg_sub _ le_rfl (min_le_right far end'))
    have small := short C root _ (seg_sub _ low (min_le_left far end')) fr
    rw [S71d.length_seg _ (by dsimp [end'];omega)] at small
    by_cases hidden : far ≤ end'
    · have bound := tail_short10 ax root high hidden (by dsimp [end'];omega) fv h later gap
      dsimp [end'] at *; omega
    · dsimp [end'] at *;omega
  have org := view.endAt
  have guard := far_guard_ten r floor full other
  have lens := congrArg List.length spell
  simp only [List.length_append] at lens
  cases d
  · apply read spell root frac _ pos.1 view.stream guard
    change a.armOrigin false+_ = a.p.near.length at org
    change a.armOrigin false≤L.length;dsimp [L];rw [List.length_append];omega
  · let inv := winv (ctxR s.val).inv
    have sp : a.rawWord true=inv R++inv Q++inv L := by
      simp only [Layout.rawWord,ite_true,inv,ctxR_winv,show a.cuts.X=g.X from rfl,spell,
        FreeGroup.invRev_append,List.append_assoc]
    have rr := ax.root_inv _ root
    have ff := fracPower_winv (ctxR s.val).inv frac
    have small := read sp rr ff (lo:=a.armOrigin true) (by
      change _≤(inv R).length
      change a.armOrigin true+_=(FreeGroup.invRev a.p.far).length at org
      simp only [inv,R,winv_length,List.length_append,FreeGroup.invRev_length] at org ⊢;omega)
      (far:=farEdge a true) (by change (inv R).length<g.X.length-g.pp;rw [winv_length];omega)
      view.stream guard
    simpa only [inv,winv_length] using small

end

end BurnsideOdd.TenRows.EqualityRows
