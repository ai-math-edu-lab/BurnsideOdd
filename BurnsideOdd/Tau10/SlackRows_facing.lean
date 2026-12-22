import BurnsideOdd.Tau10.SlackRows_protected
import BurnsideOdd.Tau10.SlackRows_square

namespace BurnsideOdd.TenRows.SlackRows

open Classical RankCtx RankR Ind GapMid S71d CanAlt RunCls WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem whole_facing_side (a : Layout w) (raw : a.cuts.pp<a.cuts.qq) (side : a.cuts.sL≠[]) :
    0<a.edits.gap ∧ a.cuts.sL=(a.edits.block (a.edits.gap-1)).E := by
  let g := a.cuts
  let h := a.edits
  let j := h.gap-1
  let b := h.block j
  have pos : 0<h.gap := by
    by_contra! no
    exact side (h.beginning (by omega)).2.1
  have index : j+1=h.gap := by dsimp [j];omega
  have bound : h.gap≤(labels g).length := h.bound
  obtain ⟨cut,sl,pp⟩ := h.before pos
  change g.sL=b.E.take (b.ℓ-b.D.length-b.v.length) at sl
  have matchlen : b.D.length+b.v.length<b.ℓ := by
    by_contra! small
    rw [show b.ℓ-b.D.length-b.v.length=0 by omega] at sl; exact side sl
  have jp : j<(labels g).length := by omega
  obtain ⟨root,blk⟩ := h.ok j jp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,upper,cutoff,_,_⟩ := blk
  change b.ℓ≤(b.D++b.v++b.E).length at upper
  change b.ℓ<(b.D++b.v++b.E).length → b.q=b.p at cutoff
  have full : (b.D++b.v++b.E).length≤b.ℓ := by
    by_contra! short
    have empty := cutoff short
    by_cases internal : h.gap<(labels g).length
    · have qq := (h.afterGap internal).1
      rw [if_neg (Nat.ne_of_gt pos)] at qq
      change g.qq=b.q at qq;change g.pp=b.p at pp
      exact raw.not_ge (by change g.qq≤g.pp;omega)
    · have last : (labels g).length=j+1 := by omega
      have out := h.result
      change output w=CanAlt.altWord g.X h.initial h.block (labels g).length at out
      rw [last,CanAlt.altWord_succ] at out
      let V := CanAlt.altWord g.X h.initial h.block j
      have outSize := congrArg List.length out
      change (output w).length=(V++((b.D++b.v++b.E).take b.ℓ++CanAlt.wseg g.X b.p b.q)).length at outSize
      rw [empty,CanAlt.wseg_self] at outSize
      simp only [List.length_append,List.length_take,List.length_nil,Nat.add_zero] at outSize
      change g.s₀=(V++b.D++b.v.take (keptR b)).length at cut
      simp only [List.length_append,List.length_take,keptR] at cut
      have size := congrArg List.length sl
      rw [List.length_take] at size
      have lim := g.win.1.2.2.2.1.2.1.1.2.1
      change g.s₃≤(output w).length at lim
      have re := a.endSide
      change g.s₀+g.sL.length+(g.qq-g.pp)+g.sR.length=g.s₃ at re
      change g.pp<g.qq at raw
      simp only [List.length_append] at upper short
      omega
  refine ⟨pos,sl.trans (List.take_of_length_le ?_)⟩
  simp only [List.length_append] at full;omega

theorem restored_mark (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (floor : 377≤n) (vac : r.a.middleHousing=0) (anch : ¬r.a.clipped false) :
    ∃ j i, j∈grid w ∧ i∈grid w ∧ r.a.cuts.s₀≤start w j ∧ start w j<r.a.cuts.raw ∧
      r.a.cuts.raw<start w j+w.mark.length ∧ start w j+w.mark.length≤start w i ∧
      r.a.firstSplit i=some (visible w (r.a.bd 1)) ∧
      w.mark <:+: (r.a.edits.block (r.a.edits.gap-1)).E ++
        seg r.a.cuts.X r.a.cuts.pp (EqualityRows.rawPos r.a (start w i)) := by
  let a := r.a
  let g := a.cuts
  have full := vacant_cuts r key vac
  have du := full.1
  simp only [nominal,if_neg anch,List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,
    not_or] at du
  obtain ⟨l,lg,ls,_,_⟩ := full.2 (visible w g.s₀) (by simp [nominal,g,a,anch])
  obtain ⟨j,jg,js,jl,jr⟩ := full.2 (visible w g.raw) (by simp [nominal,g,a,anch])
  obtain ⟨i,ig,ins,_,iEnd⟩ := vacant_raw_marks r key vac (visible w (a.bd 1)) (by simp [innerCuts,a])
  have arms := both_arms r key
  rw [(RowConstruction.bd_ends a).1] at arms
  have rawSz : g.raw=g.s₀+g.sL.length := rfl
  have mono : Monotone (visible w) := fun x y h => max_le_max_left _ (min_le_min_right _ h)
  have diff : visible w g.s₀<visible w g.raw := lt_of_le_of_ne (mono (by omega)) du.1.1
  have one := split_order ls js diff
  have two := split_order js ins arms.1
  have gridlim (t : ℕ) (mem : t∈grid w) : w.q≤start w t ∧ start w t+w.mark.length≤stop w :=
    ⟨by unfold start;omega,(Finset.mem_filter.mp mem).2⟩
  have gj := gridlim j jg
  have gl := gridlim l lg
  have ls' : start w l<visible w g.s₀ ∧ visible w g.s₀<start w l+w.mark.length := by
    simpa using List.find?_some (show (a.ordered.map Span.hi).find? _=some _ from ls)
  have raw' : visible w g.raw=g.raw := by unfold visible at jl jr ⊢;omega
  have s₀ : visible w g.s₀=g.s₀ := by unfold visible at ls' ⊢;omega
  rw [raw'] at jl jr
  rw [s₀] at ls'
  have startJ := ls'.2.le.trans one.2
  have nz : g.sL≠[] := by intro nil;rw [nil] at rawSz; simp at rawSz;omega
  have b := interior_visible r key
  have rawLen : g.pp<g.qq := b.1.trans ((Nat.le_add_right ..).trans_lt b.2.1)
  have side := (whole_facing_side a rawLen nz).2
  have iUpper : start w i≤g.rawEnd := (Nat.le_add_right ..).trans iEnd
  obtain ⟨_,st,_⟩ := g.win.1.2.2.2.1
  obtain ⟨ord,bound,pq,last,eq,_⟩ := st.1
  rw [List.append_assoc] at eq
  have rawside := (seg_split _ _ _ ord bound eq).1
  change seg (output w) g.s₀ g.raw=g.sL at rawside
  have rawi : g.raw≤start w i := jr.le.trans two.2
  have rd' := RowConstruction.raw_read a (le_refl g.raw) rawi iUpper
  change seg (output w) g.raw (start w i)=seg g.X (g.pp+(g.raw-g.raw)) (EqualityRows.rawPos a (start w i)) at rd'
  simp only [Nat.sub_self,Nat.add_zero] at rd'
  refine ⟨j,i,jg,ig,startJ,jl,jr,two.2,ins,?_⟩
  rw [←side,←rd',←rawside,←r.reads j jg]
  have lastI := (Finset.mem_filter.mp ig).2
  have endW := (WindowStream.pre_window s.val w.pre).2
  change stop w≤(output w).length at endW
  rw [GapMid.seg_append _ (by omega : g.s₀≤g.raw) rawi (by omega)]
  exact seg_sub _ startJ two.2

end BurnsideOdd.TenRows.SlackRows
