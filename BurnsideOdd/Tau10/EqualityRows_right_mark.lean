import BurnsideOdd.Tau10.EqualityRows_next_edit
import BurnsideOdd.Tau10.EqualityRows_residual

namespace BurnsideOdd.TenRows.EqualityRows

open Classical RankR RankCtx Ind S71d GapMid WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem right_restores (r : RealizedRow w true) (full : Full r.b) (ends : r.b.flanks+r.b.clips=2)
    (anch : ¬r.a.clipped true) (arm : cut r.a 5<cut r.a 6) {i : ℕ}
    (ei : chosenCut r.a i=cut r.a 5) (xi : Cross w (cut r.a 5) i) (raw : r.a.cuts.raw≤start w i) :
    let g := r.a.cuts
    start w i+w.mark.length≤g.rawEnd ∧ w.mark <:+:
      seg g.X (rawPos r.a (start w i+w.mark.length)) g.qq ++ g.sR := by
  let g := r.a.cuts
  have flank : (r.a.flank true).lo<(r.a.flank true).hi := by
    have ct := r.counts
    simp only [Budget.tuple,Prod.mk.injEq] at ct
    obtain ⟨f,c,_⟩ := ct
    have cap : (r.a.flank false).live+bit (r.a.clipped false)≤1 := by
      by_cases cl : r.a.clipped false
      · simp [bit,cl,(RowConstruction.clip_absent r.a false cl).1]
      · simp only [bit,if_neg cl,Nat.add_zero];unfold Span.live bit;split <;> omega
    by_contra no
    simp [Span.live,bit,no] at f
    simp only [bit,if_neg anch,Nat.add_zero] at c
    unfold Span.live bit at cap
    split_ifs at f c cap <;> omega
  have fc := (facing_equality r full).1 true
  have live : (facing r.a true).lo<(facing r.a true).hi := by
    by_contra no; simp [Span.live,bit,anch,no] at fc
  change visible w g.rawEnd<visible w g.s₃ at live
  have sw : visible w (stop w)=stop w := by simp [visible,stop]
  change visible w g.s₃<visible w (stop w) at flank
  rw [sw] at flank
  have c6 : cut r.a 6=visible w g.rawEnd := by rw [cut,(RowConstruction.bd_ends r.a).2]
  obtain ⟨j,ej,xj⟩ := cut_cross r full 5 (by decide) arm (by change cut r.a 6<_;omega)
  change chosenCut r.a j=cut r.a 6 at ej
  change Cross w (cut r.a 6) j at xj
  have mem : facing r.a true∈r.a.pieces := by simp [Layout.pieces,facing]
  obtain ⟨l,⟨hl,el⟩,_⟩ := boundary_label r full (List.mem_filter.mpr ⟨mem,decide_eq_true live⟩) flank
  change chosenCut r.a l=visible w g.s₃ at el
  have ij := cross_order xi xj arm (by rintro rfl;omega)
  rw [c6] at ej xj
  have spec := chosen_spec r.a hl
  have xl : Cross w (visible w g.s₃) l := ⟨(Finset.mem_filter.mp hl).1,el ▸ spec.2.1,el ▸ spec.2.2.1⟩
  have jl := cross_order xj xl live (by rintro rfl;omega)
  have hlb := marks_order (w:=w) ij
  have hrb := marks_order (w:=w) jl
  have cx : start w j<g.rawEnd := by
    have := xj.2.1;have : w.q≤start w j := by unfold start;omega
    unfold visible at *;omega
  have sx : start w l<g.s₃ := by
    have := xl.2.1;have : w.q≤start w l := by unfold start;omega
    unfold visible at *;omega
  have pq := (raw_coordinates g).1
  have rawi : g.raw≤start w i+w.mark.length := raw.trans (Nat.le_add_right ..)
  have rd := RowConstruction.raw_read r.a rawi (by omega : start w i+w.mark.length≤g.rawEnd) le_rfl
  change seg (output w) (start w i+w.mark.length) g.rawEnd=seg g.X (rawPos r.a (start w i+w.mark.length)) (rawPos r.a g.rawEnd) at rd
  have rawE : rawPos r.a g.rawEnd=g.qq := by change g.pp+(g.raw+(g.qq-g.pp)-g.raw)=_;omega
  rw [rawE] at rd
  obtain ⟨_,st,_⟩ := g.win.1.2.2.2.1
  obtain ⟨ord,bound,pq',last,eq,_⟩ := st.1
  rw [List.append_assoc] at eq
  obtain ⟨_,two⟩ := seg_split _ _ _ ord bound eq
  obtain ⟨_,out⟩ := seg_split _ _ _ (by have := (RowConstruction.copy_cuts g).2;unfold ProductCuts.rawEnd ProductCuts.raw at *;omega) bound two
  change seg (output w) (g.raw+(seg g.X g.pp g.qq).length) g.s₃=g.sR at out
  rw [GapMid.length_seg _ pq' last] at out
  refine ⟨hlb.trans cx.le,?_⟩
  rw [←rd,←out]
  change w.mark <:+: seg (output w) (start w i+w.mark.length) g.rawEnd ++ seg (output w) g.rawEnd g.s₃
  rw [seg_append _ (by omega) (by have := (RowConstruction.copy_cuts g).2;omega) bound]
  conv_lhs => rw [←r.reads j xj.1]
  exact seg_sub (output w) hlb (hrb.trans sx.le)

end BurnsideOdd.TenRows.EqualityRows
