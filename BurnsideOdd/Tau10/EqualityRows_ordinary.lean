import BurnsideOdd.Tau10.EqualityRows_turns
import BurnsideOdd.Tau10.EqualityRows_five

namespace BurnsideOdd.TenRows.EqualityRows

open WindowBranches RankR RankCtx Ind Final GapMid Sp12C S71 S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {A B : Wd m}

structure Ordinary (g : ProductCuts w) (A B : Wd m) where
  P : Wd m
  x : Wd m
  t : Wd m
  u : Wd m
  S : Wd m
  y : Wd m
  r : Wd m
  b : Wd m
  v : Wd m
  Y : Wd m
  Q : Wd m
  D₁ : Wd m
  D₂ : Wd m
  D₃ : Wd m
  P₀ : Wd m
  E₁ : Wd m
  E₂ : Wd m
  E₃ : Wd m
  selected : Sp12E.SeamEW s.val w.left w.side w.right g.X g.left g.middle g.right
    A B P x t u S y r b v Y Q
  below : u.length < n*b.length
  two : (ctxR s.val).Type2 P S v g.left D₁ D₂ D₃ P₀ E₁ E₂ E₃ g.right
  middle : g.middle = D₃ ++ P₀ ++ E₃

namespace Ordinary

variable (c : Ordinary g A B)

abbrev armL := g.left ++ P719.lcp c.D₃ c.D₁

abbrev sideL := P719.dM c.D₃ c.D₁ c.D₂

abbrev center := P719.dQ c.D₃ c.D₁ c.D₂ ++ c.P₀ ++ P719.lcp c.E₃ c.E₁

abbrev sideR := P719.dM c.E₃ c.E₁ c.E₂

abbrev armR := P719.dQ c.E₃ c.E₁ c.E₂ ++ g.right

abbrev l := c.armL.length

abbrev d := c.l+c.sideL.length

abbrev p := c.d+c.center.length

abbrev e := c.p+c.sideR.length

theorem split : g.X = c.armL ++ c.sideL ++ c.center ++ c.sideR ++ c.armR := by
  have sel := c.selected
  obtain ⟨_,_,_,_,_,_,_,word,_⟩ := sel
  rw [word,c.middle]
  conv_lhs => rw [P719.decomp c.D₃ c.D₁ c.D₂,P719.decomp c.E₃ c.E₁ c.E₂]
  simp only [armL,sideL,center,sideR,armR,List.append_assoc]

theorem center_eq : seg g.X c.d c.p = c.center := by
  have h : g.X = (c.armL ++ c.sideL) ++ c.center ++ (c.sideR ++ c.armR) := by
    simpa only [List.append_assoc] using c.split
  simpa only [p,d,l,List.length_append] using GapMid.seg_eq h

theorem input_spelling : c.u = c.x ++ c.Q ++ c.y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := c.selected
  exact h

theorem below_complement : (ctxR s.val).IsCompl c.b c.u c.v := by
  obtain ⟨_,_,_,_,_,_,_,_,turn,_⟩ := c.selected
  rcases turn.compl with h | ⟨eq,_,_⟩
  · exact h
  · have l := congrArg List.length eq
    simp only [List.length_append,length_flatten_replicate] at l
    have := c.below
    change c.u.length = n*c.b.length + c.v.length at l
    omega

theorem center_bare : c.center <:+: c.v := by
  obtain ⟨left,hL⟩ := P719.dQ_suffix c.D₃ c.D₁ c.D₂
  obtain ⟨right,hR⟩ := P719.lcp_prefix_right c.E₃ c.E₁
  refine ⟨left,right,?_⟩
  rw [c.two.hv,← hL,← hR]
  simp only [center,List.append_assoc]

def OnRow (a : Layout w) (c : Ordinary a.cuts a.ops.A a.ops.B) : Prop :=
  a.p = ⟨c.armL,c.sideL,c.center,c.sideR,[],c.armR⟩

open private bd0 bd6 from BurnsideOdd.Tau10.EqualityRows_edges in
theorem on_row (r : RealizedRow w true) (floor : 377≤n) (full : Full r.b)
    (kind : r.kind=.P) (sides : r.b.sides=2) (per : r.b.periodic=1) :
    ∃ c : Ordinary r.a.cuts r.a.ops.A r.a.ops.B, OnRow r.a c := by
  obtain ⟨h,a,b,c₃,d,e,f,g,v,Y,_,ty,mid,below,sp⟩ := ordinary_only r floor full kind sides per
  let c : Ordinary r.a.cuts r.a.ops.A r.a.ops.B :=
    ⟨h.P,h.x,h.t,h.u,h.S,h.y,h.z,h.a,h.v,h.Y,h.core,a,b,c₃,d,e,f,g,h.seam,below,ty,mid⟩
  refine ⟨c,?_⟩
  split at sp
  · exact sp
  · rename_i none
    exfalso
    apply none
    have src := r.source
    rw [kind] at src
    obtain ⟨l,_,_,u⟩ := active_middle r src.2.1 sides
    change cut r.a 0 < cut r.a 1 at l
    change cut r.a 5 < cut r.a 6 at u
    constructor
    · rw [cut,cut,bd0] at l
      simpa [Layout.bd,Spelling.words,sp] using l
    · rw [cut,cut,bd6] at u
      simpa [Layout.bd,Spelling.words,sp,mid,Nat.add_assoc] using u

theorem interval_short {p} (r : RealizedRow w p) (floor : 377≤n) {l d q e : ℕ}
    (ld : l≤d) (dq : d≤q) (qe : q≤e)
    (left : visible w r.a.cuts.raw < visible w (project r.a.cuts l))
    (right : visible w (project r.a.cuts e) < visible w r.a.cuts.rawEnd) :
    S47.Short (ctxR s.val) 12 (seg r.a.cuts.X d q) := by
  let g := r.a.cuts
  have h1 : max w.q (min g.raw (stop w)) < max w.q (min (g.raw+(min l g.qq-g.pp)) (stop w)) := left
  have h2 : max w.q (min (g.raw+(min e g.qq-g.pp)) (stop w)) <
      max w.q (min (g.raw+(g.qq-g.pp)) (stop w)) := right
  let b := g.raw+(d-g.pp)
  let z := g.raw+(q-g.pp)
  have bp : rawPos r.a b=d := by change g.pp+(b-g.raw)=_;dsimp [b];omega
  have zp : rawPos r.a z=q := by change g.pp+(z-g.raw)=_;dsimp [z];omega
  have raw := clipped_stream r floor (b:=b) (e:=z)
    (show g.raw≤b by dsimp [b];omega) (by dsimp [b,z];omega)
    (show z≤g.raw+(g.qq-g.pp) by dsimp [z];omega)
    (by dsimp [b];omega) (by dsimp [z];omega)
  rwa [bp,zp] at raw

open private bd0 bd6 from BurnsideOdd.Tau10.EqualityRows_edges in
theorem center_short {p} (r : RealizedRow w p) {c : Ordinary r.a.cuts r.a.ops.A r.a.ops.B}
    (pos : OnRow r.a c) (floor : 377≤n)
    (l : cut r.a 0 < cut r.a 1) (u : cut r.a 5 < cut r.a 6) :
    S47.Short (ctxR s.val) 12 c.center := by
  change r.a.p=_ at pos
  rw [← c.center_eq]
  apply interval_short r floor (l:=c.l) (e:=c.e) (Nat.le_add_right ..) (Nat.le_add_right ..) (Nat.le_add_right ..)
  · rw [cut,cut,bd0] at l
    simpa [Layout.bd,Spelling.words,pos,Ordinary.l] using l
  · rw [cut,cut,bd6] at u
    simpa [Layout.bd,Spelling.words,pos,Ordinary.e,Ordinary.p,Ordinary.d,Ordinary.l,Nat.add_assoc] using u

end Ordinary

end BurnsideOdd.TenRows.EqualityRows
