import BurnsideOdd.Tau11.LayoutCuts_cuts
import BurnsideOdd.Tau11.SeamStage

namespace BurnsideOdd.LayoutCuts
open AssemblyGeometry RankR RankCtx Ind Final GapMid Sp12C S71 S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)} {w : AssemblyGeometry.Window s}
  {g : ProductCuts w} {A B : Wd m}

structure Seam (g : ProductCuts w) (A B : Wd m) where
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

namespace Seam
variable (c : Seam g A B)
abbrev armL := g.left ++ P719.lcp c.D₃ c.D₁
abbrev sideL := P719.dM c.D₃ c.D₁ c.D₂
abbrev center := P719.dQ c.D₃ c.D₁ c.D₂ ++ c.P₀ ++ P719.lcp c.E₃ c.E₁
abbrev sideR := P719.dM c.E₃ c.E₁ c.E₂
abbrev armR := P719.dQ c.E₃ c.E₁ c.E₂ ++ g.right
abbrev l := c.armL.length
abbrev d := c.l+c.sideL.length
abbrev p := c.d+c.center.length
abbrev e := c.p+c.sideR.length

def Positioned : Prop :=
  let z := markStart w
  let h := w.mark.length
  let stop := w.q+11*w.V.length
  let cl := g.raw < w.q ∧ w.q < rawCut g c.l
  let cr := rawCut g c.e < stop ∧ stop < g.rawEnd
  (w.q < g.s₀ ∨ cl) ∧ (g.s₃ < stop ∨ cr) ∧
  EqualEnd cl (Sp12D.inside z h 10 (max g.raw w.q) (rawCut g c.l)).card ∧
  EqualEnd cr (Sp12D.inside z h 10 (rawCut g c.e) (min stop g.rawEnd)).card ∧
  ∃ j, g.pp < c.l ∧ c.e < g.qq ∧ w.q ≤ z j ∧ z (j+4)+h ≤ stop ∧
    (z j < rawCut g c.l ∧ rawCut g c.l < z j+h) ∧
    (z (j+1) < rawCut g c.d ∧ rawCut g c.d < z (j+1)+h) ∧
    rawCut g c.d ≤ z (j+2) ∧ z (j+2)+h ≤ rawCut g c.p ∧
    (z (j+3) < rawCut g c.p ∧ rawCut g c.p < z (j+3)+h) ∧
    (z (j+4) < rawCut g c.e ∧ rawCut g c.e < z (j+4)+h)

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

theorem center_mark (pos : c.Positioned) : w.mark <:+: c.center := by
  obtain ⟨_,_,_,_,j,sl,sr,_,end4,_,_,bound1,bound2,_,_⟩ := pos
  have d1 : c.l ≤ c.d := Nat.le_add_right _ _
  have d2 : c.d ≤ c.p := Nat.le_add_right _ _
  have d3 : c.p ≤ c.e := Nat.le_add_right _ _
  have z : markStart w (j+2) ≤ markStart w (j+4) := by
    simp only [markStart,Nat.add_mul]; omega
  rw [← c.center_eq]
  exact housed_mark g (j+2) (by omega) (by omega) bound1 bound2 (by omega) d2

theorem center_stream (pos : c.Positioned) : FracPower w.V c.center := by
  obtain ⟨_,_,_,_,j,sl,sr,start,stop,_,D,_,_,P,_⟩ := pos
  have d1 : c.l ≤ c.d := Nat.le_add_right _ _
  have d2 : c.d ≤ c.p := Nat.le_add_right _ _
  have d3 : c.p ≤ c.e := Nat.le_add_right _ _
  have a : w.q ≤ rawCut g c.d := by have := D.1; dsimp [markStart] at this; omega
  have b : rawCut g c.p ≤ w.q+11*w.V.length := by
    have h := P.2
    simp only [markStart,Nat.add_mul] at h stop
    omega
  have eq := (raw_word g (show g.pp ≤ c.d by omega) d2 (show c.p ≤ g.qq by omega))
  have win := (window_word w).1
  refine ⟨11,?_⟩
  change c.center <:+: GapMid.pw w.V 11
  rw [←c.center_eq,eq,←win]
  exact seg_sub _ a b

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

theorem seam_lengths (floor : 413 ≤ n) (tight : Tight s.val w.V) (pos : c.Positioned) :
    c.v.length < 35*c.b.length ∧ c.Q.length < 44*c.b.length ∧
    12*c.b.length ≤ c.x.length ∧ 12*c.b.length ≤ c.y.length := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hb,fu,_,spell,Qshort,_,lx,ly,_⟩ := c.selected
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  let inv := winv (ctxR s.val).inv
  have root := ax.root_inv _ hb
  have neg := c.below_complement
  have fv : FracPower (inv c.b) c.v := ⟨n,(show c.v <+: _ from ⟨_,neg.append_winv⟩).isInfix⟩
  have sd := S47.side_short ax c.two.side_D₂
  have se := S47.side_short ax c.two.side_E₁
  have fd : c.D₂ <:+: c.v := by
    rw [c.two.hv]
    exact ((List.prefix_append _ _).trans (List.prefix_append _ _)).isInfix
  have fe : c.E₁ <:+: c.v := by rw [c.two.hv]; exact (List.suffix_append _ _).isInfix
  have ld := sd _ root _ (List.infix_refl _) (S47.frac_sub fv fd)
  have le := se _ root _ (List.infix_refl _) (S47.frac_sub fv fe)
  have text : FracPower (w.V.rotate 0) c.center := by simpa using c.center_stream pos
  have short := LayoutStageNs.stream_shortUpper s.val ax w.pre.2.1.1
    (fun h => w.pre.2.1.2.2.2 ((mem_root s.val).1 h)) tight 0 text
  have lc := short _ root _ (List.infix_refl _) (S47.frac_sub fv c.center_bare)
  have lv := congrArg List.length c.two.hv
  simp only [List.length_append] at lv
  change c.D₂.length < 11*(winv _ c.b).length at ld
  change c.E₁.length < 11*(winv _ c.b).length at le
  simp only [winv_length] at ld le lc
  have lc' : c.P₀.length ≤ c.center.length := by simp only [center,List.length_append]; omega
  have vb : c.v.length < 35*c.b.length := by omega
  have fq : FracPower c.b c.Q := S47.frac_sub fu ⟨c.x,c.y,spell.symm⟩
  have sq : c.Q.length < 44*c.b.length := Qshort _ hb _ (List.infix_refl _) fq
  have eq := neg.length
  change c.u.length + c.v.length = n*c.b.length at eq
  have su := congrArg List.length spell
  simp only [List.length_append] at su
  have ends : (n-79)*c.b.length < c.x.length+c.y.length := by
    have := Nat.mul_le_mul_right c.b.length (show 79 ≤ n by omega)
    rw [Nat.sub_mul]; omega
  have en : ((n:ℚ)-79)*c.b.length < (c.x.length:ℚ)+c.y.length := by
    have h : (79:ℕ) ≤ n := by omega
    exact_mod_cast (show (n-79)*c.b.length < c.x.length+c.y.length from ends)
  have floor' := Nat.mul_le_mul_right c.b.length floor
  have fl : (413:ℚ)*c.b.length ≤ (n:ℚ)*c.b.length := by exact_mod_cast floor'
  change (c.x.length:ℚ) ≤ ((n:ℚ)/2+3*11+1)*c.b.length at lx
  change (c.y.length:ℚ) ≤ ((n:ℚ)/2+3*11+1)*c.b.length at ly
  refine ⟨vb,sq,?_,?_⟩
  · exact_mod_cast (show (12:ℚ)*c.b.length ≤ c.x.length by nlinarith)
  · exact_mod_cast (show (12:ℚ)*c.b.length ≤ c.y.length by nlinarith)

end Seam
end BurnsideOdd.LayoutCuts
