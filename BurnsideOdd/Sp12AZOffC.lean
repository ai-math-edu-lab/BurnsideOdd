import BurnsideOdd.Sp12AZRead
import BurnsideOdd.Zone

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AZ

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X Sp12E Sp12U Sp12P Sp12W

variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))

theorem read_le {W U tail v c : Wd m} {b : ℕ} (spell : W=U++tail)
    (occ : OccAt (ctxR T) 63 W b v) (before : b<U.length) (hc : c ∈ (ctxR T).Root)
    (fc : FracPower c v) (nr : ¬ ReadsInto (ctxR T) U tail) :
    b+v.length ≤ U.length+37*c.length := by
  by_contra! big
  apply nr
  have ew := occ.end_le
  have size : W.length=U.length+tail.length := by rw [spell,List.length_append]
  have ne : U≠[] := by rintro rfl;simp at before
  let z := U.getLast ne
  have uz : U=U.dropLast++[z] := (List.dropLast_append_getLast ne).symm
  have ul := congrArg List.length uz
  simp only [List.length_append,List.length_singleton] at ul
  let j := b+v.length-U.length
  have jp : 37*c.length < j := by dsimp [j];omega
  have jl : j≤tail.length := by dsimp [j];omega
  refine ⟨c,hc,z,U.dropLast,j,uz,jl,jp,?_⟩
  have w : W=U.dropLast++([z]++tail.take j)++tail.drop j := by
    rw [spell];conv_lhs => rw [uz]
    simp only [List.append_assoc,List.take_append_drop]
  apply S47.frac_sub fc
  rw [← win_of_eq w,← occ.win]
  exact win_sub W (by omega) (by simp only [List.length_append,List.length_singleton,List.length_take];dsimp [j];omega) ew

theorem off_len (hn : 449 ≤ n) {A L D tail u hq b : Wd m} {g q : ℕ}
    (og : OccAt (ctxR T) 63 A g u) (ov : OccAt (ctxR T) 63 A q hq) (lt : g < q)
    (hb : b ∈ (ctxR T).Root) (fb : FracPower b hq)
    (hA : A = L++D++tail) (qL : q < L.length) (gL : g+u.length ≤ L.length)
    (sh : S47.Short (ctxR T) 26 (seg A (g+u.length) L.length))
    (sD : S47.Short (ctxR T) 12 D) (nr : ¬ ReadsInto (ctxR T) (L++D) tail) :
    hq.length < 88*b.length := by
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨gr,hgr,fgr,-⟩ := og.root
  have ov1 := og.overlap ax ov lt hgr fgr hb fb
  rw [ctxR_τ] at ov1
  have mn := Nat.mul_le_mul_left 13 (Nat.min_le_right gr.length b.length)
  have ew := ov.end_le
  have Al : A.length = L.length+D.length+tail.length := by rw [hA]; simp only [List.length_append]
  let e := q+hq.length
  have hseg : seg A q e = hq := by
    rw [L718.seg_eq_win, show e-q = hq.length by dsimp [e]; omega]; exact ov.win
  have fsub {i j : ℕ} (hi : q ≤ i) (hj : j ≤ e) : FracPower b (seg A i j) :=
    S47.frac_sub fb (hseg ▸ seg_sub A hi hj)
  let c1 := max q (g+u.length)
  have p26 {j : ℕ} (hj : j ≤ e) (hjL : j ≤ L.length) (hc : c1 ≤ j) : j-c1 < 26*b.length := by
    have := sh b hb (seg A c1 j) (seg_sub A (le_max_right _ _) hjL) (fsub (le_max_left _ _) hj)
    rwa [GapMid.length_seg A hc (by omega)] at this
  have hD : seg A L.length (L.length+D.length) = D := GapMid.seg_eq hA
  by_cases eL : e ≤ L.length
  · by_cases ce : c1 ≤ e
    · have := p26 le_rfl eL ce
      dsimp [c1, e] at this ce; omega
    · dsimp [c1, e] at ce; omega
  · have h1 := p26 (j:=L.length) (by omega) le_rfl (by dsimp [c1]; omega)
    by_cases eD : e ≤ L.length+D.length
    · have := sD b hb (seg A L.length e) (hD ▸ seg_sub A le_rfl eD) (fsub (by omega) le_rfl)
      rw [GapMid.length_seg A (by omega) (by omega)] at this
      dsimp [c1, e] at h1 this eL; omega
    · have h2 := sD b hb D (List.infix_refl _) (hD ▸ fsub (by omega) (by omega))
      have h3 := read_le T (U:=L++D) (by rw [hA]) ov (by simp only [List.length_append]; omega)
        hb fb nr
      simp only [List.length_append] at h3
      dsimp [c1, e] at h1 eL; omega

section Window

variable {r : ℕ}

def RightReadB (d : Sp12P.Window m n r) : Prop :=
  ∃ F tail, winv (ctxR d.T).inv d.B = winv (ctxR d.T).inv d.r₀ ++ F ++ tail ∧
    S47.Short (ctxR d.T) 12 F ∧ ¬ ReadsInto (ctxR d.T) (winv (ctxR d.T).inv d.r₀ ++ F) tail

theorem rightReadB_of_shapeA {d : Sp12P.Window m n r} (hn : 449 ≤ n)
    {P w S a v A₀ B₀ x t y u Y Q W₁ W₂ W₃ W₄ : Wd m}
    (seam : SeamEW d.T d.left d.middle d.right d.X d.l₀ d.mid d.r₀ A₀ B₀ P x t w S y u a v Y Q)
    (lgy : 13 * a.length ≤ y.length)
    (sh : ShapeA (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄) : RightReadB d := by
  have ax : (ctxR d.T).Axioms := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨F, loss, sF⟩ := Sp12Q.lossR_of_shapeA d hn sh
  obtain ⟨-, -, -, -, -, -, -, -, -, -, eB, -, -, ha, hfw, hmax, hw, -⟩ := seam
  set inv := (ctxR d.T).inv with hinv
  obtain ⟨preB, hpreB⟩ := d.fw.1.1.2.2.2.1
  have hB : winv inv d.B = winv inv d.r₀ ++ winv inv F ++ (winv inv y ++ (winv inv u ++ winv inv preB)) := by
    rw [← hpreB, eB, loss]; simp only [winv_append, List.append_assoc]
  have hyw : winv inv y <+: winv inv w := ⟨winv inv Q ++ winv inv x, by
    rw [hw]; simp only [winv_append, List.append_assoc]⟩
  have lgy' : 13 * (winv inv a).length ≤ (winv inv y).length := by
    rw [winv_length, winv_length]; exact lgy
  have nr := Sp12Q.noread ax rfl (rest := winv inv u ++ winv inv preB) hyw (ax.maxOcc_winv hmax)
    (ax.root_inv a ha) (fracPower_winv inv hfw) lgy'
  have eS : winv inv S = winv inv d.r₀ ++ winv inv F := by rw [loss, winv_append]
  rw [eS] at nr
  exact ⟨winv inv F, _, hB, LayLarge.short_winv d.T ax sF, nr⟩

theorem l0_lt_qq (d : Sp12P.Window m n r)
    (vis : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀) :
    d.l₀.length < d.qq := by
  have pq := d.stretch.1.2.2.1
  obtain ⟨-,h⟩ := vis
  simp only [cw, clamp, WinLow.cut2, WinLow.cut1] at h
  omega

end Window

def OffC (A : Wd m) (q : ℕ) : Prop :=
  ∀ u B, ((TState.ofWord (ctxR T) 63 A).sys (ctxR T)).Side [] q u B → u.length < 88 * B
def OnC (A : Wd m) (g q : ℕ) : Prop :=
  ∀ u B, ((TState.ofWord (ctxR T) 63 A).sys (ctxR T)).Side [g] q u B → u.length < 88 * B

theorem offC_of (hn : 449 ≤ n) {A L D tail u : Wd m} {g q : ℕ} (H : (ctxR T).WordHyp 63 A)
    (og : OccAt (ctxR T) 63 A g u) (lt : g < q)
    (hA : A = L++D++tail) (qL : q < L.length) (gL : g+u.length ≤ L.length)
    (sh : S47.Short (ctxR T) 26 (seg A (g+u.length) L.length))
    (sD : S47.Short (ctxR T) 12 D) (nr : ¬ ReadsInto (ctxR T) (L++D) tail) : OffC T A q := by
  intro z B side
  obtain ⟨P,x,k',y,S,b,o,hz,hB⟩ := (TState.side_of_not_mem (List.not_mem_nil)).mp side
  have o' : (TState.ofWord (ctxR T) 63 A).Occ (ctxR T) q P x k' y S b := o
  obtain ⟨-,hb,fb,-⟩ := occAux_data _ _ _ o'
  obtain ⟨pl,lo⟩ := TState.ofWord_occ ((hyps T (by omega) (by decide) (by omega)).1) H o'
  rw [hz, hB]
  exact off_len T hn og ⟨P,S,lo,pl⟩ lt hb fb hA qL gL sh sD nr

end BurnsideOdd.Sp12AZ
