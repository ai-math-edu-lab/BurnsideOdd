import BurnsideOdd.Sp12WWindow

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12W

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X Sp12E Sp12U Sp12P

variable {m n r : ℕ}

theorem right_arm_strict {q e s₀ sl pp qq : ℕ} {L₀ M : Wd m} (pq : pp ≤ qq)
    (v2 : clamp q e (s₀ + sl + (WinLow.cut2 L₀ M pp qq - pp)) < clamp q e (s₀ + sl + (qq - pp))) :
    L₀.length + M.length < qq := by
  unfold clamp WinLow.cut2 WinLow.cut1 at *
  omega

namespace Win

variable (d : Sp12P.Window m n r)

theorem k12 : d.k₁ ≤ d.k₂ := by
  simp only [Sp12P.Window.k₁, Sp12P.Window.k₂, WinLow.cut2]; exact le_max_left _ _

theorem blk_left_one (hn : 449 ≤ n) (one : 0 < d.nr) {K : ℕ} (K2 : d.ol+2 ≤ K) :
    ∀ j₀ x, j₀+K≤10 → x=d.q+d.kr%d.V.length+j₀*d.V.length → d.c≤x →
      x+(Pat d.Y d.w K).length≤d.s₀+(d.S₀.length+(d.k₁-d.pp)) →
      XBlock d.T d.X d.near d.far (d.pp+(x-d.c)+(d.ol*d.Y.length+d.Y.length)+d.w.length) := by
  intro j₀ x hj hx lo hi
  obtain ⟨j₁,x₁,hj₁,hx₁,lo₁,hi₁,-⟩ := d.span hn (K:=0) one
  have yl : d.Y.length = d.V.length := List.length_rotate ..
  have len := length_pat d.Y d.w K
  have len0 := length_pat d.Y d.w 0
  have wy := (d.patData hn).w_le
  have wl := (d.patData hn).t_le
  rw [ctxR_τ] at wl
  have ap := ((hyps d.T (by omega) (by decide) (by omega)).1.root_primitive _ (d.patData hn).root).length_pos
  rw [yl] at len wy
  have kk := k12 d
  have mK := Nat.mul_le_mul_right d.V.length K2
  rw [Nat.add_mul] at mK
  have sj : d.start j₀ = x := hx.symm
  have sj₁ : d.start j₁ = x₁ := hx₁.symm
  change d.s₀+d.S₀.length+(d.k₂-d.pp) ≤ x₁ at lo₁
  change d.s₀+d.S₀.length ≤ x at lo
  have ord : (j₀+K)*d.V.length < j₁*d.V.length := by
    rw [Nat.add_mul]; omega
  have lt := Nat.lt_of_mul_lt_mul_right ord
  have st : d.start (j₀+(d.ol+2)) = x + d.ol*d.V.length + 2*d.V.length := by
    rw [d.start_add, sj, Nat.add_mul]; omega
  obtain ⟨n1, e1, nf⟩ := pat_between d hn (i₀ := j₀+(d.ol+2)) (i₁ := j₁) (by omega) (by omega)
    (by rw [st]; dsimp only [Sp12P.Window.c]; omega) (by rw [sj₁]; omega)
  have e2 : d.pp+(d.start (j₀+(d.ol+2))-d.c) ≤ d.pp+(d.start j₁-d.c)+d.w.length := by
    rw [st, sj₁]; dsimp only [Sp12P.Window.c]; omega
  apply xblock_frac d.T (i := d.pp+(d.start (j₀+(d.ol+2))-d.c))
  · rw [yl, st]; dsimp only [Sp12P.Window.c]; omega
  · omega
  · intro c hc fc
    exact nf c hc (S47.frac_sub fc (seg_sub _ le_rfl e1))

theorem blk_right_one (hn : 449 ≤ n) (one : 0 < d.nl) {K : ℕ} (K2 : d.orr+2 ≤ K) :
    ∀ j₀ x, j₀+K≤10 → x=d.q+d.kr%d.V.length+j₀*d.V.length → d.c+(d.k₂-d.pp)≤x →
      x+(Pat d.Y d.w K).length≤d.b →
      XBlockL d.T d.X d.near d.far
        (d.pp+(x-d.c)+(Pat d.Y d.w K).length-(d.orr*d.Y.length+d.Y.length)-d.w.length) := by
  intro j₀ x hj hx lo hi
  obtain ⟨j₁,x₁,hj₁,hx₁,lo₁,hi₁,-⟩ := d.span hn (K:=0) one
  have yl : d.Y.length = d.V.length := List.length_rotate ..
  have len := length_pat d.Y d.w K
  have len0 := length_pat d.Y d.w 0
  have wy := (d.patData hn).w_le
  have wl := (d.patData hn).t_le
  rw [ctxR_τ] at wl
  have ap := ((hyps d.T (by omega) (by decide) (by omega)).1.root_primitive _ (d.patData hn).root).length_pos
  rw [yl] at len wy
  have kk := k12 d
  have mK := Nat.mul_le_mul_right d.V.length K2
  rw [Nat.add_mul] at mK
  have sj : d.start j₀ = x := hx.symm
  have sj₁ : d.start j₁ = x₁ := hx₁.symm
  change d.s₀+d.S₀.length+(d.k₂-d.pp) ≤ x at lo
  change d.s₀+d.S₀.length ≤ x₁ at lo₁
  change x+(Pat d.Y d.w K).length ≤ d.s₀+d.S₀.length+(d.qq-d.pp) at hi
  have ord : j₁*d.V.length < j₀*d.V.length := by
    omega
  have lt := Nat.lt_of_mul_lt_mul_right ord
  obtain ⟨n1, e1, nf⟩ := pat_between d hn (i₀ := j₁) (i₁ := j₀) lt (by omega)
    (by rw [sj₁]; dsimp only [Sp12P.Window.c]; omega)
    (by rw [sj]; dsimp only [Sp12P.Window.b, Sp12P.Window.c]; omega)
  refine xblockL_frac d.T n1 ?_ ?_ nf
  · rw [sj₁, sj]; omega
  · rw [sj, yl]; omega

theorem blk_left_far (hn : 449 ≤ n)
    (vis : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀)
    (anch : d.b ≤ d.ev) {K : ℕ} (K1 : d.ol+1 ≤ K) :
    ∀ j₀ x, j₀+K≤10 → x=d.q+d.kr%d.V.length+j₀*d.V.length → d.c≤x →
      x+(Pat d.Y d.w K).length≤d.s₀+(d.S₀.length+(d.k₁-d.pp)) →
      XBlock d.T d.X d.near d.far (d.pp+(x-d.c)+(d.ol*d.Y.length+d.Y.length)+d.w.length) := by
  intro j₀ x hj hx lo hi
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have yl : d.Y.length = d.V.length := List.length_rotate ..
  have len := length_pat d.Y d.w K
  have mK := Nat.mul_le_mul_right d.Y.length K1
  rw [Nat.add_mul] at mK
  have sj : d.start j₀ = x := hx.symm
  have pq := d.stretch.1.2.2.1
  have kk := k12 d
  change d.s₀+d.S₀.length ≤ x at lo
  change x+(Pat d.Y d.w K).length≤d.s₀+(d.S₀.length+(max d.pp (min d.l₀.length d.qq)-d.pp)) at hi
  have pl := d.grid_place hn (j:=j₀) (K:=K) hj (by rw [sj]; exact lo)
    (by rw [sj]; dsimp only [Sp12P.Window.b, Sp12P.Window.c]; omega)
  rw [sj] at pl
  obtain ⟨h1,h2⟩ := Sp12Q.mid_in_raw d vis
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have far : d.far = d.qq := by
    dsimp only [Sp12P.Window.far]; rw [min_eq_right (show d.b ≤ d.ev from anch)]
    dsimp only [Sp12P.Window.b]; omega
  have strict := right_arm_strict pq vis.2
  have lp := pl.near_le
  have le := pl.le_far
  have pos := Nat.mul_pos (by omega : 0<K) (d.patData hn).ypos
  rcases d.valid.2.2.2.1.2.2.1 with ⟨P,u,S,tr,side,hpos⟩|empty|early
  · have bf : d.pp < P.length := by
      by_contra! bad
      rcases hpos with h|⟨_,_,c,hc,fc⟩
      · omega
      · apply not_fraction ax (d.patData hn) (by omega : 1 ≤ K) hc
        rw [←pl.spell]
        exact S47.frac_sub fc (seg_sub _ (by omega) (by omega))
    obtain ⟨after,sd⟩ := side bf
    apply xblock_guard d.T hn (g := P.length) (u' := u) ⟨P,S,tr.1,rfl⟩
    · omega
    · omega
    · rw [far]; exact FinWide.sideBit_short ax (by change 1≤12;decide) le_rfl sd
    · exact d.raw_short hn (by omega)
  · omega
  · omega

theorem blk_right_far (hn : 449 ≤ n)
    (vis : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀)
    (anch : d.q ≤ d.c) {K : ℕ} (K1 : d.orr+1 ≤ K) :
    ∀ j₀ x, j₀+K≤10 → x=d.q+d.kr%d.V.length+j₀*d.V.length → d.c+(d.k₂-d.pp)≤x →
      x+(Pat d.Y d.w K).length≤d.b →
      XBlockL d.T d.X d.near d.far
        (d.pp+(x-d.c)+(Pat d.Y d.w K).length-(d.orr*d.Y.length+d.Y.length)-d.w.length) := by
  intro j₀ x hj hx lo hi
  have len := length_pat d.Y d.w K
  have mK := Nat.mul_le_mul_right d.Y.length K1
  rw [Nat.add_mul] at mK
  have near : d.near = d.pp := by
    dsimp only [Sp12P.Window.near]; rw [max_eq_right anch]; omega
  obtain ⟨h1,h2⟩ := Sp12Q.mid_in_raw d vis
  obtain ⟨P,u,S,tr,ge,side⟩ := left_guardV d hn vis
  apply xblockL_guard d.T hn (g := P.length) (u' := u) ⟨P,S,tr.1,rfl⟩
  · omega
  · omega
  · rw [near]; exact side
  · exact d.raw_short hn (by omega)

end Win

open Win

theorem protect_rightW {d : Sp12P.Window m n r} (odd : n % 2 = 1) (hn : 449 ≤ n)
    {P w S a v A₀ B₀ x t y u Y Q F : Wd m}
    (seam : SeamEW d.T d.left d.middle d.right d.X d.l₀ d.mid d.r₀ A₀ B₀ P x t w S y u a v Y Q)
    (vis : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀)
    (loss : S = F ++ d.r₀) (sF : S47.Short (ctxR d.T) 12 F) {K : ℕ} (pair : d.orr+1 ≤ K)
    (blk : ∀ j₀ x, j₀+K≤10 → x=d.q+d.kr%d.V.length+j₀*d.V.length → d.c+(d.k₂-d.pp)≤x →
      x+(Pat d.Y d.w K).length≤d.b →
      XBlockL d.T d.X d.near d.far
        (d.pp+(x-d.c)+(Pat d.Y d.w K).length-(d.orr*d.Y.length+d.Y.length)-d.w.length)) :
    d.nr ≤ K := by
  have ax : (ctxR d.T).Axioms := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨-, lgy⟩ := Sp12Q.seam_longUpper d hn seam vis
  obtain ⟨h1,h2⟩ := Sp12Q.mid_in_raw d vis
  obtain ⟨-, cB, -, -, -, -, sB, -, -, -, eB, -, -, ha, hfw, hmax, hw, -⟩ := seam
  set inv := (ctxR d.T).inv with hinv
  obtain ⟨preB, hpreB⟩ := sB
  have hB₀ : winv inv B₀ = winv inv d.r₀ ++ winv inv F ++ (winv inv y ++ (winv inv u ++ winv inv preB)) := by
    rw [← hpreB, eB, loss]; simp only [winv_append, List.append_assoc]
  have hyw : winv inv y <+: winv inv w := ⟨winv inv Q ++ winv inv x, by
    rw [hw]; simp only [winv_append, List.append_assoc]⟩
  have lgy' : 13 * (winv inv a).length ≤ (winv inv y).length := by
    rw [winv_length, winv_length]; exact lgy
  have nr := Sp12Q.noread ax rfl (rest := winv inv u ++ winv inv preB) hyw (ax.maxOcc_winv hmax)
    (ax.root_inv a ha) (fracPower_winv inv hfw) lgy'
  have eS : winv inv S = winv inv d.r₀ ++ winv inv F := by rw [loss, winv_append]
  rw [eS] at nr
  exact right_testW d odd hn cB hB₀ pair (by omega) blk (LayLarge.short_winv d.T ax sF) nr

theorem protect_right_one {d : Sp12P.Window m n r} (odd : n % 2 = 1) (hn : 449 ≤ n)
    {P w S a v A₀ B₀ x t y u Y Q F : Wd m}
    (seam : SeamEW d.T d.left d.middle d.right d.X d.l₀ d.mid d.r₀ A₀ B₀ P x t w S y u a v Y Q)
    (vis : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀)
    (loss : S = F ++ d.r₀) (sF : S47.Short (ctxR d.T) 12 F) (one : 0 < d.nl) :
    d.nr ≤ d.orr + 2 :=
  protect_rightW odd hn seam vis loss sF (by omega) (blk_right_one d hn one le_rfl)

theorem protect_right_far {d : Sp12P.Window m n r} (odd : n % 2 = 1) (hn : 449 ≤ n)
    {P w S a v A₀ B₀ x t y u Y Q F : Wd m}
    (seam : SeamEW d.T d.left d.middle d.right d.X d.l₀ d.mid d.r₀ A₀ B₀ P x t w S y u a v Y Q)
    (vis : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀)
    (loss : S = F ++ d.r₀) (sF : S47.Short (ctxR d.T) 12 F) (anch : d.q ≤ d.c) :
    d.nr ≤ d.orr + 1 :=
  protect_rightW odd hn seam vis loss sF le_rfl (blk_right_far d hn vis anch le_rfl)

end BurnsideOdd.Sp12W
