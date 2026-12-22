import BurnsideOdd.Tau10.EqualityRows_faces

namespace BurnsideOdd.TenRows.EqualityRows

open WindowBranches RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {A B : Wd m}

theorem scanX (g : ProductCuts w) : g.X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-115) := by
  have h := g.win.1.2.2.2.1.1.2.2.2.2.1
  convert h using 2

theorem left_face (c : Ordinary g A B) (floor : 377 ≤ n) :
    ∃ a : Face s g.X c.P c.b c.center, a.pre = c.armL ++ c.sideL ∧ a.bare = c.v := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨left,hL⟩ := P719.dQ_suffix c.D₃ c.D₁ c.D₂
  obtain ⟨right,hR⟩ := P719.lcp_prefix_right c.E₃ c.E₁
  have neg := c.below_complement
  have vert := WindowGuard.recut_vertex ax c.two.hL c.two.triD (P719.decomp c.D₃ c.D₁ c.D₂) hL []
  simp only [List.append_nil] at vert
  refine ⟨⟨c.armL ++ c.sideL, c.sideR ++ c.armR, left, right, c.v, ?_, ?_, ⟨_,neg.append_winv⟩,
    vert⟩, rfl, rfl⟩
  · simpa only [List.append_assoc] using c.split
  · rw [c.two.hv, ← hL, ← hR]
    simp only [Ordinary.center, List.append_assoc]

theorem left_common (c : Ordinary g A B) (odd : n%2=1) (floor : 377 ≤ n)
    (tight : Tight s.val w.V) (pos : c.Positioned) (f : FactorTurn s A c.P c.x c.b) :
    ∃ r, f.W = commonL c ++ r := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨a, hpre, hbare⟩ := left_face c floor
  obtain ⟨canA,_⟩ := c.selected
  obtain ⟨vb,_,_,_⟩ := c.seam_lengths floor tight pos
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have mark : GapMid.pw (w.a₀++w.a₁) 10 <:+: c.center := pat.pow.trans (c.center_mark pos)
  obtain ⟨trail, hmid, _, _, hW⟩ := a.synchronize f odd floor canA (old_can c floor)
    (by rw [hbare]; exact vb) (center_length c floor tight pos) pat.root mark
  obtain ⟨r, hr⟩ := hmid
  refine ⟨r ++ (f.E₃ ++ f.R), ?_⟩
  rw [hW, hpre, ← hr]
  simp only [commonL, List.append_assoc]

theorem turnStep_of {F P x b : Wd m} (f : FactorTurn s F P x b) (hx : x ≠ []) :
    P719a.TurnStep (ctxR s.val) F f.W :=
  ⟨P, x ++ f.t, f.S, b, f.v, f.turn, by simp [hx]⟩

theorem factor_W_can {F P x b : Wd m} (f : FactorTurn s F P x b) (floor : 377 ≤ n) :
    f.W ∈ (ctxR s.val).Can := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  rw [f.turn.hB]
  exact ax.can_mem _

theorem y_ne_nil (c : Ordinary g A B) (floor : 377 ≤ n) (tight : Tight s.val w.V)
    (pos : c.Positioned) : inverseWord s c.y ≠ [] := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hb,_⟩ := c.selected
  have bp := (ax.root_primitive _ hb).length_pos
  obtain ⟨_,_,_,ly⟩ := c.seam_lengths floor tight pos
  intro h
  have : (inverseWord s c.y).length = 0 := by rw [h]; rfl
  rw [inverseWord, winv_length] at this
  omega

theorem x_ne_nil (c : Ordinary g A B) (floor : 377 ≤ n) (tight : Tight s.val w.V)
    (pos : c.Positioned) : c.x ≠ [] := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hb,_⟩ := c.selected
  have bp := (ax.root_primitive _ hb).length_pos
  obtain ⟨_,_,lx,_⟩ := c.seam_lengths floor tight pos
  intro h
  have : c.x.length = 0 := by rw [h]; rfl
  omega

theorem right_face (c : Ordinary g A B) (floor : 377 ≤ n) :
    ∃ a : Face s (inverseWord s g.X) (inverseWord s c.S) c.reflectedRoot (inverseWord s c.center),
      a.pre = inverseWord s (c.sideR ++ c.armR) ∧ a.bare = inverseWord s c.v := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨left,hL⟩ := P719.dQ_suffix c.D₃ c.D₁ c.D₂
  obtain ⟨right,hR⟩ := P719.lcp_prefix_right c.E₃ c.E₁
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,root,_⟩ := c.selected
  have comp := c.below_complement
  have invComp : (ctxR s.val).IsCompl c.reflectedRoot (inverseWord s c.u) (inverseWord s c.v) := by
    obtain ⟨_,_,ray⟩ := comp.rotate_pow (ax.root_primitive _ root).length_pos
    exact ⟨c.v,ray,rfl⟩
  have vs := v_split c hL hR
  refine ⟨⟨inverseWord s (c.sideR ++ c.armR), inverseWord s (c.armL ++ c.sideL),
    inverseWord s right, inverseWord s left, inverseWord s c.v, ?_, ?_, ⟨_,invComp.append_winv⟩,
    ?_⟩, rfl, rfl⟩
  · rw [c.split]; simp only [inverseWord, winv_append, List.append_assoc]
  · rw [vs]; simp only [inverseWord, winv_append, List.append_assoc]
  · simp only [inverseWord, ax.cls_winv, right_cls c floor hR, mul_inv_rev]

theorem right_common (c : Ordinary g A B) (odd : n%2=1) (floor : 377 ≤ n)
    (tight : Tight s.val w.V) (pos : c.Positioned)
    (f : FactorTurn s (inverseWord s B) (inverseWord s c.S) (inverseWord s c.y) c.reflectedRoot) :
    ∃ r, f.W = commonR c ++ r := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨a, hpre, hbare⟩ := right_face c floor
  obtain ⟨_,canB,_⟩ := c.selected
  obtain ⟨vb,_,_,_⟩ := c.seam_lengths floor tight pos
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have mark0 : GapMid.pw (w.a₀++w.a₁) 10 <:+: c.center := pat.pow.trans (c.center_mark pos)
  have mark : GapMid.pw (inverseWord s (w.a₀++w.a₁)) 10 <:+: inverseWord s c.center := by
    rw [inverseWord, ← GapMid.winv_pw]; exact S47.winv_infix _ mark0
  have ilen : c.reflectedRoot.length = c.b.length := by
    simp [Ordinary.reflectedRoot, inverseWord, winv_length]
  obtain ⟨trail, hmid, _, _, hW⟩ := a.synchronize f odd floor (ordinary_inverse_can odd floor canB)
    (inv_old_can c floor)
    (by rw [hbare, inverseWord, winv_length, ilen]; exact vb)
    (by rw [inverseWord, winv_length, ilen]; exact center_length c floor tight pos)
    (ax.root_inv _ pat.root) mark
  obtain ⟨r, hr⟩ := hmid
  refine ⟨r ++ (f.E₃ ++ f.R), ?_⟩
  rw [hW, hpre, ← hr]
  simp only [commonR, List.append_assoc]

theorem grid_word (w : WindowBranches.Window s) (j : ℕ)
    (fits : start w j + w.mark.length ≤ w.q+10*w.V.length) :
    seg (output w) (start w j) (start w j + w.mark.length) = w.mark := by
  let i := w.kr % w.V.length + j*w.V.length
  have zi : start w j = w.q+i := by dsimp [i,start]; omega
  have bound : i+w.mark.length ≤ 10*w.V.length := by omega
  obtain ⟨win,lim⟩ := window_word w
  have h := GapMid.split3 (output w) (show w.q ≤ w.q+10*w.V.length by omega) lim
  rw [win] at h
  have qlen : ((output w).take w.q).length = w.q := by simp only [List.length_take]; omega
  have shifted := GapMid.seg_shift h (r:=i) (l:=w.mark.length) (by rwa [length_pw])
  rw [qlen,←zi] at shifted
  rw [shifted]
  have rot : w.V.rotate w.kr = w.mark ++ w.G := w.pre.2.2.1.2.2.2.1
  have le := congrArg List.length rot
  rw [List.length_rotate,List.length_append] at le
  apply List.ext_getElem?
  intro t
  by_cases ht : t < w.mark.length
  · rw [seg,List.getElem?_drop,List.getElem?_take_of_lt (by omega),S71.getElem?_pow (by omega)]
    have spell : (w.V.rotate w.kr)[t]? = w.mark[t]? := by rw [rot,List.getElem?_append_left ht]
    rw [←spell, ← pw_of_lt (by rw [List.length_rotate]; omega), pw_rotate w.pre.2.1.1.length_pos]
    apply pw_congr
    simp [i,Nat.add_mod]
  · rw [List.getElem?_eq_none (by rw [GapMid.length_seg _ (by omega) (by rw [length_pw]; omega)]; omega),
      List.getElem?_eq_none (by omega)]

private theorem take_seg {α : Type*} (W : List α) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ W.length) :
    W.take i ++ seg W i j = W.take j := by
  have e1 := GapMid.split3 W hij hj
  have e2 := (List.take_append_drop j W).symm
  exact List.append_cancel_right (e1.symm.trans e2)

theorem left_separators (c : Ordinary g A B) (floor : 377 ≤ n) {j : ℕ}
    (lo : g.pp < c.l) (hi : c.e < g.qq)
    (stop : start w (j+4) + w.mark.length ≤ w.q + 10*w.V.length)
    (s2 : start w (j+2) + w.mark.length ≤ rawCut g c.p)
    (hraw : g.raw ≤ start w j) :
    ∃ U F d : Wd m, U ++ F ++ GapMid.pw d 10 <+: commonL c ∧ (ctxR s.val).Sep F ∧
      d ∈ (ctxR s.val).Root ∧ g.pp ≤ U.length ∧
      U.length = g.pp + (start w j - g.raw) ∧ w.mark <+: F ∧
      (U ++ F ++ GapMid.pw d 10).length ≤ g.pp + (start w (j+1) - g.raw) + w.mark.length := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have fits := pat.w_le
  rw [List.length_rotate] at fits
  change w.mark.length ≤ w.V.length at fits
  obtain ⟨ld,dp,pe,_⟩ := c.recut_lengths
  obtain ⟨pq,qX,_,_⟩ := raw_coordinates g
  have z1 : start w (j+1) = start w j + w.V.length := by
    simp only [start, Nat.add_mul, Nat.one_mul]; omega
  have z2 : start w (j+2) = start w j + 2*w.V.length := by
    simp only [start, Nat.add_mul]; omega
  have z4 : start w (j+4) = start w j + 4*w.V.length := by
    simp only [start, Nat.add_mul]; omega
  obtain ⟨x0, hx0⟩ : ∃ x, x = g.pp + (start w j - g.raw) := ⟨_, rfl⟩
  obtain ⟨x1, hx1⟩ : ∃ x, x = g.pp + (start w (j+1) - g.raw) := ⟨_, rfl⟩
  have r0 : rawCut g x0 = start w j := by simp only [rawCut]; omega
  have r0h : rawCut g (x0+w.mark.length) = start w j + w.mark.length := by
    simp only [rawCut]; omega
  have r1 : rawCut g x1 = start w (j+1) := by simp only [rawCut]; omega
  have r1h : rawCut g (x1+w.mark.length) = start w (j+1) + w.mark.length := by
    simp only [rawCut]; omega
  have cpX : x1 + w.mark.length ≤ c.p := by
    simp only [rawCut] at s2
    omega
  have hp : c.p = c.armL.length + c.sideL.length + c.center.length := rfl
  have hcl : (commonL c).length = c.armL.length + c.sideL.length + c.center.length := by
    simp only [commonL, List.length_append]
  have hXl := congrArg List.length (commonL_X c)
  rw [List.length_append] at hXl
  have Xp : c.p ≤ g.X.length := by omega
  have m0 : seg g.X x0 (x0+w.mark.length) = w.mark := by
    rw [raw_word g (by omega) (by omega) (by omega), r0, r0h]
    exact grid_word w j (by omega)
  have m1 : seg g.X x1 (x1+w.mark.length) = w.mark := by
    rw [raw_word g (by omega) (by omega) (by omega), r1, r1h]
    exact grid_word w (j+1) (by omega)
  obtain ⟨L1,R1,hJ⟩ := pat.pow
  change L1 ++ GapMid.pw (w.a₀ ++ w.a₁) 10 ++ R1 = w.mark at hJ
  have hl : L1.length + (GapMid.pw (w.a₀ ++ w.a₁) 10).length + R1.length = w.mark.length := by
    rw [← hJ]; simp only [List.length_append]
  have hpw : (GapMid.pw (w.a₀ ++ w.a₁) 10).length = 10 * (w.a₀ ++ w.a₁).length := length_pw _ _
  obtain ⟨o, ho⟩ : ∃ y, y = x1 + L1.length := ⟨_, rfl⟩
  have splitJ := GapMid.seg_split g.X L1 (GapMid.pw (w.a₀ ++ w.a₁) 10 ++ R1)
    (show x1 ≤ x1+w.mark.length by omega) (by omega) (by rw [m1, ← hJ, List.append_assoc])
  rw [← ho] at splitJ
  have splitP := GapMid.seg_split g.X (GapMid.pw (w.a₀ ++ w.a₁) 10) R1
    (show o ≤ x1+w.mark.length by omega) (by omega) splitJ.2
  have power : seg g.X o (o + 10*(w.a₀ ++ w.a₁).length) = GapMid.pw (w.a₀ ++ w.a₁) 10 := by
    have := splitP.1
    rwa [length_pw] at this
  refine ⟨g.X.take x0, seg g.X x0 o, w.a₀ ++ w.a₁, ?_, ?_, pat.root, ?_, ?_, ?_, ?_⟩
  · have e : g.X.take x0 ++ seg g.X x0 o ++ GapMid.pw (w.a₀ ++ w.a₁) 10 =
        g.X.take (o + 10*(w.a₀ ++ w.a₁).length) := by
      rw [← power, take_seg g.X (show x0 ≤ o by omega) (by omega),
        take_seg g.X (by omega) (by omega)]
    rw [e]
    have cX : commonL c <+: g.X := ⟨_, (commonL_X c).symm⟩
    apply List.prefix_of_prefix_length_le (List.take_prefix _ _) cX
    rw [List.length_take]
    omega
  · refine ⟨GapMid.pw (w.a₀ ++ w.a₁) 10, w.a₀ ++ w.a₁, pat.root, ⟨10, List.infix_refl _⟩, ?_,
      by rw [length_pw]; exact le_rfl⟩
    have sub : seg g.X x0 (x0+w.mark.length) <:+: seg g.X x0 o :=
      seg_sub _ le_rfl (by omega)
    rw [m0, ← hJ] at sub
    exact List.IsInfix.trans ⟨L1, R1, rfl⟩ sub
  · simp only [List.length_take]
    omega
  · simp only [List.length_take]
    omega
  · rw [← GapMid.seg_append g.X (show x0 ≤ x0 + w.mark.length by omega) (by omega) (by omega), m0]
    exact List.prefix_append _ _
  · rw [List.length_append, List.length_append, List.length_take, hpw,
      GapMid.length_seg g.X (show x0 ≤ o by omega) (by omega)]
    omega

theorem rawEnd_le (g : ProductCuts w) : g.s₀ ≤ g.raw ∧ g.rawEnd ≤ g.s₃ := by
  obtain ⟨start, stop, pq, bound, copy, _, _, _, _⟩ := g.win.1.2.2.2.1.2.1.1
  have h : seg (output w) g.s₀ g.s₃ = g.sL ++ (seg g.X g.pp g.qq ++ g.sR) := by
    simpa only [List.append_assoc] using copy
  have size := congrArg List.length h
  rw [GapMid.length_seg _ start stop] at size
  simp only [List.length_append, GapMid.length_seg g.X pq bound] at size
  constructor
  · simp only [ProductCuts.raw]; omega
  · simp only [ProductCuts.rawEnd, ProductCuts.raw]; omega

end BurnsideOdd.TenRows.EqualityRows
