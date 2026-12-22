import BurnsideOdd.Tau10.EqualityRows_reserves
import BurnsideOdd.Tau10.EqualityRows_sync

namespace BurnsideOdd.TenRows.EqualityRows

open WindowBranches RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {A B : Wd m}

theorem old_can (c : Ordinary g A B) (floor : 377 ≤ n) : g.X ∈ (ctxR s.val).Can := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨_,_,_,_,_,_,_,_,turn,_⟩ := c.selected
  rw [turn.hB]
  exact ax.can_mem _

theorem center_length (c : Ordinary g A B) (floor : 377 ≤ n) (_tight : Tight s.val w.V)
    (pos : c.Positioned) : c.center.length < 12*c.b.length := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hb,_⟩ := c.selected
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have root := ax.root_inv _ hb
  have neg := c.below_complement
  have fv : FracPower (winv (ctxR s.val).inv c.b) c.v :=
    ⟨n,(show c.v <+: _ from ⟨_,neg.append_winv⟩).isInfix⟩
  have short := pos.2
  have lc := short _ root _ (List.infix_refl _) (S47.frac_sub fv c.center_bare)
  simpa only [winv_length] using lc

theorem right_cls (c : Ordinary g A B) (floor : 377 ≤ n) {right : Wd m}
    (hR : P719.lcp c.E₃ c.E₁ ++ right = c.E₁) :
    (ctxR s.val).cls (c.sideR ++ c.armR) = (ctxR s.val).cls right * (ctxR s.val).cls c.S := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have tri := ax.tri_cls _ _ _ c.two.triE
  have dec := congrArg (ctxR s.val).cls (P719.decomp c.E₃ c.E₁ c.E₂)
  have h1 := congrArg (ctxR s.val).cls hR
  simp only [ax.cls_append] at dec h1
  have key : (ctxR s.val).cls (P719.lcp c.E₃ c.E₁) * ((ctxR s.val).cls (P719.dM c.E₃ c.E₁ c.E₂) *
      (ctxR s.val).cls (P719.dQ c.E₃ c.E₁ c.E₂)) = (ctxR s.val).cls (P719.lcp c.E₃ c.E₁) *
      ((ctxR s.val).cls right * (ctxR s.val).cls c.E₂) := by
    calc _ = (ctxR s.val).cls c.E₃ := by rw [dec, mul_assoc]
      _ = (ctxR s.val).cls c.E₁ * (ctxR s.val).cls c.E₂ := tri.symm
      _ = _ := by rw [← h1, mul_assoc]
  have key' := mul_left_cancel key
  rw [c.two.hR]
  simp only [Ordinary.sideR, Ordinary.armR, ax.cls_append]
  rw [← mul_assoc, key', mul_assoc]

theorem inv_old_can (c : Ordinary g A B) (floor : 377 ≤ n) :
    inverseWord s g.X ∈ (ctxR s.val).Can := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨_,_,_,_,_,_,_,_,turn,_⟩ := c.selected
  rw [turn.hB, inverseWord, ← ctxR_can_winv s.val]
  exact ax.can_mem _

theorem v_split (c : Ordinary g A B) {left right : Wd m}
    (hL : left ++ P719.dQ c.D₃ c.D₁ c.D₂ = c.D₂) (hR : P719.lcp c.E₃ c.E₁ ++ right = c.E₁) :
    c.v = left ++ c.center ++ right := by
  rw [c.two.hv, ← hL, ← hR]
  simp only [Ordinary.center, List.append_assoc]

theorem left_face2 (c : Ordinary g A B) (floor : 377 ≤ n) {left right : Wd m}
    (hL : left ++ P719.dQ c.D₃ c.D₁ c.D₂ = c.D₂) (hR : P719.lcp c.E₃ c.E₁ ++ right = c.E₁) :
    ∃ a : Face s g.X c.P c.b c.center, a.pre = c.armL ++ c.sideL ∧ a.bare = c.v ∧
      a.trim = left := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have neg := c.below_complement
  have vert := WindowGuard.recut_vertex ax c.two.hL c.two.triD (P719.decomp c.D₃ c.D₁ c.D₂) hL []
  simp only [List.append_nil] at vert
  exact ⟨⟨c.armL ++ c.sideL, c.sideR ++ c.armR, left, right, c.v,
    by simpa only [List.append_assoc] using c.split, v_split c hL hR, ⟨_,neg.append_winv⟩, vert⟩,
    rfl, rfl, rfl⟩

theorem right_face2 (c : Ordinary g A B) (floor : 377 ≤ n) {left right : Wd m}
    (hL : left ++ P719.dQ c.D₃ c.D₁ c.D₂ = c.D₂) (hR : P719.lcp c.E₃ c.E₁ ++ right = c.E₁) :
    ∃ a : Face s (inverseWord s g.X) (inverseWord s c.S) c.reflectedRoot (inverseWord s c.center),
      a.pre = inverseWord s (c.sideR ++ c.armR) ∧ a.bare = inverseWord s c.v ∧
      a.trim = inverseWord s right := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,root,_⟩ := c.selected
  have comp := c.below_complement
  have invComp : (ctxR s.val).IsCompl c.reflectedRoot (inverseWord s c.u) (inverseWord s c.v) := by
    obtain ⟨_,_,ray⟩ := comp.rotate_pow (ax.root_primitive _ root).length_pos
    exact ⟨c.v,ray,rfl⟩
  have vs := v_split c hL hR
  refine ⟨⟨inverseWord s (c.sideR ++ c.armR), inverseWord s (c.armL ++ c.sideL),
    inverseWord s right, inverseWord s left, inverseWord s c.v, ?_, ?_, ⟨_,invComp.append_winv⟩,
    ?_⟩, rfl, rfl, rfl⟩
  · rw [c.split]; simp only [inverseWord, winv_append, List.append_assoc]
  · rw [vs]; simp only [inverseWord, winv_append, List.append_assoc]
  · simp only [inverseWord, ax.cls_winv, right_cls c floor hR, mul_inv_rev]

abbrev commonL (c : Ordinary g A B) : Wd m := c.armL ++ c.sideL ++ c.center

theorem commonL_X (c : Ordinary g A B) : g.X = commonL c ++ (c.sideR ++ c.armR) := by
  simpa only [commonL, List.append_assoc] using c.split

noncomputable abbrev commonR (c : Ordinary g A B) : Wd m :=
  inverseWord s (c.sideR ++ c.armR) ++ inverseWord s c.center

theorem commonR_X (c : Ordinary g A B) :
    inverseWord s g.X = commonR c ++ inverseWord s (c.armL ++ c.sideL) := by
  rw [c.split]; simp only [commonR, inverseWord, winv_append, List.append_assoc]

def SeamQ (s : Final5.Stage3 m n 10 (k+1)) (W : Wd m) (i' j' : ℕ) (c₀ : Wd m) (bl : ℕ) : Prop :=
  (ctxR s.val).MaxOcc (W.take i') (S71d.seg W i' j') (W.drop j') ∧ j' ≤ W.length ∧ i' ≤ j' ∧
    c₀ ∈ (ctxR s.val).Root ∧ FracPower c₀ (S71d.seg W i' j') ∧ c₀.length = bl

theorem seam_basic (c : Ordinary g A B) (floor : 377 ≤ n) (tight : Tight s.val w.V)
    (pos : c.Positioned) :
    c.D₂.length < 10*c.b.length ∧ c.E₁.length < 10*c.b.length ∧
    c.b.length ≤ c.center.length := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hb,_⟩ := c.selected
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have root := ax.root_inv _ hb
  have neg := c.below_complement
  have fv : FracPower (winv (ctxR s.val).inv c.b) c.v :=
    ⟨n,(show c.v <+: _ from ⟨_,neg.append_winv⟩).isInfix⟩
  have fd : c.D₂ <:+: c.v := by
    rw [c.two.hv]
    exact ((List.prefix_append _ _).trans (List.prefix_append _ _)).isInfix
  have fe : c.E₁ <:+: c.v := by rw [c.two.hv]; exact (List.suffix_append _ _).isInfix
  have ld := S47.side_short ax c.two.side_D₂ _ root _ (List.infix_refl _) (S47.frac_sub fv fd)
  have le := S47.side_short ax c.two.side_E₁ _ root _ (List.infix_refl _) (S47.frac_sub fv fe)
  change c.D₂.length < 10*(winv _ c.b).length at ld
  change c.E₁.length < 10*(winv _ c.b).length at le
  rw [winv_length] at ld le
  refine ⟨ld, le, ?_⟩

  by_contra! hshort
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have mark : GapMid.pw (w.a₀++w.a₁) 10 <:+: c.center := pat.pow.trans (c.center_mark pos)
  have fc : FracPower (winv (ctxR s.val).inv c.b) c.center := S47.frac_sub fv c.center_bare
  have ibp := (ax.root_primitive _ root).length_pos
  obtain ⟨ρ, hρ⟩ := Blk.frac_prefix_rotate ibp fc
  have cpos : 0 < c.center.length := by
    have := mark.length_le
    have := (ax.root_primitive _ pat.root).length_pos
    rw [length_pw] at *; omega
  have y1 : (winv (ctxR s.val).inv c.b).rotate ρ <+:
      (List.replicate c.center.length ((winv (ctxR s.val).inv c.b).rotate ρ)).flatten := by
    obtain ⟨N, hN⟩ : ∃ N, c.center.length = N + 1 := ⟨_, (Nat.succ_pred_eq_of_pos cpos).symm⟩
    rw [hN, List.replicate_succ, List.flatten_cons]
    exact List.prefix_append _ _
  have inRot : c.center <+: (winv (ctxR s.val).inv c.b).rotate ρ :=
    List.prefix_of_prefix_length_le hρ y1 (by rw [List.length_rotate, winv_length]; omega)
  exact ax.cor_4_6 _ pat.root _ (ax.root_rotate _ root ρ) (mark.trans inRot.isInfix)

end BurnsideOdd.TenRows.EqualityRows
