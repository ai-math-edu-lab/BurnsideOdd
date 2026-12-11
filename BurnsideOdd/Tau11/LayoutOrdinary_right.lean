import BurnsideOdd.Tau11.LayoutOrdinary_left

namespace BurnsideOdd.LayoutOrdinary
open AssemblyGeometry RankR RankCtx Ind Final GapMid Sp12C S71 S71d S47h RunCls LayoutCuts

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)} {w : AssemblyGeometry.Window s}
  {g : ProductCuts w} {A B : Wd m}

theorem right_cls (c : LayoutCuts.Seam g A B) (floor : 413 ≤ n) {right : Wd m}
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
  simp only [LayoutCuts.Seam.sideR, LayoutCuts.Seam.armR, ax.cls_append]
  rw [← mul_assoc, key', mul_assoc]

theorem inv_old_can (c : LayoutCuts.Seam g A B) (floor : 413 ≤ n) :
    inverseWord s g.X ∈ (ctxR s.val).Can := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨_,_,_,_,_,_,_,_,turn,_⟩ := c.selected
  rw [turn.hB, inverseWord, ← ctxR_can_winv s.val]
  exact ax.can_mem _

theorem v_split (c : LayoutCuts.Seam g A B) {left right : Wd m}
    (hL : left ++ P719.dQ c.D₃ c.D₁ c.D₂ = c.D₂) (hR : P719.lcp c.E₃ c.E₁ ++ right = c.E₁) :
    c.v = left ++ c.center ++ right := by
  rw [c.two.hv, ← hL, ← hR]
  simp only [LayoutCuts.Seam.center, List.append_assoc]

theorem right_face (c : LayoutCuts.Seam g A B) (floor : 413 ≤ n) :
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

noncomputable abbrev commonR (c : LayoutCuts.Seam g A B) : Wd m :=
  inverseWord s (c.sideR ++ c.armR) ++ inverseWord s c.center

theorem commonR_X (c : LayoutCuts.Seam g A B) :
    inverseWord s g.X = commonR c ++ inverseWord s (c.armL ++ c.sideL) := by
  rw [c.split]; simp only [commonR, inverseWord, winv_append, List.append_assoc]

theorem right_common (c : LayoutCuts.Seam g A B) (odd : n%2=1) (floor : 413 ≤ n)
    (tight : Tight s.val w.V) (pos : c.Positioned)
    (f : FactorTurn s (inverseWord s B) (inverseWord s c.S) (inverseWord s c.y) c.reflectedRoot) :
    ∃ r, f.W = commonR c ++ r := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨a, hpre, hbare⟩ := right_face c floor
  obtain ⟨_,canB,_⟩ := c.selected
  obtain ⟨vb,_,_,_⟩ := c.seam_lengths floor tight pos
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have mark0 : GapMid.pw (w.a₀++w.a₁) 11 <:+: c.center := pat.pow.trans (c.center_mark pos)
  have mark : GapMid.pw (inverseWord s (w.a₀++w.a₁)) 11 <:+: inverseWord s c.center := by
    rw [inverseWord, ← GapMid.winv_pw]; exact S47.winv_infix _ mark0
  have ilen : c.reflectedRoot.length = c.b.length := by
    simp [LayoutCuts.Seam.reflectedRoot, inverseWord, winv_length]
  obtain ⟨trail, hmid, _, _, hW⟩ := a.synchronize f odd floor (inverse_canonical odd floor canB)
    (inv_old_can c floor)
    (by rw [hbare, inverseWord, winv_length, ilen]; exact vb)
    (by rw [inverseWord, winv_length, ilen]; exact center_short c floor tight pos)
    (ax.root_inv _ pat.root) mark
  obtain ⟨r, hr⟩ := hmid
  refine ⟨r ++ (f.E₃ ++ f.R), ?_⟩
  rw [hW, hpre, ← hr]
  simp only [commonR, List.append_assoc]

theorem right_guard_in_W (c : LayoutCuts.Seam g A B) (odd : n%2=1) (floor : 413 ≤ n)
    (tight : Tight s.val w.V) (pos : c.Positioned)
    (f : FactorTurn s (inverseWord s B) (inverseWord s c.S) (inverseWord s c.y) c.reflectedRoot) :
    ∃ P u S S', Turned s.val (tieCR s.val) g.X P u S ∧ g.qq ≤ P.length ∧
      SideBit s.val (seg g.X g.qq P.length) ∧ u ++ S <:+ B ∧
      Turned s.val (tieCR s.val) (inverseWord s g.X) (inverseWord s S) (inverseWord s u)
        (inverseWord s P) ∧
      inverseWord s S ++ inverseWord s u <+: inverseWord s B ∧
      (ctxR s.val).LongOcc 58 f.W (inverseWord s S) (inverseWord s u) S' := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨P,u,S,on,afterQQ,sideBit,suf⟩ := c.right_guard floor pos
  have suf0 := suf
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-126+81≤n; linarith) (scanX g)
  have onI : Turned s.val (tieCR s.val) (inverseWord s g.X) (inverseWord s S) (inverseWord s u)
      (inverseWord s P) :=
    ⟨longOcc_winv ax on.1, by
      rw [inverseWord, winv_length]
      exact (GapMid.turned_winv s.val (by decide) (by omega) H on.1).mp on.2⟩
  obtain ⟨t, ht⟩ := suf
  have pre : inverseWord s S ++ inverseWord s u <+: inverseWord s B :=
    ⟨inverseWord s t, by rw [← ht]; simp only [inverseWord, winv_append, List.append_assoc]⟩
  obtain ⟨r, hW⟩ := right_common c odd floor tight pos f
  have occ : (ctxR s.val).LongOcc 58 (commonR c ++ inverseWord s (c.armL ++ c.sideL))
      (inverseWord s S) (inverseWord s u) (inverseWord s P) := by
    rw [← commonR_X c]; exact onI.1
  obtain ⟨_,hi⟩ := c.positive_copy pos
  obtain ⟨ld,dp,pe,_⟩ := c.recut_lengths
  have sz := congrArg List.length c.split
  have so := congrArg List.length on.1.1
  simp only [List.length_append] at sz so
  have hlt : (inverseWord s S).length + (inverseWord s u).length < (commonR c).length := by
    simp only [commonR, inverseWord, winv_length, List.length_append]
    simp only [LayoutCuts.Seam.e, LayoutCuts.Seam.p, LayoutCuts.Seam.d, LayoutCuts.Seam.l,
      List.length_append] at hi ld dp pe sz
    omega
  obtain ⟨S',occ'⟩ := L519.longOcc_common_prefix (R' := r) occ hlt
  exact ⟨P,u,S,S',on,afterQQ,sideBit,suf0,onI,pre,hW ▸ occ'⟩

end BurnsideOdd.LayoutOrdinary
