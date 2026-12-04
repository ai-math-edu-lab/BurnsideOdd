import BurnsideOdd.Lay15Z

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx S71 S71b S71c

section Words

variable {α : Type*} {C : RankCtx α} {θ : ℕ}

set_option maxHeartbeats 1600000 in
theorem sparse_endS (hC : C.Axioms) (h15 : C.τ = 15) (hθ : 78 ≤ θ)
    {Y W Pu u E₂ R v : List α} {b K : ℕ}
    (hW : W = Pu ++ u ++ E₂ ++ R)
    (hY : Primitive Y) (hYR : Y ∉ C.Root) (hsp : ¬ LapDense C Y)
    (hu : OccAt C θ W Pu.length u) (hv : OccAt C θ W b v)
    (hb : b ≤ Pu.length + u.length + E₂.length) (hE : S47.Short C 15 E₂)
    (hR : FracPower Y (S71d.seg W (Pu.length + u.length + E₂.length) K))
    (hend : b + v.length ≤ K) :
    b + v.length ≤ Pu.length + u.length + E₂.length := by
  have hτθ : C.τ + 1 ≤ θ := by omega
  rcases lt_trichotomy b Pu.length with hlt | heq | hgt
  · have := hv.lt_end hC hτθ hu hlt
    omega
  · rw [heq] at hv
    have e := hu.unique hv
    rw [← e]
    omega
  · by_contra hcon
    push Not at hcon
    obtain ⟨f, hf, hfv, hθf⟩ := hv.root
    obtain ⟨g, hg, hgu, -⟩ := hu.root
    have hov := hu.overlap hC hv hgt hg hgu hf hfv
    rw [h15] at hov
    have hmin : 16 * min g.length f.length ≤ 16 * f.length :=
      Nat.mul_le_mul_left _ (min_le_right _ _)
    have hvl := hv.end_le
    have hve : S71d.seg W b (b + v.length) = v := by
      obtain ⟨P', S', hl, hP'⟩ := hv
      exact S71d.seg_eq hl.1 hP'.symm (by omega)
    have lW : W.length = Pu.length + u.length + E₂.length + R.length := by
      rw [hW]; simp only [List.length_append]
    obtain ⟨e1, he1⟩ : ∃ e1, e1 = max b (Pu.length + u.length) := ⟨_, rfl⟩
    have hEe : S71d.seg W (Pu.length + u.length) (Pu.length + u.length + E₂.length) = E₂ :=
      S71d.seg_eq (P := Pu ++ u) (Q := R) (by rw [hW]) (by simp) (by simp)
    have x1v : S71d.seg W e1 (Pu.length + u.length + E₂.length) <:+: v := by
      have hs := S71d.seg_sub W (i := b) (j := b + v.length) (i' := e1)
        (j' := Pu.length + u.length + E₂.length) (by omega) (by omega)
      rwa [hve] at hs
    have x1E : S71d.seg W e1 (Pu.length + u.length + E₂.length) <:+: E₂ := by
      have hs := S71d.seg_sub W (i := Pu.length + u.length) (j := Pu.length + u.length + E₂.length)
        (i' := e1) (j' := Pu.length + u.length + E₂.length) (by omega) le_rfl
      rwa [hEe] at hs
    have s1 := hE f hf _ x1E (S71.fracPower_infix hfv x1v)
    rw [S71d.length_seg W (by omega)] at s1
    have x2v : S71d.seg W (Pu.length + u.length + E₂.length) (b + v.length) <:+: v := by
      have hs := S71d.seg_sub W (i := b) (j := b + v.length) (i' := Pu.length + u.length + E₂.length)
        (j' := b + v.length) (by omega) le_rfl
      rwa [hve] at hs
    have x2Y : FracPower Y (S71d.seg W (Pu.length + u.length + E₂.length) (b + v.length)) :=
      S71.fracPower_infix hR (S71d.seg_sub W le_rfl hend)
    have s2 := lap_short_46 hC h15 hY hYR hsp hf x2Y (S71.fracPower_infix hfv x2v)
    rw [S71d.length_seg W hvl] at s2
    have hθ' : 78 * f.length ≤ θ * f.length := Nat.mul_le_mul_right _ hθ
    omega

end Words

section Ctx

open RankR Ind S71d GapMid BurnsideOdd.LayLarge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

set_option maxHeartbeats 1600000 in
theorem exit46_false (hC : (ctxR T).Axioms) (h : τ = 15) {Z B B₀ u y S p R P w Q x a z Y : Wd m}
    {f : ℕ} (hYp : Primitive Y) (hYR : Y ∉ (ctxR T).Root)
    (hsp : ¬ LapDense (ctxR T) (winv (ctxR T).inv Y))
    (hB : B = B₀ ++ u ++ y ++ S) (hS : S = p ++ R) (hZ : R <:+ Z)
    (sp : S47.Short (ctxR T) τ p)
    (hmax : (ctxR T).MaxOcc P w S) (hw : w = x ++ Q ++ y) (ha : a ∈ (ctxR T).Root)
    (hfw : FracPower a w) (hy : (τ+1) * a.length ≤ y.length)
    (occ : OccAt (ctxR T) (5*τ+3) (winv (ctxR T).inv B) f z)
    (fR : f < R.length) (reach : R.length ≤ f + z.length)
    (per : FracPower Y (S71d.seg Z (Z.length - R.length) (Z.length - f))) : False := by
  have hτC : (ctxR T).τ = τ := ctxR_τ T
  obtain ⟨c, hc, fc, big⟩ := occ.root
  have cpos : 0 < c.length := S47.root_pos hC hc
  have hBl : B.length = B₀.length + u.length + y.length + S.length := by
    rw [hB]; simp only [List.length_append]
  have hSl : S.length = p.length + R.length := by rw [hS, List.length_append]
  have hRZ := hZ.length_le
  have hwB : winv (ctxR T).inv B = winv (ctxR T).inv S ++ winv (ctxR T).inv y ++
      winv (ctxR T).inv u ++ winv (ctxR T).inv B₀ := by
    rw [hB]; simp only [winv_append, List.append_assoc]
  have lwB : (winv (ctxR T).inv B).length = B.length := winv_length _ _
  obtain ⟨Pz,Sz,ofr,ef⟩ := occ
  have zseg : S71d.seg (winv (ctxR T).inv B) f (f+z.length) = z :=
    S71d.seg_eq ofr.1 ef.symm (by rw [ef])
  have hAz : f + z.length ≤ (winv (ctxR T).inv B).length := by
    have := congrArg List.length ofr.1; simp only [List.length_append] at this; omega
  have before : R.length < f + 46*c.length := by
    have hq : S71d.seg (winv (ctxR T).inv B) f R.length <:+: z := by
      rw [← zseg]; exact S71d.seg_sub _ le_rfl reach
    have fq : FracPower c (S71d.seg (winv (ctxR T).inv B) f R.length) := S71.fracPower_infix fc hq
    have rB : R <:+ B := ⟨B₀ ++ u ++ y ++ p, by rw [hB, hS]; simp only [List.append_assoc]⟩
    have e1 : S71d.seg (winv (ctxR T).inv B) f R.length =
        winv (ctxR T).inv (S71d.seg B (B.length - R.length) (B.length - f)) := by
      rw [seg_winv _ B fR.le (by omega)]
    have e2 : S71d.seg B (B.length - R.length) (B.length - f) = R.take (R.length - f) := by
      rw [show B.length - f = B.length - R.length + (R.length - f) by omega]
      exact suf_seg rB (by omega)
    have e3 : S71d.seg Z (Z.length - R.length) (Z.length - f) = R.take (R.length - f) := by
      rw [show Z.length - f = Z.length - R.length + (R.length - f) by omega]
      exact suf_seg hZ (by omega)
    rw [e1, e2, ← e3] at fq
    have fY := fracPower_winv (ctxR T).inv per
    have hXp : Primitive (winv (ctxR T).inv Y) := GapMid.primitive_winv hC.inv_inv hYp
    have hXR : winv (ctxR T).inv Y ∉ (ctxR T).Root := by
      intro hr
      have := hC.root_inv _ hr
      rw [winv_winv hC.inv_inv] at this
      exact hYR this
    have lt := lap_short_46 hC (by rw [hτC, h]) hXp hXR hsp hc fY fq
    have len : (S71d.seg Z (Z.length - R.length) (Z.length - f)).length = R.length - f :=
      by rw [S71d.length_seg Z (by omega)]; omega
    rw [winv_length, len] at lt
    omega
  obtain ⟨w₁, S₂, hA₂, hmax₂⟩ := FinWide.maxOcc_at T hC (A := winv (ctxR T).inv B)
    (A'' := winv (ctxR T).inv S ++ winv (ctxR T).inv y ++ winv (ctxR T).inv u)
    (Ps := winv (ctxR T).inv S) (x := winv (ctxR T).inv y) (t := winv (ctxR T).inv u)
    (w := winv (ctxR T).inv w) (S := winv (ctxR T).inv P)
    (Qy := winv (ctxR T).inv Q ++ winv (ctxR T).inv x)
    (a := winv (ctxR T).inv a)
    ⟨winv (ctxR T).inv B₀, hwB.symm⟩ rfl (hC.maxOcc_winv hmax)
    (by rw [hw]; simp only [winv_append, List.append_assoc])
    (hC.root_inv a ha) (fracPower_winv _ hfw) (by rw [winv_length, winv_length]; exact hy)
  have shp : S47.Short (ctxR T) τ (S71d.seg (winv (ctxR T).inv B) R.length S.length) := by
    rw [seg_winv _ B (by omega) (by omega)]
    have e : S71d.seg B (B.length - S.length) (B.length - R.length) = p := by
      apply S71d.seg_eq (P := B₀ ++ u ++ y) (Q := R)
      · rw [hB, hS]; simp only [List.append_assoc]
      · simp only [List.length_append] at hBl ⊢; omega
      · simp only [List.length_append] at hBl ⊢; omega
    rw [e]; exact short_winv T hC sp
  have p1 : min S.length (f + z.length) - R.length < τ * c.length := by
    have sub1 : S71d.seg (winv (ctxR T).inv B) R.length (min S.length (f+z.length)) <:+: z := by
      have h0 := S71d.seg_sub (winv (ctxR T).inv B) (show f ≤ R.length by omega)
        (Nat.min_le_right S.length (f+z.length))
      rwa [zseg] at h0
    have sub2 : S71d.seg (winv (ctxR T).inv B) R.length (min S.length (f+z.length)) <:+:
        S71d.seg (winv (ctxR T).inv B) R.length S.length :=
      S71d.seg_sub _ le_rfl (Nat.min_le_left _ _)
    have hh := shp c hc _ sub2 (S71.fracPower_infix fc sub1)
    rw [S71d.length_seg _ ((Nat.min_le_left _ _).trans (by omega))] at hh
    exact hh
  have p2 : f + z.length ≤ S.length ∨ f + z.length < S.length + (τ+1)*c.length := by
    by_cases hle : f + z.length ≤ S.length
    · exact Or.inl hle
    · right
      obtain ⟨a₂,ha₂,fa₂⟩ := hmax₂.1
      have ov := hC.occ_overlap (ofr.1.symm.trans hA₂) ofr.2.1 hc fc hmax₂ ha₂ fa₂
        (by rw [ef, winv_length]; omega)
      rw [ctxR_τ, ef, winv_length] at ov
      have mn : (τ+1) * min c.length a₂.length ≤ (τ+1) * c.length :=
        Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
      omega
  have e5 : (5*τ+3)*c.length = 5*(τ*c.length) + 3*c.length := by ring
  have e1 : (τ+1)*c.length = τ*c.length + c.length := by ring
  have t15 : τ * c.length = 15 * c.length := by rw [h]
  rw [e5] at big
  rw [e1] at p2
  omega

end Ctx

end BurnsideOdd.Lay15
