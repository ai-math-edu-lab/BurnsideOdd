import BurnsideOdd.Lay15ZE

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx S71 S71b S71c

section Gen

variable {α : Type*}

def ReclassD (C : RankCtx α) (L u R v : List α) : Prop :=
  (∃ L' D₁ Xr : List α, C.can (L ++ v ++ R) = L' ++ Xr ∧ L = L' ++ D₁ ∧ P719a.SideBitC C D₁) ∨
  (∃ L' E₃ Rt : List α, C.can (L ++ v ++ R) = L' ++ E₃ ++ Rt ∧ L' <+: L ∧ C.Side E₃ ∧
    (Rt <:+ R ∨ ∃ s, Rt = s ++ R))

end Gen

section Tower

variable {m n τ : ℕ} {R : ℕ∞}

open TowerFull FinWide

theorem tail_split {a u Rr Rt : Wd m} (h : TurnTail n τ a u Rr Rt) :
    Rt <:+ Rr ∨ ∃ s, Rt = s ++ Rr := by
  obtain ⟨s, -, -, hRt⟩ := h
  rcases le_or_gt Rt.length Rr.length with hle | hlt
  · exact Or.inl (List.suffix_of_suffix_length_le hRt (List.suffix_append s Rr) hle)
  · right
    obtain ⟨s', hs'⟩ := List.suffix_of_suffix_length_le (List.suffix_append s Rr) hRt hlt.le
    exact ⟨s', hs'.symm⟩

theorem classif_zeroD (T : TowerFull m n τ 0 R) (r S : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (h3 : T.toTower.IH3At r) (hτn : τ ≤ n) (hτ : 1 ≤ τ) :
    ∀ a ∈ (T.toTower.ctxS r S).Root, ∀ L u R v : Wd m, L ++ u ++ R ∈ (T.toTower.ctxS r S).Can →
      (T.toTower.ctxS r S).MaxOcc L u R → (T.toTower.ctxS r S).IsCompl a u v →
      τ * a.length ≤ u.length → ReclassD (T.toTower.ctxS r S) L u R v := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  have hi : (i : ℕ∞) ≤ R := by simpa using hR
  have hS : T.toTower.SideFree i := T.toTower.sideFree_zero i h3
  intro a ha L u R v hA hmax hv hτu
  have ha' : (List.replicate n a).flatten ∈ T.Rel (i + 1) := ha
  obtain ⟨hal, -⟩ := T.toTower.root_facts h3 ha'
  have hmL : ∀ (L₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → ¬ FracPower a ([c] ++ u) := by
    intro L₀ c hL hf
    have h := (hmax.2 [c] [] L₀ R hL (by simp) ⟨a, ha, by simpa using hf⟩).1
    exact List.cons_ne_nil _ _ h
  have hmR : ∀ (R₀ : Wd m) (c : Fin m × Bool), R = [c] ++ R₀ → ¬ FracPower a (u ++ [c]) := by
    intro R₀ c hR hf
    have h := (hmax.2 [] [c] L R₀ (by simp) hR ⟨a, ha, by simpa using hf⟩).2
    exact List.cons_ne_nil _ _ h
  obtain ⟨w, hw, hvw⟩ := hv
  have hu : u <+: (List.replicate n a).flatten := ⟨w, hw⟩
  have hun : u.length ≤ n * a.length := by
    have := hu.length_le
    rwa [length_flatten_replicate] at this
  have hvw' : v = FreeGroup.invRev w := hvw.trans (TowerGlue.winv_linv w)
  have hcompl : TurnCompl n a u v := by
    left
    rw [hvw', FreeGroup.invRev_invRev]
    exact hw
  have hA' : L ++ u ++ R ∈ T.Can i := hA
  have hτpos : 0 < τ * a.length := Nat.mul_pos (by omega) hal
  rcases lemma_4_25_i_genZ T hi h3 hS hτn (N := n) ha' hA' hmL hmR hu hτu hcompl with
    ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', h⟩ | ⟨L', D₁, D₃', E₃, Rt, h⟩ | ⟨L', E₃, Rt, h, -⟩
  · exact Or.inl ⟨L', D₁, D₃ ++ v' ++ E₃ ++ R', by
      show T.can i (L ++ v ++ R) = _; rw [h.hres]; simp only [List.append_assoc], h.hL,
      Or.inr ⟨D₁, ⟨D₁, D₂, D₃, h.triD, Or.inl rfl⟩, List.infix_refl _⟩⟩
  · obtain ⟨D₂, D₃, t, triD, -⟩ := h.triD
    exact Or.inl ⟨L', D₁, D₃' ++ E₃ ++ Rt, by
      show T.can i (L ++ v ++ R) = _; rw [h.hres]; simp only [List.append_assoc], h.hL,
      Or.inr ⟨D₁, ⟨D₁, D₂, D₃, triD, Or.inl rfl⟩, List.infix_refl _⟩⟩
  · obtain ⟨E₁, E₂, triE⟩ := h.triE
    exact Or.inr ⟨L', E₃, Rt, by show T.can i (L ++ v ++ R) = _; rw [h.hres], h.hL,
      ⟨E₁, E₂, E₃, triE, Or.inr (Or.inr rfl)⟩, tail_split h.tail⟩

theorem classifHigh_zeroD (T : TowerFull m n τ 0 R) (r S : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (h3 : T.toTower.IH3At r) (hτn : τ ≤ n) :
    ∀ a ∈ (T.toTower.ctxS r S).Root, ∀ L u R v : Wd m, L ++ u ++ R ∈ (T.toTower.ctxS r S).Can →
      (T.toTower.ctxS r S).MaxOcc L u R → S47h.ComplHigh (T.toTower.ctxS r S) a u v →
      ReclassD (T.toTower.ctxS r S) L u R v := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  have hi : (i : ℕ∞) ≤ R := by simpa using hR
  have hS : T.toTower.SideFree i := T.toTower.sideFree_zero i h3
  intro a ha L u R v hA hmax hv
  have ha' : (List.replicate n a).flatten ∈ T.Rel (i + 1) := ha
  obtain ⟨hal, -⟩ := T.toTower.root_facts h3 ha'
  have hmL : ∀ (L₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → ¬ FracPower a ([c] ++ u) := by
    intro L₀ c hL hf
    have h := (hmax.2 [c] [] L₀ R hL (by simp) ⟨a, ha, by simpa using hf⟩).1
    exact List.cons_ne_nil _ _ h
  have hmR : ∀ (R₀ : Wd m) (c : Fin m × Bool), R = [c] ++ R₀ → ¬ FracPower a (u ++ [c]) := by
    intro R₀ c hR hf
    have h := (hmax.2 [] [c] L R₀ (by simp) hR ⟨a, ha, by simpa using hf⟩).2
    exact List.cons_ne_nil _ _ h
  obtain ⟨N, hpre⟩ := hv.prefix
  have hul : u.length = n * a.length + v.length := hv.length
  obtain ⟨hu, N', hvN⟩ := hv
  have hA' : L ++ u ++ R ∈ T.Can i := hA
  by_cases hbig : (n + τ) * a.length ≤ u.length
  · have e1 : (n + τ) * a.length = n * a.length + τ * a.length := by ring
    have hvl2 : v.length ≤ N' * a.length := by
      have h := hvN.length_le
      rw [length_flatten_replicate] at h
      exact h
    have hτN : τ ≤ N' := Nat.le_of_mul_le_mul_right (by omega) hal
    have hτv : (List.replicate τ a).flatten <+: v :=
      List.prefix_of_prefix_length_le (TowerFull.pow_prefix_le hτN) hvN
        (by rw [length_flatten_replicate]; omega)
    have hu' : u = (List.replicate n a).flatten ++ v := hu
    have hA'' : L ++ ((List.replicate n a).flatten ++ v) ++ R ∈ T.Can i := by
      rw [← hu']; exact hA'
    have e := (T.lemma_4_25_type1 hi h3 ha' hA'' hτv).2
    exact Or.inl ⟨L, [], v ++ R, by
      show T.can i (L ++ v ++ R) = _; rw [e]; simp only [List.append_assoc], by simp, Or.inl rfl⟩
  · have hτu : τ * a.length ≤ u.length := by
      have : τ * a.length ≤ n * a.length := Nat.mul_le_mul_right _ hτn
      omega
    have hcompl : TurnCompl n a u v := Or.inr hu
    rcases lemma_4_25_i_genZ T hi h3 hS hτn (N := N) ha' hA' hmL hmR hpre hτu hcompl with
      ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', h⟩ | ⟨L', D₁, D₃', E₃, Rt, h⟩ | ⟨L', E₃, Rt, h, -⟩
    · exact Or.inl ⟨L', D₁, D₃ ++ v' ++ E₃ ++ R', by
        show T.can i (L ++ v ++ R) = _; rw [h.hres]; simp only [List.append_assoc], h.hL,
        Or.inr ⟨D₁, ⟨D₁, D₂, D₃, h.triD, Or.inl rfl⟩, List.infix_refl _⟩⟩
    · obtain ⟨D₂, D₃, t, triD, -⟩ := h.triD
      exact Or.inl ⟨L', D₁, D₃' ++ E₃ ++ Rt, by
        show T.can i (L ++ v ++ R) = _; rw [h.hres]; simp only [List.append_assoc], h.hL,
        Or.inr ⟨D₁, ⟨D₁, D₂, D₃, triD, Or.inl rfl⟩, List.infix_refl _⟩⟩
    · obtain ⟨E₁, E₂, triE⟩ := h.triE
      exact Or.inr ⟨L', E₃, Rt, by show T.can i (L ++ v ++ R) = _; rw [h.hres], h.hL,
        ⟨E₁, E₂, E₃, triE, Or.inr (Or.inr rfl)⟩, tail_split h.tail⟩

end Tower

section Ctx

open RankR Ind S71d GapMid RunCls

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem turn_reclass (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) (hT : T.toTower.RelSpecUpTo k)
    {Y X P w S a v : Wd m} (t : S47h.TurnG (ctxR T) Y X P w S a v)
    (hτw : τ * a.length ≤ w.length) : ReclassD (ctxR T) P w S v := by
  have hcl := classif_zeroD (setData T (D0 T)) (k + 1) τ (by omega) (sub_cast k)
    ((setData T (D0 T)).ih3At_of_relSpec (relSpec0 T) (sub_cast k) (by omega) (by omega))
    (by omega) (by omega)
  have hch := classifHigh_zeroD (setData T (D0 T)) (k + 1) τ (by omega) (sub_cast k)
    ((setData T (D0 T)).ih3At_of_relSpec (relSpec0 T) (sub_cast k) (by omega) (by omega))
    (by omega)
  have hYc : P ++ w ++ S ∈ (ctxR T).Can := by rw [← t.hA]; exact t.can
  rcases t.compl with hv | hv
  · exact hcl a t.root P w S v hYc t.max hv hτw
  · exact hch a t.root P w S v hYc t.max hv

set_option maxHeartbeats 1600000 in
theorem left_exit_false (hC : (ctxR T).Axioms) (hτ : 5 ≤ τ)
    {A Ps x t w S Q y a z V Lst D₁ : Wd m} {f kr : ℕ} (nr : NonRoot T V) (ht : Tight T V)
    (hAA : Ps ++ x ++ t <+: A) (hP : Ps = Lst ++ D₁) (sp : S47.Short (ctxR T) τ D₁)
    (hmax : (ctxR T).MaxOcc Ps w S) (hw : w = x ++ Q ++ y) (ha : a ∈ (ctxR T).Root)
    (hfw : FracPower a w) (hx : (τ+1) * a.length ≤ x.length)
    (occ : OccAt (ctxR T) (5*τ+3) A f z) (fL : f < Lst.length) (reach : Lst.length ≤ f + z.length)
    (per : FracPower (V.rotate kr) (S71d.seg A f Lst.length)) : False := by
  obtain ⟨c, hc, fc, big⟩ := occ.root
  have cpos : 0 < c.length := S47.root_pos hC hc
  obtain ⟨At, hAt⟩ := hAA
  have lPs : Ps.length = Lst.length + D₁.length := by rw [hP, List.length_append]
  obtain ⟨Pz,Sz,ofr,ef⟩ := occ
  have zseg : S71d.seg A f (f+z.length) = z :=
    S71d.seg_eq ofr.1 ef.symm (by rw [ef])
  have hAz : f + z.length ≤ A.length := by
    have := congrArg List.length ofr.1; simp only [List.length_append] at this; omega
  have hAl : A.length = Ps.length + x.length + t.length + At.length := by
    rw [← hAt]; simp only [List.length_append]
  have before : Lst.length < f + (τ+2)*c.length := by
    by_contra! hb
    have hq : S71d.seg A f Lst.length <:+: z := by
      rw [← zseg]; exact S71d.seg_sub _ le_rfl reach
    have fq : FracPower c (S71d.seg A f Lst.length) := S71.fracPower_infix fc hq
    have len : (S71d.seg A f Lst.length).length = Lst.length - f := by
      rw [S71d.length_seg A (by omega)]
    exact not_tight_of_frac T hC nr.1 (fun h => nr.2.2.2 ((mem_root T).1 h)) kr hc per fq
      (by rw [len]; omega) ht
  obtain ⟨w₁, S₂, hA₂, hmax₂⟩ := FinWide.maxOcc_at T hC (A := A) (A'' := Ps ++ x ++ t)
    (Ps := Ps) (x := x) (t := t) (w := w) (S := S) (Qy := Q ++ y) (a := a)
    ⟨At, hAt⟩ rfl hmax (by rw [hw]; simp only [List.append_assoc]) ha hfw hx
  have shp : S47.Short (ctxR T) τ (S71d.seg A Lst.length Ps.length) := by
    have e : S71d.seg A Lst.length Ps.length = D₁ := by
      apply S71d.seg_eq (P := Lst) (Q := x ++ t ++ At)
      · rw [← hAt, hP]; simp only [List.append_assoc]
      · rfl
      · omega
    rw [e]; exact sp
  have p1 : min Ps.length (f + z.length) - Lst.length < τ * c.length := by
    have sub1 : S71d.seg A Lst.length (min Ps.length (f+z.length)) <:+: z := by
      have h0 := S71d.seg_sub A (show f ≤ Lst.length by omega)
        (Nat.min_le_right Ps.length (f+z.length))
      rwa [zseg] at h0
    have sub2 : S71d.seg A Lst.length (min Ps.length (f+z.length)) <:+:
        S71d.seg A Lst.length Ps.length :=
      S71d.seg_sub _ le_rfl (Nat.min_le_left _ _)
    have hh := shp c hc _ sub2 (S71.fracPower_infix fc sub1)
    rw [S71d.length_seg _ ((Nat.min_le_left _ _).trans (by omega))] at hh
    exact hh
  have p2 : f + z.length ≤ Ps.length ∨ f + z.length < Ps.length + (τ+1)*c.length := by
    by_cases hle : f + z.length ≤ Ps.length
    · exact Or.inl hle
    · right
      obtain ⟨a₂,ha₂,fa₂⟩ := hmax₂.1
      have ov := hC.occ_overlap (ofr.1.symm.trans hA₂) ofr.2.1 hc fc hmax₂ ha₂ fa₂ (by omega)
      rw [ctxR_τ] at ov
      have mn : (τ+1) * min c.length a₂.length ≤ (τ+1) * c.length :=
        Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
      omega
  have e5 : (5*τ+3)*c.length = 5*(τ*c.length) + 3*c.length := by ring
  have e2 : (τ+2)*c.length = τ*c.length + 2*c.length := by ring
  have e1 : (τ+1)*c.length = τ*c.length + c.length := by ring
  rw [e5] at big
  rw [e2] at before
  rw [e1] at p2
  have tpos : 0 < τ * c.length := Nat.mul_pos (by omega) cpos
  omega

end Ctx

end BurnsideOdd.Lay15
