import BurnsideOdd.Lay15Q

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx S71 S71b S71c LeftEntry

section Words

variable {α : Type*} {C : RankCtx α} {θ : ℕ}

theorem occ_left_sharpY (hC : C.Axioms) (hτ : 2 ≤ C.τ) {a a₀ a₁ w₀ X₁ Y : List α} {mm : ℕ}
    (hae : a = a₀ ++ a₁) (hwe : w₀ = GapMid.pw a mm ++ a₀) (hYe : Y = w₀ ++ X₁)
    (ha : a ∈ C.Root) (ha₁ : a₁ ≠ []) (hmm : C.τ + 1 ≤ mm) (hY : Primitive Y)
    (hX₁ : X₁ = [] ∨ MaxIn (FracPower a) X₁ w₀ X₁)
    {W Pre R : List α} (eW : W = Pre ++ (Y ++ a) ++ R)
    {b : ℕ} {v : List α} (ho : OccAt C θ W b v) (hb : b ≤ Pre.length) :
    b + v.length < Pre.length + Y.length + a.length := by
  by_contra hcon
  have haP := hC.root_primitive a ha
  have hal := haP.length_pos
  have hwpre : GapMid.pw a (C.τ + 1) <+: w₀ := by
    obtain ⟨l, hl⟩ : ∃ l, mm = (C.τ + 1) + l := ⟨mm - (C.τ + 1), by omega⟩
    rw [hwe, hl, GapMid.pw_add a (C.τ + 1) l, List.append_assoc]
    exact List.prefix_append _ _
  have hapre : a <+: w₀ := by
    have : a <+: GapMid.pw a (C.τ + 1) := by
      rw [GapMid.pw_succ]; exact List.prefix_append _ _
    exact this.trans hwpre
  have hp : win W Pre.length (Y ++ a).length = Y ++ a := win_of_eq eW
  obtain ⟨c, hc, hfc, -⟩ := ho.root
  have hWl := ho.end_le
  have hpv : Y ++ a <:+: v := by
    rw [← hp]
    conv_rhs => rw [← ho.win]
    exact win_sub W hb (by simp only [List.length_append]; omega) hWl
  have hpc : FracPower c (Y ++ a) := S71.fracPower_infix hfc hpv
  have hpow : GapMid.pw a (C.τ + 1) <:+: Y ++ a := by
    rw [hYe, List.append_assoc]
    exact (hwpre.trans (List.prefix_append _ _)).isInfix
  obtain ⟨k, hk⟩ := root_of_pow_succ hC hτ ha hc hpc hpow
  have hpa : FracPower a (Y ++ a) := by
    have h := S71b.fracPower_rotate (hC.root_primitive c hc).length_pos hpc k
    rw [← hk] at h
    exact h
  have hYa : a <+: Y ++ a := by
    rw [hYe, List.append_assoc]; exact hapre.trans (List.prefix_append _ _)
  have hpre := frac_phase0 hal hpa hYa
  by_cases hX : X₁ = []
  ·
    subst hX
    rw [List.append_nil] at hYe
    by_cases h0 : a₀ = []
    · subst h0
      rw [List.append_nil] at hwe
      have := hY a mm (by rw [hYe, hwe])
      omega
    ·
      have h0l : 0 < a₀.length := List.length_pos_iff.mpr h0
      have h1l : 0 < a₁.length := List.length_pos_iff.mpr ha₁
      have hLl : (Y ++ a).length = mm * a.length + a₀.length + a.length := by
        rw [hYe, hwe]; simp only [List.length_append, GapMid.length_pw]
      have hmmL : mm + 2 ≤ (Y ++ a).length := by
        have : mm ≤ mm * a.length := Nat.le_mul_of_pos_right mm hal
        rw [hLl]; omega
      obtain ⟨l, hl⟩ : ∃ l, (Y ++ a).length = mm + 2 + l := ⟨_, (Nat.add_sub_cancel' hmmL).symm⟩
      rw [hl, GapMid.pw_add, GapMid.pw_add, hYe, hwe] at hpre
      rw [List.append_assoc, List.append_assoc] at hpre
      have h2 := (List.prefix_append_right_inj (GapMid.pw a mm)).1 hpre
      have e2 : GapMid.pw a 2 = a₀ ++ a₁ ++ (a₀ ++ a₁) := by
        simp [GapMid.pw, List.replicate_succ, hae]
      rw [e2, hae] at h2
      simp only [List.append_assoc] at h2
      have h3 := (List.prefix_append_right_inj a₀).1 h2
      have h4 : a₁ ++ a₀ <+: a₁ ++ (a₀ ++ (a₁ ++ GapMid.pw (a₀ ++ a₁) l)) := by
        rw [← List.append_assoc]; exact List.prefix_append _ _
      have hc' : a₀ ++ a₁ = a₁ ++ a₀ :=
        List.IsPrefix.eq_of_length (List.prefix_of_prefix_length_le h3 h4
          (by simp only [List.length_append]; omega)) (by simp only [List.length_append]; omega)
      exact not_comm_of_primitive (hae ▸ haP) h0 ha₁ hc'
  ·
    obtain ⟨x, X₁', rfl⟩ : ∃ x X₁', X₁ = x :: X₁' := by
      cases X₁ with
      | nil => exact absurd rfl hX
      | cons x X₁' => exact ⟨x, X₁', rfl⟩
    rcases hX₁ with h | hmax
    · exact hX h
    · have hf : FracPower a ([] ++ w₀ ++ [x]) := by
        apply S71.fracPower_infix hpa
        rw [List.nil_append, hYe]
        exact (List.prefix_append_right_inj w₀ |>.2 (by simp : [x] <+: x :: X₁')
          |>.trans (List.prefix_append _ _)).isInfix
      have := hmax.2 [] [x] List.nil_suffix (by simp) hf
      simp at this

set_option maxHeartbeats 1600000 in
theorem sparse_end (hC : C.Axioms) (h15 : C.τ = 15) (hS : C.S ≤ 15) (hθ : 78 ≤ θ)
    {Y W Pu u E₂ R v : List α} {b K : ℕ}
    (hW : W = Pu ++ u ++ E₂ ++ R)
    (hY : Primitive Y) (hYR : Y ∉ C.Root) (hsp : ¬ LapDense C Y)
    (hu : OccAt C θ W Pu.length u) (hv : OccAt C θ W b v)
    (hb : b ≤ Pu.length + u.length + E₂.length) (hE : C.Side E₂)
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
    have s1 := S47.side_short hC hE f hf _ x1E (S71.fracPower_infix hfv x1v)
    rw [S71d.length_seg W (by omega)] at s1
    have x2v : S71d.seg W (Pu.length + u.length + E₂.length) (b + v.length) <:+: v := by
      have hs := S71d.seg_sub W (i := b) (j := b + v.length) (i' := Pu.length + u.length + E₂.length)
        (j' := b + v.length) (by omega) le_rfl
      rwa [hve] at hs
    have x2Y : FracPower Y (S71d.seg W (Pu.length + u.length + E₂.length) (b + v.length)) :=
      S71.fracPower_infix hR (S71d.seg_sub W le_rfl hend)
    have s2 := lap_short_46 hC h15 hY hYR hsp hf x2Y (S71.fracPower_infix hfv x2v)
    rw [S71d.length_seg W hvl] at s2
    have hS' : C.S * f.length ≤ 15 * f.length := Nat.mul_le_mul_right _ hS
    have hθ' : 78 * f.length ≤ θ * f.length := Nat.mul_le_mul_right _ hθ
    omega

end Words

section Ctx

open RankR Ind S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.LayLarge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 12800000 in
theorem prodEq_decide (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) {A Z A' V a₀ a₁ G Pu u Su E₂ : Wd m} {kr mm pp x₁ : ℕ}
    (can : A ∈ (rankData T (tieCR T) dec).Can)
    (scan : Z ∈ S47.SCan (ctxR T) ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ)))
    (lz : A' <+: Z) (la : A' <+: A)
    (nr : NonRoot T V) (data : R78Data T V a₀ a₁ G kr mm) (thick : τ+1 ≤ mm)
    (tr : Turned T (tieCR T) Z Pu u Su) (hside : (ctxR T).Side E₂) (hSu : Su = E₂ ++ Z.drop pp)
    (hpx : pp < x₁)
    (hZP : Z = Z.take x₁ ++ GapMid.Pat (V.rotate kr) (w0 a₀ a₁ mm) 4 ++
      Z.drop (x₁ + (GapMid.Pat (V.rotate kr) (w0 a₀ a₁ mm) 4).length))
    (hA' : x₁ + 4*V.length + (a₀++a₁).length < A'.length)
    (hnoZ : ∀ b v, OccAt (ctxR T) (5*τ+3) Z b v → pp < b → b + v.length < A'.length → False)
    (hperZ : ∀ i j, pp ≤ i → i ≤ j → j ≤ x₁ + 3*V.length →
      FracPower (V.rotate kr) (S71d.seg Z i j)) : False := by
  have hτ : 5 ≤ τ := by omega
  have hd : 7*τ+4 ≤ 11*τ+5 := by omega
  let := fbOrd m
  have K := ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have hC := K.ax
  have hτC : (ctxR T).τ = τ := ctxR_τ T
  have hs : (ctxR T).S ≤ (ctxR T).τ := by rw [ctxR_S, ctxR_τ]
  have Dp : Loc4.PatD (ctxR T) (V.rotate kr) (w0 a₀ a₁ mm) G (a₀ ++ a₁) := Loc4.patD_rotV T hC nr data
  obtain ⟨ha, ha1, hmmτ, hrot, hX₁⟩ := data
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have hal : 0 < (a₀ ++ a₁).length := (hC.root_primitive _ ha).length_pos
  have hYp : Primitive (V.rotate kr) := S71.primitive_rotate nr.1 kr
  have hYR : V.rotate kr ∉ (ctxR T).Root := Dp.notRoot
  obtain ⟨wr, hwr⟩ : ∃ wr, wr = GapMid.pw (a₀ ++ a₁) (mm - 1 - τ) ++ a₀ := ⟨_, rfl⟩
  have hw : w0 a₀ a₁ mm = (a₀ ++ a₁) ++ GapMid.pw (a₀ ++ a₁) τ ++ wr := by
    rw [hwr]
    change GapMid.pw (a₀ ++ a₁) mm ++ a₀ = _
    rw [show mm = 1 + (τ + (mm - 1 - τ)) by omega, GapMid.pw_add, GapMid.pw_add]
    simp [GapMid.pw, List.append_assoc]
  have hY : V.rotate kr = (a₀ ++ a₁) ++ GapMid.pw (a₀ ++ a₁) τ ++ (wr ++ G) := by
    have hw' : GapMid.pw (a₀ ++ a₁) mm ++ a₀ = _ := hw
    rw [hrot, hw']; simp only [List.append_assoc]
  have lY := congrArg List.length hY
  simp only [List.length_append, GapMid.length_pw, yl] at lY
  have lal : (a₀ ++ a₁).length = a₀.length + a₁.length := List.length_append
  have p4 : GapMid.pw (V.rotate kr) 4 = V.rotate kr ++ V.rotate kr ++ V.rotate kr ++ V.rotate kr := by
    simp [GapMid.pw, List.append_assoc]
  have hZY : Z = Z.take x₁ ++ (GapMid.pw (V.rotate kr) 4 ++ (a₀ ++ a₁)) ++
      Z.drop (x₁ + 4*V.length + (a₀++a₁).length) := by
    have lP4 := length_pat (V.rotate kr) (w0 a₀ a₁ mm) 4
    have lw0 := congrArg List.length hw
    simp only [List.length_append, GapMid.length_pw] at lw0
    have hseg : S71d.seg Z x₁ (x₁ + (4*V.length + (a₀++a₁).length)) =
        GapMid.pw (V.rotate kr) 4 ++ (a₀ ++ a₁) := by
      apply S71d.seg_eq (P := Z.take x₁)
        (Q := GapMid.pw (a₀ ++ a₁) τ ++ wr ++
          Z.drop (x₁ + (GapMid.Pat (V.rotate kr) (w0 a₀ a₁ mm) 4).length))
      · conv_lhs => rw [hZP]
        rw [GapMid.Pat, hw]; simp only [List.append_assoc]
      · rw [List.length_take]; have := lz.length_le; omega
      · rw [List.length_take, p4]; simp only [List.length_append, yl]; have := lz.length_le; omega
    have := L718.eq_of_seg hseg (by have := lz.length_le; omega)
    rwa [← Nat.add_assoc] at this
  obtain ⟨U₁, hU₁⟩ : ∃ U₁, U₁ = Z.take x₁ := ⟨_, rfl⟩
  obtain ⟨Rz, hRz⟩ : ∃ Rz, Rz = Z.drop (x₁ + 4*V.length + (a₀++a₁).length) := ⟨_, rfl⟩
  rw [← hU₁, ← hRz] at hZY
  have lzl := lz.length_le
  have lU₁ : U₁.length = x₁ := by
    rw [hU₁, List.length_take]; omega
  have lZ : Z.length = x₁ + 4*V.length + (a₀++a₁).length + Rz.length := by
    have := congrArg List.length hZY
    rw [p4] at this; simp only [List.length_append, yl, lU₁] at this ⊢; omega
  obtain ⟨N, hN⟩ : ∃ N, N = x₁ + 3*V.length := ⟨_, rfl⟩
  have hZN : Z.take N = U₁ ++ (V.rotate kr ++ V.rotate kr ++ V.rotate kr) := by
    rw [hZY, p4, hN]
    rw [show U₁ ++ (V.rotate kr ++ V.rotate kr ++ V.rotate kr ++ V.rotate kr ++ (a₀ ++ a₁)) ++ Rz =
      (U₁ ++ (V.rotate kr ++ V.rotate kr ++ V.rotate kr)) ++ (V.rotate kr ++ (a₀ ++ a₁) ++ Rz) by
        simp only [List.append_assoc]]
    rw [List.take_left' (by simp only [List.length_append, lU₁, yl]; omega)]
  have lN : (Z.take N).length = N := by
    rw [hZN]; simp only [List.length_append, lU₁, yl]; omega
  have hNA : N ≤ A'.length := by omega
  have lPu : Pu.length + u.length + E₂.length = pp := by
    have := congrArg List.length tr.1.1
    rw [hSu] at this
    simp only [List.length_append, List.length_drop] at this; omega
  have huW : ∀ Q : Wd m, OccAt (ctxR T) (5*τ+3) (Z.take N ++ Q) Pu.length u := by
    intro Q
    have hu0 : (ctxR T).LongOcc (5*τ+3) (Z.take N ++ Z.drop N) Pu u Su := by
      rw [List.take_append_drop]; exact tr.1
    obtain ⟨S', ho⟩ := L519.longOcc_common_prefix (R' := Q) hu0 (by rw [lN]; omega)
    exact ⟨_, _, ho, rfl⟩
  have hZ4 : Z = (U₁ ++ (V.rotate kr ++ V.rotate kr ++ V.rotate kr)) ++ (V.rotate kr ++ (a₀ ++ a₁)) ++ Rz := by
    rw [hZY, p4]; simp only [List.append_assoc]
  have lUN : (U₁ ++ (V.rotate kr ++ V.rotate kr ++ V.rotate kr)).length = N := by
    simp only [List.length_append, lU₁, yl]; omega
  have sharp := fun {W Pre R : Wd m} (eW : W = Pre ++ (V.rotate kr ++ (a₀ ++ a₁)) ++ R) {b : ℕ} {v : Wd m}
      (ho : OccAt (ctxR T) (5*τ+3) W b v) (hb : b ≤ Pre.length) =>
    occ_left_sharpY hC (by rw [hτC]; omega) (rfl : a₀ ++ a₁ = a₀ ++ a₁) (rfl : w0 a₀ a₁ mm = _)
      hrot ha ha1 (by rw [hτC]; exact thick) hYp hX₁ eW ho hb
  have hfarZ : ∀ b v, OccAt (ctxR T) (5*τ+3) Z b v → pp < b → N ≤ b := by
    intro b v hov hb
    by_contra hbN
    push Not at hbN
    have e := sharp hZ4 hov (by rw [lUN]; omega)
    rw [lUN, yl] at e
    exact hnoZ b v hov hb (by omega)
  have hfarA : ∀ b v, OccAt (ctxR T) (5*τ+3) A b v → pp < b → N ≤ b := by
    intro b v hov hb
    by_contra hbN
    push Not at hbN
    obtain ⟨Rz', hRz'⟩ := lz
    obtain ⟨Ra, hRa⟩ := la
    have eA : A = (U₁ ++ (V.rotate kr ++ V.rotate kr ++ V.rotate kr)) ++ (V.rotate kr ++ (a₀ ++ a₁)) ++
        (A.drop (x₁ + 4*V.length + (a₀++a₁).length)) := by
      have hK : (U₁ ++ (V.rotate kr ++ V.rotate kr ++ V.rotate kr) ++ (V.rotate kr ++ (a₀ ++ a₁))).length =
          x₁ + 4*V.length + (a₀++a₁).length := by
        simp only [List.length_append, lU₁, yl]; omega
      have tk : A.take (x₁ + 4*V.length + (a₀++a₁).length) = Z.take (x₁ + 4*V.length + (a₀++a₁).length) := by
        rw [← hRa, ← hRz', List.take_append_of_le_length (by omega),
          List.take_append_of_le_length (by omega)]
      have tz : Z.take (x₁ + 4*V.length + (a₀++a₁).length) =
          U₁ ++ (V.rotate kr ++ V.rotate kr ++ V.rotate kr) ++ (V.rotate kr ++ (a₀ ++ a₁)) := by
        conv_lhs => rw [hZ4]
        rw [List.take_left' hK]
      rw [← tz, ← tk, List.take_append_drop]
    have e := sharp eA hov (by rw [lUN]; omega)
    rw [lUN, yl] at e
    have hZ' : Z = A' ++ Rz' := hRz'.symm
    have hA'' : A = A' ++ Ra := hRa.symm
    rw [hA''] at hov
    have hb' := Inert.occAt_back (R := Rz') hov (by omega)
    rw [← hZ'] at hb'
    exact hnoZ b v hb' hb (by omega)
  have hpow : (a₀ ++ a₁) ++ GapMid.pw (a₀ ++ a₁) τ = GapMid.pw (a₀ ++ a₁) τ ++ (a₀ ++ a₁) := by
    simp only [GapMid.pw]; rw [← S71d.pow_succ_eq, S71d.pow_succ_eq']
  have hYa : V.rotate kr = GapMid.pw (a₀ ++ a₁) τ ++ ((a₀ ++ a₁) ++ (wr ++ G)) := by
    rw [hY, hpow]; simp only [List.append_assoc]
  obtain ⟨E₁, hE₁⟩ : ∃ E₁, E₁ = x₁ + V.length + (a₀ ++ a₁).length := ⟨_, rfl⟩
  have hZK : Z.take N = U₁ ++ (V.rotate kr ++ (a₀ ++ a₁)) ++
      (GapMid.pw (a₀ ++ a₁) τ ++ (wr ++ G) ++ V.rotate kr) := by
    rw [hZN]
    have e : V.rotate kr ++ V.rotate kr ++ V.rotate kr = V.rotate kr ++
        ((a₀ ++ a₁) ++ GapMid.pw (a₀ ++ a₁) τ ++ (wr ++ G)) ++ V.rotate kr := by rw [← hY]
    rw [e]; simp only [List.append_assoc]
  have lK : (U₁ ++ (V.rotate kr ++ (a₀ ++ a₁))).length = E₁ := by
    simp only [List.length_append, lU₁, yl, hE₁]; omega
  have hZK2 : Z.take N = Z.take E₁ ++ (GapMid.pw (a₀ ++ a₁) τ ++ (wr ++ G) ++
      (GapMid.pw (a₀ ++ a₁) τ ++ ((a₀ ++ a₁) ++ (wr ++ G)))) := by
    have tk : Z.take E₁ = U₁ ++ (V.rotate kr ++ (a₀ ++ a₁)) := by
      have e : Z.take E₁ = (Z.take N).take E₁ := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [e, hZK, List.take_left' lK]
    rw [tk, hZK, ← hYa]
  have hWN : ∀ Q : Wd m, (Z.take N ++ Q).take N = Z.take N := fun Q => List.take_left' lN
  have hafter : ∀ e₀, e₀ ≤ E₁ → ∃ N₀ M₀ d₀ Z₀ : Wd m, d₀ ∈ (ctxR T).Root ∧ (ctxR T).Sep N₀ ∧
      ∀ Q : Wd m, (Z.take N ++ Q).drop e₀ =
        (N₀ ++ M₀) ++ (List.replicate (ctxR T).τ d₀).flatten ++ (Z₀ ++ Q) := by
    intro e₀ he₀
    have sep : (ctxR T).Sep (GapMid.pw (a₀ ++ a₁) τ) :=
      ⟨GapMid.pw (a₀ ++ a₁) τ, a₀ ++ a₁, ha, ⟨τ, List.infix_refl _⟩, List.infix_refl _,
        by rw [GapMid.length_pw, ctxR_S]⟩
    refine ⟨S71d.seg Z e₀ E₁ ++ GapMid.pw (a₀ ++ a₁) τ, wr ++ G, a₀ ++ a₁, (a₀ ++ a₁) ++ (wr ++ G),
      ha, sep_mono sep (List.suffix_append _ _).isInfix, fun Q => ?_⟩
    have lt : (Z.take E₁).length = E₁ := by
      rw [List.length_take]; omega
    rw [hZK2, hτC, List.append_assoc, List.drop_append_of_le_length (by omega)]
    simp only [S71d.seg, GapMid.pw, List.append_assoc]
  have hisoOf : ∀ i' (w : Wd m), (ctxR T).StrongIsoIn w → w <:+: S71d.seg (Z.take N) i' N →
      ∀ (Q : Wd m) i k, i ≤ i' → N ≤ k → k ≤ (Z.take N ++ Q).length →
        (ctxR T).StrongIsoIn (win (Z.take N ++ Q) i (k - i)) := by
    intro i' w hw hwi Q i k hi hk hkl
    rw [← L718.seg_eq_win]
    refine strongIso_mono hw (hwi.trans ?_)
    have e1 : S71d.seg (Z.take N ++ Q) i' N = S71d.seg Z i' N := S71d.seg_congr (hWN Q) le_rfl
    have e2 : S71d.seg (Z.take N) i' N = S71d.seg Z i' N :=
      S71d.seg_congr (c := N) (by rw [List.take_take, Nat.min_self]) le_rfl
    rw [e2, ← e1]; exact S71d.seg_sub _ hi hk
  have hsharp : ∀ (Q : Wd m) b v, OccAt (ctxR T) (5*τ+3) (Z.take N ++ Q) b v → b ≤ pp →
      b + v.length < E₁ := by
    intro Q b v hov hb
    have eW : Z.take N ++ Q = U₁ ++ (V.rotate kr ++ (a₀ ++ a₁)) ++
        (GapMid.pw (a₀ ++ a₁) τ ++ (wr ++ G) ++ V.rotate kr ++ Q) := by
      rw [hZK]; simp only [List.append_assoc]
    have e := sharp eW hov (by omega)
    rw [lU₁, yl] at e
    omega
  have hEN : E₁ ≤ N := by omega
  by_cases hden : LapDense (ctxR T) (V.rotate kr)
  ·
    obtain ⟨d₁, hd₁, d₂, hd₂, M, s, t, hst⟩ := hden
    have hseg : S71d.seg (Z.take N) E₁ N = GapMid.pw (a₀ ++ a₁) τ ++ (wr ++ G) ++ V.rotate kr :=
      S71d.seg_eq (hZK.trans (List.append_nil _).symm) lK.symm (by
        simp only [List.length_append, GapMid.length_pw, yl]; omega)
    have hiso3 : (ctxR T).StrongIsoIn (GapMid.pw (a₀ ++ a₁) τ ++ (wr ++ G) ++ V.rotate kr) := by
      refine ⟨a₀ ++ a₁, ha, d₁, hd₁, d₂, hd₂, (wr ++ G) ++ s, M, [], t, ?_⟩
      rw [← hst, hτC]; simp only [GapMid.pw, List.append_assoc, List.nil_append]
    exact left_iso_false T dec hT hodd hτ hn hd can lz la scan tr (x := pp) (E := E₁) (N := N)
      (by omega) (by omega) hEN hNA (fun Q b v hov hb => hsharp Q b v hov hb) hfarZ hfarA
      (fun Q i k hi hk hkl => hisoOf E₁ _ hiso3 (by rw [hseg]) Q i k hi hk hkl)
      (fun e₀ he₀ => hafter e₀ (by omega))
  ·
    have hseg : S71d.seg (Z.take N) x₁ N = V.rotate kr ++ V.rotate kr ++ V.rotate kr :=
      S71d.seg_eq (hZN.trans (List.append_nil _).symm) lU₁.symm (by
        simp only [List.length_append, yl]; omega)
    have hiso2 : (ctxR T).StrongIsoIn (V.rotate kr ++ V.rotate kr ++ V.rotate kr) := by
      refine strongIso_mono (Loc4.strongIso_pat2 Dp) ⟨[], G, ?_⟩
      have e3 : V.rotate kr ++ V.rotate kr ++ V.rotate kr =
          V.rotate kr ++ V.rotate kr ++ (w0 a₀ a₁ mm ++ G) := by
        congr 1
      rw [e3]; simp only [GapMid.Pat, GapMid.pw, List.replicate, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.append_assoc, List.nil_append]
    obtain ⟨Rd, hRd⟩ : ∃ Rd, Rd = Z.drop pp := ⟨_, rfl⟩
    have hZp : Z = Pu ++ u ++ E₂ ++ Rd := by
      have := tr.1.1
      rw [hSu, ← hRd] at this
      rw [this]; simp only [List.append_assoc]
    have hTN : Z.take N = Pu ++ u ++ E₂ ++ S71d.seg Z pp N := by
      rw [← S71d.take_seg Z (show pp ≤ N by omega)]
      congr 1
      rw [hZp]; exact List.take_left' (by simp only [List.length_append]; omega)
    have hleft : ∀ (Q : Wd m) b v, OccAt (ctxR T) (5*τ+3) (Z.take N ++ Q) b v → b ≤ pp →
        b + v.length < pp + 1 := by
      intro Q b v hov hb
      have hR : FracPower (V.rotate kr) (S71d.seg (Z.take N ++ Q) (Pu.length + u.length + E₂.length) E₁) := by
        rw [S71d.seg_congr (L₂ := Z) (by rw [hWN Q]) hEN]
        exact hperZ _ _ (by omega) (by omega) (by omega)
      have := sparse_end hC (by rw [hτC]; exact h) (by rw [ctxR_S]; omega) (by omega)
        (W := Z.take N ++ Q) (R := S71d.seg Z pp N ++ Q)
        (by rw [hTN]; simp only [List.append_assoc]) hYp hYR hden (huW Q) hov (by omega) hside hR
        (by have := hsharp Q b v hov hb; omega)
      omega
    exact left_iso_false T dec hT hodd hτ hn hd can lz la scan tr (x := pp) (E := pp + 1) (N := N)
      (by omega) (by omega) (by omega) hNA hleft hfarZ hfarA
      (fun Q i k hi hk hkl => hisoOf x₁ _ hiso2 (by rw [hseg]) Q i k (by omega) hk hkl)
      (fun e₀ he₀ => hafter e₀ (by omega))

set_option maxHeartbeats 12800000 in
theorem prodEq15_holds (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) : ProdEq15At T dec := by
  intro A B A' E B' V a₀ a₁ G L R kr mm s₀ s₁ s₂ s₃ pp qq S₀ S₁ P Q thick fw stE rightS cut₁ cut₂
    word lo hi h5 h5' h6 h6'
  have hτ : 5 ≤ τ := by omega
  have hd : 7*τ+4 ≤ 11*τ+5 := by omega
  let := fbOrd m
  have K := ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have hC := K.ax
  have hτC : (ctxR T).τ = τ := ctxR_τ T
  have fw0 := fw
  obtain ⟨inst,nr,data,window,scan,anc,can,noLong⟩ := fw
  have data0 := data
  have Dp : Loc4.PatD (ctxR T) (V.rotate kr) (w0 a₀ a₁ mm) G (a₀ ++ a₁) := Loc4.patD_rotV T hC nr data
  obtain ⟨ha, ha1, hmmτ, hrot, hX₁⟩ := data
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have eqY : V.rotate kr = w0 a₀ a₁ mm ++ G := hrot
  have hal : 0 < (a₀ ++ a₁).length := (hC.root_primitive _ ha).length_pos
  have lw : (w0 a₀ a₁ mm).length = mm*(a₀++a₁).length + a₀.length := by
    change (GapMid.pw (a₀++a₁) mm ++ a₀).length = _
    rw [List.length_append, GapMid.length_pw]
  have lV : V.length = (w0 a₀ a₁ mm).length + G.length := by
    rw [← yl, eqY, List.length_append]
  have tv : τ*V.length = 15*V.length := by rw [h]
  have mmh : 16*(a₀++a₁).length ≤ mm*(a₀++a₁).length := Nat.mul_le_mul_right _ (by omega)
  have l1 := length_pat (V.rotate kr) (w0 a₀ a₁ mm) 1
  have l2 := length_pat (V.rotate kr) (w0 a₀ a₁ mm) 2
  have l4 := length_pat (V.rotate kr) (w0 a₀ a₁ mm) 4
  have l11 := length_pat (V.rotate kr) (w0 a₀ a₁ mm) 11
  rw [yl] at l1 l2 l4 l11
  have st := stE.1
  have side := stE.2
  obtain ⟨hs03,hs3C,hpq,hqZ,stretch,side0,-,-,-⟩ := st
  let C := Cw T dec A' E B'
  change s₃ ≤ C.length at hs3C
  change C = P ++ Pat (V.rotate kr) (w0 a₀ a₁ mm) 11 ++ Q at word
  let c := s₀ + S₀.length
  let b := c + (qq-pp)
  have hc : c = s₀ + S₀.length := rfl
  have hb : b = c + (qq-pp) := rfl
  have parts : S71d.seg C s₀ s₃ = S₀ ++ (S71d.seg (A' ++ E ++ B') pp qq ++ S₁) := by
    simpa only [List.append_assoc] using stretch
  obtain ⟨first,rest⟩ := GapMid.seg_split C S₀ _ hs03 hs3C parts
  have oldLen := GapMid.length_seg (A' ++ E ++ B') hpq hqZ
  have stretchLen := GapMid.length_seg C hs03 hs3C
  rw [parts, List.length_append, List.length_append, oldLen] at stretchLen
  have cs : c ≤ s₃ := by omega
  obtain ⟨old,last⟩ := GapMid.seg_split C (S71d.seg (A' ++ E ++ B') pp qq) S₁ cs hs3C rest
  rw [oldLen] at old last
  change S71d.seg C c b = S71d.seg (A' ++ E ++ B') pp qq at old
  clear_value b c
  have bs : b ≤ s₃ := by omega
  have cb : c ≤ b := by omega
  have eqEnd : pp + (b-c) = qq := by clear * - hb hpq; omega
  have align {j l : ℕ} (lo : c ≤ j) (hi : j+l ≤ b) :=
    seg_aligned (W := C) (Z := A' ++ E ++ B') (g := pp) (bs.trans hs3C) cb
      (by rw [eqEnd]; exact hqZ) (by rw [eqEnd]; exact old) lo hi
  have q0def : q0 T dec A' E B' L = q0 T dec A' E B' L := rfl
  have decomp := P719.decomp C A' B'
  change P719.dM C A' B' = _ at window
  rw [window] at decomp
  have whole : C = (P719.lcp C A' ++ L) ++ GapMid.pw V τ ++ (R ++ P719.dQ C A' B') := by
    simpa only [List.append_assoc] using decomp
  have hqC : (P719.lcp C A' ++ L).length = q0 T dec A' E B' L := by simp [q0, off, C]
  have winSpell : S71d.seg C (q0 T dec A' E B' L) (q0 T dec A' E B' L + τ*V.length) =
      GapMid.pw V τ := by
    apply S71d.seg_eq whole
    · exact hqC.symm
    · rw [GapMid.length_pw, hqC]
  have Clen : q0 T dec A' E B' L + τ*V.length ≤ C.length := by
    have := congrArg List.length whole
    simp only [List.length_append, GapMid.length_pw] at this hqC; omega
  have winFrac {i j : ℕ} (hi : q0 T dec A' E B' L ≤ i) (hj : j ≤ q0 T dec A' E B' L + τ*V.length) :
      FracPower (V.rotate kr) (S71d.seg C i j) := by
    apply S71b.fracPower_rotate nr.1.length_pos _ kr
    apply S71.fracPower_infix (show FracPower V (GapMid.pw V τ) from ⟨τ,List.infix_refl _⟩)
    rw [← winSpell]
    exact S71d.seg_sub C hi hj
  have c1 : pp ≤ WinLow.cut1 A' pp qq := by unfold WinLow.cut1; omega
  have c2 : WinLow.cut1 A' pp qq ≤ WinLow.cut2 A' E pp qq := by unfold WinLow.cut2; omega
  have k1eq : WinLow.cut1 A' pp qq < qq → pp < WinLow.cut1 A' pp qq →
      WinLow.cut1 A' pp qq = A'.length := by
    intro h1 h2
    clear * - h1 h2
    unfold WinLow.cut1 at *; omega
  have k2eq : WinLow.cut2 A' E pp qq < qq → pp < WinLow.cut1 A' pp qq →
      WinLow.cut2 A' E pp qq = A'.length + E.length := by
    intro h1 h2
    clear * - h1 h2
    unfold WinLow.cut2 WinLow.cut1 at *; omega
  generalize hk1 : WinLow.cut1 A' pp qq = k1 at cut₁ cut₂ c1 c2 k1eq k2eq
  generalize hk2 : WinLow.cut2 A' E pp qq = k2 at cut₂ c2 k2eq
  have s2eq : s₂ + pp = c + k2 := by clear * - cut₁ cut₂ c1 c2 hc; omega
  have s1eq : s₁ + pp = c + k1 := by clear * - cut₁ c1 hc; omega
  have hqP : q0 T dec A' E B' L ≤ P.length := by omega
  have hPw : P.length + 11*V.length + (w0 a₀ a₁ mm).length ≤ q0 T dec A' E B' L + τ*V.length := by
    omega
  have hP3 : P.length + 11*V.length + (w0 a₀ a₁ mm).length ≤ s₃ := by omega
  have hwV : (w0 a₀ a₁ mm).length ≤ V.length := by omega
  have k1def := hk1
  have k2def := hk2
  unfold WinLow.cut1 at k1def
  unfold WinLow.cut2 WinLow.cut1 at k2def
  have c3 : k2 ≤ qq := by omega
  have s12 : s₁ < s₂ := by omega
  have s2b : s₂ ≤ b := by omega
  have hw0 : 0 < (w0 a₀ a₁ mm).length := by
    have := Nat.mul_le_mul_right (a₀++a₁).length (show 1 ≤ mm by omega); omega
  have e0 : Pat (V.rotate kr) (w0 a₀ a₁ mm) 0 = w0 a₀ a₁ mm := GapMid.pat_zero _ _
  have core0 := pat_at eqY (i := 0) (j := 0) (by norm_num) word
  rw [e0, Nat.zero_mul, Nat.add_zero] at core0
  have core5 := pat_at eqY (i := 5) (j := 0) (by norm_num) word
  rw [e0, yl] at core5
  have wFrac : FracPower (a₀ ++ a₁) (w0 a₀ a₁ mm) :=
    ⟨mm + 1, by
      change GapMid.pw (a₀ ++ a₁) mm ++ a₀ <:+: _
      rw [show (List.replicate (mm+1) (a₀ ++ a₁)).flatten = GapMid.pw (a₀ ++ a₁) mm ++ (a₀ ++ a₁) by
        simp [GapMid.pw, List.replicate_succ', List.flatten_append]]
      exact (List.prefix_append_right_inj _ |>.2 (List.prefix_append a₀ a₁)).isInfix⟩
  have s0P : s₀ ≤ P.length := by omega
  have hcP1 : c < P.length + V.length := by
    by_contra hh
    push Not at hh
    have sub : w0 a₀ a₁ mm <:+: S₀ := by
      rw [← core0, ← first]; exact S71d.seg_sub C s0P (by omega)
    have pin : GapMid.pw (a₀ ++ a₁) τ <:+: w0 a₀ a₁ mm := pw_infix_of_le (a₀ ++ a₁) (by omega) a₀
    rcases side0 with rfl | ⟨D, hD, hSD⟩
    · have := sub.length_le; simp only [List.length_nil] at this; omega
    · exact side_noPow T hC hD hSD ha (pin.trans sub)
  have hpk1 : pp < k1 := by omega
  have k1q : k1 < qq := by omega
  have Lk : k1 = A'.length := k1eq k1q hpk1
  have k2le : k2 ≤ A'.length + E.length := by omega
  have midsub : S71d.seg C s₁ s₂ <:+: E := by
    have al := align (j := s₁) (l := s₂ - s₁) (by omega) (by omega)
    rw [show s₁ + (s₂ - s₁) = s₂ by omega] at al
    rw [al]
    have eE : S71d.seg (A' ++ E ++ B') A'.length (A'.length + E.length) = E :=
      S71d.seg_eq (P := A') (Q := B') rfl rfl (by simp)
    have hsub := S71d.seg_sub (A' ++ E ++ B') (i := A'.length) (j := A'.length + E.length)
      (i' := pp + (s₁ - c)) (j' := pp + (s₁ - c) + (s₂ - s₁)) (by omega) (by omega)
    rwa [eE] at hsub
  have hs5 : P.length + 5*V.length + (a₀++a₁).length < s₁ := by
    by_contra hh
    push Not at hh
    have tail : S71d.seg C s₁ (P.length + 5*V.length + (w0 a₀ a₁ mm).length) <:+: w0 a₀ a₁ mm := by
      have hsub := S71d.seg_sub C (i := P.length + 5*V.length)
        (j := P.length + 5*V.length + (w0 a₀ a₁ mm).length) (i' := s₁)
        (j' := P.length + 5*V.length + (w0 a₀ a₁ mm).length) (by omega) le_rfl
      rwa [core5] at hsub
    have tlen := S71d.length_seg C (i := s₁) (j := P.length + 5*V.length + (w0 a₀ a₁ mm).length)
      (by omega)
    obtain ⟨d, hd, -, hpre⟩ := pow_prefix hC ha (S71.fracPower_infix wFrac tail) (by
      rw [tlen, hτC]
      have := Nat.mul_le_mul_right (a₀++a₁).length (show τ + 1 ≤ mm from thick)
      rw [Nat.add_mul, Nat.one_mul] at this; omega)
    apply E_noPow T hk (by omega) hC inst.1.2.2.2.2.1 hd
    rw [show GapMid.pw d τ = (List.replicate (ctxR T).τ d).flatten by rw [hτC]]
    exact (hpre.isInfix.trans (S71d.seg_sub C le_rfl (by omega))).trans midsub
  have ppL : pp < A'.length := by omega
  have ppq : pp < qq := by omega
  obtain ⟨Pu, u, Su, E₂, tr, sideE, sideWord⟩ := side ppL ppq
  have su := congrArg List.length tr.1.1
  rw [sideWord] at su
  simp only [List.length_append, List.length_drop] at su
  have sideEnd : Pu.length + u.length + E₂.length = pp := by omega
  have hκ : ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ)) + ((7*τ+4 : ℕ) : ℚ) ≤ n := by
    have : ((7*τ+4 : ℕ) : ℚ) ≤ ((11*τ+5 : ℕ) : ℚ) := by exact_mod_cast hd
    linarith
  have D1 : Loc4H.PatD1 (ctxR T) (V.rotate kr) (w0 a₀ a₁ mm) G (a₀ ++ a₁) :=
    Loc4H.patD1_rotV T hC nr data0 thick
  have lzA : A' <+: A' ++ E ++ B' := ⟨E ++ B', by simp only [List.append_assoc]⟩
  have lZ := lzA.length_le
  have hcP : P.length < c := by
    by_contra hh
    push Not at hh
    have spell := pat_at eqY (i := 0) (j := 4) (by norm_num) word
    rw [yl] at spell
    have hal := align (j := P.length + 0 * V.length)
      (l := (Pat (V.rotate kr) (w0 a₀ a₁ mm) 4).length) (by omega) (by omega)
    have text := hal.symm.trans spell
    exact ThickWide.oldL4D T dec hT hodd hτ hn hκ anc.1 inst.1.1 (anc.2.1.trans inst.1.2.2.1) scan D1
      tr (x := pp + (P.length + 0 * V.length - c)) (by omega) (by omega)
      (eq_of_seg text (by omega))
      (noLong_transfer T hal (by omega) (by omega) (by omega) (by omega) noLong)
  have spell1 := pat_at eqY (i := 1) (j := 4) (by norm_num) word
  rw [yl] at spell1
  have hal1 := align (j := P.length + 1 * V.length)
    (l := (Pat (V.rotate kr) (w0 a₀ a₁ mm) 4).length) (by omega) (by omega)
  have hZP := eq_of_seg (hal1.symm.trans spell1) (by omega)
  have hnoZ : ∀ b' v, OccAt (ctxR T) (5*τ+3) (A' ++ E ++ B') b' v → pp < b' →
      b' + v.length < A'.length → False := by
    have hal := align (j := c) (l := A'.length - pp) le_rfl (by omega)
    have := noLong_transfer T hal (by omega) (by omega) (by omega) (by omega) noLong
    intro b' v ho hb' hbe
    exact this b' v ho (by omega) (by omega)
  have hperZ : ∀ i j, pp ≤ i → i ≤ j → j ≤ pp + (P.length + 1 * V.length - c) + 3*V.length →
      FracPower (V.rotate kr) (S71d.seg (A' ++ E ++ B') i j) := by
    intro i j hi hij hj
    have e := align (j := c + (i - pp)) (l := j - i) (by omega) (by omega)
    rw [show pp + (c + (i - pp) - c) = i by omega, show i + (j - i) = j by omega] at e
    rw [← e]
    exact winFrac (by omega) (by omega)
  exact prodEq_decide T dec hk hT hodd h hn inst.1.1 scan lzA (anc.2.1.trans inst.1.2.2.1) nr data0
    thick tr sideE sideWord (x₁ := pp + (P.length + 1 * V.length - c)) (by omega) hZP (by omega)
    hnoZ hperZ

end Ctx

end BurnsideOdd.Lay15
