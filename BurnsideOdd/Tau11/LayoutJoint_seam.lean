import BurnsideOdd.Tau11.LayoutPrepared_leaves
import BurnsideOdd.Tau11.LossStage

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLJOINT

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E S47h

section General

variable {α : Type*} {C : RankCtx α}

def Reader (C : RankCtx α) (A L : List α) : Prop :=
  ∃ c ∈ C.Root, ∃ st z : ℕ, st < L.length ∧ z ≤ A.length ∧
    FracPower c (S71d.seg A st z) ∧ 58 * c.length ≤ z - st ∧
    S47.Short C 13 (S71d.seg A st L.length)

theorem piece (hC : C.Axioms) {A W c : List α} (hc : c ∈ C.Root) {t st z lo hi : ℕ}
    (fe : FracPower c (S71d.seg A st z)) (hW : S71d.seg A lo hi = W) (short : S47.Short C t W)
    (hlo : st ≤ lo) (hhi : hi ≤ A.length) : min hi z - lo < t * c.length := by
  by_cases live : lo ≤ min hi z
  · have f := S47.frac_sub fe (S71d.seg_sub A hlo (Nat.min_le_right hi z))
    have sub : S71d.seg A lo (min hi z) <:+: W := by
      rw [← hW]; exact S71d.seg_sub A le_rfl (Nat.min_le_left hi z)
    have small := short c hc _ sub f
    rwa [S71d.length_seg A ((Nat.min_le_left hi z).trans hhi)] at small
  · have e := short c hc [] List.nil_infix ⟨0, List.nil_infix⟩
    simp only [List.length_nil] at e
    omega

theorem stop11 (hC : C.Axioms) (tau : C.τ = 11) {A P x rest w S a e : List α}
    (hA : A = P ++ x ++ rest) (hxw : x <+: w) (hmax : C.MaxOcc P w S) (ha : a ∈ C.Root)
    (hfa : FracPower a w) (long : 12 * a.length ≤ x.length) (he : e ∈ C.Root)
    {st z : ℕ} (sl : st < P.length) (fe : FracPower e (S71d.seg A st z)) :
    z < P.length + 12 * e.length := by
  by_contra h
  push Not at h
  have hne : P ≠ [] := by
    intro h0; rw [h0, List.length_nil] at sl; omega
  obtain ⟨P', zl, hP⟩ : ∃ P' zl, P = P' ++ [zl] :=
    ⟨P.dropLast, P.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have hPl : P.length = P'.length + 1 := by rw [hP, List.length_append, List.length_singleton]
  obtain ⟨r, hr⟩ := hxw
  let j := min (12 * e.length) x.length
  have hjx : j ≤ x.length := Nat.min_le_right _ _
  have htk : (x.take j).length = j := by rw [List.length_take]; omega
  have hA' : A = P' ++ ([zl] ++ x.take j) ++ (x.drop j ++ rest) := by
    rw [hA, hP]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [← List.append_assoc (List.take j x), List.take_append_drop]
  have sg : S71d.seg A (P.length - 1) (P.length + j) = [zl] ++ x.take j :=
    S71d.seg_eq hA' (by omega) (by simp only [List.length_append, List.length_singleton, htk]; omega)
  have fseg : FracPower e ([zl] ++ x.take j) := by
    rw [← sg]; exact S47.frac_sub fe (S71d.seg_sub A (by omega) (by omega))
  have hxt : w.take j = x.take j := by
    rw [← hr, List.take_append_of_le_length hjx]
  have hwl : j ≤ w.length := by rw [← hr, List.length_append]; omega
  have hmax' : C.MaxOcc (P' ++ [zl]) (w.take j ++ w.drop j) S := by
    rw [List.take_append_drop, ← hP]; exact hmax
  have key := hC.overlap_lt_left (Y := P') (q := [zl]) (c := w.take j) (p := w.drop j) (X := S)
    hmax' (List.cons_ne_nil _ _) ha (by rw [List.take_append_drop]; exact hfa) he
    (by rw [hxt]; exact fseg)
  rw [tau, List.length_take, min_eq_left hwl] at key
  have m1 := Nat.min_le_left a.length e.length
  have m2 := Nat.min_le_right a.length e.length
  have := key.2
  omega

theorem read_K (hC : C.Axioms) (tau : C.τ = 11) {A L F K₀ G x rest w S a c : List α} {g : ℕ}
    (hA : A = L ++ F ++ K₀ ++ G ++ x ++ rest) (sF : S47.Short C 11 F) (sG : S47.Short C g G)
    (hxw : x <+: w) (hmax : C.MaxOcc (L ++ F ++ K₀ ++ G) w S) (ha : a ∈ C.Root)
    (hfa : FracPower a w) (long : 12 * a.length ≤ x.length) (hc : c ∈ C.Root) {st z : ℕ}
    (sl : st < L.length) (zA : z ≤ A.length) (fc : FracPower c (S71d.seg A st z))
    (price : 58 * c.length ≤ z - st) (stream : S47.Short C 13 (S71d.seg A st L.length)) :
    ∃ (U : List α) (xl : α) (l s₃ : ℕ), L ++ F = U ++ [xl] ∧ l ≤ K₀.length ∧
      (0 < l → FracPower c ([xl] ++ K₀.take l)) ∧ s₃ < g * c.length ∧ s₃ ≤ G.length ∧
      58 * c.length + 3 ≤ 36 * c.length + l + s₃ ∧ (l < K₀.length → 34 * c.length ≤ l) := by
  have hA' : A = (L ++ F ++ K₀ ++ G) ++ x ++ rest := hA
  have zP := stop11 hC tau hA' hxw hmax ha hfa long hc
    (by simp only [List.length_append]; omega) fc
  have lA : A.length = L.length + F.length + K₀.length + G.length + x.length + rest.length := by
    rw [hA]; simp only [List.length_append]
  have p1 := piece hC hc fc (lo := st) (hi := L.length) rfl stream le_rfl (by omega)
  have p2 := piece hC hc fc (lo := L.length) (hi := L.length + F.length)
    (S71d.seg_eq (P := L) (M := F) (Q := K₀ ++ G ++ x ++ rest) (by rw [hA]; simp only [List.append_assoc])
      rfl rfl) sF (by omega) (by omega)
  have p3 := piece hC hc fc (lo := L.length + F.length + K₀.length)
    (hi := L.length + F.length + K₀.length + G.length)
    (S71d.seg_eq (P := L ++ F ++ K₀) (M := G) (Q := x ++ rest) (by rw [hA]; simp only [List.append_assoc])
      (by simp only [List.length_append]) (by simp only [List.length_append])) sG (by omega) (by omega)
  have hne : L ++ F ≠ [] := by
    intro h0; have := congrArg List.length h0; simp only [List.length_append, List.length_nil] at this
    omega
  obtain ⟨U, xl, hUx⟩ : ∃ U xl, L ++ F = U ++ [xl] :=
    ⟨(L ++ F).dropLast, (L ++ F).getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have hUl : U.length + 1 = L.length + F.length := by
    have := congrArg List.length hUx; simp only [List.length_append, List.length_singleton] at this
    omega
  simp only [List.length_append] at zP
  obtain ⟨l, hl⟩ : ∃ l, l = min (L.length + F.length + K₀.length) z - (L.length + F.length) :=
    ⟨_, rfl⟩
  obtain ⟨s₃, hs₃⟩ : ∃ s₃, s₃ = min (L.length + F.length + K₀.length + G.length) z -
      (L.length + F.length + K₀.length) := ⟨_, rfl⟩
  refine ⟨U, xl, l, s₃, hUx, by omega, fun lpos => ?_, by rw [hs₃]; exact p3,
    by omega, by omega, fun inside => by omega⟩
  have hlk : l ≤ K₀.length := by omega
  have htk : (K₀.take l).length = l := by rw [List.length_take]; omega
  have hA2 : A = U ++ ([xl] ++ K₀.take l) ++ (K₀.drop l ++ (G ++ x ++ rest)) := by
    have e1 : A = (L ++ F) ++ K₀ ++ (G ++ x ++ rest) := by rw [hA]; simp only [List.append_assoc]
    rw [e1, hUx]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [← List.append_assoc (K₀.take l), List.take_append_drop]
  have sg : S71d.seg A (L.length + F.length - 1) (L.length + F.length + l) = [xl] ++ K₀.take l :=
    S71d.seg_eq hA2 (by omega) (by simp only [List.length_append, List.length_singleton, htk]; omega)
  rw [← sg]
  exact S47.frac_sub fc (S71d.seg_sub A (by omega) (by omega))

end General

variable {m n k : ℕ}

theorem long_xy11 (hn : 413 ≤ n) {x Q y w s a : Wd m} (hw : w = x ++ Q ++ y)
    (hQ : Q.length < 44 * a.length)
    (lx : (x.length : ℚ) ≤ ((n : ℚ) / 2 + 3 * ((11 : ℕ) : ℚ) + 1) * a.length)
    (ly : (y.length : ℚ) ≤ ((n : ℚ) / 2 + 3 * ((11 : ℕ) : ℚ) + 1) * a.length)
    (hsl : s.length + n * a.length < w.length + 11 * a.length) :
    12 * a.length ≤ x.length ∧ 12 * a.length ≤ y.length := by
  have hwl : w.length = x.length + Q.length + y.length := by
    rw [hw, List.length_append, List.length_append]
  have hs : (n : ℚ) * a.length < (w.length : ℚ) + 11 * a.length := by
    have : n * a.length < w.length + 11 * a.length := by omega
    exact_mod_cast this
  have hwq : (w.length : ℚ) = x.length + Q.length + y.length := by exact_mod_cast hwl
  have hQq : (Q.length : ℚ) < 44 * a.length := by exact_mod_cast hQ
  have h413 : (413 : ℚ) * a.length ≤ (n : ℚ) * a.length :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg _)
  have a0 : (0 : ℚ) ≤ a.length := Nat.cast_nonneg _
  push_cast at lx ly
  constructor
  · by_contra h
    push Not at h
    have hq : (x.length : ℚ) < 12 * a.length := by exact_mod_cast h
    nlinarith
  · by_contra h
    push Not at h
    have hq : (y.length : ℚ) < 12 * a.length := by exact_mod_cast h
    nlinarith

theorem right_read (T : TowerFull m n 11 0 (k : ℕ∞)) (hn : 413 ≤ n)
    {B₀ S S' R₀ E₂ K s' y w P rest a : Wd m}
    (ax : (ctxR T).Axioms) (hS' : S' ++ R₀ = S)
    (eqR : winv (ctxR T).inv S' ++ winv (ctxR T).inv s' = winv (ctxR T).inv E₂ ++ K)
    (sE₂ : S47.Short (ctxR T) 11 E₂)
    (hB₀ : winv (ctxR T).inv B₀ = winv (ctxR T).inv S ++ winv (ctxR T).inv y ++ rest)
    (hyw : y <:+ w) (hmax : (ctxR T).MaxOcc P w S) (ha : a ∈ (ctxR T).Root) (hfw : FracPower a w)
    (lgy : 12 * a.length ≤ y.length)
    (rr : Reader (ctxR T) (winv (ctxR T).inv B₀) (winv (ctxR T).inv R₀)) :
    ∃ (c : Wd m) (U : Wd m) (yl : Fin m × Bool) (r : ℕ), c ∈ (ctxR T).Root ∧
      winv (ctxR T).inv R₀ ++ winv (ctxR T).inv E₂ = U ++ [yl] ∧ r ≤ K.length ∧
      FracPower c ([yl] ++ K.take r) ∧ 22 * c.length < r := by
  set inv := (ctxR T).inv with hinv
  obtain ⟨c, hc, st, z, sl, zA, fc, price, stream⟩ := rr
  have hcl := (ax.root_primitive c hc).length_pos
  have sE₂' : S47.Short (ctxR T) 11 (winv inv E₂) := LayLarge.short_winv T ax sE₂
  have hmax' := ax.maxOcc_winv hmax
  have hfw' := fracPower_winv inv hfw
  have hyw' : winv inv y <+: winv inv w := by
    obtain ⟨pre, hpre⟩ := hyw
    exact ⟨winv inv pre, by rw [← hpre, winv_append]⟩
  have lgy' : 12 * (winv inv a).length ≤ (winv inv y).length := by
    rw [winv_length, winv_length]; exact lgy
  have hSw : winv inv S = winv inv R₀ ++ winv inv S' := by rw [← hS', winv_append]
  have snil : S47.Short (ctxR T) 1 ([] : Wd m) := S47.short_nil ax le_rfl
  have cut : winv inv S' <+: winv inv E₂ ++ K := ⟨winv inv s', eqR⟩
  by_cases le : (winv inv S').length ≤ (winv inv E₂).length
  · exfalso
    have pre : winv inv S' <+: winv inv E₂ :=
      List.prefix_of_prefix_length_le cut (List.prefix_append _ _) le
    have hA : winv inv B₀ = winv inv R₀ ++ winv inv S' ++ [] ++ [] ++ winv inv y ++ rest := by
      rw [hB₀, hSw]; simp only [List.append_nil]
    have hm : (ctxR T).MaxOcc (winv inv R₀ ++ winv inv S' ++ [] ++ []) (winv inv w) (winv inv P) := by
      simp only [List.append_nil]; rw [← hSw]; exact hmax'
    obtain ⟨U, yl, r, s₃, -, rl, -, s3, s3l, bd, -⟩ := read_K ax rfl hA (sE₂'.infix pre.isInfix)
      snil hyw' hm (ax.root_inv a ha) hfw' lgy' hc sl zA fc price stream
    simp only [List.length_nil] at rl s3l
    omega
  · obtain ⟨K₀, hK₀⟩ : winv inv E₂ <+: winv inv S' :=
      List.prefix_of_prefix_length_le (List.prefix_append _ _) cut (by omega)
    have hK : K = K₀ ++ winv inv s' := by
      rw [← hK₀, List.append_assoc] at eqR; exact (List.append_cancel_left eqR).symm
    have hA : winv inv B₀ = winv inv R₀ ++ winv inv E₂ ++ K₀ ++ [] ++ winv inv y ++ rest := by
      rw [hB₀, hSw, ← hK₀]; simp only [List.append_nil, List.append_assoc]
    have hm : (ctxR T).MaxOcc (winv inv R₀ ++ winv inv E₂ ++ K₀ ++ []) (winv inv w) (winv inv P) := by
      rw [List.append_nil, List.append_assoc, hK₀, ← hSw]; exact hmax'
    obtain ⟨U, yl, r, s₃, hU, rl, fr, s3, s3l, bd, -⟩ := read_K ax rfl hA sE₂' snil hyw' hm
      (ax.root_inv a ha) hfw' lgy' hc sl zA fc price stream
    simp only [List.length_nil] at s3l
    have r22 : 22 * c.length < r := by omega
    have kl : K.length = K₀.length + (winv inv s').length := by rw [hK, List.length_append]
    refine ⟨c, U, yl, r, hc, hU, by omega, ?_, r22⟩
    rw [hK, List.take_append_of_le_length rl]
    exact fr (by omega)

theorem joint_seam (T : TowerFull m n 11 0 (k : ℕ∞)) (hn : 413 ≤ n)
    {A'' E B'' X L₀ M R₀ A₀ B₀ P x t w S y u a v Y Q W₁ W₂ W₃ W₄ : Wd m}
    (seam : SeamEW T A'' E B'' X L₀ M R₀ A₀ B₀ P x t w S y u a v Y Q)
    (hC : ShapeC (ctxR T) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄)
    (rl : Reader (ctxR T) A₀ L₀)
    (rr : Reader (ctxR T) (winv (ctxR T).inv B₀) (winv (ctxR T).inv R₀)) : False := by
  have ax : (ctxR T).Axioms := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨cA, cB, -, -, -, pA, sB, -, -, eA, eB, lP, rS, ha, hfw, hmax, hw, hQ, -, lx, ly, -, -, -⟩ :=
    seam
  obtain ⟨p, e', D₁, D₂, D₃, E₁, E₂, K, s', hP, hM, h1, h2, h4, hR, hwl, triD, triE, hp, heK, hs,
    hsS, hsl, hmaxK⟩ := hC
  have hal := (ax.root_primitive a ha).length_pos
  have fQ : FracPower a Q := S47.frac_sub hfw ⟨x, y, hw.symm⟩
  have hQl : Q.length < 44 * a.length := hQ a ha Q (List.infix_refl _) fQ
  obtain ⟨lgx, lgy⟩ := long_xy11 hn hw hQl lx ly (by simpa [ctxR_n, ctxR_τ] using hsl)
  have sE₁ : S47.Short (ctxR T) 11 E₁ :=
    FinWide.sideBit_short ax (by change 1 ≤ 11; decide) le_rfl
      (Or.inr ⟨E₁, ⟨E₁, E₂, W₃, triE, Or.inl rfl⟩, List.infix_refl _⟩)
  have sE₂ : S47.Short (ctxR T) 11 E₂ :=
    FinWide.sideBit_short ax (by change 1 ≤ 11; decide) le_rfl
      (Or.inr ⟨E₂, ⟨E₁, E₂, W₃, triE, Or.inr (Or.inl rfl)⟩, List.infix_refl _⟩)
  have sD₁ : S47.Short (ctxR T) 11 D₁ :=
    FinWide.sideBit_short ax (by change 1 ≤ 11; decide) le_rfl
      (Or.inr ⟨D₁, ⟨D₁, D₂, D₃, triD, Or.inl rfl⟩, List.infix_refl _⟩)
  have sD₃ : S47.Short (ctxR T) 11 D₃ :=
    FinWide.sideBit_short ax (by change 1 ≤ 11; decide) le_rfl
      (Or.inr ⟨D₃, ⟨D₁, D₂, D₃, triD, Or.inr (Or.inr rfl)⟩, List.infix_refl _⟩)
  obtain ⟨restA, hrestA⟩ := pA
  have hA₀ : A₀ = P ++ x ++ (t ++ restA) := by rw [← hrestA, eA]; simp only [List.append_assoc]
  have spellL : P = L₀ ++ e' ++ D₁ := by rw [hP, hp, List.append_assoc]
  have hxw : x <+: w := ⟨Q ++ y, by rw [hw, List.append_assoc]⟩
  obtain ⟨c, hc, st, z, sl, zA, fc, price, stream⟩ := id rl
  have hcl := (ax.root_primitive c hc).length_pos
  have cutL : e' <+: E₁ ++ K := ⟨D₃, heK⟩
  by_cases le : e'.length ≤ E₁.length
  · have pre : e' <+: E₁ := List.prefix_of_prefix_length_le cutL (List.prefix_append _ _) le
    have hA : A₀ = L₀ ++ e' ++ [] ++ D₁ ++ x ++ (t ++ restA) := by
      rw [hA₀, spellL, List.append_nil]
    have hm : (ctxR T).MaxOcc (L₀ ++ e' ++ [] ++ D₁) w S := by
      rw [List.append_nil, ← spellL]; exact hmax
    obtain ⟨U, xl, l, s₃, -, ll, -, s3, -, bd, -⟩ := read_K ax rfl hA (sE₁.infix pre.isInfix) sD₁
      hxw hm ha hfw lgx hc sl zA fc price stream
    simp only [List.length_nil] at ll
    omega
  obtain ⟨K₁, hK₁⟩ : E₁ <+: e' := List.prefix_of_prefix_length_le (List.prefix_append _ _)
    (⟨D₃, heK⟩ : e' <+: E₁ ++ K) (by omega)
  have spellK : K = K₁ ++ D₃ := by
    rw [← hK₁, List.append_assoc] at heK; exact (List.append_cancel_left heK).symm
  have hA : A₀ = L₀ ++ E₁ ++ K₁ ++ D₁ ++ x ++ (t ++ restA) := by
    rw [hA₀, spellL, ← hK₁]; simp only [List.append_assoc]
  have hm : (ctxR T).MaxOcc (L₀ ++ E₁ ++ K₁ ++ D₁) w S := by
    rw [List.append_assoc L₀ E₁ K₁, hK₁, ← spellL]; exact hmax
  obtain ⟨U, xl, l, s₃, hU, ll, fl, s3, -, bd, inside⟩ := read_K ax rfl hA sE₁ sD₁ hxw hm ha hfw
    lgx hc sl zA fc price stream
  have l11 : 11 * c.length < l := by omega
  obtain ⟨S', hS'⟩ := rS
  set inv := (ctxR T).inv with hinv
  have ii : ∀ z, inv (inv z) = z := ax.inv_inv
  have eqR : winv inv S' ++ winv inv s' = winv inv E₂ ++ K := by
    have h := congrArg (winv inv) hsS
    rw [← hS'] at h
    simp only [winv_append, winv_winv ii, List.append_assoc] at h
    exact List.append_cancel_left h
  obtain ⟨preB, hpreB⟩ := sB
  have hB₀ : winv inv B₀ = winv inv S ++ winv inv y ++ (winv inv u ++ winv inv preB) := by
    rw [← hpreB, eB]; simp only [winv_append, List.append_assoc]
  have hyw : y <:+ w := ⟨x ++ Q, by rw [hw]⟩
  obtain ⟨c', U', yl, r, hc', hU', rk, fr, r22⟩ := right_read T hn ax hS' eqR sE₂ hB₀ hyw hmax ha
    hfw lgy rr
  have different : xl ≠ yl := by
    intro hxy
    have e2 : E₂ ++ R₀ = inv xl :: winv inv U' := by
      have h := congrArg (winv inv) hU'
      rw [← winv_append, winv_winv ii, winv_append] at h
      rw [h, hxy]; simp [winv]
    exact hmaxK U (winv inv U') xl hU e2
  have fl' : FracPower c ([xl] ++ K.take l) := by
    rw [spellK, List.take_append_of_le_length ll]; exact fl (by omega)
  exact LossStageNs.type4_at_cancel ax rfl different hc hc' spellK sD₃ ll rk fl' fr l11 r22 inside

theorem noReader_B4 (T : TowerFull m n 11 0 (k : ℕ∞)) (hn : 413 ≤ n)
    {A'' E B'' X L₀ M R₀ A₀ B₀ P x t w S y u a v Y Q W₁ W₂ W₃ W₄ : Wd m}
    (seam : SeamEW T A'' E B'' X L₀ M R₀ A₀ B₀ P x t w S y u a v Y Q)
    (hB : ShapeB4 (ctxR T) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄) (lgx : 12 * a.length ≤ x.length) :
    ¬ Reader (ctxR T) A₀ L₀ := by
  intro rl
  have ax : (ctxR T).Axioms := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨cA, cB, -, -, -, pA, sB, -, -, eA, eB, lP, rS, ha, hfw, hmax, hw, hQ, -, lx, ly, -, -, -⟩ :=
    seam
  obtain ⟨p, e', D₁, D₂, D₃, E₁, E₂, hP, hM, h1, h2, h4, hR, hwl, triD, triE, hp, he'⟩ := hB
  have sE₁ : S47.Short (ctxR T) 11 E₁ :=
    FinWide.sideBit_short ax (by change 1 ≤ 11; decide) le_rfl
      (Or.inr ⟨E₁, ⟨E₁, E₂, W₃, triE, Or.inl rfl⟩, List.infix_refl _⟩)
  have sD₁ : S47.Short (ctxR T) 11 D₁ :=
    FinWide.sideBit_short ax (by change 1 ≤ 11; decide) le_rfl
      (Or.inr ⟨D₁, ⟨D₁, D₂, D₃, triD, Or.inl rfl⟩, List.infix_refl _⟩)
  obtain ⟨restA, hrestA⟩ := pA
  have spellL : P = L₀ ++ e' ++ D₁ := by rw [hP, hp, List.append_assoc]
  have hA : A₀ = L₀ ++ e' ++ [] ++ D₁ ++ x ++ (t ++ restA) := by
    rw [← hrestA, eA, spellL]; simp only [List.append_assoc, List.append_nil]
  have hm : (ctxR T).MaxOcc (L₀ ++ e' ++ [] ++ D₁) w S := by
    rw [List.append_nil, ← spellL]; exact hmax
  have hxw : x <+: w := ⟨Q ++ y, by rw [hw, List.append_assoc]⟩
  obtain ⟨c, hc, st, z, sl, zA, fc, price, stream⟩ := rl
  obtain ⟨U, xl, l, s₃, -, ll, -, s3, -, bd, -⟩ := read_K ax rfl hA (sE₁.infix he'.isInfix) sD₁
    hxw hm ha hfw lgx hc sl zA fc price stream
  simp only [List.length_nil] at ll
  omega

end BurnsideOdd.CLJOINT
