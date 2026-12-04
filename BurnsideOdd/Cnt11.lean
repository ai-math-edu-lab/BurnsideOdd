import BurnsideOdd.N38
import BurnsideOdd.ToggleD
import BurnsideOdd.L718B
import BurnsideOdd.ZoneY
import BurnsideOdd.WinLowD
import BurnsideOdd.Cor711S
import BurnsideOdd.GapMid2H
import BurnsideOdd.GapLongI
import BurnsideOdd.ZoneL
import BurnsideOdd.ZoneJ
import BurnsideOdd.CertV
import BurnsideOdd.LetterY6C

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Cnt11

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp

section Gen

variable {α : Type*} {C : RankCtx α} {θ : ℕ}

theorem win_lab {A Pre V Post u : List α} {N p s t : ℕ}
    (hA : A = Pre ++ (List.replicate N V).flatten ++ Post) (hΛ : 0 < V.length)
    (hp : Pre.length < p) (hend : p + t * V.length + u.length < Pre.length + N * V.length)
    (hst : s + 3 ≤ t)
    (hocc : ∀ i, s ≤ i → i ≤ t → OccAt C θ A (p + i * V.length) u)
    (hall : ∀ c w, OccAt C θ A c w → p + s * V.length ≤ c →
      c + w.length ≤ p + t * V.length + u.length → c % V.length = p % V.length)
    (h2 : ∀ c w, OccAt C θ A c w → Pre.length < c → c + w.length < Pre.length + N * V.length →
      w.length < 2 * V.length)
    {c : ℕ} {w : List α} (hc : OccAt C θ A c w) (h1 : Pre.length < c)
    (h1' : c + w.length < Pre.length + N * V.length) :
    c % V.length = p % V.length ∧ w = u := by
  have hw2 := h2 c w hc h1 h1'
  obtain ⟨q, r, hqr, hrl⟩ : ∃ q r, c + V.length * p - p = V.length * q + r ∧ r < V.length :=
    ⟨(c + V.length * p - p) / V.length, (c + V.length * p - p) % V.length,
      (Nat.div_add_mod _ _).symm, Nat.mod_lt _ hΛ⟩
  have hΛp : p ≤ V.length * p := Nat.le_mul_of_pos_left p hΛ
  have e1 : V.length * (s + p) = V.length * s + V.length * p := by ring
  have e2 : s * V.length = V.length * s := Nat.mul_comm _ _
  have key : (p + s * V.length + r) + V.length * q = c + V.length * (s + p) := by omega
  have hmod : (p + s * V.length + r) % V.length = c % V.length := by
    have m1 : ((p + s * V.length + r) + V.length * q) % V.length =
        (p + s * V.length + r) % V.length := Nat.add_mul_mod_self_left _ _ _
    have m2 : (c + V.length * (s + p)) % V.length = c % V.length :=
      Nat.add_mul_mod_self_left _ _ _
    rw [← m1, key, m2]
  have m3 : (s + 3) * V.length ≤ t * V.length := Nat.mul_le_mul_right _ hst
  have e3 : (s + 3) * V.length = s * V.length + 3 * V.length := by ring
  have ho' : OccAt C θ A (p + s * V.length + r) w :=
    OccAt.shift hA hc h1 h1' (by omega) (by omega) hmod
  have hcm := hall _ w ho' (by omega) (by omega)
  have hr0 : r = 0 := by
    have m4 : (p + s * V.length + r) % V.length = (p + r) % V.length := by
      rw [show p + s * V.length + r = (p + r) + s * V.length by ring, Nat.add_mul_mod_self_right]
    have h3 : Nat.ModEq V.length p (p + r) := by
      show p % V.length = (p + r) % V.length
      rw [← m4, hcm]
    have hd := (Nat.modEq_iff_dvd' (by omega)).mp h3
    rw [show p + r - p = r by omega] at hd
    exact Nat.eq_zero_of_dvd_of_lt hd hrl
  subst hr0
  rw [Nat.add_zero] at ho' hmod hcm
  refine ⟨by rw [← hmod, hcm], OccAt.unique ho' (hocc s le_rfl (by omega))⟩

end Gen

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem win_short (hn : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) {θ : ℕ} {V : Wd m}
    (hV : NonRoot T V) (h78 : R78 (RankR.ctxR T) V)
    {A Pre Post : Wd m} {N : ℕ} (hA : A = Pre ++ (List.replicate N V).flatten ++ Post)
    {c : ℕ} {w : Wd m} (hc : OccAt (RankR.ctxR T) θ A c w) (h1 : Pre.length < c)
    (h2 : c + w.length < Pre.length + N * V.length) : w.length < 2 * V.length := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T hn hτ hτn).1
  obtain ⟨a₀, a₁, X₁, kr, mm, ha, ha₁, hmm, hrot, hmax⟩ := h78
  have hak : (List.replicate (RankR.ctxR T).τ (a₀ ++ a₁)).flatten <:+: V.rotate kr := by
    rw [RankR.ctxR_τ, hrot]
    exact (pw_infix_of_le (a₀ ++ a₁) hmm a₀).trans (List.prefix_append _ _).isInfix
  have hXR : V ∉ (RankR.ctxR T).Root := fun h => hV.2.2.2 ((RankR.mem_root T).1 h)
  obtain ⟨a, ha', hfrac, -⟩ := hc.root
  obtain ⟨P, S, hl, hP⟩ := hc
  have hsub : seg A P.length (P.length + w.length) <:+:
      seg A Pre.length (Pre.length + (List.replicate N V).flatten.length) :=
    seg_sub A (by omega) (by rw [length_flatten_replicate]; omega)
  rw [GapMid.seg_eq hl.1, GapMid.seg_eq hA] at hsub
  exact frac_window_lt_two hC hV.1 hXR ha hak ha' ⟨N, hsub⟩ hfrac

set_option maxHeartbeats 1000000 in
theorem span_big (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) (hTP : CertQ.TurnPosQ T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {eA f KQ : ℕ}
    (hQ : ∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T X x ∧ eA < E x ∧
      ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (E x) w ∧
        E x + w.length < f) → s.card ≤ KQ)
    {Pre V Post u : Wd m} {N p s t : ℕ}
    (hCe : RankR.canRw T (RankR.tieCR T) X = Pre ++ (List.replicate N V).flatten ++ Post)
    (hVl : 0 < V.length) (hp : Pre.length < p + s * V.length)
    (hend : p + t * V.length + u.length < Pre.length + N * V.length) (hst : s ≤ t)
    (hocc : ∀ i, s ≤ i → i ≤ t →
      OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (p + i * V.length) u)
    (hsA : eA < p + s * V.length) (htB : p + t * V.length + u.length < f)
    (hB : ∃ c w ρ, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w ∧
      p + s * V.length ≤ c ∧ c + w.length ≤ p + t * V.length + u.length ∧
      ρ ∈ (RankR.ctxR T).Root ∧ FracPower ρ w ∧ (9 * τ + 5) * ρ.length ≤ w.length) :
    t - s ≤ KQ + 1 := by
  classical
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HCw : (RankR.ctxR T).WordHyp (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) := HR.canR
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hθ : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3 := by rw [hττ]; omega
  have NL : ∀ y w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) y w →
      (¬ ∃ x, CertM.LiveT T X x ∧ E x = y) →
      CertM.NewLab (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) E
        (CertM.LiveT T X) y :=
    fun y w ho hn => ⟨OccAt.mem_labels hC HCw ho, hn⟩
  have hIm : ∀ S : Finset ℕ, (∀ c ∈ S, (∃ w, OccAt (RankR.ctxR T) (5 * τ + 3)
      (RankR.canRw T (RankR.tieCR T) X) c w ∧ eA < c ∧ c + w.length < f) ∧
        ∃ x, CertM.LiveT T X x ∧ E x = c) → S.card ≤ KQ := by
    intro S hS'
    rw [← Finset.card_image_of_injective S E.symm.injective]
    apply hQ
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    obtain ⟨⟨w, hw, h1, h2⟩, y, hy, hey⟩ := hS' c hc
    rw [Equiv.apply_symm_apply]
    have hsy : E.symm c = y := by rw [← hey, Equiv.symm_apply_apply]
    exact ⟨by rw [hsy]; exact hy, h1, w, hw, h2⟩
  obtain ⟨Λ, hΛe⟩ : ∃ L, L = V.length := ⟨_, rfl⟩
  rw [← hΛe] at hVl hp hend hocc hsA htB hB
  obtain ⟨c₀, w₀, ρ, hc₀, hc1, hc2, hρ, hfρ, hbig⟩ := hB
  rcases Nat.eq_or_lt_of_le hst with hst' | hst'
  · omega
  obtain ⟨j, hj⟩ : ∃ x, x = (c₀ - p) / Λ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ x, x = (c₀ - p) % Λ := ⟨_, rfl⟩
  have hrl : r < Λ := by rw [hr]; exact Nat.mod_lt _ hVl
  have hdm : Λ * ((c₀ - p) / Λ) + (c₀ - p) % Λ = c₀ - p := Nat.div_add_mod (c₀ - p) Λ
  rw [← hj, ← hr] at hdm
  have hcomm : Λ * j = j * Λ := Nat.mul_comm _ _
  have hps : p ≤ p + s * Λ := Nat.le_add_right _ _
  have hcE : c₀ = p + j * Λ + r := by omega
  have hmodr : ∀ i, (p + i * Λ + r) % Λ = (p + r) % Λ := by
    intro i
    rw [show p + i * Λ + r = (p + r) + i * Λ by ring, Nat.add_mul_mod_self_right]
  have hsj : s ≤ j := by
    by_contra h
    have := Nat.mul_le_mul_right Λ (show j + 1 ≤ s by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have fam : ∀ i, s ≤ i → i < t →
      OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (p + i * Λ + r) w₀ ∧
      p + i * Λ + r + w₀.length ≤ p + t * Λ + u.length := by
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · have hjt : j ≤ t := by
        by_contra h
        have m := Nat.mul_le_mul_right Λ (show t + 1 ≤ j by omega)
        rw [Nat.add_mul, Nat.one_mul] at m
        have := OccAt.lt_end hC hθ (hocc t hst le_rfl) hc₀ (by omega)
        omega
      have hc₀' : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
          (p + j * Λ) w₀ := by
        have e : c₀ = p + j * Λ := by omega
        rw [← e]; exact hc₀
      have hw : w₀ = u := OccAt.unique hc₀' (hocc j hsj hjt)
      intro i hi1 hi2
      rw [hr0, Nat.add_zero, hw]
      have m := Nat.mul_le_mul_right Λ (show i ≤ t by omega)
      exact ⟨hocc i hi1 (by omega), by omega⟩
    · have hjt : j + 1 ≤ t := by
        by_contra h
        have m := Nat.mul_le_mul_right Λ (show t ≤ j by omega)
        have := OccAt.lt_end hC hθ (hocc t hst le_rfl) hc₀ (by omega)
        omega
      have hnext := OccAt.lt_end hC hθ hc₀ (hocc (j + 1) (by omega) hjt)
        (by rw [Nat.add_mul, Nat.one_mul]; omega)
      rw [Nat.add_mul, Nat.one_mul] at hnext
      have hkey : r + w₀.length < Λ + u.length := by omega
      intro i hi1 hi2
      have m1 : s * Λ ≤ i * Λ := Nat.mul_le_mul_right _ hi1
      have m2 := Nat.mul_le_mul_right Λ (show i + 1 ≤ t by omega)
      rw [Nat.add_mul, Nat.one_mul] at m2
      refine ⟨?_, by omega⟩
      exact OccAt.shift (c' := p + i * Λ + r) hCe hc₀ (by omega) (by rw [← hΛe]; omega)
        (by omega) (by rw [← hΛe]; omega) (by rw [← hΛe, hmodr i, hcE, hmodr j])
  obtain ⟨F, hF⟩ : ∃ S : Finset ℕ, S = (Finset.Ico s t).image (fun i => p + i * Λ + r) :=
    ⟨_, rfl⟩
  have hinj : Function.Injective (fun i => p + i * Λ + r) := by
    intro i i' h
    simp only at h
    exact Nat.eq_of_mul_eq_mul_right hVl (by omega)
  have hcF : F.card = t - s := by
    rw [hF, Finset.card_image_of_injective _ hinj, Nat.card_Ico]
  have memF : ∀ c ∈ F, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w₀ ∧
      eA < c ∧ c + w₀.length < f := by
    intro c hc
    rw [hF, Finset.mem_image] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    rw [Finset.mem_Ico] at hi
    have m1 : s * Λ ≤ i * Λ := Nat.mul_le_mul_right _ hi.1
    obtain ⟨ho, hle⟩ := fam i hi.1 hi.2
    exact ⟨ho, by omega, by omega⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := F) (fun c => ∃ x, CertM.LiveT T X x ∧ E x = c)
  have c1 : (F.filter (fun c => ∃ x, CertM.LiveT T X x ∧ E x = c)).card ≤ KQ := by
    apply hIm
    intro c hc
    rw [Finset.mem_filter] at hc
    obtain ⟨ho, h1, h2⟩ := memF c hc.1
    exact ⟨⟨w₀, ho, h1, h2⟩, hc.2⟩
  have c2 : (F.filter (fun c => ¬ ∃ x, CertM.LiveT T X x ∧ E x = c)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    have oa := (memF a ha.1).1
    have ob := (memF b hb.1).1
    have qa := new_big_prefix T hτ hn hX hA hS hTP HT oa ha.2 hρ hfρ hbig
    have qb := new_big_prefix T hτ hn hX hA hS hTP HT ob hb.2 hρ hfρ hbig
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact absurd ⟨a, b, h, qb, NL a w₀ oa ha.2, NL b w₀ ob hb.2⟩
        (CorrT.newLab_prefix T (by omega) (by omega) hX hA hS HT)
    · exact h
    · exact absurd ⟨b, a, h, qa, NL b w₀ ob hb.2, NL a w₀ oa ha.2⟩
        (CorrT.newLab_prefix T (by omega) (by omega) hX hA hS HT)
  omega

set_option maxHeartbeats 2000000 in
theorem span_small_count (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {eA f KQ : ℕ}
    (hQ : ∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T X x ∧ eA < E x ∧
      ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (E x) w ∧
        E x + w.length < f) → s.card ≤ KQ)
    {lo hi : ℕ} (hlo : eA < lo) (hhi : hi < f)
    (hsmall : ∀ c w ρ, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
      lo ≤ c → c + w.length ≤ hi → ρ ∈ (RankR.ctxR T).Root → FracPower ρ w →
      w.length < (9 * τ + 5) * ρ.length)
    (hNT : ∀ s' : Finset ℕ, (∀ x ∈ s', ∃ w r : Wd m, OccAt (RankR.ctxR T) (5 * τ + 3) X x w ∧
      r ∈ (RankR.ctxR T).Root ∧ FracPower r w ∧
      n * r.length < w.length + (13 * τ + 6) * r.length) → s'.card ≤ 2)
    (S : Finset ℕ) (hSm : ∀ c ∈ S, ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3)
      (RankR.canRw T (RankR.tieCR T) X) c w ∧ lo ≤ c ∧ c + w.length ≤ hi) :
    S.card ≤ KQ + 6 := by
  classical
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have HCw : (RankR.ctxR T).WordHyp (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) := HR.canR
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hθ : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3 := by rw [hττ]; omega
  have hσs : (turnedX T X).Pairwise (· < ·) := S71c.canCfgW_sorted hC HX _ _ _
  have hlive : ∀ i, i < (turnedX T X).length → CertM.LiveT T X ((turnedX T X).getD i 0) :=
    fun i hi =>
      CertM.live_turned_tower T (by omega) (by omega) (RankR.tieCR T) hX (CertP.getD_mem hi) _
  have Tmono : ∀ i i', i ≤ i' → i' < (turnedX T X).length →
      E ((turnedX T X).getD i 0) ≤ E ((turnedX T X).getD i' 0) := by
    intro i i' h hi'
    rcases Nat.eq_or_lt_of_le h with h | h
    · rw [h]
    · exact (HT.1.mono _ _ (hlive i (by omega)) (hlive i' hi')
        (CertP.getD_lt_getD hσs h hi')).le
  have hpos : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
      c < (RankR.canRw T (RankR.tieCR T) X).length := by
    intro c w ho
    have he := ho.end_le
    obtain ⟨aE, haE, -, hθE⟩ := ho.root
    have := (hC.root_primitive aE haE).length_pos
    have : 0 < (5 * τ + 3) * aE.length := Nat.mul_pos (by omega) this
    omega
  have Tocc : ∀ i, i < (turnedX T X).length → ∃ w,
      OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
        (E ((turnedX T X).getD i 0)) w :=
    fun i hi => OccAt.of_label hC HCw (HT.1.mem _ (hlive i hi)).2
  have hex : ∀ N, ∃ i, i = (turnedX T X).length ∨
      (i < (turnedX T X).length ∧ N ≤ E ((turnedX T X).getD i 0)) :=
    fun N => ⟨_, Or.inl rfl⟩
  set G : ℕ → ℕ := fun N => Nat.find (hex N) with hG
  have G1 : ∀ N, G N ≤ (turnedX T X).length := fun N => Nat.find_min' (hex N) (Or.inl rfl)
  have G2 : ∀ N i, i < G N → i < (turnedX T X).length → E ((turnedX T X).getD i 0) < N := by
    intro N i hi hit
    have := Nat.find_min (hex N) hi
    push Not at this
    exact this.2 hit
  have G3 : ∀ N, G N < (turnedX T X).length → N ≤ E ((turnedX T X).getD (G N) 0) := by
    intro N h
    rcases Nat.find_spec (hex N) with h' | h'
    · exact absurd h' (by simp only [hG] at h; omega)
    · exact h'.2
  have Gmono : ∀ N N', N ≤ N' → G N ≤ G N' := by
    intro N N' h
    apply Nat.find_min' (hex N)
    rcases Nat.find_spec (hex N') with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h'.1, le_trans h h'.2⟩
  have gpos : ∀ N w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) N w →
      (¬ ∃ x, CertM.LiveT T X x ∧ E x = N) →
      (G N = 0 → N < q₀) ∧ (0 < G N → (CanAlt.altWord X q₀ Bk (G N - 1)).length ≤ N ∧
        N < (CanAlt.altWord X q₀ Bk (G N)).length) := by
    intro N w hN hnew
    have hNe : ∀ i, i < (turnedX T X).length → N ≠ E ((turnedX T X).getD i 0) :=
      fun i hi he => hnew ⟨_, hlive i hi, he.symm⟩
    have hNC := hpos N w hN
    have hq0 : (CanAlt.altWord X q₀ Bk 0).length ≤ q₀ := by simp [CanAlt.altWord]
    constructor
    · intro h0
      rcases Nat.eq_zero_or_pos (turnedX T X).length with ht0 | ht0
      · have hCw : RankR.canRw T (RankR.tieCR T) X = CanAlt.altWord X q₀ Bk 0 := by
          rw [hA.1, ht0]
        rw [hCw] at hNC
        omega
      · have hle := G3 N (by omega)
        rw [h0] at hle
        have hlt : N < E ((turnedX T X).getD 0 0) := lt_of_le_of_ne hle (hNe 0 ht0)
        by_contra hge
        exact CorrT.lab_before_img T (by omega) (by omega) hX hA hS HT ht0 hN (by omega) hlt
    · intro hg
      have hgt := G1 N
      have h1 := G2 N (G N - 1) (by omega) (by omega)
      constructor
      · by_contra hlt
        exact no_after T (by omega) (by omega) hX hA hS HT (i := G N - 1) (by omega) hN h1
          (by unfold CertP.remPos; omega)
      · rcases Nat.lt_or_ge (G N) (turnedX T X).length with hgl | hgl
        · have hle := G3 N hgl
          have hlt : N < E ((turnedX T X).getD (G N) 0) := lt_of_le_of_ne hle (hNe _ hgl)
          by_contra hge
          exact CorrT.lab_before_img T (by omega) (by omega) hX hA hS HT hgl hN (by omega) hlt
        · have e : G N = (turnedX T X).length := by omega
          rw [e, ← hA.1]
          exact hNC
  have NL : ∀ y w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) y w →
      (¬ ∃ x, CertM.LiveT T X x ∧ E x = y) →
      CertM.NewLab (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) E
        (CertM.LiveT T X) y :=
    fun y w ho hn => ⟨OccAt.mem_labels hC HCw ho, hn⟩
  have gap2 : ∀ g (s' : Finset ℕ), (∀ c ∈ s', (∃ w, OccAt (RankR.ctxR T) (5 * τ + 3)
      (RankR.canRw T (RankR.tieCR T) X) c w) ∧ (¬ ∃ x, CertM.LiveT T X x ∧ E x = c) ∧
        G c = g) → s'.card ≤ 2 := by
    intro g s' hs'
    apply card_le_two_of
    intro a ha b hb c hc hab hbc
    obtain ⟨⟨wa, hoa⟩, na, ga⟩ := hs' a ha
    obtain ⟨⟨wb, hob⟩, nb, gb⟩ := hs' b hb
    obtain ⟨⟨wc, hoc⟩, nc, gc⟩ := hs' c hc
    rcases Nat.eq_zero_or_pos g with h0 | hg
    · have hb0 := (gpos b wb hob nb).1 (by rw [gb, h0])
      exact CorrT.newLab_prefix T (by omega) (by omega) hX hA hS HT
        ⟨a, b, hab, hb0, NL a wa hoa na, NL b wb hob nb⟩
    · have pa := (gpos a wa hoa na).2 (by omega)
      have pc := (gpos c wc hoc nc).2 (by omega)
      rw [ga] at pa
      rw [gc] at pc
      have hg1 := G1 a
      rw [ga] at hg1
      exact CorrT.newLab_block T (by omega) (by omega) hX hA hS HT (j := g - 1) (by omega)
        ⟨a, b, c, hab, hbc, pa.1, by rw [show g - 1 + 1 = g by omega]; exact pc.2,
          NL a wa hoa na, NL b wb hob nb, NL c wc hoc nc⟩
  have hgetinj : ∀ i i', i < (turnedX T X).length → i' < (turnedX T X).length →
      (turnedX T X).getD i 0 = (turnedX T X).getD i' 0 → i = i' := by
    intro i i' hi hi' he
    rcases Nat.lt_trichotomy i i' with h | h | h
    · exact absurd he (ne_of_lt (CertP.getD_lt_getD hσs h hi'))
    · exact h
    · exact absurd he (ne_of_gt (CertP.getD_lt_getD hσs h hi))
  obtain ⟨Si, hSi⟩ : ∃ s : Finset ℕ, s = S.filter (fun c => ∃ x, CertM.LiveT T X x ∧ E x = c) :=
    ⟨_, rfl⟩
  obtain ⟨Sn, hSn⟩ : ∃ s : Finset ℕ,
      s = S.filter (fun c => ¬ ∃ x, CertM.LiveT T X x ∧ E x = c) := ⟨_, rfl⟩
  have hsplit : Si.card + Sn.card = S.card := by
    rw [hSi, hSn]; exact Finset.card_filter_add_card_filter_not _
  have hcI : Si.card ≤ KQ := by
    rw [← Finset.card_image_of_injective Si E.symm.injective]
    apply hQ
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    rw [hSi, Finset.mem_filter] at hc
    obtain ⟨hcS, y, hy, hey⟩ := hc
    obtain ⟨w, hw, h1, h2⟩ := hSm c hcS
    rw [Equiv.apply_symm_apply]
    have hsy : E.symm c = y := by rw [← hey, Equiv.symm_apply_apply]
    exact ⟨by rw [hsy]; exact hy, by omega, w, hw, by omega⟩
  have hcN : Sn.card ≤ 6 := by
    by_cases hne : Sn.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    have ha1 := Finset.min'_mem Sn hne
    obtain ⟨a, hae⟩ : ∃ v, v = Sn.min' hne := ⟨_, rfl⟩
    rw [← hae] at ha1
    have memN : ∀ c, c ∈ Sn → (∃ w, OccAt (RankR.ctxR T) (5 * τ + 3)
        (RankR.canRw T (RankR.tieCR T) X) c w ∧ lo ≤ c ∧ c + w.length ≤ hi) ∧
        ¬ ∃ x, CertM.LiveT T X x ∧ E x = c := by
      intro c hc
      rw [hSn, Finset.mem_filter] at hc
      exact ⟨hSm c hc.1, hc.2⟩
    have hle1 : ∀ N ∈ Sn, a ≤ N := fun N hN => by rw [hae]; exact Finset.min'_le Sn N hN
    have c1 : (Sn.filter (fun c => G c = G a)).card ≤ 2 := by
      apply gap2 (G a)
      intro c hc
      rw [Finset.mem_filter] at hc
      obtain ⟨⟨w, hw, -⟩, hn⟩ := memN c hc.1
      exact ⟨⟨w, hw⟩, hn, hc.2⟩
    have later : ∀ c ∈ Sn, G c ≠ G a → 1 ≤ G c ∧ G c - 1 < (turnedX T X).length ∧
        ∃ w r : Wd m, OccAt (RankR.ctxR T) (5 * τ + 3) X ((turnedX T X).getD (G c - 1) 0) w ∧
          r ∈ (RankR.ctxR T).Root ∧ FracPower r w ∧
          n * r.length < w.length + (13 * τ + 6) * r.length := by
      intro c hc hgc
      obtain ⟨⟨wc, hoc, hc1, hc2⟩, hnc⟩ := memN c hc
      obtain ⟨⟨wa, hoa, ha1', ha2'⟩, hna⟩ := memN a ha1
      have hGa := Gmono _ _ (hle1 c hc)
      have hGt := G1 c
      have hj : G c - 1 < (turnedX T X).length := by omega
      refine ⟨by omega, hj, ?_⟩
      have hTj : E ((turnedX T X).getD (G c - 1) 0) < c := G2 c (G c - 1) (by omega) hj
      have haT : a < E ((turnedX T X).getD (G c - 1) 0) := by
        have a1 := G3 a (by omega)
        have a2 := Tmono (G a) (G c - 1) (by omega) hj
        exact lt_of_le_of_ne (le_trans a1 a2) (fun he => hna ⟨_, hlive _ hj, he.symm⟩)
      obtain ⟨wj, hoj⟩ := Tocc _ hj
      have hend := OccAt.lt_end hC hθ hoj hoc hTj
      obtain ⟨ρ, hρ, hfρ, -⟩ := hoj.root
      have hsm := hsmall _ wj ρ hoj (by omega) (by omega) hρ hfρ
      have hunc : (Bk (G c - 1)).ℓ =
          ((Bk (G c - 1)).D ++ (Bk (G c - 1)).v ++ (Bk (G c - 1)).E).length := by
        rcases blk_cut_or_uncut T hτ hn hX hA hj with hcut | hunc
        · exfalso
          refine cut_gap_empty T hτ hn hX hA hS HT hj hcut hoc hTj (fun hj1 => ?_)
          rw [show G c - 1 + 1 = G c by omega] at hj1 ⊢
          exact lt_of_le_of_ne (G3 c hj1) (fun he => hnc ⟨_, hlive _ hj1, he.symm⟩)
        · exact hunc
      exact N38.img_small_near_top T hτ hn hX hA hS HT hj hunc hoj hρ hfρ hsm
    obtain ⟨Lt, hLt⟩ : ∃ s : Finset ℕ, s = Sn.filter (fun c => G c ≠ G a) := ⟨_, rfl⟩
    have memL : ∀ c, c ∈ Lt → c ∈ Sn ∧ G c ≠ G a := by
      intro c hc
      rw [hLt, Finset.mem_filter] at hc
      exact hc
    have hfib : ∀ g ∈ Lt.image G, (Lt.filter (fun c => G c = g)).card ≤ 2 := by
      intro g _
      apply gap2 g
      intro c hc
      rw [Finset.mem_filter] at hc
      obtain ⟨hcS, -⟩ := memL c hc.1
      obtain ⟨⟨w, hw, -⟩, hn⟩ := memN c hcS
      exact ⟨⟨w, hw⟩, hn, hc.2⟩
    have hLc := Finset.card_le_mul_card_image Lt 2 hfib
    have hinjG : Set.InjOn (fun g => (turnedX T X).getD (g - 1) 0) ((Lt.image G : Finset ℕ) : Set ℕ) := by
      intro g hg g' hg' he
      simp only at he
      rw [Finset.mem_coe, Finset.mem_image] at hg hg'
      obtain ⟨c, hc, rfl⟩ := hg
      obtain ⟨c', hc', rfl⟩ := hg'
      obtain ⟨hcS, hgc⟩ := memL c hc
      obtain ⟨hcS', hgc'⟩ := memL c' hc'
      obtain ⟨g1, gj, -⟩ := later c hcS hgc
      obtain ⟨g1', gj', -⟩ := later c' hcS' hgc'
      have := hgetinj _ _ gj gj' he
      omega
    have hIc := Finset.card_image_of_injOn hinjG
    have hNT2 := hNT ((Lt.image G).image (fun g => (turnedX T X).getD (g - 1) 0)) (by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨g, hg, rfl⟩ := hz
      rw [Finset.mem_image] at hg
      obtain ⟨c, hc, rfl⟩ := hg
      obtain ⟨hcS, hgc⟩ := memL c hc
      exact (later c hcS hgc).2.2)
    have hsub : Sn ⊆ Sn.filter (fun c => G c = G a) ∪ Lt := by
      intro c hc
      rw [Finset.mem_union, Finset.mem_filter, hLt, Finset.mem_filter]
      by_cases h : G c = G a
      · exact Or.inl ⟨hc, h⟩
      · exact Or.inr ⟨hc, h⟩
    have := Finset.card_le_card hsub
    have := Finset.card_union_le (Sn.filter (fun c => G c = G a)) Lt
    omega
  omega

theorem nonshift_small (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {eA f KQ : ℕ}
    (hQ : ∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T X x ∧ eA < E x ∧
      ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (E x) w ∧
        E x + w.length < f) → s.card ≤ KQ)
    (hNT : ∀ s' : Finset ℕ, (∀ x ∈ s', ∃ w r : Wd m, OccAt (RankR.ctxR T) (5 * τ + 3) X x w ∧
      r ∈ (RankR.ctxR T).Root ∧ FracPower r w ∧
      n * r.length < w.length + (13 * τ + 6) * r.length) → s'.card ≤ 2)
    {Pre V Post u : Wd m} {N p s t : ℕ}
    (hCe : RankR.canRw T (RankR.tieCR T) X = Pre ++ (List.replicate N V).flatten ++ Post)
    (hVl : 0 < V.length) (hp : Pre.length < p + s * V.length)
    (hend : p + t * V.length + u.length < Pre.length + N * V.length) (hst : s ≤ t)
    (hocc : ∀ i, s ≤ i → i ≤ t →
      OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (p + i * V.length) u)
    (hsA : eA < p + s * V.length) (htB : p + t * V.length + u.length < f)
    (hsmall : ∀ c w ρ, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
      p + s * V.length ≤ c → c + w.length ≤ p + t * V.length + u.length →
      ρ ∈ (RankR.ctxR T).Root → FracPower ρ w → w.length < (9 * τ + 5) * ρ.length)
    {c : ℕ} {w : Wd m}
    (hc : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w)
    (hc1 : p + s * V.length ≤ c) (hc2 : c + w.length ≤ p + t * V.length + u.length)
    (hcm : c % V.length ≠ p % V.length) :
    2 * (t - s + 1) ≤ KQ + 7 := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have := P719C.shift_extra2 hC (θ := 5 * τ + 3) (by rw [RankR.ctxR_τ]; omega) hCe hVl hp hend
    hst hocc (eA := p + s * V.length - 1) (f := p + t * V.length + u.length + 1) (B := KQ + 6)
    (by omega) (by omega)
    (fun S' hS' => span_small_count T hτ hn hX hA hS HT hQ (lo := p + s * V.length)
      (hi := p + t * V.length + u.length) hsA htB hsmall hNT S'
      (fun c' hc' => by
        obtain ⟨w', hw', h1, h2⟩ := hS' c' hc'
        exact ⟨w', hw', by omega, by omega⟩))
    hc hc1 hc2 hcm
  omega

end Tower

end Cnt11

end BurnsideOdd
