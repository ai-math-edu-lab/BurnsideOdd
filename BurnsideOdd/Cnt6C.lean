import BurnsideOdd.Cnt6B

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.Cnt6

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp Cnt11 Flank CntBaseF Cnt8 Seam3

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

set_option maxHeartbeats 1000000 in
theorem span_big6 (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) (hTP : CertQ.TurnPosQ T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {eA f KQ : ℕ} {Pre V Post u : Wd m} {N p s t : ℕ}
    (hQ : ∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T X x ∧ eA < E x ∧
      ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (E x) w ∧
        E x + w.length < f) →
      ResW T (RankR.canRw T (RankR.tieCR T) X) E Pre.length (Pre.length + N * V.length)
        V.length s → s.card ≤ KQ)
    (hCe : RankR.canRw T (RankR.tieCR T) X = Pre ++ (List.replicate N V).flatten ++ Post)
    (hVl : 0 < V.length) (hp : Pre.length < p + s * V.length)
    (hend : p + t * V.length + u.length < Pre.length + N * V.length) (hst : s ≤ t)
    (hocc : ∀ i, s ≤ i → i ≤ t →
      OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (p + i * V.length) u)
    (hsA : eA < p + s * V.length) (htB : p + t * V.length + u.length < f)
    (hB : ∃ c w ρ, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w ∧
      p + s * V.length ≤ c ∧ c + w.length ≤ p + t * V.length + u.length ∧
      ρ ∈ (RankR.ctxR T).Root ∧ FracPower ρ w ∧ (9 * τ + 5) * ρ.length ≤ w.length)
    (hNew : ∀ c w ρ, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
      p + s * V.length ≤ c → c + w.length ≤ p + t * V.length + u.length →
      ρ ∈ (RankR.ctxR T).Root → FracPower ρ w → (9 * τ + 5) * ρ.length ≤ w.length →
      c % V.length ≠ p % V.length → ∃ x, CertM.LiveT T X x ∧ E x = c) :
    t - s ≤ KQ := by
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
  obtain ⟨Λ, hΛe⟩ : ∃ L, L = V.length := ⟨_, rfl⟩
  rw [← hΛe] at hVl hp hend hocc hsA htB hB hQ hNew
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
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  ·
    have hjt : j ≤ t := by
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
    rw [hw] at hfρ hbig
    obtain ⟨F, hF⟩ : ∃ S : Finset ℕ, S = (Finset.Icc s t).image (fun i => p + i * Λ) :=
      ⟨_, rfl⟩
    have hinj : Function.Injective (fun i => p + i * Λ) := by
      intro i i' h
      simp only at h
      exact Nat.eq_of_mul_eq_mul_right hVl (by omega)
    have hcF : F.card = t + 1 - s := by
      rw [hF, Finset.card_image_of_injective _ hinj, Nat.card_Icc]
    have memF : ∀ c ∈ F, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c u ∧
        eA < c ∧ c + u.length < f := by
      intro c hc
      rw [hF, Finset.mem_image] at hc
      obtain ⟨i, hi, rfl⟩ := hc
      rw [Finset.mem_Icc] at hi
      have m1 : s * Λ ≤ i * Λ := Nat.mul_le_mul_right _ hi.1
      have m2 : i * Λ ≤ t * Λ := Nat.mul_le_mul_right _ hi.2
      exact ⟨hocc i hi.1 hi.2, by omega, by omega⟩
    have modF : ∀ c ∈ F, c % Λ = p % Λ := by
      intro c hc
      rw [hF, Finset.mem_image] at hc
      obtain ⟨i, -, rfl⟩ := hc
      exact Nat.add_mul_mod_self_right _ _ _
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := F) (fun c => ∃ x, CertM.LiveT T X x ∧ E x = c)
    have c1 : (F.filter (fun c => ∃ x, CertM.LiveT T X x ∧ E x = c)).card ≤ KQ := by
      rw [← Finset.card_image_of_injective _ E.symm.injective]
      apply hQ
      · intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨c, hc, rfl⟩ := hx
        rw [Finset.mem_filter] at hc
        obtain ⟨ho, h1, h2⟩ := memF c hc.1
        obtain ⟨y, hy, hey⟩ := hc.2
        rw [Equiv.apply_symm_apply]
        have hsy : E.symm c = y := by rw [← hey, Equiv.symm_apply_apply]
        exact ⟨by rw [hsy]; exact hy, h1, u, ho, h2⟩
      · refine ⟨u, p, ?_⟩
        intro x hx w ho _ _
        rw [Finset.mem_image] at hx
        obtain ⟨c, hc, rfl⟩ := hx
        rw [Finset.mem_filter] at hc
        rw [Equiv.apply_symm_apply] at ho ⊢
        exact ⟨OccAt.unique ho (memF c hc.1).1, modF c hc.1⟩
    have c2 : (F.filter (fun c => ¬ ∃ x, CertM.LiveT T X x ∧ E x = c)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      have oa := (memF a ha.1).1
      have ob := (memF b hb.1).1
      have qa := FloorWide.W.N37.W.GapMid.new_big_prefix T hτ hn hX hA hS hTP HT oa ha.2 hρ hfρ hbig
      have qb := FloorWide.W.N37.W.GapMid.new_big_prefix T hτ hn hX hA hS hTP HT ob hb.2 hρ hfρ hbig
      rcases Nat.lt_trichotomy a b with h | h | h
      · exact absurd ⟨a, b, h, qb, NL a u oa ha.2, NL b u ob hb.2⟩
          (CorrT.newLab_prefix T (by omega) (by omega) hX hA hS HT)
      · exact h
      · exact absurd ⟨b, a, h, qa, NL b u ob hb.2, NL a u oa ha.2⟩
          (CorrT.newLab_prefix T (by omega) (by omega) hX hA hS HT)
    omega
  ·
    have hjt : j + 1 ≤ t := by
      by_contra h
      have m := Nat.mul_le_mul_right Λ (show t ≤ j by omega)
      have := OccAt.lt_end hC hθ (hocc t hst le_rfl) hc₀ (by omega)
      omega
    have hnext := OccAt.lt_end hC hθ hc₀ (hocc (j + 1) (by omega) hjt)
      (by rw [Nat.add_mul, Nat.one_mul]; omega)
    rw [Nat.add_mul, Nat.one_mul] at hnext
    have hkey : r + w₀.length < Λ + u.length := by omega
    have fam : ∀ i, s ≤ i → i < t →
        OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (p + i * Λ + r) w₀ ∧
        p + i * Λ + r + w₀.length ≤ p + t * Λ + u.length := by
      intro i hi1 hi2
      have m1 : s * Λ ≤ i * Λ := Nat.mul_le_mul_right _ hi1
      have m2 := Nat.mul_le_mul_right Λ (show i + 1 ≤ t by omega)
      rw [Nat.add_mul, Nat.one_mul] at m2
      refine ⟨?_, by omega⟩
      exact OccAt.shift (c' := p + i * Λ + r) hCe hc₀ (by omega) (by rw [← hΛe]; omega)
        (by omega) (by rw [← hΛe]; omega) (by rw [← hΛe, hmodr i, hcE, hmodr j])
    have hres : (p + r) % Λ ≠ p % Λ := by
      intro h
      have h' := Nat.sub_mod_eq_zero_of_mod_eq h
      rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt hrl] at h'
      omega
    obtain ⟨F, hF⟩ : ∃ S : Finset ℕ, S = (Finset.Ico s t).image (fun i => p + i * Λ + r) :=
      ⟨_, rfl⟩
    have hinj : Function.Injective (fun i => p + i * Λ + r) := by
      intro i i' h
      simp only at h
      exact Nat.eq_of_mul_eq_mul_right hVl (by omega)
    have hcF : F.card = t - s := by
      rw [hF, Finset.card_image_of_injective _ hinj, Nat.card_Ico]
    have memF : ∀ c ∈ F, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w₀ ∧
        eA < c ∧ c + w₀.length < f ∧ p + s * Λ ≤ c ∧ c + w₀.length ≤ p + t * Λ + u.length ∧
        c % Λ = (p + r) % Λ := by
      intro c hc
      rw [hF, Finset.mem_image] at hc
      obtain ⟨i, hi, rfl⟩ := hc
      rw [Finset.mem_Ico] at hi
      have m1 : s * Λ ≤ i * Λ := Nat.mul_le_mul_right _ hi.1
      obtain ⟨ho, hle⟩ := fam i hi.1 hi.2
      exact ⟨ho, by omega, by omega, by omega, hle, hmodr i⟩
    have hall : ∀ c ∈ F, ∃ x, CertM.LiveT T X x ∧ E x = c := by
      intro c hc
      obtain ⟨ho, -, -, h1, h2, hm⟩ := memF c hc
      exact hNew c w₀ ρ ho h1 h2 hρ hfρ hbig (by rw [hm]; exact hres)
    have c1 : F.card ≤ KQ := by
      rw [← Finset.card_image_of_injective _ E.symm.injective]
      apply hQ
      · intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨c, hc, rfl⟩ := hx
        obtain ⟨ho, h1, h2, -⟩ := memF c hc
        obtain ⟨y, hy, hey⟩ := hall c hc
        rw [Equiv.apply_symm_apply]
        have hsy : E.symm c = y := by rw [← hey, Equiv.symm_apply_apply]
        exact ⟨by rw [hsy]; exact hy, h1, w₀, ho, h2⟩
      · refine ⟨w₀, p + r, ?_⟩
        intro x hx w ho _ _
        rw [Finset.mem_image] at hx
        obtain ⟨c, hc, rfl⟩ := hx
        rw [Equiv.apply_symm_apply] at ho ⊢
        exact ⟨OccAt.unique ho (memF c hc).1, (memF c hc).2.2.2.2.2⟩
    omega

end Tower

end BurnsideOdd.Cnt6
