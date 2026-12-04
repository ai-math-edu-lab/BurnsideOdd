import BurnsideOdd.FlankB
import BurnsideOdd.N38B
import BurnsideOdd.FlankC
import BurnsideOdd.Cnt11
import BurnsideOdd.Deep38C

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Flank

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp Cnt11

section Holds11

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 2000000 in
theorem zoneCountL11At (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {d : ℕ} (hd : 11 * τ + 6 ≤ d)
    (hdn : 2 * (2 * τ + d) + 10 * τ + 4 ≤ n) :
    L718.ZoneCountL T dec d 11 := by
  classical
  intro A B A'' E B'' hI V hV N L₁ R₁ hw X L₀ Mm R₀ hXd hanc hWX h78 hcZ hr p M u hM hF
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨-, -, Ef, eA, eB, -, -, HTT, -, hZA, hZB, hQ, -, hQ6⟩ :=
    zoneData7F T dec hk hT hodd hτ hn (d := d) hd hdn hI hV hw hXd hanc hcZ hF
  have hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) :=
    scan_mono (by have : ((11 * τ + 6 : ℕ) : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
                  linarith) hXd
  obtain ⟨q₀, Bk, hAD, hS, hTP⟩ := CertQ.altRunExistsQ T hτ (by omega) hX
  have hNT : ∀ s' : Finset ℕ, (∀ x ∈ s', ∃ w r : Wd m,
      OccAt (RankR.ctxR T) (5 * τ + 3) X x w ∧ r ∈ (RankR.ctxR T).Root ∧ FracPower r w ∧
      n * r.length < w.length + (13 * τ + 6) * r.length) → s'.card ≤ 2 := by
    intro s' hs'
    have H := Final.hyp_tieCR T hτ (by omega) hodd hT
    have hsub : (RankR.rankData T (RankR.tieCR T) dec).Can ⊆
        S47.SCan (RankR.ctxR T) ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1) := by
      rw [RankR.Can_eq_range T (RankR.tieCR T) dec H]
      rintro _ ⟨Y, rfl⟩
      obtain ⟨hY1, -⟩ := H.lamForm_spec Y
      exact H.lem519 _ (H.lam_mu hY1)
    obtain ⟨hXe, hL, hR, hbr⟩ := hanc
    obtain ⟨⟨hAc, hBc, hA''A, hB''B, hFree, -⟩, -, -⟩ := hI
    have hAb := (hsub hAc).2
    have hBb := (hsub hBc).2
    have hnq : (38 * (τ : ℚ) + 18) ≤ n := by exact_mod_cast hn
    have hτq : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
    have hκ0 : (0 : ℚ) ≤ (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 := by linarith
    have hκ : (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 + (((RankR.ctxR T).τ + 1 : ℕ) : ℚ) ≤
        (n : ℚ) - ((13 * τ + 6 : ℕ) : ℚ) := by
      rw [RankR.ctxR_τ]; push_cast; linarith
    have hdq : ((2 * τ + d : ℕ) : ℚ) ≤ (n : ℚ) - ((13 * τ + 6 : ℕ) : ℚ) := by
      have : 2 * τ + d + (13 * τ + 6) ≤ n := by omega
      have h' : ((2 * τ + d + (13 * τ + 6) : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast this
      push_cast at h' ⊢; linarith
    refine neartop_card hC (θ := 5 * τ + 3) hXe (hL.trans hA''A).isInfix (hR.trans hB''B).isInfix hAb hBb hκ0 hκ
      ?_ s' ?_
    · intro c w a ho ha hf hbig h1 h2
      have hin := occ_inside hXe ho h1 h2
      rcases hbr with ⟨-, -, hME, -⟩ | ⟨-, r, r', x', y', a', -, -, -, -, -, -, -, -, hsh, -⟩
      · obtain ⟨a1, ha1, hf1, hθa1⟩ := ho.root
        have hal := (hC.root_primitive a1 ha1).length_pos
        have hle : (τ + 1) * a1.length ≤ w.length := by
          have : (τ + 1) * a1.length ≤ (5 * τ + 3) * a1.length :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        exact E_noPow T hk (by omega) hC hFree ha1
          (by rw [← hME]; exact (pow_infix_of_frac hal hf1 hle).trans hin)
      · have hs1 := hsh a ha w hin hf
        have h3 : ((w.length : ℕ) : ℚ) < (((2 * τ + d) * a.length : ℕ) : ℚ) := by
          exact_mod_cast hs1
        have hap : (0 : ℚ) ≤ a.length := Nat.cast_nonneg _
        have hm := mul_le_mul_of_nonneg_right hdq hap
        push_cast at h3 hbig hm
        linarith
    · intro x hx
      obtain ⟨w, r, ho, hr', hf, hlt⟩ := hs' x hx
      refine ⟨w, r, ho, hr', hf, ?_⟩
      have h3 : ((n * r.length : ℕ) : ℚ) < ((w.length + (13 * τ + 6) * r.length : ℕ) : ℚ) := by
        exact_mod_cast hlt
      push_cast at h3 ⊢
      linarith
  refine ⟨eA, eB, hZA, hZB, ?_⟩
  obtain ⟨hp, hend, hocc⟩ := hF
  intro s₀ t₀ hst ht hsA htB
  have e := P719.decomp (cZ T (RankR.tieCR T) dec A'' E B'') A'' B''
  have hm : P719.dM (cZ T (RankR.tieCR T) dec A'' E B'') A'' B'' =
      P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' := rfl
  rw [hm, hw] at e
  have e' : cZ T (RankR.tieCR T) dec A'' E B'' =
      (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁) ++
        (List.replicate N V).flatten ++
        (R₁ ++ P719.dQ (cZ T (RankR.tieCR T) dec A'' E B'') A'' B'') := by
    conv_lhs => rw [e]
    simp only [List.append_assoc]
  have hCe : RankR.canRw T (RankR.tieCR T) X =
      (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁) ++
        (List.replicate N V).flatten ++
        (R₁ ++ P719.dQ (cZ T (RankR.tieCR T) dec A'' E B'') A'' B'') := hcZ.symm.trans e'
  have hoff : off T (RankR.tieCR T) dec A'' E B'' =
      (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'').length := rfl
  have hPl : (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁).length =
      off T (RankR.tieCR T) dec A'' E B'' + L₁.length := by
    rw [List.length_append, hoff]
  have mt : t₀ * V.length ≤ (M - 1) * V.length := Nat.mul_le_mul_right _ (by omega)
  have hVl : 0 < V.length := hV.1.length_pos
  have hocc' : ∀ i, s₀ ≤ i → i ≤ t₀ → OccAt (RankR.ctxR T) (5 * τ + 3)
      (RankR.canRw T (RankR.tieCR T) X) (p + i * V.length) u :=
    fun i _ h2 => by rw [← hcZ]; exact hocc i (by omega)
  have htB' : p + t₀ * V.length + u.length < (RankR.canRw T (RankR.tieCR T) X).length - eB := by
    rw [← hcZ]; omega
  by_cases hbig : ∃ c w ρ, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w ∧
      p + s₀ * V.length ≤ c ∧ c + w.length ≤ p + t₀ * V.length + u.length ∧
      ρ ∈ (RankR.ctxR T).Root ∧ FracPower ρ w ∧ (9 * τ + 5) * ρ.length ≤ w.length
  ·
    have := span_big T hτ hn hX hAD hS hTP HTT (eA := eA)
      (f := (RankR.canRw T (RankR.tieCR T) X).length - eB) (KQ := 7) hQ hCe hVl
      (by rw [hPl]; omega) (by rw [hPl]; omega) hst hocc' hsA htB' hbig
    omega
  push Not at hbig
  by_cases hex : ∃ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w ∧
      p + s₀ * V.length ≤ c ∧ c + w.length ≤ p + t₀ * V.length + u.length ∧
      c % V.length ≠ p % V.length
  ·
    obtain ⟨c, w, hc, hc1, hc2, hcm⟩ := hex
    have := nonshift_small T hτ hn hX hAD hS HTT (eA := eA)
      (f := (RankR.canRw T (RankR.tieCR T) X).length - eB) (KQ := 7) hQ hNT hCe hVl
      (by rw [hPl]; omega) (by rw [hPl]; omega) hst hocc' hsA htB' hbig hc hc1 hc2 hcm
    omega
  ·
    push Not at hex
    by_cases h3 : s₀ + 3 ≤ t₀
    · have := allshift_count6 T hτ hn hX hAD hS HTT (eA := eA)
        (f := (RankR.canRw T (RankR.tieCR T) X).length - eB) (KQ := 7) hQ hCe hVl
        (by rw [hPl]; omega) (by rw [hPl]; omega) h3
        (fun c w hc h1 h2 => win_short T (by omega) (by omega) (by omega) hV h78 hCe hc h1 h2)
        hocc' hex hsA htB' hNT
        (fun j hj hle s' hs' => by have := hQ6 j hj hle s' hs'; omega)
      omega
    · omega

theorem zoneCountL_holds11 (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) :
    L718.ZoneCountL T dec (11 * τ + 6) 11 :=
  zoneCountL11At T dec hk hT hodd hτ hn le_rfl (by omega)

end Holds11

section Top

theorem burnside_infinite_n38_11 {m n τ : ℕ} (hm : 2 ≤ m) (hτ : 24 ≤ τ) (hodd : n % 2 = 1)
    (hn : 38 * τ + 18 ≤ n) : Infinite (Burnside m n) :=
  N38.infinite_of_zonesL_n38 hm hτ (b' := 11) (by omega) hodd (11 * τ + 6) (by omega) (by omega)
    hn (fun k T hT _ =>
      zoneCountL_holds11 T (T.dec (k + 1)) (by omega) hT hodd (by omega) hn)

end Top

end Flank

end BurnsideOdd
