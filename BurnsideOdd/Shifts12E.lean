import BurnsideOdd.Cnt15D
import BurnsideOdd.CntLarge
import BurnsideOdd.LayLargeT
import BurnsideOdd.Shifts12

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sh15

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp Cnt11 Flank CntBaseF Cnt8 Seam3 Sh719 RunCls
open Cnt6 Cnt3 CntMid Cnt15

section NTX

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def ZoneCountAll (d b b₂ : ℕ) : Prop :=
  ∀ A B A'' E B'' : Wd m, Inst T (RankR.tieCR T) dec A B A'' E B'' →
    ∀ V : Wd m, NonRoot T V → ∀ (N : ℕ) (L₁ R₁ : Wd m),
      P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L₁ ++ GapMid.pw V N ++ R₁ →
      ∀ X L₀ Mm R₀ : Wd m, X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - d) →
      AnchorD T d A'' E B'' X L₀ Mm R₀ → (RankR.ctxR T).WordHyp (5 * τ + 3) X →
      R78 (RankR.ctxR T) V →
      cZ T (RankR.tieCR T) dec A'' E B'' = RankR.canRw T (RankR.tieCR T) X →
      LongIn T (cZ T (RankR.tieCR T) dec A'' E B'')
        (off T (RankR.tieCR T) dec A'' E B'' + L₁.length)
        (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length) →
      ∀ (p M : ℕ) (u : Wd m), 1 ≤ M →
        Fam T (cZ T (RankR.tieCR T) dec A'' E B'') (off T (RankR.tieCR T) dec A'' E B'' + L₁.length)
          (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length) V.length p M u →
        (∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (cZ T (RankR.tieCR T) dec A'' E B'') c w →
          off T (RankR.tieCR T) dec A'' E B'' + L₁.length < c →
          c + w.length < off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length →
          c % V.length = p % V.length) →
        ∃ eA eB : ℕ,
          (p ≤ eA → ZoneSide T (cZ T (RankR.tieCR T) dec A'' E B'')
            (off T (RankR.tieCR T) dec A'' E B'' + L₁.length) eA) ∧
          ((cZ T (RankR.tieCR T) dec A'' E B'').length - (p + (M - 1) * V.length + u.length) ≤ eB →
            ZoneSide T (winv (RankR.ctxR T).inv (cZ T (RankR.tieCR T) dec A'' E B''))
              ((cZ T (RankR.tieCR T) dec A'' E B'').length -
                (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length)) eB) ∧
          (∀ s t, s ≤ t → t < M → eA < p + s * V.length →
            eB < (cZ T (RankR.tieCR T) dec A'' E B'').length - (p + t * V.length + u.length) →
            t - s < b) ∧
          (p ≤ eA →
            (cZ T (RankR.tieCR T) dec A'' E B'').length - (p + (M - 1) * V.length + u.length) ≤ eB →
            ∀ s t, s ≤ t → t + 1 < M → eA < p + s * V.length →
              eB < (cZ T (RankR.tieCR T) dec A'' E B'').length - (p + t * V.length + u.length) →
              t - s < b₂)

end NTX

end BurnsideOdd.Sh15

namespace BurnsideOdd.Shifts12

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls

section Fam

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

set_option maxHeartbeats 1600000 in
theorem fam_bound (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) (hn : 36 * τ + 16 ≤ n)
    {W Pre Y Post u : Wd m} {N p M eA eB b₂ : ℕ}
    (hW : W = Pre ++ GapMid.pw Y N ++ Post) (hY : Primitive Y) (hYR : Y ∉ (RankR.ctxR T).Root)
    (hM1 : 1 ≤ M) (hqp : Pre.length < p)
    (hend : p + (M - 1) * Y.length + u.length < Pre.length + N * Y.length)
    (hex : Pre.length + N * Y.length ≤ p + M * Y.length + u.length)
    (hocc : ∀ s, s < M → OccAt (RankR.ctxR T) (5 * τ + 3) W (p + s * Y.length) u)
    (hZA : p ≤ eA → ZoneSide T W Pre.length eA)
    (hZB : W.length - (p + (M - 1) * Y.length + u.length) ≤ eB →
      ZoneSide T (winv (RankR.ctxR T).inv W) (W.length - (Pre.length + N * Y.length)) eB)
    (hcnt : ∀ s t, s ≤ t → t < M → eA < p + s * Y.length →
      eB < W.length - (p + t * Y.length + u.length) → t - s < 6)
    (hcnt2 : p ≤ eA → W.length - (p + (M - 1) * Y.length + u.length) ≤ eB →
      ∀ s t, s ≤ t → t + 1 < M → eA < p + s * Y.length →
        eB < W.length - (p + t * Y.length + u.length) → t - s < b₂) :
    M ≤ max 10 (b₂ + 8) ∧
    (∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) W c w → Pre.length < c →
      c + w.length < Pre.length + N * Y.length → w.length < 2 * Y.length →
      c % Y.length ≠ p % Y.length → M ≤ max 9 (b₂ + 6)) := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T hn1 hτ hτn).1
  have hYl := hY.length_pos
  have hWl : W.length = Pre.length + N * Y.length + Post.length := by
    rw [hW]; simp only [List.length_append, length_pw]
  have eMv : M * Y.length = (M - 1) * Y.length + Y.length := by
    conv_lhs => rw [show M = (M - 1) + 1 by omega]
    ring
  obtain ⟨zL, hzL4, hzL, hzLF⟩ := zone_side T hn1 hτ hτn hn hW hY hYR hM1 hqp hend hocc
    (e := eA) (fun h _ => hZA (by omega))
  replace hzLF : zL = 4 → ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) W c w →
      ¬ (p < c ∧ c < p + Y.length) := fun h => (hzLF h).2.2.1
  have hW' := mirror_window T hW
  have hYil : (winv (RankR.ctxR T).inv Y).length = Y.length := winv_length _ _
  have hPostl : (winv (RankR.ctxR T).inv Post).length = Post.length := winv_length _ _
  have hul : (winv (RankR.ctxR T).inv u).length = u.length := winv_length _ _
  obtain ⟨p', hp'⟩ : ∃ p', p' = W.length - (p + (M - 1) * Y.length + u.length) := ⟨_, rfl⟩
  have hocc' : ∀ s, s < M → OccAt (RankR.ctxR T) (5 * τ + 3) (winv (RankR.ctxR T).inv W)
      (p' + s * (winv (RankR.ctxR T).inv Y).length) (winv (RankR.ctxR T).inv u) := by
    intro s hs
    have h1' := occAt_winv T hC (hocc (M - 1 - s) (by omega))
    have hsplit : (M - 1) * Y.length = (M - 1 - s) * Y.length + s * Y.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    rw [hYil]
    have : p' + s * Y.length = W.length - (p + (M - 1 - s) * Y.length) - u.length := by omega
    rw [this]; exact h1'
  obtain ⟨zR, hzR4, hzR, hzRF⟩ := zone_side T hn1 hτ hτn hn hW'
    (primitive_winv hC.inv_inv hY) (notRoot_winv T hC hYR) hM1
    (by rw [hPostl]; omega) (by rw [hPostl, hYil, hul]; omega) hocc' (e := eB)
    (fun h _ => by
      rw [hYil] at h
      have hz := hZB (by omega)
      rw [show W.length - (Pre.length + N * Y.length) =
        (winv (RankR.ctxR T).inv Post).length by rw [hPostl]; omega] at hz
      exact hz)
  replace hzRF : zR = 4 → ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (winv (RankR.ctxR T).inv W) c w →
      ¬ (p' < c ∧ c < p' + (winv (RankR.ctxR T).inv Y).length) := fun h => (hzRF h).2.2.1
  rw [hYil] at hzR
  have hA1 : ∀ z, z < M → (∀ s, s < M → p + s * Y.length ≤ eA → s < zL) → zL ≤ z →
      eA < p + z * Y.length := by
    intro z hz _ hzz
    by_contra hle
    push Not at hle
    have := hzL z hz hle
    omega
  have hB1 : ∀ z, z < M → zR ≤ z →
      eB < W.length - (p + (M - 1 - z) * Y.length + u.length) := by
    intro z hz hzz
    by_contra hle
    push Not at hle
    have hsplit : (M - 1) * Y.length = (M - 1 - z) * Y.length + z * Y.length := by
      rw [← Nat.add_mul]; congr 1; omega
    have := hzR z hz (by omega)
    omega
  have claim : M ≤ 6 + zL ∨ M ≤ 6 + zR ∨ M ≤ b₂ + zL + zR := by
    by_cases hA : p ≤ eA
    · by_cases hB : W.length - (p + (M - 1) * Y.length + u.length) ≤ eB
      · right; right
        have hzL1 : 0 < zL := hzL 0 hM1 (by rw [Nat.zero_mul, Nat.add_zero]; exact hA)
        have hzR1 : 0 < zR := hzR 0 hM1 (by rw [Nat.zero_mul, Nat.add_zero, hp']; exact hB)
        by_contra hc
        push Not at hc
        have := hcnt2 hA hB zL (M - 1 - zR) (by omega) (by omega) (hA1 zL (by omega) hzL le_rfl)
          (hB1 zR (by omega) le_rfl)
        omega
      · left
        by_contra hc
        push Not at hc
        have := hcnt zL (M - 1) (by omega) (by omega) (hA1 zL (by omega) hzL le_rfl) (by omega)
        omega
    · right; left
      by_contra hc
      push Not at hc
      have := hcnt 0 (M - 1 - zR) (Nat.zero_le _) (by omega)
        (by rw [Nat.zero_mul, Nat.add_zero]; omega) (hB1 zR (by omega) le_rfl)
      omega
  refine ⟨?_, fun c0 w0 hc0 g1 g2 hw0 hne => ?_⟩
  · rcases claim with h | h | h
    · exact le_trans (by omega : M ≤ 10) (le_max_left _ _)
    · exact le_trans (by omega : M ≤ 10) (le_max_left _ _)
    · exact le_trans (by omega : M ≤ b₂ + 8) (le_max_right _ _)
  · by_cases hMBase : M ≤ 9
    · exact le_trans hMBase (le_max_left _ _)
    have hm3 : 3 * Y.length ≤ (M - 1) * Y.length := Nat.mul_le_mul_right _ (by omega)
    have hzL3 : zL ≤ 3 := by
      by_contra h
      have hnb := hzLF (by omega)
      obtain ⟨c', hc', l1, l2⟩ :=
        between_of_nonshift T hW hYl hc0 g1 g2 hw0 hqp (by omega) hne
      exact hnb c' w0 hc' ⟨l1, l2⟩
    have hzR3 : zR ≤ 3 := by
      by_contra h
      have hnb := hzRF (by omega)
      have hm0 := occAt_winv T hC hc0
      have hw0l : (winv (RankR.ctxR T).inv w0).length = w0.length := winv_length _ _
      have hc0e := hc0.end_le
      have hne' : (W.length - c0 - w0.length) % (winv (RankR.ctxR T).inv Y).length ≠
          p' % (winv (RankR.ctxR T).inv Y).length := by
        intro hmod
        rw [hYil] at hmod
        have hle : p' ≤ W.length - c0 - w0.length := by
          by_contra hlt
          push Not at hlt
          have h3 : Nat.ModEq Y.length (W.length - c0 - w0.length) p' := hmod
          have hd := (Nat.modEq_iff_dvd' hlt.le).mp h3
          have := Nat.le_of_dvd (by omega) hd
          omega
        have hsh : OccAt (RankR.ctxR T) (5 * τ + 3) (winv (RankR.ctxR T).inv W) p'
            (winv (RankR.ctxR T).inv w0) :=
          OccAt.shift hW' hm0 (by rw [hPostl]; omega) (by rw [hPostl, hYil, hw0l]; omega)
            (by rw [hPostl]; omega) (by rw [hPostl, hYil, hw0l]; omega)
            (by rw [hYil]; exact hmod.symm)
        have ho'0 := hocc' 0 hM1
        rw [Nat.zero_mul, Nat.add_zero] at ho'0
        have hww := congrArg List.length (OccAt.unique hsh ho'0)
        rw [hw0l, hul] at hww
        have hsum : c0 + (W.length - c0 - w0.length) = p + p' + (M - 1) * Y.length := by omega
        have hm1 : Nat.ModEq Y.length (c0 + (W.length - c0 - w0.length)) (p + p') := by
          show (c0 + (W.length - c0 - w0.length)) % Y.length = (p + p') % Y.length
          rw [hsum, Nat.add_mul_mod_self_right]
        exact hne (Nat.ModEq.add_right_cancel hmod hm1)
      obtain ⟨c', hc', l1, l2⟩ := between_of_nonshift T hW' (by rw [hYil]; exact hYl) hm0
        (by rw [hPostl]; omega) (by rw [hPostl, hYil, hw0l]; omega)
        (by rw [hw0l, hYil]; exact hw0) (show (winv (RankR.ctxR T).inv Post).length < p' by
          rw [hPostl]; omega) (by rw [hPostl, hYil]; omega) hne'
      exact hnb c' _ hc' ⟨l1, l2⟩
    rcases claim with h | h | h
    · exact le_trans (by omega : M ≤ 9) (le_max_left _ _)
    · exact le_trans (by omega : M ≤ 9) (le_max_left _ _)
    · exact le_trans (by omega : M ≤ b₂ + 6) (le_max_right _ _)

end Fam

section Tower15

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 1600000 in
theorem win_alt (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1) (hτ : 6 ≤ τ)
    (hn : 36 * τ + 17 ≤ n) {A B A'' E B'' V L₁ R₁ : Wd m}
    (hI : Inst T (RankR.tieCR T) dec A B A'' E B'') (hV : NonRoot T V)
    (h78 : R78 (RankR.ctxR T) V)
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' =
      L₁ ++ GapMid.pw V τ ++ R₁)
    (hl : LongIn T (cZ T (RankR.tieCR T) dec A'' E B'')
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length)
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + τ * V.length)) :
    ∃ p M : ℕ, τ ≤ M + 2 ∧
      (∃ u, OccAt (RankR.ctxR T) (5 * τ + 3) (cZ T (RankR.tieCR T) dec A'' E B'') p u ∧
        off T (RankR.tieCR T) dec A'' E B'' + L₁.length < p ∧
        p + u.length < off T (RankR.tieCR T) dec A'' E B'' + L₁.length + τ * V.length) ∧
      (∀ b₂, Cnt3.ZoneCountNTX T dec (11 * τ + 6) 6 b₂ → M ≤ max 10 (b₂ + 8) ∧
        ((∃ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (cZ T (RankR.tieCR T) dec A'' E B'') c w ∧
            off T (RankR.tieCR T) dec A'' E B'' + L₁.length < c ∧
            c + w.length < off T (RankR.tieCR T) dec A'' E B'' + L₁.length + τ * V.length ∧
            c % V.length ≠ p % V.length) →
          τ ≤ M + 1 ∧ M ≤ max 9 (b₂ + 6))) ∧
      (∀ b₂, Sh15.ZoneCountAll T dec (11 * τ + 6) 6 b₂ →
        (∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (cZ T (RankR.tieCR T) dec A'' E B'') c w →
          off T (RankR.tieCR T) dec A'' E B'' + L₁.length < c →
          c + w.length < off T (RankR.tieCR T) dec A'' E B'' + L₁.length + τ * V.length →
          c % V.length = p % V.length) → M ≤ max 10 (b₂ + 8)) := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨Pre, Post, eC, hPrel⟩ := window_split T dec hw
  have hVl := hV.1.length_pos
  have hVR : V ∉ (RankR.ctxR T).Root := fun h => hV.2.2.2 ((RankR.mem_root T).1 h)
  obtain ⟨X, L₀, Mm, R₀, hI', hV', h78', hw', hX, hanc, hWX, hcZ, hl'⟩ :=
    Sh719.longWin_of T dec hT hodd (by omega) hn (d := 11 * τ + 6) (by omega) (by omega) hI hV h78 hw hl
  obtain ⟨L, u, R, a, hCe, hmax, ha, hfrac, hmeas, h1, h2⟩ := hl
  have ho : OccAt (RankR.ctxR T) (5 * τ + 3) (cZ T (RankR.tieCR T) dec A'' E B'') L.length u :=
    ⟨L, R, ⟨hCe, hmax, a, ha, hfrac, hmeas⟩, rfl⟩
  rw [← hPrel] at h1 h2
  obtain ⟨p, M, hqp, hpv, -, -, hM1, hend, hex, hocc⟩ := family_exact T eC hVl ho h1 h2
  have h2v : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (cZ T (RankR.tieCR T) dec A'' E B'') c w →
      Pre.length < c → c + w.length < Pre.length + τ * V.length → w.length < 2 * V.length :=
    fun c w hc g1 g2 => Cnt11.win_short T (by omega) (by omega) (by omega) hV h78 eC hc g1 g2
  have o0 := hocc 0 hM1
  rw [Nat.zero_mul, Nat.add_zero] at o0
  have h2u : u.length < 2 * V.length :=
    h2v p u o0 hqp (by have := Nat.zero_le ((M - 1) * V.length); omega)
  have hMlo : τ ≤ M + 2 := strict_count hVl hM1 hpv h2u hex
  have hF : Fam T (cZ T (RankR.tieCR T) dec A'' E B'')
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length)
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + τ * V.length) V.length p M u :=
    ⟨by rw [← hPrel]; exact hqp, by rw [← hPrel]; exact hend, hocc⟩
  have hpu : p + u.length < Pre.length + τ * V.length := by
    have := Nat.zero_le ((M - 1) * V.length)
    omega
  refine ⟨p, M, hMlo, ⟨u, o0, by rw [← hPrel]; exact hqp, by rw [← hPrel]; exact hpu⟩,
    fun b₂ Z => ?_, fun b₂ Z hall => ?_⟩
  · obtain ⟨eA, eB, hZA, hZB, hcnt, hcnt2⟩ :=
      Z A B A'' E B'' hI' V hV' τ L₁ R₁ hw' X L₀ Mm R₀ hX hanc hWX h78' hcZ hl' p M u hM1 hF
    rw [← hPrel] at hZA hZB
    obtain ⟨hb1, hb2⟩ := fam_bound T (by omega) (by omega) (by omega) (by omega) eC hV.1 hVR hM1
      hqp hend hex hocc hZA hZB hcnt hcnt2
    refine ⟨hb1, ?_⟩
    rintro ⟨c, w, hc, g1, g2, hne⟩
    rw [← hPrel] at g1 g2
    have hw0 := h2v c w hc g1 g2
    have hm3 : 3 * V.length ≤ (M - 1) * V.length := Nat.mul_le_mul_right _ (by omega)
    have o1 := hocc 1 (by omega)
    rw [Nat.one_mul] at o1
    have hshort : u.length < V.length := by
      by_contra hs
      push Not at hs
      exact hne (span_all T hC (by omega) eC hVl hqp (by omega) o0 o1 hs h2v c w hc g1 g2)
    exact ⟨strict_count_short hVl hM1 hpv hshort hex, hb2 c w hc g1 g2 hw0 hne⟩
  · obtain ⟨eA, eB, hZA, hZB, hcnt, hcnt2⟩ :=
      Z A B A'' E B'' hI' V hV' τ L₁ R₁ hw' X L₀ Mm R₀ hX hanc hWX h78' hcZ hl' p M u hM1 hF hall
    rw [← hPrel] at hZA hZB
    exact (fam_bound T (by omega) (by omega) (by omega) (by omega) eC hV.1 hVR hM1
      hqp hend hex hocc hZA hZB hcnt hcnt2).1

theorem all_congruent_of (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 11 ≤ τ) (hn : 36 * τ + 17 ≤ n) {b₂ : ℕ}
    (Z : Cnt3.ZoneCountNTX T dec (11 * τ + 6) 6 b₂) (hb : b₂ + 8 ≤ τ)
    {A B A'' E B'' V L₁ R₁ : Wd m}
    (hI : Inst T (RankR.tieCR T) dec A B A'' E B'') (hV : NonRoot T V)
    (h78 : R78 (RankR.ctxR T) V)
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' =
      L₁ ++ GapMid.pw V τ ++ R₁)
    {c c' : ℕ} {w w' : Wd m}
    (hc : OccAt (RankR.ctxR T) (5 * τ + 3) (cZ T (RankR.tieCR T) dec A'' E B'') c w)
    (g1 : off T (RankR.tieCR T) dec A'' E B'' + L₁.length < c)
    (g2 : c + w.length < off T (RankR.tieCR T) dec A'' E B'' + L₁.length + τ * V.length)
    (hc' : OccAt (RankR.ctxR T) (5 * τ + 3) (cZ T (RankR.tieCR T) dec A'' E B'') c' w')
    (g1' : off T (RankR.tieCR T) dec A'' E B'' + L₁.length < c')
    (g2' : c' + w'.length < off T (RankR.tieCR T) dec A'' E B'' + L₁.length + τ * V.length) :
    c % V.length = c' % V.length := by
  have hl : LongIn T (cZ T (RankR.tieCR T) dec A'' E B'')
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length)
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + τ * V.length) := by
    obtain ⟨P, S, ⟨hA, hmax, a, ha, hf, hm⟩, hP⟩ := hc
    exact ⟨P, w, S, a, hA, hmax, ha, hf, hm, by omega, by omega⟩
  obtain ⟨p, M, hMlo, -, hZ, -⟩ := win_alt T dec hT hodd (by omega) hn hI hV h78 hw hl
  obtain ⟨-, hns⟩ := hZ b₂ Z
  have key : ∀ x wx, OccAt (RankR.ctxR T) (5 * τ + 3) (cZ T (RankR.tieCR T) dec A'' E B'') x wx →
      off T (RankR.tieCR T) dec A'' E B'' + L₁.length < x →
      x + wx.length < off T (RankR.tieCR T) dec A'' E B'' + L₁.length + τ * V.length →
      x % V.length = p % V.length := by
    intro x wx hx h1 h2
    by_contra hne
    obtain ⟨hM1, hM2⟩ := hns ⟨x, wx, hx, h1, h2, hne⟩
    rcases le_max_iff.mp hM2 with h | h <;> omega
  rw [key c w hc g1 g2, key c' w' hc' g1' g2']

end Tower15

end BurnsideOdd.Shifts12
