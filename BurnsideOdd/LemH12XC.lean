import BurnsideOdd.LemH12XA
import BurnsideOdd.Cnt15F

namespace BurnsideOdd.LemH12X

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls Shifts12

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

set_option maxHeartbeats 3200000 in
theorem no_family (hn1 : 1 ≤ n) (hτ : 12 ≤ τ) (hτn : τ ≤ n) (hn : 36 * τ + 16 ≤ n)
    (HF : LemmaF T) {W Pre Y Post w : Wd m} {eA eB p M b₂ : ℕ} (hb : b₂ + 9 ≤ τ)
    (hW : W = Pre ++ GapMid.pw Y τ ++ Post) (hY : Primitive Y) (hYR : Y ∉ (RankR.ctxR T).Root)
    (hscan : W ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1))
    (h2u : w.length < 2 * Y.length) (hM1 : 1 ≤ M) (hqp : Pre.length < p)
    (hpv : p ≤ Pre.length + Y.length)
    (hend : p + (M - 1) * Y.length + w.length < Pre.length + τ * Y.length)
    (hex : Pre.length + τ * Y.length ≤ p + M * Y.length + w.length)
    (hocc : ∀ j, j < M → OccAt (RankR.ctxR T) (5 * τ + 3) W (p+j*Y.length) w)
    (hall : ∀ c w', OccAt (RankR.ctxR T) (5 * τ + 3) W c w' → Pre.length < c →
      c+w'.length < Pre.length+τ*Y.length → c%Y.length = p%Y.length)
    (hZA : p ≤ eA → ZoneSide T W Pre.length eA)
    (hZB : W.length - (p + (M - 1) * Y.length + w.length) ≤ eB →
      ZoneSide T (winv (RankR.ctxR T).inv W) (W.length - (Pre.length + τ * Y.length)) eB)
    (hcnt : ∀ s t, s ≤ t → t < M → eA < p + s * Y.length →
      eB < W.length - (p + t * Y.length + w.length) → t - s < 6)
    (hcnt2 : p ≤ eA → W.length - (p + (M - 1) * Y.length + w.length) ≤ eB →
      ∀ s t, s ≤ t → t + 1 < M → eA < p + s * Y.length →
        eB < W.length - (p + t * Y.length + w.length) → t - s < b₂) : False := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T hn1 (by omega) hτn).1
  have hYl := hY.length_pos
  have o0 := hocc 0 hM1
  rw [Nat.zero_mul, Nat.add_zero] at o0
  obtain ⟨a, ha, hfa, hθa⟩ := o0.root
  have hA := (hC.root_primitive a ha).length_pos
  have hMlo : τ ≤ M + 2 := strict_count hYl hM1 hpv h2u hex
  have hMhi : M ≤ τ := strict_count_le hYl hM1 hqp hend
  have hm3 : 3 * Y.length ≤ (M - 1) * Y.length := Nat.mul_le_mul_right _ (by omega)
  have eMv : M * Y.length = (M - 1) * Y.length + Y.length := by
    conv_lhs => rw [show M = (M - 1) + 1 by omega]
    ring
  have o1 := hocc 1 (by omega)
  rw [Nat.one_mul] at o1
  have hWl : W.length = Pre.length + τ * Y.length + Post.length := by
    rw [hW]; simp only [List.length_append, length_pw]
  obtain ⟨zL, hzL4, hzL, hzLF⟩ := zone_pack T hn1 (by omega) hτn hn hW hY hYR hscan hM1 hqp hpv
    hend hocc h2u ha hfa (e := eA)
    (fun h _ => hZA (by omega))
  have hW' := mirror_window T hW
  have hYil : (winv (RankR.ctxR T).inv Y).length = Y.length := winv_length _ _
  have hPostl : (winv (RankR.ctxR T).inv Post).length = Post.length := winv_length _ _
  have hul : (winv (RankR.ctxR T).inv w).length = w.length := winv_length _ _
  have hal : (winv (RankR.ctxR T).inv a).length = a.length := winv_length _ _
  obtain ⟨p', hp'⟩ : ∃ p', p' = W.length - (p + (M - 1) * Y.length + w.length) := ⟨_, rfl⟩
  have hocc' : ∀ s, s < M → OccAt (RankR.ctxR T) (5 * τ + 3) (winv (RankR.ctxR T).inv W)
      (p' + s * (winv (RankR.ctxR T).inv Y).length) (winv (RankR.ctxR T).inv w) := by
    intro s hs
    have h1' := occAt_winv T hC (hocc (M - 1 - s) (by omega))
    have hsplit : (M - 1) * Y.length = (M - 1 - s) * Y.length + s * Y.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    rw [hYil]
    have : p' + s * Y.length = W.length - (p + (M - 1 - s) * Y.length) - w.length := by omega
    rw [this]; exact h1'
  obtain ⟨zR, hzR4, hzR, hzRF⟩ := zone_pack T hn1 (by omega) hτn hn hW'
    (primitive_winv hC.inv_inv hY) (notRoot_winv T hC hYR)
    (GapMid.scan_winv_ctxR T hn1 (by omega) hτn hscan) hM1
    (by rw [hPostl]; omega) (by rw [hPostl, hYil]; omega) (by rw [hPostl, hYil, hul]; omega)
    hocc' (by rw [hul, hYil]; exact h2u) (hC.root_inv a ha) (fracPower_winv _ hfa) (e := eB)
    (fun h _ => by
      rw [hYil] at h
      have hz := hZB (by omega)
      rw [show W.length - (Pre.length + τ * Y.length) =
        (winv (RankR.ctxR T).inv Post).length by rw [hPostl]; omega] at hz
      exact hz)
  rw [hYil] at hzR
  have hA1 : ∀ z, z < M → (∀ s, s < M → p + s * Y.length ≤ eA → s < zL) → zL ≤ z →
      eA < p + z * Y.length := by
    intro z hz _ hzz
    by_contra hle
    push Not at hle
    have := hzL z hz hle
    omega
  have hB1 : ∀ z, z < M → zR ≤ z →
      eB < W.length - (p + (M - 1 - z) * Y.length + w.length) := by
    intro z hz hzz
    by_contra hle
    push Not at hle
    have hsplit : (M - 1) * Y.length = (M - 1 - z) * Y.length + z * Y.length := by
      rw [← Nat.add_mul]; congr 1; omega
    have := hzR z hz (by omega)
    omega
  have claim : M ≤ 6 + zL ∨ M ≤ 6 + zR ∨ M ≤ b₂ + zL + zR := by
    by_cases hA : p ≤ eA
    · by_cases hB : W.length - (p + (M - 1) * Y.length + w.length) ≤ eB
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
  obtain ⟨hAll, hword⟩ := allSh_of_mod T hC hW hYl hqp hpv hex o0 hall
  have hAll' : AllSh T (winv (RankR.ctxR T).inv W) (winv (RankR.ctxR T).inv Post).length τ
      (winv (RankR.ctxR T).inv Y).length p' M := by
    intro c' w' hc' g1 g2
    rw [hPostl] at g1
    rw [hPostl, hYil] at g2
    have hmo := mirror_occ T hC hc'
    have hend' := hc'.end_le
    rw [winv_length] at hend'
    have hwl : (winv (RankR.ctxR T).inv w').length = w'.length := winv_length _ _
    obtain ⟨j, hj, hcj⟩ := hAll _ _ hmo (by omega) (by rw [hwl]; omega)
    have hwu := hword _ _ hmo (by omega) (by rw [hwl]; omega)
    have hlen : w'.length = w.length := by rw [← hwl, hwu]
    have hsplit : (M - 1) * Y.length = j * Y.length + (M - 1 - j) * Y.length := by
      rw [← Nat.add_mul]; congr 1; omega
    refine ⟨M - 1 - j, by omega, ?_⟩
    rw [hYil]; omega
  have hov : w.length < Y.length + a.length := span_overhang T hC hYl o0 o1 ha hfa
  have h8 : (8 * τ + 4) * a.length = 8 * (τ * a.length) + 4 * a.length := by ring
  have h4 : (4 * τ + 1) * a.length = 4 * (τ * a.length) + a.length := by ring
  have hFL : zL = 4 → (8 * τ + 4) * a.length < w.length ∧
      p - Pre.length < (Y.length - w.length) + (4 * τ + 1) * a.length :=
    fun hz => (hzLF hz).2.2 HF hAll
  have hFR : zR = 4 → (8 * τ + 4) * a.length < w.length ∧
      p' - Post.length < (Y.length - w.length) + (4 * τ + 1) * a.length := by
    intro hz
    have := (hzRF hz).2.2 HF hAll'
    rwa [hPostl, hYil, hul, hal] at this
  rcases (show M + 2 = τ ∨ M + 1 = τ ∨ M = τ by omega) with hj | hj | hj
  · have eN := split_N (v := Y.length) hM1 hj
    have hsp : Y.length ≤ w.length := by
      by_contra hs
      push Not at hs
      have := strict_count_short hYl hM1 hpv hs hex
      omega
    have hz : zL = 4 ∨ zR = 4 := by omega
    rcases hz with hz | hz
    · obtain ⟨f1, f2⟩ := hFL hz
      omega
    · obtain ⟨f1, f2⟩ := hFR hz
      omega
  · have eN := split_N (v := Y.length) hM1 hj
    have hzz : zL = 4 ∧ zR = 4 := by omega
    obtain ⟨f1, f2⟩ := hFL hzz.1
    obtain ⟨-, f3⟩ := hFR hzz.2
    omega
  · omega

end BurnsideOdd.LemH12X
