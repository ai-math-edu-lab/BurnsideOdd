import BurnsideOdd.Prop520Word

namespace BurnsideOdd

variable {α ι : Type*}

namespace SideSys

variable [DecidableEq ι]

theorem lemma_5_12 {Y : SideSys ι α} (hY : Y.Ax) {n E K : ℕ} (hQ : Y.Quant n E K) {a : ι}
    (ha : a ∈ Y.labels) {z₀ : List α} {B₀ : ℕ} (hz₀ : Y.Side [] a z₀ B₀) :
    (2 * z₀.length + K * B₀ + 4 * (E * B₀) ≤ n * B₀ →
      ∀ (c c' : List ι) (w w' : List α) (Bw Bw' : ℕ), Y.Cfg c → Y.Cfg c' → a ∉ c → a ∈ c' →
        Y.Side c a w Bw → Y.Side c' a w' Bw' → w.length < w'.length) ∧
    (n * B₀ + K * B₀ + 4 * (E * B₀) ≤ 2 * z₀.length →
      ∀ (c c' : List ι) (w w' : List α) (Bw Bw' : ℕ), Y.Cfg c → Y.Cfg c' → a ∉ c → a ∈ c' →
        Y.Side c a w Bw → Y.Side c' a w' Bw' → w'.length < w.length) := by
  have h0 : Y.Cfg ([] : List ι) := cfg_nil Y
  have tU : ∀ (c : List ι) (w : List α) (Bw : ℕ), Y.Cfg c → a ∉ c → Y.Side c a w Bw →
      w.length < z₀.length + 2 * (E * B₀) ∧ z₀.length < w.length + 2 * (E * B₀) := by
    intro c w Bw hc hac hw
    have eB : Bw = B₀ := (hY.root ha hc.1 h0.1 hw hz₀).1
    have t1 := hQ.two ha hc.1 h0.1 hc.2 h0.2
      ⟨fun h => absurd h hac, fun h => absurd h (by simp)⟩ hw hz₀
    have t2 := hQ.two ha h0.1 hc.1 h0.2 hc.2
      ⟨fun h => absurd h (by simp), fun h => absurd h hac⟩ hz₀ hw
    rw [eB] at t1
    exact ⟨t1, t2⟩
  have tV : ∀ (c' : List ι) (w' : List α) (Bw' : ℕ), Y.Cfg c' → a ∈ c' → Y.Side c' a w' Bw' →
      n * B₀ < z₀.length + 2 * (E * B₀) + w'.length + K * B₀ ∧
        w'.length + z₀.length < n * B₀ + K * B₀ + 2 * (E * B₀) := by
    intro c' w' Bw' hc' hac' hw'
    obtain ⟨u, Bu, hu⟩ := hY.exists_side ha (hc'.erase a).1
    obtain ⟨u1, u2⟩ := tU _ u Bu (hc'.erase a) (not_mem_erase_self hc'.1 a) hu
    have eB : Bw' = B₀ := (hY.root ha hc'.1 h0.1 hw' hz₀).1
    obtain ⟨cp1, cp2⟩ := hQ.compl ha hc'.1 hc'.2 hac' hw' hu
    rw [eB] at cp1 cp2
    exact ⟨by omega, by omega⟩
  refine ⟨fun hlow c c' w w' Bw Bw' hc hc' hac hac' hw hw' => ?_,
    fun hhigh c c' w w' Bw Bw' hc hc' hac hac' hw hw' => ?_⟩
  · obtain ⟨u1, -⟩ := tU c w Bw hc hac hw
    obtain ⟨v1, -⟩ := tV c' w' Bw' hc' hac' hw'
    omega
  · obtain ⟨-, u2⟩ := tU c w Bw hc hac hw
    obtain ⟨-, v2⟩ := tV c' w' Bw' hc' hac' hw'
    omega

theorem not_winsV_of_low {Y : SideSys ι α} (hY : Y.Ax) {n E K : ℕ} (hQ : Y.Quant n E K)
    {lam m : ℕ → ℕ} {t : Prop} {a : ι} (ha : a ∈ Y.labels) {z₀ : List α} {B₀ : ℕ}
    (hz₀ : Y.Side [] a z₀ B₀) (hlow : 2 * z₀.length + K * B₀ + 4 * (E * B₀) ≤ n * B₀) :
    ¬ Y.WinsV lam m t a := by
  rintro ⟨NU, NV, hU, hV, hw⟩
  obtain ⟨⟨γu, zu, Bu, hAu, hzu, hNU⟩, -⟩ := hU
  obtain ⟨⟨γv, zv, Bv, hAv, hzv, hNV⟩, -⟩ := hV
  have k := (lemma_5_12 hY hQ ha hz₀).1 hlow γu (a :: γv) zu zv Bu Bv ⟨hAu.1, hAu.2.1⟩
    (SideSys.Cfg.cons (Y := Y) ⟨hAv.1, hAv.2.1⟩ ha hAv.2.2.1) hAu.2.2.1 (by simp) hzu hzv
  rcases hw with h | ⟨h, -⟩ <;> omega

theorem not_mem_canCfg_of_low {Y : SideSys ι α} (hY : Y.Ax) {n E K : ℕ} (hQ : Y.Quant n E K)
    {lam m : ℕ → ℕ} (tie : ι → Bool) {a : ι} {z₀ : List α} {B₀ : ℕ}
    (hz₀ : Y.Side [] a z₀ B₀) (hlow : 2 * z₀.length + K * B₀ + 4 * (E * B₀) ≤ n * B₀) :
    a ∉ Y.canCfg lam m tie := by
  intro hm
  have ha : a ∈ Y.labels := (mem_canCfg.mp hm).1
  have hz' : (Y.shift []).Side [] a z₀ B₀ := ⟨[], List.nodup_nil, by simp, hz₀⟩
  exact not_winsV_of_low (hY.shift (cfg_nil Y)) (hQ.shift hY (cfg_nil Y)) ha hz' hlow
    ((mem_canCfg_iff_winsV ha).mp hm)

end SideSys

section Words

variable {C : RankCtx α} {θ : ℕ} {A : List α}

def RankCtx.RightContext (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (lo hi : ℕ)
    (P u M R : List α) : Prop :=
  C.LongOcc θ (P ++ u ++ (M ++ R)) P u (M ++ R) ∧
  (∃ a ∈ C.Root, FracPower a u ∧ lo * a.length < 2 * u.length ∧ 2 * u.length < hi * a.length) ∧
  ∀ (kind : Bool) (seq σ : List ℕ),
    (TState.ofWord C θ (P ++ u ++ (M ++ R))).Cand C lam m kind seq σ →
    seq[0]? = some P.length →
    (∀ i ∈ seq, ∃ v S', C.LongOcc θ (P ++ u ++ (M ++ R)) ((P ++ u ++ (M ++ R)).take i) v S' ∧
      i + v.length < (P ++ u ++ M).length) ∧
    ∀ R' : List α, C.WordHyp θ (P ++ u ++ (M ++ R')) →
      (TState.ofWord C θ (P ++ u ++ (M ++ R'))).Cand C lam m kind seq σ

end Words

end BurnsideOdd
