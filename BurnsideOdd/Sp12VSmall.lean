import BurnsideOdd.Sp12VFixed

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12V

open RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C Sp12D Sp12X Sp12Y Sp12Z Sp12R L510 Low

variable {m n : ℕ}

def HatMatched (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 12 1) {P u S P' w S' b : Wd m},
    P ++ u ++ S ∈ (ctxR s.val).Can → (ctxR s.val).MaxOcc P u S → b ∈ (ctxR s.val).Root →
    FracPower b u → ((ctxR s.val).τ + 1) * b.length ≤ u.length →
    u.length + (2 * (ctxR s.val).S + (ctxR s.val).τ + 1) * b.length ≤ (ctxR s.val).n * b.length →
    (ctxR s.val).HatOcc P u S P' w S' →
    n * b.length < u.length + w.length + 2 * b.length

theorem smallVerdict_of (hn : 449 ≤ n) (hm : HatMatched m n) : SmallVerdict m n := by
  intro s Y H i v ov small σ cfg z d side label
  classical
  have K := ctxR_std s.val (by decide) (by omega)
  have hs := TState.ofWord_invG K.ax H
  have hnd := TState.ofWord_nodup K.ax H
  have hBd := TState.ofWord_bounded K.ax H
  have hi : i ∈ (TState.ofWord (ctxR s.val) 63 Y).labels := ov.mem_labels K.ax H
  obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀, ho₀⟩ := TState.occ_exists hs hi
  obtain ⟨pz, long⟩ := TState.ofWord_occ K.ax H ho₀
  have hv : v = x₀ ++ k₀ ++ y₀ := OccAt.unique ov ⟨P₀, S₀, long, pz⟩
  obtain ⟨-, hb₀, hfb₀, -⟩ := occAux_data _ _ _ ho₀
  have hsm := small b₀ hb₀ (by rw [hv]; exact hfb₀)
  rw [hv] at hsm
  have hS := ctxR_S s.val
  have hτ := ctxR_τ s.val
  have floor : 256 ≤ thr n 12 label := by unfold thr; split <;> omega
  have ceil : thr n 12 label + 274 ≤ 2 * n := by unfold thr; split <;> omega
  have side' : (TState.ofWord (ctxR s.val) 63 Y).Side (ctxR s.val) σ i z d := side
  by_cases bit : i ∈ σ
  · rw [TState.side_of_mem bit] at side'
    obtain ⟨P, x, k, y, S, b, P', S', ho, hH, hB⟩ := side'
    obtain ⟨hbl, hlen, -, -⟩ := TState.occ_run_len K.ax K.S1 K.Sle K.τS hs hnd
      (cfg.1.erase i) (not_mem_erase_self cfg.1 i) ho₀ ho
    obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ ho
    have hA := (TState.invG_run K.ax K.S1 K.Sle K.τS (σ.erase i) _ hs).1
    rw [TState.occ_word ho] at hA
    have hμ := Blk.mu_run K.ax K.S1 K.Sle K.τS hs hnd hBd ho₀ (cfg.1.erase i)
      (not_mem_erase_self cfg.1 i) ho
    have hmat := hm s hA hM hb hfb (by simp only [List.length_append]; omega) hμ hH
    rw [hS, hτ] at hlen
    simp only [decide_eq_true bit, Bool.not_true, Cmp]
    rw [hB]
    rw [hbl] at hmat ⊢
    have c2 := Nat.mul_le_mul_right b₀.length ceil
    nlinarith
  · rw [TState.side_of_not_mem bit] at side'
    obtain ⟨P, x, k, y, S, b, ho, hz, hB⟩ := side'
    obtain ⟨hbl, hlen, -, -⟩ := TState.occ_run_len K.ax K.S1 K.Sle K.τS hs hnd cfg.1 bit ho₀ ho
    simp only [decide_eq_false bit, Bool.not_false, Cmp]
    rw [hB, hbl, hz]
    rw [hS, hτ] at hlen
    have c1 := Nat.mul_le_mul_right b₀.length floor
    nlinarith

theorem rankTwoProduct_of_matched (odd : n % 2 = 1) (hn : 449 ≤ n) (hm : HatMatched m n)
    (sa : SmallAdjRun m n) : RankTwoProduct m n 12 :=
  rankTwoProduct_of_small odd hn (smallVerdict_of hn hm) sa

end BurnsideOdd.Sp12V
