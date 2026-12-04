import BurnsideOdd.Prop719
import BurnsideOdd.Prop520WordB

namespace BurnsideOdd

namespace RankR

variable {m n τ k : ℕ}

section IH4

variable (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool) (dec : Wd m → Wd m → Dec10 m)

theorem scan_of_low (hn : 10 * τ + 8 ≤ n) {A : Wd m} (hA : A ∈ T.Can k)
    (h : ∀ a u : Wd m, (List.replicate n a).flatten ∈ relDef T → FracPower a u → u <:+: A →
      2 * u.length + (10 * τ + 4) * a.length ≤ n * a.length) :
    A ∈ S47.SCan (ctxR T) ((n : ℚ) - (8 * (τ : ℚ) + 5) - (2 * (τ : ℚ) + 1)) := by
  refine ⟨by rw [ctxR_Can]; exact hA, fun c hc x hx hf => ?_⟩
  have h1 := h c x ((mem_root T).1 hc) hf hx
  have h2 : (n - (10 * τ + 4)) * c.length ≤ 2 * ((n - (10 * τ + 6)) * c.length) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have e0 : (n - (10 * τ + 4)) * c.length + (10 * τ + 4) * c.length = n * c.length := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  have h3 : x.length ≤ (n - (10 * τ + 6)) * c.length := by omega
  have e : (((n - (10 * τ + 6) : ℕ)) : ℚ) =
      (n : ℚ) - (8 * (τ : ℚ) + 5) - (2 * (τ : ℚ) + 1) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [← e]
  exact_mod_cast h3

theorem canCfgW_nil_of_low (hτ : 2 ≤ τ) (hn : 10 * τ + 8 ≤ n) {A : Wd m} (hA : A ∈ T.Can k)
    (h : ∀ a u : Wd m, (List.replicate n a).flatten ∈ relDef T → FracPower a u → u <:+: A →
      2 * u.length + (10 * τ + 4) * a.length ≤ n * a.length) (tie : ℕ → Bool) :
    (ctxR T).canCfgW (5 * τ + 3) (thr n τ) mSeq tie A = [] := by
  have hs := scan_of_low T hn hA h
  have hC := (hyps T (by omega) hτ (by omega)).1
  have H : (ctxR T).WordHyp (5 * τ + 3) A := wordHyp_of_bounded T (by omega) (by
    have : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
    linarith) hs
  have hY := H.sysAx hC
  have hQ := H.sysQuant hC
  apply List.eq_nil_iff_forall_not_mem.2
  intro a ha
  have haL : a ∈ (TState.ofWord (ctxR T) (5 * τ + 3) A).labels := (SideSys.mem_canCfg.mp ha).1
  obtain ⟨z, B, hz⟩ := hY.exists_side haL (γ := []) List.nodup_nil
  have hz' : (TState.ofWord (ctxR T) (5 * τ + 3) A).Side (ctxR T) [] a z B := hz
  rw [TState.side_of_not_mem (by simp)] at hz'
  obtain ⟨P, x, kk, y, S, b, ho, hzE, hBE⟩ := hz'
  obtain ⟨-, hb, hfb, -⟩ := occAux_data _ _ _ ho
  have hw : (TState.ofWord (ctxR T) (5 * τ + 3) A).word = P ++ (x ++ kk ++ y) ++ S :=
    TState.occ_word ho
  rw [TState.ofWord_word] at hw
  have hlow := h b (x ++ kk ++ y) ((mem_root T).1 hb) hfb ⟨P, S, hw.symm⟩
  rw [← hzE] at hlow
  rw [← hBE] at hlow
  have key : 2 * z.length + 2 * (ctxR T).S * B + 4 * (((ctxR T).S + (ctxR T).τ + 1) * B) ≤
      (ctxR T).n * B := by
    rw [ctxR_S, ctxR_τ, ctxR_n]
    have e : 2 * τ * B + 4 * ((τ + τ + 1) * B) = (10 * τ + 4) * B := by ring
    omega
  exact SideSys.not_mem_canCfg_of_low hY hQ tie hz key ha

theorem canRw_self_of_low (hτ : 2 ≤ τ) (hn : 10 * τ + 8 ≤ n) {A : Wd m} (hA : A ∈ T.Can k)
    (h : ∀ a u : Wd m, (List.replicate n a).flatten ∈ relDef T → FracPower a u → u <:+: A →
      2 * u.length + (10 * τ + 4) * a.length ≤ n * a.length) :
    canRw T tieW A = A := by
  unfold canRw
  rw [RankCtx.canR_eq, canCfgW_nil_of_low T hτ hn hA h]
  exact TState.ofWord_word _ _ _

theorem ih4_rankR (hτ : 2 ≤ τ) (hn : 10 * τ + 8 ≤ n) (H : Sec6.Hyp (ctx6 T tieW))
    (L6 : Sec6.Lemma617Input (ctx6 T tieW)) :
    ∀ A, A ∈ T.Can k →
      (∀ a u : Wd m, (List.replicate n a).flatten ∈ (rankData T tieW dec).Rel → FracPower a u →
        u <:+: A → 2 * u.length + (10 * τ + 4) * a.length ≤ n * a.length) →
      A ∈ (rankData T tieW dec).Can := by
  intro A hA h
  have hs := scan_of_low T hn hA h
  refine ⟨A, ?_⟩
  show canNew T tieW A = A
  have e1 : H.canFull A = (ctx6 T tieW).canR A := H.lemma622 L6 hs
  rw [← canFull_eq T tieW H A, e1]
  exact canRw_self_of_low T tieW hτ hn hA h

end IH4

end RankR

end BurnsideOdd
