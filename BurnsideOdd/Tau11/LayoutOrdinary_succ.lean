import BurnsideOdd.Tau11.LayoutOrdinary_septh

namespace BurnsideOdd.LayoutOrdinary
open RankCtx RankR Ind S71 S71b S71c S71d GapMid

variable {m n k : ℕ}

theorem short_winv {α : Type*} {C : RankCtx α} (hC : C.Axioms) {j : ℕ} {X : List α}
    (h : S47.Short C j X) : S47.Short C j (winv C.inv X) := by
  intro c hc x hx hf
  have hx' : winv C.inv x <:+: X := by
    have := S47.winv_infix C.inv hx
    rwa [winv_winv hC.inv_inv] at this
  have := h _ (hC.root_inv _ hc) _ hx' (fracPower_winv C.inv hf)
  simpa only [winv_length] using this

theorem notFrac_winv {α : Type*} {C : RankCtx α} (hC : C.Axioms) {N : List α}
    (h : ¬ C.IsFrac N) : ¬ C.IsFrac (winv C.inv N) := by
  rintro ⟨b, hb, fb⟩
  apply h
  refine ⟨winv C.inv b, hC.root_inv _ hb, ?_⟩
  have := fracPower_winv C.inv fb
  rwa [winv_winv hC.inv_inv] at this

theorem succ_beyond (T : TowerFull m n 11 0 (k : ℕ∞)) (hn : 413 ≤ n)
    {Y P u S T₁ T₂ N Rest : Wd m} (hY : Y = (P ++ u) ++ T₁ ++ T₂ ++ N ++ Rest)
    (H : (ctxR T).WordHyp 58 Y) (guard : (ctxR T).LongOcc 58 Y P u S)
    (sh1 : S47.Short (ctxR T) 11 T₁) (sh2 : S47.Short (ctxR T) 13 (T₂ ++ N))
    (nf : ¬ (ctxR T).IsFrac N) :
    ∀ q, succOf P.length (TState.ofWord (ctxR T) 58 Y).labels = some q →
      ((P ++ u) ++ T₁ ++ T₂).length ≤ q := by
  intro q su
  have K := ctxR_std T (by decide) (by omega)
  have lt := ofWord_succOf_lt _ (TState.ofWord_sorted K.ax H) su
  obtain ⟨v, ov⟩ := OccAt.of_label K.ax H (succOf_mem _ su)
  have ov' := ov
  obtain ⟨P', S', lv, hq⟩ := ov'
  obtain ⟨c, hc, fc, bigc⟩ := lv.2.2
  obtain ⟨a, ha, fa, _⟩ := guard.2.2
  have og : OccAt (ctxR T) 58 Y P.length u := ⟨P, S, guard, rfl⟩
  have over := og.overlap K.ax ov lt ha fa hc fc
  have mn : min a.length c.length ≤ c.length := Nat.min_le_right _ _
  have tau : (ctxR T).τ = 11 := rfl
  rw [tau] at over
  have cp := (K.ax.root_primitive _ hc).length_pos
  by_contra! early
  have lens := congrArg List.length hY
  simp only [List.length_append] at lens early
  have lv1 := congrArg List.length lv.1
  simp only [List.length_append] at lv1
  have vseg : seg Y q (q + v.length) = v := by
    have := GapMid.seg_eq lv.1; rwa [hq] at this
  let g0 := P.length + u.length
  let e := g0 + T₁.length + T₂.length + N.length
  let kk := g0 + T₁.length + T₂.length
  have nseg : seg Y kk e = N := by
    have h' : Y = ((P ++ u) ++ T₁ ++ T₂) ++ N ++ Rest := hY
    have := GapMid.seg_eq h'
    simpa only [List.length_append, kk, e, g0, Nat.add_assoc] using this
  have rseg : seg Y g0 e = T₁ ++ T₂ ++ N := by
    have h' : Y = (P ++ u) ++ (T₁ ++ T₂ ++ N) ++ Rest := by rw [hY]; simp only [List.append_assoc]
    have := GapMid.seg_eq h'
    simpa only [List.length_append, e, g0, Nat.add_assoc] using this
  have short : S47.Short (ctxR T) 24 (T₁ ++ T₂ ++ N) := by
    have := sh1.append sh2
    simpa only [List.append_assoc] using this
  by_cases far : e < q + v.length
  · apply nf
    refine ⟨c, hc, ?_⟩
    rw [← nseg]
    have sub : seg Y kk e <:+: seg Y q (q + v.length) := seg_sub _ (by omega) (by omega)
    rw [vseg] at sub
    exact S47.frac_sub fc sub
  · by_cases mid : g0 ≤ q + v.length
    · let s1 := max q g0
      have piece : (seg Y s1 (q + v.length)).length < 24 * c.length := by
        apply short c hc
        · rw [← rseg]; exact seg_sub _ (by omega) (by omega)
        · have sub : seg Y s1 (q + v.length) <:+: seg Y q (q + v.length) :=
            seg_sub _ (by omega) le_rfl
          rw [vseg] at sub
          exact S47.frac_sub fc sub
      rw [GapMid.length_seg _ (by omega) (by omega)] at piece
      have : 12 * min a.length c.length ≤ 12 * c.length := Nat.mul_le_mul_left _ mn
      omega
    · have : 12 * min a.length c.length ≤ 12 * c.length := Nat.mul_le_mul_left _ mn
      omega

end BurnsideOdd.LayoutOrdinary
