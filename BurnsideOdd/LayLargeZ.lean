import BurnsideOdd.LayLargeX

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.LayLarge

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide S47h

section Gen

variable {α : Type*} {C : RankCtx α} {θ : ℕ}

theorem mark_seg {W x : List α} (hx : ∀ c ∈ C.Root, FracPower c x → False) {s b : ℕ}
    {v : List α} (hs : S71d.seg W s (s + x.length) = x) (ho : OccAt C θ W b v) (hb : b ≤ s)
    (he : s + x.length ≤ b + v.length) : False := by
  have hvseg : S71d.seg W b (b + v.length) = v := by
    rw [seg_eq_win, Nat.add_sub_cancel_left]; exact ho.win
  have sub := S71d.seg_sub W hb he
  rw [hs, hvseg] at sub
  obtain ⟨c, hc, hfc, -⟩ := ho.root
  exact hx c hc (S71.fracPower_infix hfc sub)

theorem core_seg {W Pre R Y w G : List α} {N i : ℕ} (hW : W = Pre ++ GapMid.pw Y N ++ R)
    (eqY : Y = w ++ G) (hi : i < N) :
    S71d.seg W (Pre.length + i * Y.length) (Pre.length + i * Y.length + (w ++ G.take 1).length) =
      w ++ G.take 1 := by
  obtain ⟨l, hl⟩ : ∃ l, N = i + (1 + l) := ⟨N - i - 1, by omega⟩
  apply S71d.seg_eq (P := Pre ++ GapMid.pw Y i) (Q := G.drop 1 ++ GapMid.pw Y l ++ R)
  · rw [hW, hl, GapMid.pw_add, GapMid.pw_add]
    have e1 : GapMid.pw Y 1 = w ++ G.take 1 ++ G.drop 1 := by
      simp only [GapMid.pw, List.replicate_one, List.flatten_cons, List.flatten_nil,
        List.append_nil, eqY, List.append_assoc, List.take_append_drop]
    rw [e1]; simp only [List.append_assoc]
  · simp only [List.length_append, GapMid.length_pw]
  · simp only [List.length_append, GapMid.length_pw]

end Gen

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem inv_mark_nofrac (hC : (ctxR T).Axioms) (hτ : 2 ≤ τ) {V a₀ a₁ G : Wd m} {kr mm : ℕ}
    (data : R78Data T V a₀ a₁ G kr mm) (thick : τ+1 ≤ mm) (hG : G ≠ []) :
    ∀ c ∈ (ctxR T).Root, FracPower c (winv (ctxR T).inv (w0 a₀ a₁ mm) ++
      winv (ctxR T).inv (G.drop (G.length - 1))) → False := by
  intro c hc hf
  rw [← winv_append] at hf
  have h2 := fracPower_winv (ctxR T).inv hf
  rw [winv_winv hC.inv_inv] at h2
  exact CoreWider.thick_max_left T hC hτ data thick hG (hC.root_inv c hc) h2

end BurnsideOdd.LayLarge
