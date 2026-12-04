import BurnsideOdd.ZoneJ
import BurnsideOdd.CertV
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace WinLow

open RankCtx Ind S71 S71b S71c S71d L510 CanAlt GapMid

section Assemble

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)

theorem assembleSpace2 {X L₀ M R₀ C Sx Dx : Wd m} {gL gR pp qq : ℕ} (hX : X = L₀ ++ M ++ R₀)
    (hgg : gL ≤ gR) (hgC : gR ≤ C.length) (hpq : pp ≤ qq) (hqX : qq ≤ X.length)
    (hrep : seg C gL gR = Sx ++ seg X pp qq ++ Dx)
    (hleft : (∃ P u S, Turned T tieW X P u S ∧ P.length + u.length ≤ pp) ∨ pp = qq ∨
      L₀.length ≤ pp)
    (hright : (∃ P u S, Turned T tieW X P u S ∧ (qq ≤ P.length ∨ (P.length ≤ qq ∧
      qq ≤ P.length + u.length ∧
      ∃ c ∈ (RankR.ctxR T).Root, FracPower c (seg X P.length qq)))) ∨ pp = qq ∨
      qq ≤ L₀.length + M.length) :
    ∃ (s₁ s₂ g₀ g₁ h₀ h₁ : ℕ) (Xp : Wd m), seg C gL s₁ = Sx ++ seg X g₀ g₁ ∧
      g₁ ≤ L₀.length ∧
      (g₀ < g₁ → ∃ P u S, Turned T tieW X P u S ∧ P.length + u.length ≤ g₀) ∧
      seg C s₁ s₂ <:+: M ∧ seg C s₂ gR = seg X h₀ h₁ ++ Xp ++ Dx ∧
      (Xp = [] ∨ ∃ c ∈ (RankR.ctxR T).Root, FracPower c Xp) ∧ L₀.length + M.length ≤ h₀ ∧
      (h₀ < h₁ → ∃ P u S, Turned T tieW X P u S ∧ L₀.length + M.length ≤ P.length ∧
        h₁ ≤ P.length ∧ (Xp = [] ∨ (h₁ = P.length ∧ ∃ e, Xp = seg X h₁ e ∧
          e ≤ P.length + u.length ∧ e ≤ X.length))) := by
  have hXl : X.length = L₀.length + M.length + R₀.length := by
    rw [hX]; simp only [List.length_append]
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = max pp (min L₀.length qq) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, c = max c₁ (min (L₀.length + M.length) qq) := ⟨_, rfl⟩
  have hp1 : pp ≤ c₁ := by omega
  have h1q : c₁ ≤ qq := by omega
  have h12 : c₁ ≤ c₂ := by omega
  have h2q : c₂ ≤ qq := by omega
  have F1 : pp ≤ L₀.length → c₁ ≤ L₀.length := by omega
  have F2 : ¬ pp ≤ L₀.length → c₁ = pp := by omega
  have F3 : c₁ < c₂ → L₀.length ≤ c₁ ∧ c₂ ≤ L₀.length + M.length := by omega
  have F4 : c₂ < L₀.length + M.length → c₂ = qq := by omega
  obtain ⟨cP, hcP1, hcP2, hXp, hR2⟩ : ∃ cP : ℕ, c₂ ≤ cP ∧ cP ≤ qq ∧
      (seg X cP qq = [] ∨ ∃ c ∈ (RankR.ctxR T).Root, FracPower c (seg X cP qq)) ∧
      (max c₂ (L₀.length + M.length) < max cP (L₀.length + M.length) →
        ∃ P u S, Turned T tieW X P u S ∧ (L₀.length + M.length) ≤ P.length ∧ max cP (L₀.length + M.length) ≤ P.length ∧
          (seg X cP qq = [] ∨ (cP = P.length ∧ qq ≤ P.length + u.length))) := by
    rcases hright with ⟨P, u, S, hTu, hPq⟩ | hr2
    · refine ⟨max c₂ (min P.length qq), by omega, by omega, ?_, ?_⟩
      · by_cases hP : qq ≤ P.length
        · left; exact seg_empty X (by omega)
        · right
          rcases hPq with h | ⟨h1, -, c, hc, hf⟩
          · omega
          · exact ⟨c, hc, S71.fracPower_infix hf (seg_sub X (by omega) le_rfl)⟩
      · intro hlt
        refine ⟨P, u, S, hTu, by omega, by omega, ?_⟩
        by_cases hP : qq ≤ P.length
        · left; exact seg_empty X (by omega)
        · right
          rcases hPq with h | ⟨h1, h2, -⟩
          · omega
          · exact ⟨by omega, h2⟩
    · refine ⟨qq, by omega, le_rfl, Or.inl (seg_empty X le_rfl), ?_⟩
      intro hlt
      exfalso
      rcases hr2 with h | h <;> omega
  clear hc₁ hc₂
  have e1 := seg_append X (show pp ≤ c₁ by omega) (show c₁ ≤ qq by omega) hqX
  have e2 := seg_append X (show c₁ ≤ c₂ by omega) (show c₂ ≤ qq by omega) hqX
  have e3 := seg_append X (show c₂ ≤ cP by omega) hcP2 hqX
  have hrep' : seg C gL gR = (Sx ++ seg X pp c₁) ++
      (seg X c₁ c₂ ++ (seg X c₂ cP ++ seg X cP qq ++ Dx)) := by
    rw [hrep, ← e1, ← e2, ← e3]; simp only [List.append_assoc]
  have hlen := congrArg List.length hrep
  rw [length_seg C hgg hgC] at hlen
  simp only [List.length_append, length_seg X hpq hqX] at hlen
  have lpc : (seg X pp c₁).length = c₁ - pp := length_seg X (by omega) (by omega)
  have lcc : (seg X c₁ c₂).length = c₂ - c₁ := length_seg X (by omega) (by omega)
  obtain ⟨sA, sB⟩ := seg_split C _ _ hgg hgC hrep'
  simp only [List.length_append, lpc] at sA sB
  obtain ⟨sC, sD⟩ := seg_split C _ _ (show gL + (Sx.length + (c₁ - pp)) ≤ gR by clear hXp hR2; omega) hgC sB
  rw [lcc] at sC sD
  refine ⟨gL + (Sx.length + (c₁ - pp)), gL + (Sx.length + (c₁ - pp)) + (c₂ - c₁),
    min pp L₀.length, min c₁ L₀.length, max c₂ (L₀.length + M.length), max cP (L₀.length + M.length), seg X cP qq, ?_, by omega, ?_, ?_, ?_, hXp,
    by omega, ?_⟩
  · rw [sA]
    congr 1
    by_cases h : pp ≤ L₀.length
    · rw [Nat.min_eq_left h, Nat.min_eq_left (show c₁ ≤ L₀.length by omega)]
    · rw [seg_empty X (show c₁ ≤ pp by omega), seg_empty X (show min c₁ L₀.length ≤ min pp L₀.length by omega)]
  · intro hlt
    rcases hleft with ⟨P, u, S, hTu, hP⟩ | h | h
    · exact ⟨P, u, S, hTu, by omega⟩
    · omega
    · omega
  · rw [sC]
    by_cases h : c₁ < c₂
    · obtain ⟨f1, f2⟩ := F3 h
      have k1 : L₀.length + (c₁ - L₀.length) = c₁ := by clear * - f1; omega
      have k2 : L₀.length + (c₁ - L₀.length) + (c₂ - c₁) = c₂ := by clear * - f1 h; omega
      have k3 : c₁ - L₀.length + (c₂ - c₁) ≤ M.length := by clear * - f1 f2 h; omega
      have hsh := seg_shift (C := X) (U := L₀) (W := M) (U' := R₀) hX (r := c₁ - L₀.length)
        (l := c₂ - c₁) k3
      rw [k2, k1] at hsh
      rw [hsh]; exact seg_infix M _ _
    · rw [seg_empty X (by omega)]; exact List.nil_infix
  · rw [sD]
    have : seg X c₂ cP = seg X (max c₂ (L₀.length + M.length)) (max cP (L₀.length + M.length)) := by
      by_cases h : (L₀.length + M.length) ≤ c₂
      · rw [Nat.max_eq_left h, Nat.max_eq_left (show (L₀.length + M.length) ≤ cP by omega)]
      · rw [seg_empty X (show cP ≤ c₂ by omega), seg_empty X (by omega)]
    rw [this]
  · intro hlt
    obtain ⟨P, u, S, hTu, h1, h2, h3⟩ := hR2 hlt
    refine ⟨P, u, S, hTu, h1, h2, ?_⟩
    rcases h3 with h | ⟨h4, h5⟩
    · exact Or.inl h
    · right
      refine ⟨by omega, qq, ?_, h5, hqX⟩
      rw [show max cP (L₀.length + M.length) = cP by omega]

end Assemble

section Core

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)

theorem spaceRem_core2 (hC : (RankR.ctxR T).Axioms) (hτ4 : 4 ≤ τ)
    {X L₀ M R₀ : Wd m} (hX : X = L₀ ++ M ++ R₀) (H : (RankR.ctxR T).WordHyp (5 * τ + 3) X)
    {κ : ℚ} (hBd : S47.Bounded (RankR.ctxR T) κ X) (hκ : κ + ((11 * τ + 5 : ℕ) : ℚ) ≤ (n : ℚ))
    {V a₀ a₁ X₁ : Wd m} {kr mm N q : ℕ} (hV : NonRoot T V) (hR : R78Data T V a₀ a₁ X₁ kr mm)
    (hN : 6 ≤ N)
    (hW : seg (RankR.canRw T tieW X) q (q + N * V.length) = GapMid.pw V N)
    (hq : q + N * V.length ≤ (RankR.canRw T tieW X).length)
    (hL : ¬ LongInP T (GoodX T tieW X) (RankR.canRw T tieW X) q (q + N * V.length))
    (hLpre : ∀ P' : Wd m, P' <+: RankR.canRw T tieW X → P' <+: L₀ → P'.length ≤ q)
    (hRsuf : ∀ S' : Wd m, S' <:+ RankR.canRw T tieW X → S' <:+ R₀ →
      q + N * V.length + S'.length ≤ (RankR.canRw T tieW X).length) :
    ∃ (s₀ s₁ s₂ s₃ J₀ J₁ g₀ g₁ h₀ h₁ : ℕ) (S₀ Xp S₁ : Wd m),
      J₀ ≤ J₁ ∧ J₁ ≤ N - 1 ∧ N - 1 ≤ J₁ - J₀ + 3 ∧
      (∀ j, J₀ ≤ j → j < J₁ →
        s₀ ≤ q + kr % V.length + j * V.length ∧
        q + kr % V.length + j * V.length + (GapMid.pw (a₀ ++ a₁) mm ++ a₀).length ≤ s₃) ∧
      seg (RankR.canRw T tieW X) s₀ s₁ = S₀ ++ seg X g₀ g₁ ∧ SideBit T S₀ ∧
      g₁ ≤ L₀.length ∧
      (g₀ < g₁ → ∃ P u S, Turned T tieW X P u S ∧ P.length + u.length ≤ g₀) ∧
      seg (RankR.canRw T tieW X) s₁ s₂ <:+: M ∧
      seg (RankR.canRw T tieW X) s₂ s₃ = seg X h₀ h₁ ++ Xp ++ S₁ ∧ SideBit T S₁ ∧
      (Xp = [] ∨ ∃ c ∈ (RankR.ctxR T).Root, FracPower c Xp) ∧
      L₀.length + M.length ≤ h₀ ∧
      (h₀ < h₁ → ∃ P u S, Turned T tieW X P u S ∧
        L₀.length + M.length ≤ P.length ∧ h₁ ≤ P.length ∧ (Xp = [] ∨ (h₁ = P.length ∧
          ∃ e, Xp = seg X h₁ e ∧ e ≤ P.length + u.length ∧ e ≤ X.length))) := by
  classical
  have hVp := hV.1
  have hVl := hVp.length_pos
  have hVR : V ∉ (RankR.ctxR T).Root := fun h => hV.2.2.2 ((RankR.mem_root T).1 h)
  obtain ⟨ha, ha₁, hmm, hrot, hmax⟩ := hR
  have hYl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have hak : GapMid.pw (a₀ ++ a₁) τ <:+: V.rotate kr := by
    rw [hrot]; exact (pw_infix_of_le _ hmm a₀).trans (List.prefix_append _ _).isInfix
  have hτa : τ * (a₀ ++ a₁).length ≤ V.length := by
    have h1 := (pw_infix_of_le (a₀ ++ a₁) hmm a₀).length_le
    rw [length_pw] at h1
    have h2 := congrArg List.length hrot
    rw [hYl, List.length_append] at h2
    omega
  have hXl : X.length = L₀.length + M.length + R₀.length := by
    rw [hX]; simp only [List.length_append]
  obtain ⟨q₀, Bk, hCa, hok, hcl, h00, hlast⟩ := CanAlt.canRw_alt T hC tieW H
  generalize hσ : (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW X) X = σ
    at hCa hok hcl h00 hlast
  generalize hCg : RankR.canRw T tieW X = C at hCa hW hq hL hLpre hRsuf ⊢
  have hmem : ∀ j, j < σ.length →
      σ.getD j 0 ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW X) X := by
    intro j hj; rw [hσ, getD_lt σ hj]; exact List.getElem_mem hj
  have hF := fun j (hj : j < σ.length) => blk_facts T tieW hC H hBd hκ (hmem j hj) (hok j hj)
  have hD : ∀ j, j < σ.length → (Bk j).D.length ≤ (Bk j).ℓ := fun j hj => by
    obtain ⟨c, -, -, h, -⟩ := hF j hj; exact h
  have hocc : ∀ j, j < σ.length → ∃ P x k y S b,
      (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Occ (RankR.ctxR T) (σ.getD j 0) P x k y S b :=
    fun j hj => TState.occ_exists (TState.ofWord_invG hC H) (mem_labels_of_canCfg (hmem j hj))
  obtain ⟨z, hz⟩ : ∃ z, z = q + (V.length + τ * (a₀ ++ a₁).length) := ⟨_, rfl⟩
  have hex : ∃ j, j = σ.length ∨ z < (altWord X q₀ Bk j).length + (Bk j).D.length :=
    ⟨_, Or.inl rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = Nat.find hex := ⟨_, rfl⟩
  have hJs : J = σ.length ∨ z < (altWord X q₀ Bk J).length + (Bk J).D.length := by
    rw [hJ]; exact Nat.find_spec hex
  have hJm : ∀ j, j < J → ¬ (j = σ.length ∨ z < (altWord X q₀ Bk j).length + (Bk j).D.length) := by
    intro j hj; rw [hJ] at hj; exact Nat.find_min hex hj
  have hJt : J ≤ σ.length := by
    by_contra h
    exact hJm σ.length (by omega) (Or.inl rfl)
  obtain ⟨U, Sx, Dx, Rest, pp, qq, hdec, hJ0, hJpos, hJlt, hJeq⟩ := alt_gap X q₀ Bk hJt hD
  rw [← hCa] at hdec
  have hpq : pp ≤ qq ∧ qq ≤ X.length := by
    rcases Nat.eq_zero_or_pos J with h | h
    · obtain ⟨-, -, rfl, rfl⟩ := hJ0 h
      refine ⟨Nat.zero_le _, ?_⟩
      rcases Nat.eq_zero_or_pos σ.length with ht | ht
      · rw [h00 ht]
      · obtain ⟨P, x, k, y, S, b, ho⟩ := hocc 0 ht
        obtain ⟨hq0, -⟩ := (hlast ht).2 P x k y S b ho
        have hw := TState.occ_word ho
        rw [TState.ofWord_word] at hw
        have l1 := congrArg List.length hw
        simp only [List.length_append] at l1 hq0
        omega
    · obtain ⟨-, -, rfl, rfl⟩ := hJpos h
      obtain ⟨c, -, -, -, -, -, -, -, -, -, -, h3, h4⟩ := hF (J - 1) (by omega)
      exact ⟨h3, h4⟩
  rw [wseg_eq_seg X hpq.1] at hdec
  have hlenS : (seg X pp qq).length = qq - pp := length_seg X hpq.1 hpq.2
  have hCl := congrArg List.length hdec
  simp only [List.length_append, hlenS] at hCl
  have hraw : seg C U.length (U.length + (Sx.length + (qq - pp) + Dx.length)) =
      Sx ++ seg X pp qq ++ Dx := by
    have := GapMid.seg_eq hdec
    simpa only [List.length_append, hlenS] using this
  have hCW : C = C.take q ++ GapMid.pw V N ++ C.drop (q + N * V.length) := by
    have := GapMid.split3 C (show q ≤ q + N * V.length by omega) hq
    rwa [hW] at this
  have hU₀ : (C.take q).length = q := by rw [List.length_take]; omega
  have hz6 : z + 2 * V.length ≤ q + N * V.length := by
    have : 6 * V.length ≤ N * V.length := Nat.mul_le_mul_right _ hN
    omega
  obtain ⟨mL, gL, Sx', pp', hmL1, hmL2, hmL3, hmLf, hgL1, hgL2, hpp', hppp, hrepL, hSx', hleft⟩ :
      ∃ (mL gL : ℕ) (Sx' : Wd m) (pp' : ℕ), q ≤ mL ∧ mL ≤ z ∧ mL ≤ q + 2 * V.length ∧
        (mL = q ∨ ∃ B ∈ (RankR.ctxR T).Root, FracPower B (seg C q mL)) ∧
        gL ≤ mL ∧ gL ≤ U.length + (Sx.length + (qq - pp) + Dx.length) ∧ pp' ≤ qq ∧ pp ≤ pp' ∧
        seg C gL (U.length + (Sx.length + (qq - pp) + Dx.length)) = Sx' ++ seg X pp' qq ++ Dx ∧
        SideBit T Sx' ∧
        ((∃ P u S, Turned T tieW X P u S ∧ P.length + u.length ≤ pp') ∨ pp' = qq ∨
          L₀.length ≤ pp') := by
    rcases Nat.eq_zero_or_pos J with h | h
    · obtain ⟨rfl, rfl, rfl, hqq⟩ := hJ0 h
      simp only [List.length_nil, Nat.zero_add, Nat.sub_zero, List.nil_append] at hraw hdec ⊢
      have hle : min qq L₀.length ≤ q := by
        have hle0 := hLpre (X.take (min qq L₀.length)) ?_ ?_
        · rwa [List.length_take, Nat.min_eq_left (by omega)] at hle0
        · have htt : (X.take qq).take (min qq L₀.length) = X.take (min qq L₀.length) := by
            rw [List.take_take]; congr 1; omega
          have : X.take (min qq L₀.length) <+: X.take qq :=
            ⟨(X.take qq).drop (min qq L₀.length), by rw [← htt, List.take_append_drop]⟩
          refine this.trans ?_
          have hs : X.take qq = seg X 0 qq := by simp [seg]
          rw [hs, hdec]
          exact ⟨Dx ++ Rest, by simp⟩
        · rw [hX, List.append_assoc, List.take_append_of_le_length (Nat.min_le_right _ _)]
          exact List.take_prefix _ _
      have e1 := seg_append X (show 0 ≤ min qq L₀.length by omega)
        (show min qq L₀.length ≤ qq by omega) hpq.2
      have hr0 : seg C 0 (qq + Dx.length) =
          seg X 0 (min qq L₀.length) ++ (seg X (min qq L₀.length) qq ++ Dx) := by
        rw [hraw, ← e1, List.append_assoc]
      have hl0 : (seg X 0 (min qq L₀.length)).length = min qq L₀.length :=
        by rw [length_seg X (by omega) (by omega)]; omega
      obtain ⟨-, hB⟩ := seg_split C _ _ (by omega) (by omega) hr0
      rw [hl0, Nat.zero_add] at hB
      refine ⟨q, min qq L₀.length, [], min qq L₀.length, le_rfl, by omega, by omega, Or.inl rfl,
        hle, by omega, by omega, Nat.zero_le _, hB, Or.inl rfl, Or.inr (by omega)⟩
    · obtain ⟨hUeq, hSxeq, hppeq, hqqeq⟩ := hJpos h
      obtain ⟨c, hc, hgood, hDℓ, hlong, hfv, hSD, hSE, hTurn, -, -, -, -⟩ := hF (J - 1) (by omega)
      have hrs : (altWord X q₀ Bk (J - 1)).length + (Bk (J - 1)).D.length ≤ z := by
        have := hJm (J - 1) (by omega)
        omega
      have hkr : (Bk (J - 1)).v.take (keptR (Bk (J - 1))) = seg C
          ((altWord X q₀ Bk (J - 1)).length + (Bk (J - 1)).D.length) U.length := by
        have e : C = (altWord X q₀ Bk (J - 1) ++ (Bk (J - 1)).D) ++
            (Bk (J - 1)).v.take (keptR (Bk (J - 1))) ++ ((Sx ++ seg X pp qq ++ Dx) ++ Rest) := by
          rw [hdec, hUeq]; simp only [List.append_assoc]
        have := GapMid.seg_eq e
        rw [hUeq]
        simp only [List.length_append] at this ⊢
        rw [this]
      have hkl : ((Bk (J - 1)).v.take (keptR (Bk (J - 1)))).length = keptR (Bk (J - 1)) := by
        rw [List.length_take]; unfold keptR; omega
      have hUl : U.length = (altWord X q₀ Bk (J - 1)).length + (Bk (J - 1)).D.length +
          keptR (Bk (J - 1)) := by
        rw [hUeq]; simp only [List.length_append]; rw [hkl]
      have hfk : FracPower c (seg C ((altWord X q₀ Bk (J - 1)).length + (Bk (J - 1)).D.length)
          U.length) := by
        rw [← hkr]; exact S71.fracPower_infix hfv (List.take_prefix _ _).isInfix
      have hUC : U.length ≤ C.length := by omega
      have hcl' : (5 * τ + 3) * c.length ≤ U.length -
          ((altWord X q₀ Bk (J - 1)).length + (Bk (J - 1)).D.length) := by
        unfold keptR at hUl; omega
      by_cases hUq : U.length ≤ q
      · refine ⟨q, U.length, Sx, pp, le_rfl, by omega, by omega, Or.inl rfl, hUq, by omega,
          hpq.1, le_rfl, hraw, ?_, Or.inl (by rw [hppeq]; exact hTurn)⟩
        rw [hSxeq]; exact Or.inr ⟨_, hSE, (List.take_prefix _ _).isInfix⟩
      · rcases flankP T hC (Good := GoodX T tieW X) hVp hVR ha hak (by omega) hτa hW hq hL hc
          hgood (by omega) hUC hfk hcl' (by omega) (by omega) with ⟨h1, h2⟩ | ⟨h1, -⟩
        · refine ⟨U.length, U.length, Sx, pp, by omega, by omega, by omega,
            Or.inr ⟨c, hc, h2⟩, le_rfl, by omega, hpq.1, le_rfl, hraw, ?_,
            Or.inl (by rw [hppeq]; exact hTurn)⟩
          rw [hSxeq]; exact Or.inr ⟨_, hSE, (List.take_prefix _ _).isInfix⟩
        · exfalso
          have : 4 * V.length ≤ N * V.length := Nat.mul_le_mul_right _ (by omega)
          omega
  obtain ⟨mR, gR, Dx', qq', hmR1, hmR2, hmR3, hmRf, hgR1, hgR2, hgLR, hqq', hrep, hDx', hright⟩ :
      ∃ (mR gR : ℕ) (Dx' : Wd m) (qq' : ℕ), z ≤ mR ∧ mR ≤ q + N * V.length ∧ mR ≤ gR ∧
        (mR = q + N * V.length ∨
          ∃ B ∈ (RankR.ctxR T).Root, FracPower B (seg C mR (q + N * V.length))) ∧
        gR ≤ C.length ∧ pp' ≤ qq' ∧ gL ≤ gR ∧ qq' ≤ qq ∧
        seg C gL gR = Sx' ++ seg X pp' qq' ++ Dx' ∧ SideBit T Dx' ∧
        ((∃ P u S, Turned T tieW X P u S ∧ (qq' ≤ P.length ∨ (P.length ≤ qq' ∧
          qq' ≤ P.length + u.length ∧
          ∃ c ∈ (RankR.ctxR T).Root, FracPower c (seg X P.length qq')))) ∨ pp' = qq' ∨
          qq' ≤ L₀.length + M.length) := by
    rcases Nat.lt_or_ge J σ.length with h | h
    · obtain ⟨hDxeq, hlen, Rest', hRest⟩ := hJlt h
      have hz' : z < U.length + (Sx.length + (qq - pp) + Dx.length) := by
        rcases hJs with h' | h'
        · omega
        · rw [wseg_eq_seg X hpq.1] at hlen
          simp only [List.length_append, hlenS] at hlen; omega
      obtain ⟨c, hc, hgood, hDℓ, hlong, hfv, hSD, hSE, -, -, -, -, -⟩ := hF J h
      have hkl : ((Bk J).v.take (keptR (Bk J))).length = keptR (Bk J) := by
        rw [List.length_take]; unfold keptR; omega
      have hkr : (Bk J).v.take (keptR (Bk J)) = seg C (U.length + (Sx.length + (qq - pp) +
          Dx.length)) (U.length + (Sx.length + (qq - pp) + Dx.length) + keptR (Bk J)) := by
        have e : C = (U ++ (Sx ++ seg X pp qq ++ Dx)) ++ (Bk J).v.take (keptR (Bk J)) ++ Rest' := by
          rw [hdec, hRest]; simp only [List.append_assoc]
        have := GapMid.seg_eq e
        simp only [List.length_append, hlenS, hkl] at this
        rw [this]
      have hCl' : U.length + (Sx.length + (qq - pp) + Dx.length) + keptR (Bk J) ≤ C.length := by
        have e : C = (U ++ (Sx ++ seg X pp qq ++ Dx)) ++ (Bk J).v.take (keptR (Bk J)) ++ Rest' := by
          rw [hdec, hRest]; simp only [List.append_assoc]
        have := congrArg List.length e
        simp only [List.length_append, hlenS, hkl] at this
        omega
      have hfk : FracPower c (seg C (U.length + (Sx.length + (qq - pp) + Dx.length))
          (U.length + (Sx.length + (qq - pp) + Dx.length) + keptR (Bk J))) := by
        rw [← hkr]; exact S71.fracPower_infix hfv (List.take_prefix _ _).isInfix
      have hcl' : (5 * τ + 3) * c.length ≤ U.length + (Sx.length + (qq - pp) + Dx.length) +
          keptR (Bk J) - (U.length + (Sx.length + (qq - pp) + Dx.length)) := by
        unfold keptR at hkl ⊢; omega
      have hnext : ∃ P u S, Turned T tieW X P u S ∧ (qq ≤ P.length ∨ (P.length ≤ qq ∧
          qq ≤ P.length + u.length ∧ ∃ c ∈ (RankR.ctxR T).Root, FracPower c (seg X P.length qq))) := by
        obtain ⟨P, x, k, y, S, b, ho⟩ := hocc J h
        obtain ⟨hTu, -⟩ := turned_of_occ T tieW hC H (hmem J h) ho
        refine ⟨P, x ++ k ++ y, S, hTu, ?_⟩
        have hw := TState.occ_word ho
        rw [TState.ofWord_word] at hw
        obtain ⟨-, hb, hfb, -⟩ := occAux_data _ _ _ ho
        rcases Nat.eq_zero_or_pos J with h0 | h0
        · obtain ⟨-, -, -, rfl⟩ := hJ0 h0
          subst h0
          obtain ⟨-, D₁, -, hD₁⟩ := (hlast h).2 P x k y S b ho
          left
          have := congrArg List.length hD₁
          simp only [List.length_append, List.length_take] at this
          omega
        · obtain ⟨-, -, -, rfl⟩ := hJpos h0
          have hqx := hcl (J - 1) (by omega) P x k y S b (by rwa [show J - 1 + 1 = J by omega])
          by_cases hPq : (Bk (J - 1)).q ≤ P.length
          · exact Or.inl hPq
          · right
            refine ⟨by omega, by simp only [List.length_append] at hqx ⊢; omega, b, hb, ?_⟩
            have e : X = P ++ x ++ (k ++ y ++ S) := by rw [hw]; simp only [List.append_assoc]
            have hsx : seg X P.length (P.length + x.length) = x := GapMid.seg_eq e
            have hsub : seg X P.length (Bk (J - 1)).q <:+: x := by
              rw [← hsx]; exact seg_sub X le_rfl (by simp only [List.length_append] at hqx; omega)
            exact S71.fracPower_infix hfb (hsub.trans ⟨[], k ++ y, by simp [List.append_assoc]⟩)
      have hDxs : SideBit T Dx := by rw [hDxeq]; exact Or.inr ⟨_, hSD, List.infix_refl _⟩
      by_cases hgq : q + N * V.length ≤ U.length + (Sx.length + (qq - pp) + Dx.length)
      · refine ⟨q + N * V.length, U.length + (Sx.length + (qq - pp) + Dx.length), Dx, qq,
          by omega, le_rfl, hgq, Or.inl rfl, by omega, hpp', hgL2, le_rfl, hrepL, hDxs,
          Or.inl hnext⟩
      · rcases flankP T hC (Good := GoodX T tieW X) hVp hVR ha hak (by omega) hτa hW hq hL hc
          hgood (by omega) hCl' hfk hcl' (by omega) (by omega) with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exfalso; omega
        · refine ⟨U.length + (Sx.length + (qq - pp) + Dx.length),
            U.length + (Sx.length + (qq - pp) + Dx.length), Dx, qq, by omega, by omega, le_rfl,
            Or.inr ⟨c, hc, h2⟩, by omega, hpp', hgL2, le_rfl, hrepL, hDxs, Or.inl hnext⟩
    · have hJe : J = σ.length := by omega
      obtain ⟨hDx0, hRest0⟩ := hJeq hJe
      subst hDx0 hRest0
      have hqqX : qq = X.length := by
        rcases Nat.eq_zero_or_pos J with h0 | h0
        · obtain ⟨-, -, -, rfl⟩ := hJ0 h0; exact h00 (by omega)
        · obtain ⟨-, -, -, rfl⟩ := hJpos h0
          have := (hlast (by omega)).1
          rwa [show σ.length - 1 = J - 1 by omega] at this
      simp only [List.append_nil] at hdec hrepL
      simp only [List.length_nil, Nat.add_zero] at hCl hrepL hgL2
      obtain ⟨qa, hqa⟩ : ∃ qa, qa = max pp' (L₀.length + M.length) := ⟨_, rfl⟩
      have hqa1 : pp' ≤ qa := by omega
      have hqa2 : qa ≤ qq := by omega
      have e1 := seg_append X hqa1 hqa2 hpq.2
      have hr1 : seg C gL (U.length + (Sx.length + (qq - pp))) =
          (Sx' ++ seg X pp' qa) ++ seg X qa qq := by
        rw [hrepL, ← e1, List.append_assoc]
      have hl1 : (seg X pp' qa).length = qa - pp' := length_seg X hqa1 (by omega)
      obtain ⟨hA, hB⟩ := seg_split C _ _ (by omega) (by omega) hr1
      simp only [List.length_append, hl1] at hA hB
      have hsufC : seg X qa qq <:+ C := by
        rw [← hB]
        have hCe : U.length + (Sx.length + (qq - pp)) = C.length := by omega
        rw [hCe]
        exact ⟨C.take (gL + (Sx'.length + (qa - pp'))), by
          unfold seg
          rw [List.take_of_length_le le_rfl, List.take_append_drop]⟩
      have hsufR : seg X qa qq <:+ R₀ := by
        have hsh := seg_shift (C := X) (U := L₀ ++ M) (W := R₀) (U' := []) (by rw [hX]; simp)
          (r := qa - (L₀.length + M.length)) (l := qq - qa) (by omega)
        simp only [List.length_append] at hsh
        rw [show L₀.length + M.length + (qa - (L₀.length + M.length)) = qa by omega,
          show qa + (qq - qa) = qq by omega] at hsh
        rw [hsh]
        unfold seg
        rw [show qa - (L₀.length + M.length) + (qq - qa) = R₀.length by omega,
          List.take_of_length_le le_rfl]
        exact List.drop_suffix _ _
      have hRb := hRsuf _ hsufC hsufR
      rw [length_seg X hqa2 hpq.2] at hRb
      have hlr := congrArg List.length hrepL
      rw [length_seg C hgL2 (by omega)] at hlr
      simp only [List.length_append, length_seg X hpp' hpq.2] at hlr
      refine ⟨q + N * V.length, gL + (Sx'.length + (qa - pp')), [], qa, by omega, le_rfl,
        by omega, Or.inl rfl, by omega, hqa1, by omega, hqa2, by rw [List.append_nil]; exact hA,
        Or.inl rfl, Or.inr (by omega)⟩
  obtain ⟨J₀, hJ₀, hcop⟩ := copies_in_space T hC hτ4 hVp hVR ha ha₁ hmm hrot hmax hN hCW hU₀
    hmL1 (show mL ≤ mR by omega) hmR2 hmL3 hmLf hmRf
  obtain ⟨s₁, s₂, g₀, g₁, h₀, h₁, Xp, e0, hg₁, hgT, hFm, e1, hXp, hh₀, hhT⟩ :=
    assembleSpace2 T tieW hX hgLR hgR1 hgR2 (le_trans hqq' hpq.2) hrep
      (by
        rcases hleft with h | h | h
        · exact Or.inl h
        · right; left; omega
        · exact Or.inr (Or.inr h))
      hright
  refine ⟨gL, s₁, s₂, gR, J₀, J₀ + (N - 4), g₀, g₁, h₀, h₁, Sx', Xp, Dx', by omega, by omega,
    by omega, fun j hj1 hj2 => ?_, e0, hSx', hg₁, hgT, hFm, e1, hDx', hXp, hh₀, hhT⟩
  obtain ⟨c1, c2⟩ := hcop j hj1 hj2
  exact ⟨by omega, by omega⟩

end Core

section Struct

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)
  (dec : Wd m → Wd m → Dec10 m)

def SpaceStructRem7 (κ : ℚ) : Prop :=
  ∀ (A B A'' E B'' V a₀ a₁ X₁ : Wd m) (kr mm N : ℕ) (L₁ R₁ X L₀ M R₀ : Wd m),
    Inst T tieW dec A B A'' E B'' → NonRoot T V → R78Data T V a₀ a₁ X₁ kr mm →
    P719.mid (RankR.rankData T tieW dec) A'' E B'' = L₁ ++ GapMid.pw V N ++ R₁ → 6 ≤ N →
    X ∈ S47.SCan (RankR.ctxR T) κ → X = L₀ ++ M ++ R₀ → L₀ <+: A'' → R₀ <:+ B'' →
    cZ T tieW dec A'' E B'' = RankR.canRw T tieW X →
    ¬ RemHitW T tieW X (cZ T tieW dec A'' E B'') (off T tieW dec A'' E B'' + L₁.length)
      (off T tieW dec A'' E B'' + L₁.length + N * V.length) →
    ∃ (s₀ s₁ s₂ s₃ J₀ J₁ g₀ g₁ h₀ h₁ : ℕ) (S₀ Xp S₁ : Wd m),
      J₀ ≤ J₁ ∧ J₁ ≤ N - 1 ∧ N - 1 ≤ J₁ - J₀ + 3 ∧
      (∀ j, J₀ ≤ j → j < J₁ →
        s₀ ≤ off T tieW dec A'' E B'' + L₁.length + kr % V.length + j * V.length ∧
        off T tieW dec A'' E B'' + L₁.length + kr % V.length + j * V.length +
          (GapMid.pw (a₀ ++ a₁) mm ++ a₀).length ≤ s₃) ∧
      seg (cZ T tieW dec A'' E B'') s₀ s₁ = S₀ ++ seg X g₀ g₁ ∧ SideBit T S₀ ∧
      g₁ ≤ L₀.length ∧
      (g₀ < g₁ → ∃ P u S, Turned T tieW X P u S ∧ P.length + u.length ≤ g₀) ∧
      seg (cZ T tieW dec A'' E B'') s₁ s₂ <:+: M ∧
      seg (cZ T tieW dec A'' E B'') s₂ s₃ = seg X h₀ h₁ ++ Xp ++ S₁ ∧ SideBit T S₁ ∧
      (Xp = [] ∨ ∃ c ∈ (RankR.ctxR T).Root, FracPower c Xp) ∧
      L₀.length + M.length ≤ h₀ ∧
      (h₀ < h₁ → ∃ P u S, Turned T tieW X P u S ∧
        L₀.length + M.length ≤ P.length ∧ h₁ ≤ P.length ∧ (Xp = [] ∨ (h₁ = P.length ∧
          ∃ e, Xp = seg X h₁ e ∧ e ≤ P.length + u.length ∧ e ≤ X.length)))

theorem spaceStructRem7_holds (hτ : 5 ≤ τ) (hn : 36 * τ + 16 ≤ n) {κ : ℚ}
    (hκ : κ + ((11 * τ + 5 : ℕ) : ℚ) ≤ (n : ℚ)) :
    SpaceStructRem7 T tieW dec κ := by
  intro A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ X L₀ M R₀ hI hV hR hw hN hX hXe hL₀ hR₀ hcZ hrem
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hκ7 : κ + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ) := by
    have : ((7 * τ + 4 : ℕ) : ℚ) ≤ ((11 * τ + 5 : ℕ) : ℚ) := by exact_mod_cast (by omega)
    linarith
  have H := wordHyp_Z T hτ hκ7 hX
  have hVl := hV.1.length_pos
  have e := P719.decomp (cZ T tieW dec A'' E B'') A'' B''
  have hm : P719.dM (cZ T tieW dec A'' E B'') A'' B'' =
      P719.mid (RankR.rankData T tieW dec) A'' E B'' := rfl
  rw [hm, hw] at e
  have hoff : off T tieW dec A'' E B'' = (P719.lcp (cZ T tieW dec A'' E B'') A'').length := rfl
  have hpwl : (GapMid.pw V N).length = N * V.length := length_pw _ _
  have e' : cZ T tieW dec A'' E B'' = (P719.lcp (cZ T tieW dec A'' E B'') A'' ++ L₁) ++ GapMid.pw V N ++
      (R₁ ++ P719.dQ (cZ T tieW dec A'' E B'') A'' B'') := by
    conv_lhs => rw [e]
    simp only [List.append_assoc]
  have hWs := GapMid.seg_eq e'
  have hCl := congrArg List.length e'
  simp only [List.length_append] at hWs hCl
  rw [hpwl, ← hoff] at hWs
  rw [hpwl, ← hoff] at hCl
  have hMne : P719.dM (cZ T tieW dec A'' E B'') A'' B'' ≠ [] := by
    rw [hm, hw]; intro h0
    have h1 := congrArg List.length h0
    simp only [List.length_append, hpwl, List.length_nil] at h1
    have : 1 * 1 ≤ N * V.length := Nat.mul_le_mul (by omega) hVl
    omega
  have hLpre : ∀ P' : Wd m, P' <+: RankR.canRw T tieW X → P' <+: L₀ →
      P'.length ≤ off T tieW dec A'' E B'' + L₁.length := by
    intro P' h1 h2
    rw [← hcZ] at h1
    have := pre_off h1 (h2.trans hL₀)
    omega
  have hRsuf : ∀ S' : Wd m, S' <:+ RankR.canRw T tieW X → S' <:+ R₀ →
      off T tieW dec A'' E B'' + L₁.length + N * V.length + S'.length ≤
        (RankR.canRw T tieW X).length := by
    intro S' h1 h2
    rw [← hcZ] at h1 ⊢
    have := suf_dQ h1 (h2.trans hR₀) hMne
    omega
  have hL : ¬ LongInP T (GoodX T tieW X) (RankR.canRw T tieW X)
      (off T tieW dec A'' E B'' + L₁.length)
      (off T tieW dec A'' E B'' + L₁.length + N * V.length) := by
    rintro ⟨L, u, R, a, h1, h2, h3, h4, h5, h6, h7, hg⟩
    exact hrem ⟨L, u, R, a, hcZ.trans h1, h2, h3, h4, h5, h6, h7, hg⟩
  rw [hcZ] at hWs hCl ⊢
  exact spaceRem_core2 T tieW hC (by omega) hXe H hX.2 hκ hV hR hN hWs (by omega) hL hLpre hRsuf

end Struct

end WinLow

end BurnsideOdd
