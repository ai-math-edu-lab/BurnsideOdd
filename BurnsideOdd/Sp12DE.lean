import BurnsideOdd.Sp12DD

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12D

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C

theorem inside_card_le {z : ℕ → ℕ} {v ℓ N a b K : ℕ} (hz : ∀ j, z (j+1) = z j + v)
    (h : ∀ j, j + K ≤ N → a ≤ z j → z (j+K) + ℓ ≤ b → False) :
    (inside z ℓ N a b).card ≤ K := by
  by_contra hc
  push Not at hc
  have hne : (inside z ℓ N a b).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, j₀ = (inside z ℓ N a b).min' hne := ⟨_, rfl⟩
  obtain ⟨j₁, hj₁⟩ : ∃ j₁, j₁ = (inside z ℓ N a b).max' hne := ⟨_, rfl⟩
  have h0 : j₀ ∈ inside z ℓ N a b := by rw [hj₀]; exact Finset.min'_mem _ hne
  have h1 : j₁ ∈ inside z ℓ N a b := by rw [hj₁]; exact Finset.max'_mem _ hne
  have sub : inside z ℓ N a b ⊆ Finset.Icc j₀ j₁ := fun x hx =>
    Finset.mem_Icc.mpr ⟨by rw [hj₀]; exact Finset.min'_le _ x hx,
      by rw [hj₁]; exact Finset.le_max' _ x hx⟩
  have cc := Finset.card_le_card sub
  rw [Nat.card_Icc] at cc
  simp only [inside, Finset.mem_filter, Finset.mem_range] at h0 h1
  exact h j₀ (by omega) h0.2.1 (by
    have := z_mono hz (show j₀ + K ≤ j₁ by omega)
    omega)

section Caps

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem anchored_caps (hτ : 12 ≤ τ) (hodd : n % 2 = 1) (hn : 36*τ+17 ≤ n)
    (hT : T.toTower.RelSpecUpTo k)
    {A B A'' E B'' V a₀ a₁ G L R X L₀ M R₀ S₀ S₁ : Wd m} {kr mm s₀ s₃ pp qq : ℕ}
    (pw : ProdWin T A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁)
    (ht : Tight T V) (hnp : ¬ Prep T A'' E B'') :
    (q0 T (T.dec k) A'' E B'' L ≤ s₀ + S₀.length →
      coresIn T (T.dec k) A'' E B'' V a₀ a₁ L kr mm (s₀ + S₀.length)
        (s₀ + (S₀.length + (WinLow.cut1 L₀ pp qq - pp))) ≤ 3) ∧
    (s₀ + S₀.length + (qq - pp) ≤ q0 T (T.dec k) A'' E B'' L + τ * V.length →
      coresIn T (T.dec k) A'' E B'' V a₀ a₁ L kr mm
        (s₀ + S₀.length + (WinLow.cut2 L₀ M pp qq - pp)) (s₀ + S₀.length + (qq - pp)) ≤ 3) := by
  obtain ⟨pre, prod, npref, win, sx⟩ := pw
  obtain ⟨fw,stE,rightS,leftFl,rightBound,rightFrac,leftFrac,-⟩ := win
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨eX, -, -, anc'⟩ := fw.2.2.2.2.2.1
  have hLMR : L₀ = A'' ∧ M = E ∧ R₀ = B'' := by
    rcases anc' with ⟨-,h1,h2,h3⟩ | ⟨bad,-⟩
    · exact ⟨h1,h2,h3⟩
    · exact absurd bad hnp
  obtain ⟨h1,h2,h3⟩ := hLMR
  subst L₀
  subst M
  subst R₀
  subst X
  obtain ⟨inst,nr,data,word,-,-,can,noLong⟩ := id fw
  have same := tight_mm T ht data
  subst mm
  have hVl : 0 < V.length := nr.1.length_pos
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have eqY : V.rotate kr = w0 a₀ a₁ τ ++ G := data.2.2.2.1
  have wle : (w0 a₀ a₁ τ).length ≤ V.length := by
    have h := congrArg List.length eqY
    rw [yl, List.length_append] at h
    omega
  have wpos : 0 < (w0 a₀ a₁ τ).length := by
    have hap : 0 < (a₀ ++ a₁).length := (hC.root_primitive _ data.1).length_pos
    have wl := w0_length a₀ a₁ τ
    have := Nat.mul_le_mul_right (a₀ ++ a₁).length (show 1 ≤ τ by omega); omega
  have word' : P719.mid (rankData T (tieCR T) (T.dec k)) A'' E B'' =
      L ++ GapMid.pw V (τ-1+1) ++ R := by
    rw [Nat.sub_add_cancel (by omega)]; exact word
  obtain ⟨U,W₀,frame,offset⟩ := CoreWide.block_of_midWide T (T.dec k) kr hVl word'
  have op : U.length = q0 T (T.dec k) A'' E B'' L + kr % V.length := offset
  have rm := Nat.mod_lt kr hVl
  have spellAt : ∀ j K, j + K + 1 ≤ τ - 1 →
      S71d.seg (Cw T (T.dec k) A'' E B'') (U.length + j * V.length)
        (U.length + j * V.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) K).length) =
          Pat (V.rotate kr) (w0 a₀ a₁ τ) K := by
    intro j K h
    obtain ⟨S, hS, hl⟩ := CoreWide.core_word frame eqY h
    have e := GapMid.seg_eq hS
    rwa [hl, yl] at e
  have lp : (Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length = 3 * V.length + (w0 a₀ a₁ τ).length := by
    rw [length_pat, yl]
  have c1 : pp ≤ WinLow.cut1 A'' pp qq := by unfold WinLow.cut1; exact le_max_left _ _
  have c2 : WinLow.cut1 A'' pp qq ≤ WinLow.cut2 A'' E pp qq := by
    unfold WinLow.cut2; exact le_max_left _ _
  have hz : ∀ j, (fun j => q0 T (T.dec k) A'' E B'' L + kr % V.length + j * V.length) (j+1) =
      (fun j => q0 T (T.dec k) A'' E B'' L + kr % V.length + j * V.length) j + V.length :=
    fun j => by simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  have zin : ∀ j, j ≤ τ - 2 → q0 T (T.dec k) A'' E B'' L ≤ U.length + j * V.length ∧
      U.length + j * V.length + (w0 a₀ a₁ τ).length ≤ q0 T (T.dec k) A'' E B'' L + τ * V.length := by
    intro j hj
    have := Nat.mul_le_mul_right V.length hj
    have hsplit : (τ - 2) * V.length + 2 * V.length = τ * V.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  have e3 : ∀ j, (j + 3) * V.length = j * V.length + 3 * V.length := fun j => Nat.add_mul _ _ _
  refine ⟨fun anch => ?_, fun anch => ?_⟩
  · unfold coresIn
    apply inside_card_le (K := 3) hz
    intro j hj h1 h2
    have zi := zin j (by omega)
    have zi3 := zin (j+3) hj
    have := e3 j
    have u1 : s₀ + S₀.length ≤ U.length + j * V.length := by
      simp only [clamp] at h1; omega
    have u2 : U.length + j * V.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length ≤
        s₀ + (S₀.length + (WinLow.cut1 A'' pp qq - pp)) := by
      simp only [clamp] at h2; omega
    exact CoreWide.left_at T (T.dec k) hT hodd (by omega) hn (d := 11*τ+5) (by omega) ht fw stE
      (s₁ := s₀ + (S₀.length + (WinLow.cut1 A'' pp qq - pp))) rfl (spellAt j 3 (by omega))
      anch (by omega) (by omega) (by omega)
  · unfold coresIn
    apply inside_card_le (K := 3) hz
    intro j hj h1 h2
    have zi := zin j (by omega)
    have zi3 := zin (j+3) hj
    have := e3 j
    have u1 : s₀ + S₀.length + (WinLow.cut2 A'' E pp qq - pp) ≤ U.length + j * V.length := by
      simp only [clamp] at h1; omega
    have u2 : U.length + j * V.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length ≤
        s₀ + S₀.length + (qq - pp) := by
      simp only [clamp] at h2; omega
    exact CoreWide.right_at T (T.dec k) hT hodd (by omega) hn (d := 11*τ+5) (by omega) ht fw stE
      rightS (s₁ := s₀ + (S₀.length + (WinLow.cut1 A'' pp qq - pp)))
      (s₂ := s₀ + (S₀.length + (WinLow.cut1 A'' pp qq - pp)) +
        (WinLow.cut2 A'' E pp qq - WinLow.cut1 A'' pp qq)) rfl rfl (spellAt j 3 (by omega))
      (by omega) (by omega) (by omega) anch

end Caps

def ClipCap (m n τ : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n τ (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ : Wd m),
    ProdWin s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ →
    Tight s.val V → ¬ Prep s.val A'' E B'' →
    (s₀ + S₀.length < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L →
      coresIn s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L kr mm (s₀ + S₀.length)
        (s₀ + (S₀.length + (WinLow.cut1 L₀ pp qq - pp))) ≤ 5) ∧
    (q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + τ * V.length < s₀ + S₀.length + (qq - pp) →
      coresIn s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L kr mm
        (s₀ + S₀.length + (WinLow.cut2 L₀ M pp qq - pp)) (s₀ + S₀.length + (qq - pp)) ≤ 5)

def CommonSuffix (m n τ : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n τ (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ : Wd m),
    ProdWin s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ →
    Tight s.val V → ¬ Prep s.val A'' E B'' →
    2 ≤ coresIn s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L kr mm (s₀ + S₀.length)
      (s₀ + (S₀.length + (WinLow.cut1 L₀ pp qq - pp))) →
    2 ≤ coresIn s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L kr mm
      (s₀ + S₀.length + (WinLow.cut2 L₀ M pp qq - pp)) (s₀ + S₀.length + (qq - pp)) →
    coresIn s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L kr mm (s₀ + S₀.length)
        (s₀ + (S₀.length + (WinLow.cut1 L₀ pp qq - pp))) ≤
      1 + 2 * (if s₀ + S₀.length < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L then 1 else 0) ∨
    coresIn s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L kr mm
        (s₀ + S₀.length + (WinLow.cut2 L₀ M pp qq - pp)) (s₀ + S₀.length + (qq - pp)) ≤
      1 + 2 * (if q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + τ * V.length <
        s₀ + S₀.length + (qq - pp) then 1 else 0)

theorem unprepCap_of {m n τ : ℕ} (hτ : 12 ≤ τ) (hodd : n % 2 = 1) (hn : 36*τ+17 ≤ n)
    (clip : ClipCap m n τ) (cs : CommonSuffix m n τ) : UnprepCap m n τ := by
  intro k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ pw ht hp
  have hcl := clip k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ pw ht hp
  have hcs := cs k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ pw ht hp
  have han := anchored_caps s.val hτ hodd hn s.property.1 pw ht hp
  unfold armMarks clipped
  generalize coresIn s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L kr mm (s₀ + S₀.length)
    (s₀ + (S₀.length + (WinLow.cut1 L₀ pp qq - pp))) = ωL at hcl hcs han ⊢
  generalize coresIn s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L kr mm
    (s₀ + S₀.length + (WinLow.cut2 L₀ M pp qq - pp)) (s₀ + S₀.length + (qq - pp)) = ωR
    at hcl hcs han ⊢
  obtain ⟨a1, a2⟩ := han
  obtain ⟨k1, k2⟩ := hcl
  split_ifs at hcs ⊢ with g1 g2 g2
  · have := k1 g1; have := k2 g2
    by_cases b1 : 2 ≤ ωL <;> by_cases b2 : 2 ≤ ωR
    · rcases hcs b1 b2 with h | h <;> omega
    all_goals omega
  · have := k1 g1; have := a2 (by omega)
    by_cases b1 : 2 ≤ ωL <;> by_cases b2 : 2 ≤ ωR
    · rcases hcs b1 b2 with h | h <;> omega
    all_goals omega
  · have := a1 (by omega); have := k2 g2
    by_cases b1 : 2 ≤ ωL <;> by_cases b2 : 2 ≤ ωR
    · rcases hcs b1 b2 with h | h <;> omega
    all_goals omega
  · have := a1 (by omega); have := a2 (by omega)
    by_cases b1 : 2 ≤ ωL <;> by_cases b2 : 2 ≤ ωR
    · rcases hcs b1 b2 with h | h <;> omega
    all_goals omega

end BurnsideOdd.Sp12D
