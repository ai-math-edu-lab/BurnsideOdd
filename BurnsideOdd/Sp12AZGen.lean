import BurnsideOdd.Sp12AZSlot
import BurnsideOdd.Sp12AORight
import BurnsideOdd.Sp12AOLeft

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AZ

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X Sp12E Sp12U Sp12P
  Sp12W Sp12AG

abbrev WinX (m n τ : ℕ) : Type :=
  ∀ (k : ℕ), Final5.Stage3 m n τ (k+1+1) → Wd m → Wd m → Wd m → Wd m → Wd m → Wd m → Wd m →
    Wd m → Wd m → Wd m → Wd m → ℕ → ℕ → Wd m → Wd m → Wd m → Wd m → ℕ → ℕ → ℕ → ℕ →
    Wd m → Wd m → Wd m → Wd m → Wd m → Wd m → Wd m → Wd m → Wd m → Wd m → Wd m → Prop

def SupplyX (m n τ : ℕ) (Ex : WinX m n τ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n τ (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ),
    Pre s.val (tieCR s.val) (s.val.dec (k+1+1)) A B A'' E B'' V a₀ a₁ G kr mm τ L R →
    ProdInst s.val (s.val.dec (k+1+1)) A'' E B'' → ¬ PrefInst s.val (s.val.dec (k+1+1)) A'' E B'' →
    Tight s.val V → Prep s.val A'' E B'' →
    ∃ (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m),
      ProdWinE s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ ∧
      PrepSlot s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
        W₁ W₂ W₃ W₄ ∧
      Sp12E.Shape s.val P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∧
      Ex k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v W₁ W₂ W₃ W₄

def ImpX {m n τ : ℕ} (Ex Ex' : WinX m n τ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n τ (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m),
    Ex k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v W₁ W₂ W₃ W₄ →
    Ex' k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v W₁ W₂ W₃ W₄

def PrepProtectX (m n τ : ℕ) (Ex : WinX m n τ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n τ (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m),
    PrepSlot s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄ →
    Ex k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v W₁ W₂ W₃ W₄ →
    (q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀ ∨
      s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + τ * V.length) →
    (ArmsVis s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ ∨
      MidFull s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M W₁ W₂ W₃ W₄ s₀ pp qq S₀) →
    ((ShapeA (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨
        ShapeB3 (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨
        ShapeB4 (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄) →
      (AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀ →
        armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ = 0) ∧
      (¬ AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀ →
        s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + τ * V.length →
        armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ ≤ 3 ∧
        (armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ = 3 →
          LeftEnd s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L kr mm))) ∧
    (ShapeA (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ →
      (AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀ →
        armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ = 0) ∧
      (¬ AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀ →
        q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀ →
        armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ ≤ 3 ∧
        (armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ = 3 →
          RightEnd s.val (s.val.dec (k+1+1)) A'' E B'' V L kr)))

set_option maxHeartbeats 1600000 in
theorem prep_falseX {m n τ : ℕ} {Ex : WinX m n τ} (hτ : 12 ≤ τ) (hodd : n % 2 = 1) (hn : 36*τ+17 ≤ n)
    (pa : PrepAnchorTwo m n τ) (pc : PrepClipFour m n τ) (pr : PrepProtectX m n τ Ex)
    (pj : PrepJoint m n τ) (pnf : PrepNoFlank m n τ)
    (k : ℕ) (s : Final5.Stage3 m n τ (k+1+1)) {A B A'' E B'' V a₀ a₁ G L R : Wd m} {kr mm : ℕ}
    {X L₀ M R₀ : Wd m} {s₀ s₃ pp qq : ℕ} {S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m}
    (pw : ProdWinE s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁)
    (ps : PrepSlot s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄)
    (sh : Sp12E.Shape s.val P L₀ M R₀ w S a v W₁ W₂ W₃ W₄)
    (g : Ex k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v W₁ W₂ W₃ W₄)
    (ht : Tight s.val V) : False := by
  obtain ⟨I0, I4, I6, IBase, n0, n1, n2, n3, n4, n5, n6, n7, n8, nBase, cnt, b0, b4, b6, bBase,
      c0, c1, c2, c3, c4, c5, c6, c7, c8, cBase, hlate, hins, ncl, ncr, w1, w2, w3, w4,
      hvis, hmid, vL, vR, eL, eR, two⟩ :=
    prep_count s.val hτ hodd hn (by omega) s.property.1 ps
  have anch := anchored_capsP s.val hτ hodd hn s.property.1 pw.1 ht
  have PA := pa k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
    W₁ W₂ W₃ W₄ ps
  have PC := pc k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
    W₁ W₂ W₃ W₄ ps
  have PR := pr k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
    W₁ W₂ W₃ W₄ ps g
  have PJ := pj k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
    W₁ W₂ W₃ W₄ ps
  have PN := pnf k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
    W₁ W₂ W₃ W₄ ps
  clear pa pc pr pj pnf
  obtain ⟨aL, haL1, haL0, haLb⟩ := flag_of (AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀)
  obtain ⟨aR, haR1, haR0, haRb⟩ :=
    flag_of (AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀)
  obtain ⟨le, hle1, hle0, hleb⟩ := flag_of (LeftEnd s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L kr mm)
  obtain ⟨re, hre1, hre0, hreb⟩ := flag_of (RightEnd s.val (s.val.dec (k+1+1)) A'' E B'' V L kr)
  generalize hwL : armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ = wL
    at cnt vL anch PA PC PR PJ PN
  generalize hwR : armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ = wR
    at cnt vR anch PA PC PR PJ PN
  have e0 : I0 ≤ le := by
    by_cases h : 1 ≤ I0
    · have := hle1 (eL h); clear * - this b0 c0; omega
    · clear * - h; omega
  have eBase : IBase ≤ re := by
    by_cases h : 1 ≤ IBase
    · have := hre1 (eR h); clear * - this bBase cBase; omega
    · clear * - h; omega
  have tw : le + re ≤ 1 := by
    by_contra hh
    exact two (flag_one hle0 (by clear * - hh hleb hreb; omega))
      (flag_one hre0 (by clear * - hh hleb hreb; omega))
  have g0 : n0 ≤ aL ∧ n1 ≤ aL := by
    by_cases hA : AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀
    · have := haL1 hA; clear * - this c0 c1; omega
    · have := ncl hA; clear * - this; omega
  have g8 : n8 ≤ aR ∧ nBase ≤ aR := by
    by_cases hA : AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀
    · have := haR1 hA; clear * - this c8 cBase; omega
    · have := ncr hA; clear * - this; omega
  have sl1 : W₁ = [] → n3 = 0 := fun h => by rw [h] at w1; simp at w1; clear * - w1; omega
  have sl2 : W₂ = [] → n4 = 0 := fun h => by rw [h] at w2; simp at w2; clear * - w2; omega
  have sl4 : W₄ = [] → n6 = 0 := fun h => by rw [h] at w4; simp at w4; clear * - w4; omega
  have condI : (n2 = 1 ∧ n7 = 1) ∨ (n3 = 1 ∧ n5 = 1 ∧ (n4 = 1 ∨ n6 = 1)) →
      ArmsVis s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ ∨
        MidFull s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M W₁ W₂ W₃ W₄ s₀ pp qq S₀ := by
    rintro (h | h)
    · exact Or.inl (hvis.mpr h)
    · exact Or.inr (hmid.mpr h)
  by_cases hfl : q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀ ∨
      s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + τ * V.length
  ·
    have PA' := PA hfl
    have insL : ¬ AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀ →
        s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + τ * V.length := by
      intro hA
      have h0 := (ncl hA).1
      rcases hfl with h | h
      · have := hlate.mpr h; clear * - this h0; omega
      · exact h
    have latR : ¬ AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀ →
        q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀ := by
      intro hA
      have h0 := (ncr hA).2
      rcases hfl with h | h
      · exact h
      · have := hins.mpr h; clear * - this h0; omega
    have cL : wL + 3 * aL ≤ 5 ∧ wL ≤ 4 + le := by
      by_cases hA : AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀
      · have x1 := PA'.1 hA; have x2 := haL1 hA; clear * - x1 x2; omega
      · have x2 := haL0 hA
        obtain ⟨h5, h5e⟩ := PC.1 hA (insL hA)
        by_cases h55 : wL = 5
        · have x3 := hle1 (h5e h55); clear * - x2 x3 h5; omega
        · clear * - x2 h5 h55; omega
    have cR : wR + 3 * aR ≤ 5 ∧ wR ≤ 4 + re := by
      by_cases hA : AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀
      · have x1 := PA'.2 hA; have x2 := haR1 hA; clear * - x1 x2; omega
      · have x2 := haR0 hA
        obtain ⟨h5, h5e⟩ := PC.2 hA (latR hA)
        by_cases h55 : wR = 5
        · have x3 := hre1 (h5e h55); clear * - x2 x3 h5; omega
        · clear * - x2 h5 h55; omega
    have H : PrepNums τ I0 I4 I6 IBase n0 n1 n2 n3 n4 n5 n6 n7 n8 nBase wL wR aL aR le re := by
      refine ⟨cnt, b0, b4, b6, bBase, c0, c1, c2, c3, c4, c5, c6, c7, c8, cBase, haLb, haRb, g0.1, g0.2,
        g8.1, g8.2, ?_, ?_, e0, eBase, tw, by clear * - cL haLb; omega,
        by clear * - cR haRb; omega⟩
      · by_cases h : n2 = 0
        · rw [vL h]; clear * - h; omega
        · clear * - h c2 cL; omega
      · by_cases h : n7 = 0
        · rw [vR h]; clear * - h; omega
        · clear * - h c7 cR; omega
    have fl : 1 ≤ n0 + nBase := by
      rcases hfl with h | h
      · have := hlate.mpr h; clear * - this; omega
      · have := hins.mpr h; clear * - this; omega
    have protL : (ArmsVis s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ ∨
        MidFull s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M W₁ W₂ W₃ W₄ s₀ pp qq S₀) →
        (ShapeA (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨
          ShapeB3 (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨
          ShapeB4 (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄) →
        wL + 3 * aL ≤ 3 ∧ wL ≤ 2 + le := by
      intro hc hs
      obtain ⟨hp1, hp2⟩ := (PR hfl hc).1 hs
      by_cases hA : AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀
      · have x1 := hp1 hA; have x2 := haL1 hA; clear * - x1 x2; omega
      · have x2 := haL0 hA
        obtain ⟨h3, h3e⟩ := hp2 hA (insL hA)
        by_cases h33 : wL = 3
        · have x3 := hle1 (h3e h33); clear * - x2 x3 h3; omega
        · clear * - x2 h3 h33; omega
    have protR : (ArmsVis s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ ∨
        MidFull s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M W₁ W₂ W₃ W₄ s₀ pp qq S₀) →
        ShapeA (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ →
        wR + 3 * aR ≤ 3 ∧ wR ≤ 2 + re := by
      intro hc hs
      obtain ⟨hp1, hp2⟩ := (PR hfl hc).2 hs
      by_cases hA : AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀
      · have x1 := hp1 hA; have x2 := haR1 hA; clear * - x1 x2; omega
      · have x2 := haR0 hA
        obtain ⟨h3, h3e⟩ := hp2 hA (latR hA)
        by_cases h33 : wR = 3
        · have x3 := hre1 (h3e h33); clear * - x2 x3 h3; omega
        · clear * - x2 h3 h33; omega
    rcases sh with hA | hB3 | hB4 | hC
    · refine close_flank_A hτ H fl ?_ cL cR (fun hc => ⟨protL (condI hc) (Or.inl hA),
        protR (condI hc) hA⟩)
      rcases shapeA_slots hA with h | h
      · exact Or.inl (sl4 h)
      · exact Or.inr (sl2 h)
    · obtain ⟨-, -, -, -, -, -, -, -, h2, h4, -⟩ := id hB3
      exact close_flank_B hτ H fl ⟨sl2 h2, sl4 h4⟩ cL cR
        (fun hc => protL (condI hc) (Or.inr (Or.inl hB3)))
    · obtain ⟨-, -, -, -, -, -, -, -, -, h1, h2, h4, -⟩ := id hB4
      exact close_flank_B hτ H fl ⟨sl2 h2, sl4 h4⟩ cL cR
        (fun hc => protL (condI hc) (Or.inr (Or.inr hB4)))
    · have hC' := hC
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, h2, h4, -⟩ := hC'
      refine close_flank_C hτ H fl ⟨sl1 h1, sl2 h2, sl4 h4⟩ cL cR ?_
      intro h2' h7' hh
      apply PJ hC hfl (hvis.mpr ⟨h2', h7'⟩)
      obtain ⟨hl, hr⟩ := hh
      refine ⟨?_, ?_⟩
      · rcases hl with ⟨ha, hw⟩ | ⟨ha, hw⟩
        · exact Or.inl ⟨flag_one haL0 ha, hw⟩
        · refine Or.inr ⟨flag_zero haL1 ha, ?_⟩
          rcases hw with hw | ⟨hw, hl0⟩
          · exact Or.inl hw
          · exact Or.inr ⟨hw, flag_zero hle1 hl0⟩
      · rcases hr with ⟨ha, hw⟩ | ⟨ha, hw⟩
        · exact Or.inl ⟨flag_one haR0 ha, hw⟩
        · refine Or.inr ⟨flag_zero haR1 ha, ?_⟩
          rcases hw with hw | ⟨hw, hr0⟩
          · exact Or.inl hw
          · exact Or.inr ⟨hw, flag_zero hre1 hr0⟩
  ·
    have nl : ¬ q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀ := fun h => hfl (Or.inl h)
    have ni : ¬ s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + τ * V.length :=
      fun h => hfl (Or.inr h)
    obtain ⟨p5L, p5R, pnv⟩ := PN nl ni
    have a3 : wL + 2 * aL ≤ 5 ∧ wR + 2 * aR ≤ 5 := by
      refine ⟨?_, ?_⟩
      · by_cases hA : AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀
        · have x1 := anch.1 hA; have x2 := haL1 hA; clear * - x1 x2; omega
        · have x1 := p5L hA; have x2 := haL0 hA; clear * - x1 x2; omega
      · by_cases hA : AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀
        · have x1 := anch.2 hA; have x2 := haR1 hA; clear * - x1 x2; omega
        · have x1 := p5R hA; have x2 := haR0 hA; clear * - x1 x2; omega
    have H : PrepNums τ I0 I4 I6 IBase n0 n1 n2 n3 n4 n5 n6 n7 n8 nBase wL wR aL aR le re := by
      refine ⟨cnt, b0, b4, b6, bBase, c0, c1, c2, c3, c4, c5, c6, c7, c8, cBase, haLb, haRb, g0.1, g0.2,
        g8.1, g8.2, ?_, ?_, e0, eBase, tw, a3.1, a3.2⟩
      · by_cases h : n2 = 0
        · rw [vL h]; clear * - h; omega
        · clear * - h c2 a3; omega
      · by_cases h : n7 = 0
        · rw [vR h]; clear * - h; omega
        · clear * - h c7 a3; omega
    have fl : n0 = 0 ∧ nBase = 0 := by
      refine ⟨?_, ?_⟩
      · by_contra h; exact nl (hlate.mp (by clear * - h c0; omega))
      · by_contra h; exact ni (hins.mp (by clear * - h cBase; omega))
    have pnB : ∀ base : ℕ,
        ((ShapeA (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∧ base = 2) ∨
          (ShapeB3 (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∧ base = 4) ∨
          ((ShapeB4 (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨
            ShapeC (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄) ∧ base = 5)) →
        n2 = 1 → n7 = 1 → wL + wR + 2 * aL + 2 * aR ≤ base + 4 ∧
          (aL = 0 → aR = 0 → wL + wR ≤ base + 3) := by
      intro base hb h2' h7'
      obtain ⟨q1, q2, q3⟩ := pnv (hvis.mpr ⟨h2', h7'⟩) base hb
      by_cases hA : AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀ <;>
        by_cases hB : AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀
      · have x1 := q1 hA hB; have x2 := haL1 hA; have x3 := haR1 hB
        clear * - x1 x2 x3; omega
      · have x1 := q2 ⟨fun _ => hB, fun _ => hA⟩; have x2 := haL1 hA; have x3 := haR0 hB
        clear * - x1 x2 x3; omega
      · have x1 := q2 ⟨fun h => absurd h hA, fun h => absurd hB h⟩; have x2 := haL0 hA
        have x3 := haR1 hB; clear * - x1 x2 x3; omega
      · obtain ⟨r1, r2⟩ := q3 hA hB
        have x2 := haL0 hA; have x3 := haR0 hB
        refine ⟨by clear * - r1 x2 x3; omega, fun _ _ => ?_⟩
        by_contra hh
        obtain ⟨hl, hr⟩ := r2 (by clear * - r1 hh; omega)
        exact two hl hr
    rcases sh with hA | hB3 | hB4 | hC
    · refine close_noflank (base := 2) hτ H fl (Or.inl ⟨rfl, ?_⟩) a3
        (pnB 2 (Or.inl ⟨hA, rfl⟩))
      rcases shapeA_slots hA with h | h
      · exact Or.inl (sl4 h)
      · exact Or.inr (sl2 h)
    · obtain ⟨-, -, -, -, -, -, -, -, h2, h4, -⟩ := id hB3
      exact close_noflank (base := 4) hτ H fl (Or.inr (Or.inl ⟨rfl, sl2 h2, sl4 h4⟩)) a3
        (pnB 4 (Or.inr (Or.inl ⟨hB3, rfl⟩)))
    · have hB4' := hB4
      obtain ⟨-, -, -, -, -, -, -, -, -, h1, h2, h4, -⟩ := hB4'
      exact close_noflank (base := 5) hτ H fl (Or.inr (Or.inr ⟨rfl, sl1 h1, sl2 h2, sl4 h4⟩)) a3
        (pnB 5 (Or.inr (Or.inr ⟨Or.inl hB4, rfl⟩)))
    · have hC' := hC
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, h2, h4, -⟩ := hC'
      exact close_noflank (base := 5) hτ H fl (Or.inr (Or.inr ⟨rfl, sl1 h1, sl2 h2, sl4 h4⟩)) a3
        (pnB 5 (Or.inr (Or.inr ⟨Or.inr hC, rfl⟩)))

theorem tightPrep_of_namedX {m n τ : ℕ} {Ex : WinX m n τ} (hτ : 12 ≤ τ) (hodd : n % 2 = 1)
    (hn : 36*τ+17 ≤ n) (sup : SupplyX m n τ Ex)
    (pa : PrepAnchorTwo m n τ) (pc : PrepClipFour m n τ) (pr : PrepProtectX m n τ Ex)
    (pj : PrepJoint m n τ) (pnf : PrepNoFlank m n τ) :
    TightPrepNone m n τ ∧ TightPrepOne m n τ ∧ TightPrepBoth m n τ := by
  have key : ∀ (k : ℕ) (s : Final5.Stage3 m n τ (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m)
      (kr mm : ℕ) (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ : Wd m),
      ProdWin s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ →
      Tight s.val V → Prep s.val A'' E B'' → False := by
    intro k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ pw ht hp
    obtain ⟨pre, prod, npref, -, -⟩ := pw
    obtain ⟨X', L₀', M', R₀', s₀', s₃', pp', qq', S₀', S₁', P, w, S, a, v, W₁, W₂, W₃, W₄,
      pw', ps, sh, ex⟩ := sup k s A B A'' E B'' V a₀ a₁ G L R kr mm pre prod npref ht hp
    exact prep_falseX hτ hodd hn pa pc pr pj pnf k s pw' ps sh ex ht
  refine ⟨?_, ?_, ?_⟩ <;>
  · intro k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ pw ht hrow
    exact key k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ pw ht hrow.1

def LeftZeroX (m n : ℕ) (Ex : WinX m n 12) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n 12 (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m),
    PrepSlot s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄ →
    Ex k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v W₁ W₂ W₃ W₄ →
    (q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀ ∨
      s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + 12 * V.length) →
    (ArmsVis s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ ∨
      MidFull s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M W₁ W₂ W₃ W₄ s₀ pp qq S₀) →
    (ShapeA (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨
        ShapeB3 (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨
        ShapeB4 (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄) →
      AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀ →
        VisL s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ s₀ pp qq S₀ →
        armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ = 0

def RightZeroX (m n : ℕ) (Ex : WinX m n 12) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n 12 (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m),
    PrepSlot s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄ →
    Ex k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v W₁ W₂ W₃ W₄ →
    (q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀ ∨
      s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + 12 * V.length) →
    (ArmsVis s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ ∨
      MidFull s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M W₁ W₂ W₃ W₄ s₀ pp qq S₀) →
    ShapeA (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ →
      AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀ →
        VisR s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ →
        armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ = 0

theorem rightZeroX_mono {m n : ℕ} {Ex Ex' : WinX m n 12} (h : ImpX Ex' Ex) (z : RightZeroX m n Ex) :
    RightZeroX m n Ex' := by
  intro k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v W₁ W₂ W₃ W₄ ps ex
  exact z k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v W₁ W₂ W₃ W₄ ps
    (h k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v W₁ W₂ W₃ W₄ ex)

def ToGuards (m n : ℕ) (Ex : WinX m n 12) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n 12 (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m),
    Ex k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v W₁ W₂ W₃ W₄ →
    Guards s.val (s.val.dec (k+1+1)) A'' E B'' V L X s₀ s₃ pp qq

theorem prepProtectX_ofX {m n : ℕ} {Ex : WinX m n 12} (odd : n % 2 = 1) (hn : 449 ≤ n)
    (toG : ToGuards m n Ex) (azL : LeftZeroX m n Ex) (azR : RightZeroX m n Ex) :
    PrepProtectX m n 12 Ex := by
  have az : ∀ (r : ℕ) (s : Final5.Stage3 m n 12 (r+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
      (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m),
      PrepSlot s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
        W₁ W₂ W₃ W₄ →
      Ex r s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v W₁ W₂ W₃ W₄ →
      (q0 s.val (s.val.dec (r+1+1)) A'' E B'' L < s₀ ∨
        s₃ < q0 s.val (s.val.dec (r+1+1)) A'' E B'' L + 12 * V.length) →
      (ArmsVis s.val (s.val.dec (r+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ ∨
        MidFull s.val (s.val.dec (r+1+1)) A'' E B'' V L L₀ M W₁ W₂ W₃ W₄ s₀ pp qq S₀) →
      ((ShapeA (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨
          ShapeB3 (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨
          ShapeB4 (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄) →
        (AnchL s.val (s.val.dec (r+1+1)) A'' E B'' L s₀ S₀ →
          VisL s.val (s.val.dec (r+1+1)) A'' E B'' V L L₀ s₀ pp qq S₀ →
          armL s.val (s.val.dec (r+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ = 0)) ∧
      (ShapeA (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ →
        (AnchR s.val (s.val.dec (r+1+1)) A'' E B'' V L s₀ pp qq S₀ →
          VisR s.val (s.val.dec (r+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ →
          armR s.val (s.val.dec (r+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ = 0)) :=
    fun r s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v W₁ W₂ W₃ W₄
        ps ex fl vm =>
      ⟨azL r s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v W₁ W₂ W₃ W₄
          ps ex fl vm,
        azR r s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v W₁ W₂ W₃ W₄
          ps ex fl vm⟩
  intro r s A B left mid right V a₀ a₁ G L R kr mm X l₀ M r₀ s₀ s₃ pp qq S₀ S₁ P w S a v
    W₁ W₂ W₃ W₄ slot g fl vm
  obtain ⟨hL, hR⟩ := az r s A B left mid right V a₀ a₁ G L R kr mm X l₀ M r₀ s₀ s₃ pp qq S₀ S₁ P w S a v
    W₁ W₂ W₃ W₄ slot g fl vm
  obtain ⟨oL, oR⟩ := Sp12AG.prepOneArmG odd hn r s A B left mid right V a₀ a₁ G L R kr mm X l₀ M r₀ s₀ s₃
    pp qq S₀ S₁ P w S a v W₁ W₂ W₃ W₄ slot (toG r s A B left mid right V a₀ a₁ G L R kr mm X l₀ M r₀ s₀ s₃ pp qq S₀ S₁ P w S a v W₁ W₂ W₃ W₄ g) fl vm
  let d : Sp12P.Window m n r := ⟨s,A,B,left,mid,right,V,a₀,a₁,G,L,R,X,l₀,M,r₀,S₀,S₁,kr,mm,s₀,s₃,
    pp,qq,slot.1.1,slot.2.1⟩
  obtain ⟨A₀, B₀, x, t, y, u, Y, Q, seam⟩ := slot.2.2.2.1
  have o2 : d.ol ≤ 2 := Sp12Q.outer_le _ _
  have o2' : d.orr ≤ 2 := Sp12Q.outer_le _ _
  have wp' : 0 < d.w.length := by
    have wl := (d.patData hn).t_le
    rw [ctxR_τ] at wl
    have ap := ((hyps d.T (by omega) (by decide) (by omega)).1.root_primitive _ (d.patData hn).root).length_pos
    omega
  have wp : 0 < (w0 a₀ a₁ mm).length := wp'
  refine ⟨fun sh => ⟨fun hA => ?_, fun hA hs => ?_⟩, fun sh => ⟨fun hA => ?_, fun hA hs => ?_⟩⟩
  · by_cases vl : VisL s.val (s.val.dec (r+1+1)) left mid right V L l₀ s₀ pp qq S₀
    · exact hL sh hA vl
    · exact armL_zero wp vl
  · by_cases vl : VisL s.val (s.val.dec (r+1+1)) left mid right V L l₀ s₀ pp qq S₀
    · by_cases vr : VisR s.val (s.val.dec (r+1+1)) left mid right V L l₀ M s₀ pp qq S₀
      · have vis : ArmsVis s.val (s.val.dec (r+1+1)) left mid right V L l₀ M s₀ pp qq S₀ := ⟨vl, vr⟩
        have lr := leftRead_of_shape (d := d) hn seam vis sh
        have bs := Sp12W.Win.b_le_s₃ d
        change d.s₃ < d.ev at hs
        have b := protect_leftR_far (d := d) odd hn vis lr (by omega : d.b ≤ d.ev)
        have o1 : ¬ d.leftEnd → d.ol ≤ 1 := fun h => Sp12Q.outer_le_one _ h
        change d.nl ≤ 3 ∧ (d.nl = 3 → d.leftEnd)
        refine ⟨by omega, fun h3 => ?_⟩
        by_contra ne; have := o1 ne; omega
      · exact oL sh hA hs vl vr
    · have z := armL_zero (kr := kr) wp vl
      rw [z]
      exact ⟨by omega, fun h => absurd h (by omega)⟩
  · by_cases vr : VisR s.val (s.val.dec (r+1+1)) left mid right V L l₀ M s₀ pp qq S₀
    · exact hR sh hA vr
    · exact armR_zero wp vr
  · by_cases vr : VisR s.val (s.val.dec (r+1+1)) left mid right V L l₀ M s₀ pp qq S₀
    · by_cases vl : VisL s.val (s.val.dec (r+1+1)) left mid right V L l₀ s₀ pp qq S₀
      · have vis : ArmsVis s.val (s.val.dec (r+1+1)) left mid right V L l₀ M s₀ pp qq S₀ := ⟨vl, vr⟩
        change d.q < d.s₀ at hs
        obtain ⟨F, hF, sF⟩ := Sp12Q.lossR_of_shapeA d hn sh
        have b := protect_right_far (d := d) odd hn seam vis hF sF
          (by dsimp only [Sp12P.Window.c]; omega : d.q ≤ d.c)
        have o1 : ¬ d.rightEnd → d.orr ≤ 1 := fun h => Sp12Q.outer_le_one _ h
        change d.nr ≤ 3 ∧ (d.nr = 3 → d.rightEnd)
        refine ⟨by omega, fun h3 => ?_⟩
        by_contra ne; have := o1 ne; omega
      · exact oR sh hA hs vr vl
    · have z := armR_zero (kr := kr) wp vr
      rw [z]
      exact ⟨by omega, fun h => absurd h (by omega)⟩

theorem burnside_infinite_odd_449_of_X {m n : ℕ} {Ex : WinX m n 12} (hm : 2 ≤ m) (odd : n % 2 = 1)
    (hn : 449 ≤ n) (sup : SupplyX m n 12 Ex) (toG : ToGuards m n Ex)
    (azL : LeftZeroX m n Ex) (azR : RightZeroX m n Ex) :
    Infinite (Burnside m n) := by
  obtain ⟨p₀, p₁, p₂⟩ := tightPrep_of_namedX le_rfl odd (by omega) sup (Sp12P.prepAnchorTwo odd hn)
    (Sp12P.prepClipFour odd hn) (prepProtectX_ofX odd hn toG azL azR) (Sp12Q.prepJoint odd hn)
    (Sp12Q.prepNoFlank_of odd hn (Sp12Q.prepNoFlankAB_of odd hn (Sp12W.prepNoFlankA_proved odd hn))
      (Sp12Q.prepJointEntry hn))
  exact Sp12U.burnside_infinite_449_of_remaining hm odd hn
    (Sp12V.rankTwoProduct_of_smallAdjRun odd hn (Sp12AH.smallAdjRun_proved odd hn))
    (Sp12Y.thickProduct odd hn) p₀ p₁ p₂

def ExS2 (m n : ℕ) : WinX m n 12 :=
  fun k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v W₁ W₂ W₃ W₄ =>
    Sp12AO.GuardsS2 s.val (s.val.dec (k+1+1)) A'' E B'' V L X L₀ M s₀ s₃ pp qq

def ExR (m n : ℕ) : WinX m n 12 :=
  fun k s A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v W₁ W₂ W₃ W₄ =>
    Sp12AO.GuardsS2 s.val (s.val.dec (k+1+1)) A'' E B'' V L X L₀ M s₀ s₃ pp qq ∧
      RemL (ctxR s.val) w a W₄

theorem impX_R_S2 {m n : ℕ} : ImpX (ExR m n) (ExS2 m n) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ex => ex.1

theorem toGuards_R {m n : ℕ} : ToGuards m n (ExR m n) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ex => ex.1.1.1

theorem supplyX_R {m n : ℕ} (odd : n % 2 = 1) (hn : 449 ≤ n) : SupplyX m n 12 (ExR m n) := by
  intro k s A B A'' E B'' V a₀ a₁ G L R kr mm pre prod npref ht hp
  obtain ⟨X, L₀, M, R₀, s₀, s₃, pp, qq, S₀, S₁, pw, g, sr⟩ :=
    prodWinR2_exists s.val (by decide) odd (by omega) s.property.1 pre prod npref
  obtain ⟨P, w, S, a, v, W₁, W₂, W₃, W₄, ps, sh, rl⟩ := prepSlot_existsR s.val le_rfl (by omega) pw sr ht hp
  exact ⟨X, L₀, M, R₀, s₀, s₃, pp, qq, S₀, S₁, P, w, S, a, v, W₁, W₂, W₃, W₄, pw, ps, sh, g, rl⟩

end BurnsideOdd.Sp12AZ
