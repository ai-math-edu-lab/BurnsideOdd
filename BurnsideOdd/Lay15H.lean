import BurnsideOdd.Lay15F

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide
  BurnsideOdd.FinWide S47h BurnsideOdd.LayLarge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def TightLatePast15DAt : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr s₀ s₁ s₂ s₃ pp qq : ℕ}
    {S₀ S₁ U W P Q : Wd m},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr τ s₀ s₃ pp qq S₀ S₁ U W →
    SeamZR T A' B' Z L M R → Tight T V →
    q0 T dec A' E B' L₁ < s₀ → q0 T dec A' E B' L₁ + τ*V.length ≤ s₃ →
    s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)) →
    s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq) →
    Cw T dec A' E B' = P ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 11 ++ Q →
    P.length = U.length + 2*V.length →
    U.length + V.length < s₀ →
    V.length < kr % V.length + (w0 a₀ a₁ τ).length →
    P.length + 2*V.length < s₁ → s₁ < P.length + 4*V.length + (w0 a₀ a₁ τ).length →
    P.length + 6*V.length < s₂ → s₂ < P.length + 7*V.length + (w0 a₀ a₁ τ).length →
    ((q0 T dec A' E B' L₁ + τ*V.length < s₀ + S₀.length + (qq - pp) ∧
        P.length + 4*V.length < s₁ ∧ s₂ < P.length + 6*V.length + (w0 a₀ a₁ τ).length ∧
        P.length < s₀ + S₀.length ∧
        TightWide.LeftIsoFail T A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr ∧ SeamZ4 T A' Z L M) ∨
      (q0 T dec A' E B' L₁ + τ*V.length < s₀ + S₀.length + (qq - pp) ∧
        P.length + 7*V.length < s₂ ∧ P.length + 3*V.length < s₁ ∧
        (s₁ < P.length + 3*V.length + (w0 a₀ a₁ τ).length ∨
          (P.length < s₀ + S₀.length ∧ s₁ ≤ P.length + 4*V.length) ∨
          (P.length < s₀ + S₀.length ∧ P.length + 4*V.length < s₁ ∧
            TightWide.LeftIsoFail T A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr ∧ SeamZ4 T A' Z L M)))) →
    False

set_option maxHeartbeats 3200000 in
theorem tightLatePast15C_ofD (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) (rD : TightLatePast15DAt T dec) : TightLatePast15CAt T dec := by
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr s₀ s₁ s₂ s₃ pp qq S₀ S₁ U W P Q win sR tight late past
    cut₁ cut₂ word hP hs0 hroom hs1 hs1' hs2 hs2' alt
  rcases alt with h1 | h2 | h3
  · exact rD win sR tight late past cut₁ cut₂ word hP hs0 hroom hs1 hs1' hs2 hs2' (Or.inl h1)
  · exact rD win sR tight late past cut₁ cut₂ word hP hs0 hroom hs1 hs1' hs2 hs2' (Or.inr h2)
  obtain ⟨h7, h3', hb, hb', -⟩ := h3
  have hτ : 5 ≤ τ := by omega
  have win0 := win
  obtain ⟨fw,bad,stE,rightS,sx,frame,op,leftFl,rightBound,rightFrac,leftFrac⟩ := win
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  obtain ⟨wp, wy, vp⟩ := core_len T dec hτ hn fw
  have tv : τ*V.length = 15*V.length := by rw [h]
  have rm := Nat.mod_lt kr vp
  have l3 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 3
  have l11 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 11
  have ob := old_bounds T dec hτ hn fw stE.1 word (by omega) (by omega)
  exact coreJ_false T dec hT hodd hτ hn win0 sR tight cut₁ cut₂ word (i := 5) (jc := 7)
    (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hs2' (by omega) (by omega)
    (by omega) (by omega) (by omega) hb

def TightEarlyPast15DAt : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr s₀ s₁ s₂ s₃ pp qq : ℕ}
    {S₀ S₁ U W Q : Wd m},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr τ s₀ s₃ pp qq S₀ S₁ U W →
    SeamZR T A' B' Z L M R → Tight T V →
    s₀ ≤ q0 T dec A' E B' L₁ → q0 T dec A' E B' L₁ + τ*V.length ≤ s₃ →
    s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)) →
    s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq) →
    Cw T dec A' E B' = U ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 13 ++ Q →
    V.length < kr % V.length + (w0 a₀ a₁ τ).length →
    U.length + 4*V.length < s₁ → s₁ < U.length + 5*V.length + (w0 a₀ a₁ τ).length →
    U.length + 9*V.length < s₂ → s₂ < U.length + 9*V.length + (w0 a₀ a₁ τ).length →
    q0 T dec A' E B' L₁ + τ*V.length < s₀ + S₀.length + (qq - pp) →
    (s₀ + S₀.length < q0 T dec A' E B' L₁ ∨
      (s₁ < U.length + 4*V.length + (w0 a₀ a₁ τ).length ∧
        TightWide.LeftIsoFail T A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr ∧ SeamZ4 T A' Z L M)) →
    False

set_option maxHeartbeats 3200000 in
theorem tightEarlyPast15C_ofD (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) (rD : TightEarlyPast15DAt T dec) : TightEarlyPast15CAt T dec := by
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr s₀ s₁ s₂ s₃ pp qq S₀ S₁ U W Q win sR tight early past
    cut₁ cut₂ word hroom hs1 hs1' hs2 hs2' hbd left
  by_cases bp : q0 T dec A' E B' L₁ + τ*V.length < s₀ + S₀.length + (qq - pp)
  · exact rD win sR tight early past cut₁ cut₂ word hroom hs1 hs1' hs2 hs2' bp left
  have hτ : 5 ≤ τ := by omega
  have win0 := win
  obtain ⟨fw,bad,stE,rightS,sx,frame,op,leftFl,rightBound,rightFrac,leftFrac⟩ := win
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  obtain ⟨wp, wy, vp⟩ := core_len T dec hτ hn fw
  have tv : τ*V.length = 15*V.length := by rw [h]
  have rm := Nat.mod_lt kr vp
  have l3 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 3
  have lUpper := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 13
  have ob := old_bounds T dec hτ hn fw stE.1 word (by omega) (by omega)
  exact coreJ_false T dec hT hodd hτ hn win0 sR tight cut₁ cut₂ word (i := 6) (jc := 9)
    (by norm_num) (by norm_num) (by omega) (by omega) (by omega) hs2' (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)

end BurnsideOdd.Lay15
