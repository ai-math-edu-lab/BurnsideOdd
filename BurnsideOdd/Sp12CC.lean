import BurnsideOdd.Sp12CB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12C

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls

section Intrusion

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

def IntrusionR : Prop :=
  ∀ {V a₀ a₁ G : Wd m} {kr mm : ℕ}, NonRoot T V → R78Data T V a₀ a₁ G kr mm → G ≠ [] →
    ∀ c ∈ (ctxR T).Root, ∀ ι : ℕ,
      FracPower c (w0 a₀ a₁ mm ++ G ++ (w0 a₀ a₁ mm).take ι) →
        ι ≤ (a₀ ++ a₁).length + a₀.length

def IntrusionL : Prop :=
  ∀ {V a₀ a₁ G : Wd m} {kr mm : ℕ}, NonRoot T V → R78Data T V a₀ a₁ G kr mm → G ≠ [] →
    ∀ c ∈ (ctxR T).Root, ∀ ι : ℕ,
      FracPower c ((w0 a₀ a₁ mm).drop ((w0 a₀ a₁ mm).length - ι) ++ G ++ w0 a₀ a₁ mm) →
        ι ≤ (a₀ ++ a₁).length + a₀.length

end Intrusion

theorem space718_12_of_rows {m n : ℕ} (hodd : n % 2 = 1) (hn : 449 ≤ n)
    (two : RankTwoProduct m n 12) (thick : ThickProduct m n 12)
    (u0 : TightUnprepNone m n 12) (u1 : TightUnprepOne m n 12) (u2 : TightUnprepBoth m n 12)
    (p0 : TightPrepNone m n 12) (p1 : TightPrepOne m n 12) (p2 : TightPrepBoth m n 12) :
    R557.Space718 m n 12 :=
  space718_12_of_cases hodd hn (prefixCase12 hodd hn) two thick u0 u1 u2 p0 p1 p2

end BurnsideOdd.Sp12C
