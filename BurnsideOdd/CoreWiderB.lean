import BurnsideOdd.CoreWider

namespace BurnsideOdd.CoreWider

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem old_le_s3 {X L₀ M C : Wd m} {s₀ s₃ pp qq : ℕ} {S₀ S₁ : Wd m}
    (st : WinLow.Stretch T (tieCR T) X L₀ M C s₀ s₃ pp qq S₀ S₁) :
    s₀ + S₀.length + (qq - pp) ≤ s₃ := by
  obtain ⟨hs03,hs3C,hpq,hqZ,stretch,_⟩ := st
  have l := GapMid.length_seg C hs03 hs3C
  rw [stretch] at l
  simp only [List.length_append, GapMid.length_seg X hpq hqZ] at l
  omega

end BurnsideOdd.CoreWider
