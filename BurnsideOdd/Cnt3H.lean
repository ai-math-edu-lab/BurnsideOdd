import BurnsideOdd.Cnt3G

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.Cnt3

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp Cnt7 CntMid Flank Cnt8 Seam3 Six
open Cnt6

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem raise_zoneF {st p e : ℕ} {W : Wd m} (hp : st < p)
    (hz : p ≤ e → ZoneSide T W st e) : p ≤ max e st → ZoneSide T W st (max e st) := by
  intro h
  rw [max_eq_left (by omega : st ≤ e)]
  exact hz (by omega)

theorem sideB_monoF {X L : Wd m} {F : ℕ ≃ ℕ} {Lv : ℕ → Prop} {a b : ℕ}
    (le : a ≤ b) (h : SideB5 T X L F Lv a) : SideB5 T X L F Lv b := by
  have inc : ∀ z, CntB T X L F Lv b z → CntB T X L F Lv a z := by
    rintro z ⟨occ, ⟨i,live,hi,hiz⟩ | hd⟩
    · exact ⟨occ, Or.inl ⟨i,live,lt_of_le_of_lt le hi,hiz⟩⟩
    · exact ⟨occ, Or.inr hd⟩
  rcases h with ⟨one,zero⟩ | ⟨pos,y,lt,dead,lbl,all,last⟩
  · exact Or.inl ⟨fun s hs => one s (fun z hz => inc z (hs z hz)),
      fun s hs => zero s (fun z hz => ⟨inc z (hs z hz).1,(hs z hz).2⟩)⟩
  · exact Or.inr ⟨pos,y,lt,dead,lbl,fun z hz => all z (inc z hz),last⟩

variable (dec : Wd m → Wd m → Dec10 m)

end BurnsideOdd.Cnt3
