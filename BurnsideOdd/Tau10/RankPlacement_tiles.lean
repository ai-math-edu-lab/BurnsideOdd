import BurnsideOdd.Tau10.RankPlacement_placement
import BurnsideOdd.Sp12YTerminal

namespace BurnsideOdd.RankPlacement

open RankCtx RankR Ind S71d GapMid RunCls Sp12C Sp12X Sp12Y

variable {m n : ℕ} {C : RankCtx (Fin m × Bool)}

def Tiles (C : RankCtx (Fin m × Bool)) (W : Wd m) (p k : ℕ) : Prop :=
  ∃ ts : List (Wd m × Bool), (ts.map Prod.fst).flatten = W ∧ ts.length ≤ k ∧
    (ts.filter Prod.snd).length ≤ p ∧
    ∀ t ∈ ts, if t.2 then PeriodSlot C t.1 else P719a.Lr t.1

theorem Tiles.append {A B : Wd m} {p q k l : ℕ} (a : Tiles C A p k) (b : Tiles C B q l) :
    Tiles C (A++B) (p+q) (k+l) := by
  obtain ⟨as,ae,ak,ap,ac⟩ := a
  obtain ⟨bs,be,bk,bp,bc⟩ := b
  refine ⟨as++bs,by simp [ae,be],by simpa using Nat.add_le_add ak bk,
    by simpa [List.filter_append] using Nat.add_le_add ap bp,?_⟩
  intro t ht
  exact (List.mem_append.mp ht).elim (ac t) (bc t)

private theorem runTiles {W : Wd m} (h : P719a.Lr W) : Tiles C W 0 1 := by
  exact ⟨[(W,false)],by simp,by simp,by simp,by simpa using h⟩

private theorem fracTiles {W : Wd m} (h : PeriodSlot C W) : Tiles C W 1 1 := by
  exact ⟨[(W,true)],by simp,by simp,by simp,by simpa using h⟩

theorem Tiles.mono {W : Wd m} {p k p' k' : ℕ} (t : Tiles C W p k) (hp : p≤p') (hk : k≤k') :
    Tiles C W p' k' := by
  obtain ⟨ts,e,l,f,ok⟩ := t
  exact ⟨ts,e,l.trans hk,f.trans hp,ok⟩

private theorem seamTiles {D F E W : Wd m} (ld : P719a.Lr D) (pf : P719a.Lr F ∨ PeriodSlot C F)
    (le : P719a.Lr E) (hit : W <:+: D++F++E) : Tiles C W 1 3 := by
  obtain ⟨df,e,rfl,hdf,he⟩ := Sp12C.infix_append_split hit
  obtain ⟨d,f,rfl,hd,hf⟩ := Sp12C.infix_append_split hdf
  have ft : Tiles C f 1 1 := by
    rcases pf with r | ⟨c,hc,fr⟩
    · exact (runTiles (P719a.lr_infix r hf)).mono (by decide) le_rfl
    · exact fracTiles ⟨c,hc,S47.frac_sub fr hf⟩
  exact ((runTiles (P719a.lr_infix ld hd)).append ft).append (runTiles (P719a.lr_infix le he))

variable {T : TowerFull m n 10 0 (1 : ℕ∞)} {A' E B' V : Wd m} {q : ℕ}

end BurnsideOdd.RankPlacement
