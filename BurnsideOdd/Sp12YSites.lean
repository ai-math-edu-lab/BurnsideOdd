import BurnsideOdd.Sp12XTerminal
import BurnsideOdd.Sp12XStream

namespace BurnsideOdd.Sp12Y

open RankCtx RankR S71d GapMid Sp12X

variable {m : ℕ} {C : RankCtx (Fin m × Bool)} {W : Wd m}

def TerminalSites (C : RankCtx (Fin m × Bool)) (W : Wd m) (left right : Prop) : Prop :=
  ∃ sites : Set (Slot (PeriodSlot C) W),
    (∀ p ∈ sites, (left ∧ p.start=0) ∨ (right ∧ p.stop=W.length) ∨
      ∃ c ∈ C.Root, FracPower c (seg W p.start p.stop) ∧ 63*c.length ≤ p.stop-p.start) ∧
    ∀ i j, i≤j → j≤W.length →
      (∀ x, i≤x → x<j → ∀ p ∈ sites, ¬p.hits x) → P719a.Lr (seg W i j)

theorem terminal_sites_spell {left right : Prop} (root : ∃ c, c ∈ C.Root)
    (short : S47.Short C 63 W) (chain : TerminalSites C W left right) :
    ∃ P D S, W=P++D++S ∧ PeriodSlot C P ∧ P719a.Lr D ∧ PeriodSlot C S ∧
      (¬left → P=[]) ∧ (¬right → S=[]) := by
  classical
  obtain ⟨sites,ends,gaps⟩ := chain
  obtain ⟨c,hc⟩ := root
  have nil : PeriodSlot C [] := ⟨c,hc,0,List.nil_infix⟩
  let A := fun i => PeriodSlot C (W.take i) ∧ (i=0 ∨ left)
  let B := fun j => PeriodSlot C (W.drop (W.length-j)) ∧ (j=0 ∨ right)
  have a0 : A 0 := ⟨by simpa using nil,Or.inl rfl⟩
  have b0 : B 0 := ⟨by simpa using nil,Or.inl rfl⟩
  let l := Nat.findGreatest A W.length
  let r := Nat.findGreatest B W.length
  have al : A l := Nat.findGreatest_spec (Nat.zero_le _) a0
  have br : B r := Nat.findGreatest_spec (Nat.zero_le _) b0
  have ll : l≤W.length := Nat.findGreatest_le _
  have rl : r≤W.length := Nat.findGreatest_le _
  let j := max l (W.length-r)
  have lj : l≤j := le_max_left _ _
  have sj : W.length-r≤j := le_max_right _ _
  have jw : j≤W.length := max_le ll (Nat.sub_le ..)
  have gap : P719a.Lr (seg W l j) := by
    apply gaps _ _ lj jw
    intro x lx xj p mem hit
    obtain ⟨start,stop⟩ := hit
    rcases ends p mem with ⟨on,eq⟩ | ⟨on,eq⟩ | ⟨a,ha,fa,high⟩
    · have ap : A p.stop := ⟨by simpa only [seg,eq,List.drop_zero] using p.text,Or.inr on⟩
      have mx : p.stop≤l := Nat.le_findGreatest p.bound ap
      omega
    · have le : p.start≤W.length := p.ordered.trans p.bound
      have bp : B (W.length-p.start) := by
        refine ⟨?_,Or.inr on⟩
        rw [show W.length-(W.length-p.start)=p.start by omega]
        simpa only [seg,eq,List.take_length] using p.text
      have mx : W.length-p.start≤r := Nat.le_findGreatest (Nat.sub_le ..) bp
      dsimp only [j] at xj
      omega
    · have sh := short a ha _ (seg_infix ..) fa
      rw [GapMid.length_seg W p.ordered p.bound] at sh
      omega
  obtain ⟨a,ha,fs⟩ := br.1
  have sub : W.drop j <:+: W.drop (W.length-r) := by
    have e : W.drop j=(W.drop (W.length-r)).drop (j-(W.length-r)) := by
      rw [List.drop_drop,show W.length-r+(j-(W.length-r))=j by omega]
    rw [e]
    exact (List.drop_suffix ..).isInfix
  exact ⟨_,_,_,GapMid.split3 W lj jw,al.1,gap,⟨a,ha,S47.frac_sub fs sub⟩,
    fun no => by rw [al.2.resolve_right no];simp,
    fun no => by
      have e := br.2.resolve_right no
      exact List.drop_eq_nil_of_le (by dsimp [j];omega)⟩

end BurnsideOdd.Sp12Y
