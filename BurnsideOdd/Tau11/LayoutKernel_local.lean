import BurnsideOdd.Sp12AZOff

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLK7

open RankCtx RankR Sp12C Sp12P Sp12AZ

variable {ι α : Type*} [DecidableEq ι]

theorem short_successor11 {Y : SideSys ι α} {n : ℕ} {a : ι}
    (hn : 413 ≤ n) (ax : Y.Ax) (quant : Y.Quant n 23 22) (ha : a ∈ Y.labels)
    (off : ∀ σ, Y.Cfg σ → a ∉ σ → ∀ u B, Y.Side σ a u B → u.length < 104*B) :
    Y.Short (thr n 11) mSeq a := by
  intro σ z B cfg side
  have bounds (j : ℕ) : 208 ≤ thr n 11 j ∧ thr n 11 j ≤ 2*(n-126) := by unfold thr; split <;> omega
  constructor
  · intro h p
    have := off _ cfg h _ _ side
    have := Nat.mul_le_mul_right B (bounds (mSeq p)).1
    omega
  · intro h p
    obtain ⟨u,D,ou⟩ := ax.exists_side ha (cfg.1.erase a)
    have eq := (ax.root ha cfg.1 (cfg.1.erase a) side ou).1
    have small := off _ (cfg.erase a) (not_mem_erase_self cfg.1 a) _ _ ou
    have sum := (quant.compl ha cfg.1 cfg.2 h side ou).1
    have ceil := Nat.mul_le_mul_right B (bounds (mSeq p)).2
    rw [Nat.mul_assoc,Nat.sub_mul] at ceil
    subst D
    have positive := Nat.mul_le_mul_right B (show 126 ≤ n by omega)
    omega

theorem short_successor_uncertified11 {Y : SideSys ι α} {n : ℕ} {a h : ι}
    (hn : 413 ≤ n) (ax : Y.Ax) (quant : Y.Quant n 23 22) (hh : h ∈ Y.labels)
    (off : ∀ σ, Y.Cfg σ → h ∉ σ → ∀ u B, Y.Side σ h u B → u.length < 104*B) :
    ¬ Y.CertR (thr n 11) mSeq a h true :=
  SideSys.not_certR_short (short_successor11 hn ax quant hh off)

theorem uncertified_of_corners11 {Y : SideSys ι α} {n : ℕ} (hn : 413 ≤ n) (ax : Y.Ax)
    (quant : Y.Quant n 23 22) {g h : ι} (hg : succOf g Y.labels = some h)
    (cor : Corners Y g h 81 23) : ¬ Y.CertR (thr n 11) mSeq g h true :=
  short_successor_uncertified11 hn ax quant (succOf_mem _ hg) (off_of_corners ax hg cor)

end BurnsideOdd.CLK7
