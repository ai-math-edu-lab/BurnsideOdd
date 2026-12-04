import BurnsideOdd.Sp12PCaps
import BurnsideOdd.Periodic

namespace BurnsideOdd.Sp12P
open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Loc4 Sp12X Sp12E Sp12U
variable {α : Type*} {C : RankCtx α}

theorem mixed_type2 (ax : C.Axioms) {a c : List α} (ha : a∈C.Root) (hc : c∈C.Root)
    {P S v L D₁ D₂ D₃ u F₁ F₂ F₃ R K W E₁ E₂ E₃ top pre post : List α}
    (comparison : C.Type2 P S v L D₁ D₂ D₃ u F₁ F₂ F₃ R)
    {before after suffix : List α}
    (block : u=before++GapMid.pw c C.τ++suffix)
    (aligned : v=D₂++(before++GapMid.pw c C.τ++after)++E₁)
    (retained : S=E₂++(K++GapMid.pw a C.τ++W)) (facing : C.Tri E₁ E₂ E₃)
    (refCan : top++GapMid.pw c C.τ++(after++E₃++K++GapMid.pw a C.τ++post) ∈ C.Can)
    (inputCan : pre++GapMid.pw a C.τ++W ∈ C.Can) :
    C.Type2 P S v L D₁ D₂ D₃ (before++GapMid.pw c C.τ++after) E₁ E₂ E₃ (K++GapMid.pw a C.τ++W) := by
  have comp := ax.can_mem (P++v++S)
  rw [comparison.hres,block] at comp
  have comp' : (L++D₃++before)++GapMid.pw c C.τ++(suffix++F₃++R) ∈ C.Can := by
    simpa only [List.append_assoc] using comp
  have mid := ax.ih_11 c hc _ _ _ _ C.τ le_rfl comp' refCan
  have mid' : (L++D₃++before++GapMid.pw c C.τ++after++E₃++K)++GapMid.pw a C.τ++post ∈ C.Can := by
    simpa only [List.append_assoc] using mid
  have out := ax.ih_11 a ha _ _ _ _ C.τ le_rfl mid' inputCan
  let rem := before++GapMid.pw c C.τ++after
  let tail := K++GapMid.pw a C.τ++W
  have good : L++D₃++rem++E₃++tail ∈ C.Can := by
    simpa only [rem,tail,List.append_assoc] using out
  have cls : C.cls (P++v++S)=C.cls (L++D₃++rem++E₃++tail) := by
    rw [comparison.hL,aligned,retained]
    simp only [ax.cls_append,←ax.tri_cls _ _ _ comparison.triD,←ax.tri_cls _ _ _ facing,rem,tail,mul_assoc]
  have ne : rem≠[] := by
    intro eq
    have empty := congrArg List.length eq
    simp only [rem,List.length_append,length_pw,List.length_nil] at empty
    by_cases zero : C.τ=0
    · have inc := ax.cor_4_6 c hc c hc
      simp [zero] at inc
    · have := Nat.mul_pos (Nat.pos_of_ne_zero zero) (ax.root_primitive c hc).length_pos
      omega
  exact ⟨comparison.hL,retained,aligned,(ax.can_eq_of_cls _ _ cls).trans (ax.can_of_mem _ good),ne,
    comparison.triD,facing⟩

theorem short_successor {ι : Type*} [DecidableEq ι] {Y : SideSys ι α} {n : ℕ} {a : ι}
    (hn : 449≤n) (ax : Y.Ax) (quant : Y.Quant n 25 24) (ha : a∈Y.labels)
    (off : ∀ σ, Y.Cfg σ → a∉σ → ∀ u B, Y.Side σ a u B → u.length<113*B) :
    Y.Short (thr n 12) mSeq a := by
  intro σ z B cfg side
  have bounds (j : ℕ) : 226≤thr n 12 j ∧ thr n 12 j ≤ 2*(n-137) := by unfold thr;split <;> omega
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
    have positive := Nat.mul_le_mul_right B (show 137≤n by omega)
    omega

theorem short_successor_uncertified {ι : Type*} [DecidableEq ι] {Y : SideSys ι α} {n : ℕ} {a h : ι}
    (hn : 449≤n) (ax : Y.Ax) (quant : Y.Quant n 25 24) (hh : h∈Y.labels)
    (off : ∀ σ, Y.Cfg σ → h∉σ → ∀ u B, Y.Side σ h u B → u.length<113*B) :
    ¬Y.CertR (thr n 12) mSeq a h true :=
  SideSys.not_certR_short (short_successor hn ax quant hh off)

end BurnsideOdd.Sp12P
