import BurnsideOdd.Sp12AZDecide
import BurnsideOdd.Sp12UThree
import BurnsideOdd.Sp12PGrid

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AZ

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12U

section Data

variable {α : Type*}

def Keep (C : RankCtx α) (A : List α) (g q : ℕ) : Prop :=
  ∀ γ z z' B B', γ.Nodup → g ∉ γ → (TState.ofWord C 63 A).Side C γ g z B →
    (TState.ofWord C 63 A).Side C (toggle q γ) g z' B' → z.length = z'.length

def SuccAlt (C : RankCtx α) (A : List α) (g : ℕ) : Prop :=
  ∀ q, succOf g (TState.ofWord C 63 A).labels = some q →
    Keep C A g q ∨ Corners ((TState.ofWord C 63 A).sys C) g q 88 25

def GuardData (C : RankCtx α) (Z A : List α) (g : ℕ) : Prop :=
  ∃ W U V, SharedEnd ((TState.ofWord C 63 Z).sys C) ((TState.ofWord C 63 A).sys C) W U V g ∧
    SuccAlt C A g

end Data

variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))

open private pair_across from BurnsideOdd.Sp12XTwoSep in
theorem iso_raw (hn : 449≤n) {Z Pre Y w G a P u S r : Wd m}
    (D : PatD (ctxR T) Y w G a) (hz : Z = Pre++Pat Y w 3++r)
    (H : (ctxR T).WordHyp 63 Z) (guard : (ctxR T).LongOcc 63 Z P u S)
    (bf : P.length+u.length≤Pre.length)
    (sh : S47.Short (ctxR T) 26 (seg Z (P.length+u.length) (Pre++Pat Y w 3).length)) :
    ∀ q, succOf P.length (TState.ofWord (ctxR T) 63 Z).labels=some q →
      ¬ (TState.ofWord (ctxR T) 63 Z).EssNonIso (ctxR T) P.length q := by
  classical
  let C := ctxR T
  have K := ctxR_std T (by decide) (by omega)
  obtain ⟨rest,shortZ⟩ := Inert.pat_window (Pre:=Pre) (i:=0) (j:=2) D.eq (by decide : 0+2≤3) hz
  simp only [GapMid.pw,List.replicate_zero,List.flatten_nil,List.append_nil] at shortZ
  have cz : Pre++Pat Y w 2 <+: Z := ⟨rest,shortZ.symm⟩
  have y := D.ypos
  have wle := D.w_le
  obtain ⟨l,s,pow⟩ := D.pow
  let F := Y++l
  let X := Pre++F++GapMid.pw a 12
  have sep : C.Sep F := by
    apply sep_mono (Blk.sep_of_pow (C:=ctxR T) (show C.S≤C.τ from le_rfl) D.root (G₀:=l) (G₁:=s))
    change l++_++s <:+: Y++l
    rw [pow,D.eq];exact ((List.prefix_append _ _).trans (List.prefix_append _ _)).isInfix
  have xpre : X <+: Pre++Pat Y w 2 := by
    refine ⟨s++G++w,?_⟩
    have pat : Pat Y w 2=Y++Y++w := by simp [Pat,GapMid.pw,List.append_assoc]
    rw [pat]
    change (Pre++(Y++l)++(List.replicate 12 a).flatten)++(s++G++w)=_
    conv_rhs => rw [show Y++Y++w=Y++(w++G)++w by nth_rw 2 [D.eq]]
    rw [←pow];simp only [List.append_assoc,ctxR_τ]
  obtain ⟨R,ez⟩ := xpre.trans cz
  have pos := (K.ax.root_primitive a D.root).length_pos
  have Xlen : X.length=Pre.length+Y.length+l.length+12*a.length := by simp only [X,F,List.length_append,length_pw];omega
  have plen := congrArg List.length pow
  simp only [List.length_append,length_flatten_replicate,ctxR_τ] at plen
  intro q succ
  obtain ⟨v,ov⟩ := OccAt.of_label K.ax H (succOf_mem _ succ)
  have lt := ofWord_succOf_lt _ (TState.ofWord_sorted K.ax H) succ
  have far := successor_far T (j:=2) K.ax D hz guard bf sh ov lt
  have sp : C.Sep (GapMid.pw a 12) :=
    ⟨_,a,D.root,⟨12,List.infix_refl _⟩,List.infix_refl _,by rw [length_pw];exact le_rfl⟩
  exact pair_across K (by change 4*12+12+2≤63;decide) (ctxR_can_winv T) (ctxR_tri_winv T)
    ez.symm (X:=X) rfl sep sp H ⟨P,S,guard,rfl⟩ ov bf (by omega) succ

theorem oriented_zero (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449≤n)
    {Z A Y w G a P u S S' : Wd m} {raw p far : ℕ}
    (D : PatD (ctxR T) Y w G a) (sp : seg Z p (p+(Pat Y w 3).length)=Pat Y w 3)
    (rp : raw≤p) (four : p+(Pat Y w 3).length≤far) (bound : far≤Z.length)
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-137)) (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (bf : P.length+u.length≤raw)
    (side : S47.Short (ctxR T) 12 (seg Z (P.length+u.length) raw))
    (band : S47.Short (ctxR T) 14 (seg Z raw far))
    (occ' : (ctxR T).LongOcc 63 A P u S')
    (data : GuardData (ctxR T) Z A P.length) : False := by
  have ts : (Z.take p).length=p := by rw [List.length_take];omega
  have eq := L718.eq_of_seg sp (four.trans bound)
  have H := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-137+88≤n;linarith) scan
  have sh : S47.Short (ctxR T) 26 (seg Z (P.length+u.length) (Z.take p++Pat Y w 3).length) := by
    rw [List.length_append,ts,←seg_append Z bf (by omega) (by omega)]
    exact side.append (band.infix (seg_sub Z le_rfl four))
  have iso := iso_raw T hn D eq H turn.1 (by rw [ts];omega) sh
  obtain ⟨W,U,V,h,alt⟩ := data
  exact guard_false T spec odd hn scan can turn occ' h iso alt

namespace Window

open Sp12C Sp12D Sp12E Sp12P Sp12P.Window

variable {r : ℕ} (d : Sp12P.Window m n r)

theorem w_pos (hn : 449 ≤ n) : 0 < d.w.length := by
  have D := d.patData hn
  have := ((hyps d.T (by omega) (by decide) (by omega)).1.root_primitive _ D.root).length_pos
  have ht := D.t_le
  rw [ctxR_τ] at ht
  omega

end Window

end BurnsideOdd.Sp12AZ
