import BurnsideOdd.Tau10.RowConstruction_anchored
import BurnsideOdd.Tau10.RowConstruction_threshold

namespace BurnsideOdd.TenRows.RowConstruction

open Blk RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12C Sp12D Sp12U Sp12AZ

section Data

variable {α : Type*}

def Keep10 (C : RankCtx α) (A : List α) (g q : ℕ) : Prop :=
  ∀ γ z z' B B', γ.Nodup → g ∉ γ → (TState.ofWord C 53 A).Side C γ g z B →
    (TState.ofWord C 53 A).Side C (toggle q γ) g z' B' → z.length = z'.length

def SuccAlt10 (C : RankCtx α) (A : List α) (g : ℕ) : Prop :=
  ∀ q, succOf g (TState.ofWord C 53 A).labels = some q →
    Keep10 C A g q ∨ Corners ((TState.ofWord C 53 A).sys C) g q 74 21

def GuardData10 (C : RankCtx α) (Z A : List α) (g : ℕ) : Prop :=
  ∃ W U V, SharedEnd ((TState.ofWord C 53 Z).sys C) ((TState.ofWord C 53 A).sys C) W U V g ∧
    SuccAlt10 C A g

end Data

section Decision

variable {α : Type*} [LinearOrder α] {C : RankCtx α} {θ : ℕ}

theorem corner_decision10 {n : ℕ} {Z A P u S S' : List α} {W U V : List ℕ}
    (hn : 377 ≤ n) (ax : C.Axioms) (H : C.WordHyp θ Z) (HA : C.WordHyp θ A)
    (top : C.n + 2*C.S + 4*(C.S+C.τ+1) ≤ thr n 10 (mSeq 1))
    (quant : ((TState.ofWord C θ A).sys C).Quant n 21 20)
    (occ : C.LongOcc θ Z P u S) (occ' : C.LongOcc θ A P u S')
    (h : SharedEnd ((TState.ofWord C θ Z).sys C) ((TState.ofWord C θ A).sys C) W U V P.length)
    (iso : ∀ q, succOf P.length (TState.ofWord C θ Z).labels=some q →
      ¬ (TState.ofWord C θ Z).EssNonIso C P.length q)
    (cor : ∀ q, succOf P.length (TState.ofWord C θ A).labels=some q →
      Corners ((TState.ofWord C θ A).sys C) P.length q 74 21)
    (fixed : C.canCfgW θ (thr n 10) mSeq (C.tieC θ (thr n 10) mSeq A) A=[])
    (on : P.length ∈ C.canCfgW θ (thr n 10) mSeq (C.tieC θ (thr n 10) mSeq Z) Z) : False :=
  one_sided_uncert ax H HA top occ occ' h iso
    (fun q s => Threshold.uncertified_of_corners10 hn (HA.sysAx ax) quant s (cor q s)) fixed on

theorem mixed_decision10 {n : ℕ} {Z A P u S S' : List α} {W U V : List ℕ}
    (hn : 377 ≤ n) (ax : C.Axioms) (H : C.WordHyp θ Z) (HA : C.WordHyp θ A)
    (top : C.n + 2*C.S + 4*(C.S+C.τ+1) ≤ thr n 10 (mSeq 1))
    (quant : ((TState.ofWord C θ A).sys C).Quant n 21 20)
    (occ : C.LongOcc θ Z P u S) (occ' : C.LongOcc θ A P u S')
    (h : SharedEnd ((TState.ofWord C θ Z).sys C) ((TState.ofWord C θ A).sys C) W U V P.length)
    (iso : ∀ q, succOf P.length (TState.ofWord C θ Z).labels=some q →
      ¬ (TState.ofWord C θ Z).EssNonIso C P.length q)
    (alt : ∀ q, succOf P.length (TState.ofWord C θ A).labels=some q →
      (∀ γ z z' B B', γ.Nodup → P.length ∉ γ → (TState.ofWord C θ A).Side C γ P.length z B →
        (TState.ofWord C θ A).Side C (toggle q γ) P.length z' B' → z.length=z'.length) ∨
      Corners ((TState.ofWord C θ A).sys C) P.length q 74 21)
    (fixed : C.canCfgW θ (thr n 10) mSeq (C.tieC θ (thr n 10) mSeq A) A=[])
    (on : P.length ∈ C.canCfgW θ (thr n 10) mSeq (C.tieC θ (thr n 10) mSeq Z) Z) : False := by
  cases hs : succOf P.length (TState.ofWord C θ A).labels with
  | none =>
    exact one_sided_decision ax H HA top occ occ' h iso
      (fun q s => by rw [hs] at s; cases s) fixed on
  | some q =>
    rcases alt q hs with k | c
    · refine one_sided_decision ax H HA top occ occ' h iso (fun q' s => ?_) fixed on
      rw [hs] at s
      obtain rfl := Option.some.inj s
      exact k
    · refine corner_decision10 hn ax H HA top quant occ occ' h iso (fun q' s => ?_) fixed on
      rw [hs] at s
      obtain rfl := Option.some.inj s
      exact c

end Decision

section Tower

open Ind S71 S71b S71d GapMid RunCls Sp12C Sp12X

theorem guard_false10 {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377≤n)
    {Z A P u S S' : Wd m} {W U V : List ℕ}
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-115)) (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (occ' : (ctxR T).LongOcc 53 A P u S')
    (h : SharedEnd ((TState.ofWord (ctxR T) 53 Z).sys (ctxR T))
      ((TState.ofWord (ctxR T) 53 A).sys (ctxR T)) W U V P.length)
    (iso : ∀ q, succOf P.length (TState.ofWord (ctxR T) 53 Z).labels=some q →
      ¬ (TState.ofWord (ctxR T) 53 Z).EssNonIso (ctxR T) P.length q)
    (alt : ∀ q, succOf P.length (TState.ofWord (ctxR T) 53 A).labels=some q →
      (∀ γ z z' B B', γ.Nodup → P.length ∉ γ →
        (TState.ofWord (ctxR T) 53 A).Side (ctxR T) γ P.length z B →
        (TState.ofWord (ctxR T) 53 A).Side (ctxR T) (toggle q γ) P.length z' B' →
          z.length=z'.length) ∨
      Corners ((TState.ofWord (ctxR T) 53 A).sys (ctxR T)) P.length q 74 21) : False := by
  classical
  let := fbOrd m
  have K := ctxR_std T (by decide) (by omega)
  have H := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-115+74≤n;linarith) scan
  obtain ⟨HA,fixed⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T (T.dec k) spec odd (by decide) hn can
  exact mixed_decision10 hn K.ax H HA (thr_ok (by decide : 4≤10) (by omega : 32*10+14≤n)).1
    (HA.sysQuant K.ax) turn.1 occ' h iso alt fixed turn.2

end Tower

section Anch

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12U

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

open private pair_across from BurnsideOdd.Sp12XTwoSep in
theorem iso_raw10 (hn : 377≤n) {Z Pre Y w G a P u S r : Wd m}
    (D : PatD (ctxR T) Y w G a) (hz : Z = Pre++Pat Y w 3++r)
    (H : (ctxR T).WordHyp 53 Z) (guard : (ctxR T).LongOcc 53 Z P u S)
    (bf : P.length+u.length≤Pre.length)
    (sh : S47.Short (ctxR T) 22 (seg Z (P.length+u.length) (Pre++Pat Y w 3).length)) :
    ∀ q, succOf P.length (TState.ofWord (ctxR T) 53 Z).labels=some q →
      ¬ (TState.ofWord (ctxR T) 53 Z).EssNonIso (ctxR T) P.length q := by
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
  let X := Pre++F++GapMid.pw a 10
  have sep : C.Sep F := by
    apply sep_mono (Blk.sep_of_pow (C:=ctxR T) (show C.S≤C.τ from le_rfl) D.root (G₀:=l) (G₁:=s))
    change l++_++s <:+: Y++l
    rw [pow,D.eq];exact ((List.prefix_append _ _).trans (List.prefix_append _ _)).isInfix
  have xpre : X <+: Pre++Pat Y w 2 := by
    refine ⟨s++G++w,?_⟩
    have pat : Pat Y w 2=Y++Y++w := by simp [Pat,GapMid.pw,List.append_assoc]
    rw [pat]
    change (Pre++(Y++l)++(List.replicate 10 a).flatten)++(s++G++w)=_
    conv_rhs => rw [show Y++Y++w=Y++(w++G)++w by nth_rw 2 [D.eq]]
    rw [←pow];simp only [List.append_assoc,ctxR_τ]
  obtain ⟨R,ez⟩ := xpre.trans cz
  have pos := (K.ax.root_primitive a D.root).length_pos
  have Xlen : X.length=Pre.length+Y.length+l.length+10*a.length := by simp only [X,F,List.length_append,length_pw];omega
  have plen := congrArg List.length pow
  simp only [List.length_append,length_flatten_replicate,ctxR_τ] at plen
  intro q succ
  obtain ⟨v,ov⟩ := OccAt.of_label K.ax H (succOf_mem _ succ)
  have lt := ofWord_succOf_lt _ (TState.ofWord_sorted K.ax H) succ
  have far := WindowPrefix.successor_far10 T (j:=2) K.ax D hz guard bf sh ov lt
  have sp : C.Sep (GapMid.pw a 10) :=
    ⟨_,a,D.root,⟨10,List.infix_refl _⟩,List.infix_refl _,by rw [length_pw];exact le_rfl⟩
  exact pair_across K (by change 4*10+10+2≤53;decide) (ctxR_can_winv T) (ctxR_tri_winv T)
    ez.symm (X:=X) rfl sep sp H ⟨P,S,guard,rfl⟩ ov bf (by omega) succ

theorem oriented_zero10 (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377≤n)
    {Z A Y w G a P u S S' : Wd m} {raw p far : ℕ}
    (D : PatD (ctxR T) Y w G a) (sp : seg Z p (p+(Pat Y w 3).length)=Pat Y w 3)
    (rp : raw≤p) (four : p+(Pat Y w 3).length≤far) (bound : far≤Z.length)
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-115)) (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (bf : P.length+u.length≤raw)
    (side : S47.Short (ctxR T) 10 (seg Z (P.length+u.length) raw))
    (band : S47.Short (ctxR T) 12 (seg Z raw far))
    (occ' : (ctxR T).LongOcc 53 A P u S')
    (data : GuardData10 (ctxR T) Z A P.length) : False := by
  have ts : (Z.take p).length=p := by rw [List.length_take];omega
  have eq := L718.eq_of_seg sp (four.trans bound)
  have H := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-115+74≤n;linarith) scan
  have sh : S47.Short (ctxR T) 22 (seg Z (P.length+u.length) (Z.take p++Pat Y w 3).length) := by
    rw [List.length_append,ts,←seg_append Z bf (by omega) (by omega)]
    exact side.append (band.infix (seg_sub Z le_rfl four))
  have iso := iso_raw10 T hn D eq H turn.1 (by rw [ts];omega) sh
  obtain ⟨W,U,V,h,alt⟩ := data
  exact guard_false10 T spec odd hn scan can turn occ' h iso alt

end Anch

end BurnsideOdd.TenRows.RowConstruction
