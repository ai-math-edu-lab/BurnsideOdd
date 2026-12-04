import BurnsideOdd.Sp12YArm
import BurnsideOdd.Sp12YPositions

namespace BurnsideOdd.Sp12Y
open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12X
variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))

def Outer (X : Wd m) (base : ℕ) : Prop :=
  ∃ P u S D, Turned T (tieCR T) X P u S ∧ S47.Short (ctxR T) 12 D ∧
    P++u++D <+: X ∧ (P++u++D).length=base

theorem outer_left {X L M C D F : Wd m} {s e p q : ℕ} (hn : 449≤n)
    (st : Align.StretchE T (tieCR T) X L M C s e p q D F) (live : p<L.length) (pos : p<q) :
    Outer T X p := by
  obtain ⟨P,u,S,I,tr,side,len,spell⟩ := left_guard_cut T st live pos
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  exact ⟨P,u,S,I,tr,FinWide.sideBit_short ax (by change 1≤12;decide) le_rfl (Or.inr ⟨I,side,List.infix_refl _⟩),
    ⟨X.drop p,by
      conv_rhs => rw [tr.1.1,spell]
      simp only [List.append_assoc]⟩,by simpa only [List.length_append] using len⟩

theorem outer_right {X L M Y : Wd m} {p q : ℕ} (hn : 449≤n)
    (scan : X∈S47.SCan (ctxR T) ((n:ℚ)-137)) (guard : CoreWide.RightS T X L M p q)
    (live : L.length+M.length<q) (pos : p<q) (pass : Passes (ctxR T) Y) (hit : Y <:+: seg X p q) :
    Outer T (winv (ctxR T).inv X) (X.length-q) := by
  obtain ⟨P,u,S,tr,after,side⟩ := right_guard_cut T guard live pos pass hit
  let inv := (ctxR T).inv
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have H := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-137+88≤n;linarith) scan
  have tr' : Turned T (tieCR T) (winv inv X) (winv inv S) (winv inv u) (winv inv P) :=
    ⟨longOcc_winv ax tr.1,by rw [winv_length];exact (GapMid.turned_winv T (by decide) (by omega) H tr.1).mp tr.2⟩
  have len := congrArg List.length tr.1.1
  simp only [List.length_append] at len
  let D := seg X q P.length
  have dl : D.length=P.length-q := length_seg X after (by omega)
  have ds : S47.Short (ctxR T) 12 D := FinWide.sideBit_short ax (by change 1≤12;decide) le_rfl side
  have eq := GapMid.split3 X after (by omega : P.length≤X.length)
  have drop : X.drop P.length=u++S := by conv_lhs => rw [tr.1.1,List.append_assoc,List.drop_left]
  rw [drop] at eq
  exact ⟨_,_,_,winv inv D,tr',LayLarge.short_winv T ax ds,⟨winv inv (X.take q),by
    conv_rhs => rw [eq]
    simp only [D,inv,winv_append,List.append_assoc]⟩,by simp only [List.length_append,winv_length];omega⟩

def NoEntry (X G W : Wd m) : Prop := ∀ b v, G.length≤b → b<G.length+W.length →
  OccAt (ctxR T) 63 X b v → False

theorem opposite_entry {X G W M R Z Y : Wd m} (eq : X=G++W++M++R++Z)
    (sh : S47.Short (ctxR T) 26 (W++M++R)) (pass : Passes (ctxR T) Y) (hit : Y <:+: R) :
    NoEntry T X G W := by
  obtain ⟨l,r,er⟩ := hit
  have ec : X=G++(W++M++l)++Y++(r++Z) := by rw [eq,←er];simp only [List.append_assoc]
  have sub : (W++M++l)++Y <:+: W++M++R := by
    rw [←er];exact ⟨[],r,by simp only [List.nil_append,List.append_assoc]⟩
  intro b v start stop oc
  exact opposite_no_entry T ec (fun c hc u hu f => sh c hc u (hu.trans sub) f) pass start
    (by simp only [List.length_append];omega) oc

theorem factor_bounds {X G W Y : Wd m} {base e gain : ℕ} {other : Prop}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449≤n)
    (pass : Passes (ctxR T) Y) (sh : S47.Short (ctxR T) 26 W)
    (scan : X∈S47.SCan (ctxR T) ((n:ℚ)-137)) (common : G++W <+: X)
    (flag : e≤1) (gb : gain≤1) (three : CellCap Y W 3)
    (outer : Y <:+: W → Outer T X base ∧ base≤G.length ∧ (e=0 → G.length=base))
    (factor : ∃ A∈(rankData T (tieCR T) (T.dec k)).Can, G++W <+: A)
    (improve : Y <:+: W → other → gain=1 → NoEntry T X G W ∧
      ∃ A∈(rankData T (tieCR T) (T.dec k)).Can, G++W <+: A ∧ NoEntry T A G W) :
    CellCap Y W (2+e) ∧ (Y <:+: W → other → CellCap Y W (2+e-gain)) := by
  by_cases hit : Y <:+: W
  · obtain ⟨⟨P,u,S,D,tr,ds,prf,plen⟩,ge,anchor⟩ := outer hit
    have gg := (List.prefix_append G W).trans common
    have before : P.length≤G.length := by simp only [List.length_append] at plen;omega
    have ea (off : e=0) : G=P++u++D ∧ S47.Short (ctxR T) 12 D := by
      have len := (anchor off).trans plen.symm
      exact ⟨(List.prefix_iff_eq_take.mp gg).trans (by rw [len,←List.prefix_iff_eq_take.mp prf]),ds⟩
    obtain ⟨A,can,pre⟩ := factor
    have basecap := (arm_caps T spec odd hn pass sh scan can tr common pre before ea flag three).1
    refine ⟨basecap,fun _ both => ?_⟩
    by_cases g : gain=0
    · simpa only [g,Nat.sub_zero] using basecap
    obtain ⟨direct,B,bc,bp,input⟩ := improve hit both (by omega)
    have better := (arm_caps T spec odd hn pass sh scan bc tr common bp before ea flag three).2
      (by intro Z hz;rcases (by simpa using hz : Z=X ∨ Z=B) with rfl|rfl;exact direct;exact input)
    simpa only [show 2+e-gain=1+e by omega] using better
  · refine ⟨?_,fun h => (hit h).elim⟩
    intro h
    have pre : Y <+: GapMid.pw Y (2+e+1) := by simpa [GapMid.pw] using (TowerFull.pow_prefix_le (a:=Y) (by omega : 1≤2+e+1))
    exact hit (pre.isInfix.trans h)

end BurnsideOdd.Sp12Y
