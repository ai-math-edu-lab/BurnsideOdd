import BurnsideOdd.R557E
import BurnsideOdd.Align36
import BurnsideOdd.TSeam
import BurnsideOdd.AlignC
import BurnsideOdd.RunClsI
import BurnsideOdd.N38
import BurnsideOdd.RunClsB
import BurnsideOdd.ToggleD
import BurnsideOdd.L718B
import BurnsideOdd.ZoneY
import BurnsideOdd.WinLowD
import BurnsideOdd.Cor711S
import BurnsideOdd.GapMid2H
import BurnsideOdd.GapLongI
import BurnsideOdd.ZoneL
import BurnsideOdd.ZoneJ
import BurnsideOdd.CertV
import BurnsideOdd.NLow2C
import BurnsideOdd.CntMid
import BurnsideOdd.CertPos
import BurnsideOdd.P719Count
import BurnsideOdd.Cnt11
import BurnsideOdd.CntMidE
import BurnsideOdd.N37D
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Qify
import BurnsideOdd.P725B
import BurnsideOdd.TwoPowB

namespace BurnsideOdd.Sp718

set_option linter.unusedVariables false

open RankCtx RankR Ind S71 S71b S71c L510 GapMid L718 RunCls

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

private theorem short_at_side {V Y Z P u S D v c : Wd m} {i pp e kr : ℕ}
    (hC : (ctxR T).Axioms) (nr : NonRoot T V) (ht : Tight T V) (rot : Y = V.rotate kr)
    (hu : (ctxR T).LongOcc (5*τ+3) Z P u S) (hv : OccAt (ctxR T) (5*τ+3) Z i v)
    (later : P.length < i) (hd : (ctxR T).Side D)
    (sd : S71d.seg Z (P.length+u.length) pp = D)
    (hstart : P.length+u.length ≤ pp) (reach : pp ≤ i+v.length) (ends : i+v.length ≤ e)
    (per : FracPower Y (S71d.seg Z pp e)) (hc : c ∈ (ctxR T).Root) (fc : FracPower c v) :
    v.length < (3*τ+3)*c.length := by
  have hocc : OccAt (ctxR T) (5*τ+3) Z P.length u := ⟨P,S,hu,rfl⟩
  obtain ⟨b,hb,fb,_⟩ := hocc.root
  have ov := hocc.overlap hC hv later hb fb hc fc
  have lim := Nat.mul_le_mul_left (τ+1) (Nat.min_le_right b.length c.length)
  rw [ctxR_τ] at ov
  obtain ⟨Q,R,hv',hq⟩ := hv
  have eqv : S71d.seg Z i (i+v.length) = v := S71d.seg_eq hv'.1 hq.symm (by rw [hq])
  have vlen := congrArg List.length hv'.1
  simp only [List.length_append,hq] at vlen
  have side := CanAlt.frac_in_side hC hd hc
    (S71.fracPower_infix fc (eqv ▸ S71d.seg_sub Z (Nat.le_max_left i (P.length+u.length)) reach))
    (sd ▸ S71d.seg_sub Z (Nat.le_max_right i (P.length+u.length)) (le_refl pp))
  have periodic := S71.fracPower_infix per (S71d.seg_sub Z (Nat.le_max_right i pp) ends)
  have frac := S71.fracPower_infix fc (eqv ▸ S71d.seg_sub Z (Nat.le_max_left i pp) (le_refl (i+v.length)))
  have small : (S71d.seg Z (max i pp) (i+v.length)).length < (τ+2)*c.length := by
    by_contra! big
    exact not_tight_of_frac T hC nr.1 (fun h => nr.2.2.2 ((mem_root T).1 h)) kr hc
      (rot ▸ periodic) frac big ht
  rw [S71d.length_seg _ (by omega),ctxR_S] at side
  rw [S71d.length_seg _ (by omega)] at small
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at ov lim small ⊢
  omega

open private failedPair_of_four from BurnsideOdd.TSeam in
private theorem failed_in_prefix (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1)
    (hτ : 5 ≤ τ) (hn : 36*τ+18 ≤ n) {d : ℕ} (hd : 7*τ+4 ≤ d)
    {A Z L M R V a₀ a₁ G P u S : Wd m} {kr x : ℕ}
    (decomp : Z = L ++ M ++ R) (can : A ∈ (rankData T (tieCR T) dec).Can) (pre : L <+: A)
    (scan : Z ∈ S47.SCan (ctxR T) ((n : ℚ)-d)) (nr : NonRoot T V) (ht : Tight T V)
    (data : R78Data T V a₀ a₁ G kr τ) (tr : Turned T (tieCR T) Z P u S)
    (pux : P.length+u.length ≤ x)
    (inside : x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 4).length ≤ L.length)
    (bound : x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 8).length ≤ Z.length)
    (spell : S71d.seg Z x (x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 8).length) =
      Pat (V.rotate kr) (w0 a₀ a₁ τ) 8) :
    TSeam.FailedPair T Z A P.length x (V.rotate kr).length (w0 a₀ a₁ τ).length
      (τ*(a₀ ++ a₁).length) L.length := by
  let Y := V.rotate kr
  let w := w0 a₀ a₁ τ
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have D : Loc4.PatD (ctxR T) Y w G (a₀ ++ a₁) := Loc4.patD_rotV T hC nr data
  have full := eq_of_seg spell bound
  have tx : (Z.take x).length = x := by rw [List.length_take]; omega
  have t := D.t_le
  have wy := D.w_le
  have e8 := length_pat Y w 8
  change x + (Pat Y w 8).length ≤ Z.length at bound
  have part := pat_at D.eq (i := 0) (j := 4) (by decide : 0+4 ≤ 8) full
  simp only [tx,Nat.zero_mul,Nat.add_zero] at part
  have h4 := eq_of_seg part (by rw [length_pat]; omega)
  have hκ : ((n : ℚ)-d)+((7*τ+4 : ℕ) : ℚ) ≤ n := by
    have : ((7*τ+4 : ℕ) : ℚ) ≤ d := by exact_mod_cast hd
    linarith
  subst Z
  apply failedPair_of_four T dec hT hodd hτ hn hκ can pre scan nr data tr pux inside h4
  intro b v hv hx
  change x+(4*Y.length+w.length) ≤ b
  by_contra! early
  by_cases he : b+v.length ≤ x+(Pat Y w 8).length
  · obtain ⟨P',S',occ,hb⟩ := hv
    have hit := infix_of_pos (A := (L ++ M ++ R).take x) full occ.1
      (by rw [tx,hb]; omega) (by rw [tx,hb]; exact he)
    exact not_tight_of_occ T hC nr.1 (fun h => nr.2.2.2 ((mem_root T).1 h)) kr
      (by omega) (b := b) ⟨P',S',occ,hb⟩ (S71.fracPower_infix (D.frac 8) hit) ht
  · have ov := Inert.occ_rightK hC D full hv (by rw [tx]; omega) (by rw [tx]; omega)
    rw [tx] at ov
    omega

open private right_six from BurnsideOdd.RightXD in
theorem tightLargeE (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k)
    (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 36 * τ + 18 ≤ n) {d : ℕ} (hd : 7 * τ + 4 ≤ d)
    : Align.FreeCrossB8STightE T dec d 16 := by
  intro A B A' E B' V a₀ a₁ G kr N L₁ R₁ Z L M R s₀ s₁ s₂ s₃ pp qq S₀ S₁ U W ht hP fw ⟨st,side⟩
    cut₁ cut₂ word p0 _ _ p3
  let Y := V.rotate kr
  let w := w0 a₀ a₁ τ
  let q := q0 T dec A' E B' L₁
  let v := N * V.length
  let t := fun s => min (max s q) (q + v)
  by_cases hr : t s₂ ≤ U.length + 10 * Y.length
  · exact right_six T dec hT hodd hτ hn hd (K' := 7) ht fw st cut₁ cut₂ word p0 hr p3
  obtain ⟨inst,nr,data,_,scan,anc,can,noLong⟩ := fw
  have form : P719a.MidForm (ctxR T) M := by
    rcases anc.2.2.2 with ⟨h,_⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩
    · exact (hP h).elim
    · exact h
  obtain ⟨_,_,_,_,_,_,_,_,inM,_⟩ := WinLow.assembleSpace3 T (tieCR T) anc.1 st.1 st.2.1
    st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.2 cut₁ cut₂
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have noFour := midPieceBudget_holds T hC (by omega) M form V nr a₀ a₁ G kr τ data M (List.infix_refl _)
  have D : Loc4.PatD (ctxR T) Y w G (a₀ ++ a₁) := Loc4.patD_rotV T hC nr data
  have hY : Y = w ++ G := D.eq
  have yp : 0 < Y.length := D.ypos
  have wp : 0 < w.length :=
    (Nat.mul_pos (show 0 < (ctxR T).τ by rw [ctxR_τ]; omega)
      (hC.root_primitive _ D.root).length_pos).trans_le D.t_le
  have wy : w.length ≤ Y.length := D.w_le
  have sideFree (S : Wd m) (hs : SideBit T S) : ¬ w <:+: S := by
    intro hit
    have pow := (pw_infix_of_le (a₀ ++ a₁) (le_refl τ) a₀).trans hit
    rcases hs with rfl | ⟨F,hF,hs⟩
    · simpa using hit.length_le.trans_lt (by simpa using wp : ([] : Wd m).length < w.length)
    · exact side_noPow T hC hF hs data.1 pow
  obtain ⟨hs03,hs3C,hpq,hqZ,stretch,side0,side1,turnL,turnR⟩ := st
  change t s₀ ≤ U.length at p0
  change U.length + (Pat Y w 16).length ≤ t s₃ at p3
  change ¬ LongIn T _ q (q + v) at noLong
  let C := Cw T dec A' E B'
  change s₃ ≤ C.length at hs3C
  change C = U ++ Pat Y w 16 ++ W at word
  have atCore (i j : ℕ) (bound : i + j ≤ 16) := pat_at hY (i := i) (j := j) bound word
  have zero : Pat Y w 0 = w := by simp [Pat, GapMid.pw]
  have startCore (i : ℕ) (hi : i ≤ 16) :
      S71d.seg C (U.length + i*Y.length) (U.length + i*Y.length + w.length) = w := by
    simpa only [zero] using atCore i 0 (by omega)
  have len (j : ℕ) := length_pat Y w j
  have l6 := len 6
  have lLarge := len 16
  have l3 := len 3
  have lTop := len 14
  have lower : s₀ ≤ U.length ∧ q ≤ U.length := by dsimp only [t] at p0 p3; omega
  have upper : U.length + (Pat Y w 16).length ≤ s₃ ∧
      U.length + (Pat Y w 16).length ≤ q+v := by dsimp only [t] at p0 p3; omega
  have failR : U.length + 10*Y.length < s₂ := by
    by_contra! h
    apply hr
    change min (max s₂ q) (q+v) ≤ U.length + 10*Y.length
    exact (min_le_left _ _).trans (max_le h (by omega))
  have forceCut (i : ℕ) (hi : i+3 ≤ 16) (lo : s₁ ≤ U.length+i*Y.length)
      (up : U.length+i*Y.length+(Pat Y w 3).length ≤ s₂) : False := by
    apply noFour
    rw [← atCore i 3 hi]
    exact (S71d.seg_sub C lo up).trans inM
  have cutL : U.length + 6*Y.length < s₁ := by
    by_contra! h
    exact forceCut 6 (by decide) h (by omega)
  let c := s₀ + S₀.length
  let b := c + (qq-pp)
  have parts : S71d.seg C s₀ s₃ = S₀ ++ (S71d.seg Z pp qq ++ S₁) := by
    simpa only [List.append_assoc] using stretch
  obtain ⟨first,rest⟩ := GapMid.seg_split C S₀ _ hs03 hs3C parts
  have oldLen := GapMid.length_seg Z hpq hqZ
  have stretchLen := GapMid.length_seg C hs03 hs3C
  rw [parts, List.length_append, List.length_append, oldLen] at stretchLen
  have cs : c ≤ s₃ := by dsimp [c]; omega
  obtain ⟨old,last⟩ := GapMid.seg_split C (S71d.seg Z pp qq) S₁ cs hs3C rest
  rw [oldLen] at old last
  change S71d.seg C c b = S71d.seg Z pp qq at old
  change S71d.seg C b s₃ = S₁ at last
  have firstEnd : c < U.length + w.length := by
    by_contra! bad
    apply sideFree S₀ side0
    have a := startCore 0 (by decide)
    simp only [Nat.zero_mul,Nat.add_zero] at a
    rw [← first, ← a]
    exact S71d.seg_sub C lower.1 bad
  have lastStart : U.length + 16*Y.length < b := by
    by_contra! bad
    apply sideFree S₁ side1
    rw [← last, ← startCore 16 le_rfl]
    exact S71d.seg_sub C bad (by omega)
  have bs : b ≤ s₃ := by dsimp [b,c]; omega
  have cb : c ≤ b := by dsimp [b]; omega
  have eqEnd : pp + (b-c) = qq := by dsimp [b]; omega
  have align {j l : ℕ} (lo : c ≤ j) (hi : j+l ≤ b) :=
    seg_aligned (W := C) (Z := Z) (g := pp) (bs.trans hs3C) cb (by rw [eqEnd]; exact hqZ)
      (by rw [eqEnd]; exact old) lo hi
  have cut := cut₁
  change s₁ = s₀ + (S₀.length + (max pp (min L.length qq) - pp)) at cut
  have cc : c = s₀ + S₀.length := rfl
  have ppL : pp < L.length := by omega
  obtain ⟨P,u,S,E₂,tr,sideE,sideWord⟩ := side ppL (by omega)
  have su := congrArg List.length tr.1.1
  rw [sideWord] at su
  simp only [List.length_append,List.length_drop] at su
  have sideEnd : P.length+u.length+E₂.length = pp := by omega
  have sE : S71d.seg Z (P.length+u.length) pp = E₂ := by
    apply S71d.seg_eq (P := P++u) (Q := Z.drop pp)
    · simpa only [List.append_assoc,sideWord] using tr.1.1
    · rw [List.length_append]
    · rw [List.length_append,sideEnd]
  let j := if c ≤ U.length then U.length else U.length+Y.length
  let x := pp+(j-c)
  have j0 : U.length ≤ j := by dsimp [j]; split <;> omega
  have j1 : j ≤ U.length+Y.length := by dsimp [j]; split <;> omega
  have cj : c ≤ j := by dsimp [j]; split <;> omega
  have ax : x+c = pp+j := by dsimp [x]; omega
  have ey := len 8
  have sy : j+(Pat Y w 8).length ≤ b := by omega
  have jj : S71d.seg C j (j+(Pat Y w 8).length) = Pat Y w 8 := by
    dsimp [j]; split
    · simpa only [Nat.zero_mul,Nat.add_zero] using atCore 0 8 (by decide)
    · simpa only [Nat.one_mul] using atCore 1 8 (by decide)
  have z8 : S71d.seg Z x (x+(Pat Y w 8).length) = Pat Y w 8 := (align cj sy).symm.trans jj
  have zlen : x+(Pat Y w 8).length ≤ Z.length := by omega
  have px4 : x+(Pat Y w 4).length ≤ L.length := by rw [len]; omega
  obtain ⟨kind,seq,σ,i,vi,ci,f,z,_,_,_,_,_,hiZ,_,pi,ix,ent,fin,hci,fc,big,_,far,_,f0,f1,reach,_⟩ :=
    failed_in_prefix T dec hT hodd hτ hn hd anc.1 inst.1.1 (anc.2.1.trans inst.1.2.2.1)
      scan nr ht data tr (by omega) px4 zlen z8
  change i+vi.length < x+Y.length+τ*(a₀++a₁).length at fin
  change x+Y.length < i+vi.length at ent
  change f < x+3*Y.length+w.length at f1
  have tlen : τ*(a₀++a₁).length ≤ w.length := D.t_le
  by_cases aligned : c ≤ U.length
  · have jval : j = U.length := by simp [j,aligned]
    have five := pat_at hY (i := 0) (j := 5) (by decide : 0+5 ≤ 8) (eq_of_seg z8 zlen)
    have tx : (Z.take x).length = x := by rw [List.length_take]; omega
    simp only [tx,Nat.zero_mul,Nat.add_zero] at five
    have preL := anc.2.1.trans inst.1.2.2.1
    have lz : L <+: Z := ⟨M++R,by rw [anc.1,List.append_assoc]⟩
    have cut5 : x+(Pat Y w 5).length ≤ L.length := by rw [len]; omega
    have inA := (seg_pre_eq preL lz cut5).trans five
    have frame := eq_of_seg inA (cut5.trans preL.length_le)
    have atx : (A.take x).length = x := by rw [List.length_take]; have := preL.length_le; omega
    have ov := Inert.occ_rightK hC D frame far (by rw [atx]; omega)
      (by rw [atx]; have := len 5; omega)
    rw [atx,ctxR_τ] at ov
    omega
  · have s0 : U.length ≤ c := Nat.le_of_not_ge aligned
    let e := i+vi.length
    have pe : pp ≤ e := by dsimp [e]; omega
    have boundE : c+(e-pp) ≤ U.length+(Pat Y w 16).length := by dsimp [e]; omega
    have ac := align (le_refl c) (show c+(e-pp) ≤ b by dsimp [e]; omega)
    rw [Nat.sub_self,Nat.add_zero,Nat.add_sub_of_le pe] at ac
    have p0 := atCore 0 16 (by decide)
    simp only [Nat.zero_mul,Nat.add_zero] at p0
    have per : FracPower Y (S71d.seg Z pp e) := by
      rw [← ac]
      exact S71.fracPower_infix (D.frac 16) (p0 ▸ S71d.seg_sub C s0 boundE)
    have small := short_at_side T hC nr ht rfl tr.1 hiZ pi sideE sE (by omega) pe
      (le_refl e) per hci fc
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right ci.length (by omega : 3*τ+3 ≤ 7*τ+4) |>.trans big.le)) small

end BurnsideOdd.Sp718
