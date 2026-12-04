import BurnsideOdd.CoreWideC

namespace BurnsideOdd.TightWide

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def LeftIsoFail (A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m) (kr : ℕ) : Prop :=
  ∃ (P u S D z : Wd m) (pp x f : ℕ),
    Turned T (tieCR T) Z P u S ∧ (ctxR T).Side D ∧
    S = D ++ Z.drop pp ∧ P.length+u.length ≤ pp ∧ pp ≤ x ∧
    S71d.seg Z x (x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length) = Pat (V.rotate kr) (w0 a₀ a₁ τ) 3 ∧
    FracPower (V.rotate kr) (S71d.seg Z pp (x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length)) ∧
    (∃ B J : Wd m, V.rotate kr = B++J ∧ 0 < B.length ∧ B.length < τ*(a₀++a₁).length ∧
      S71d.seg Z pp x = J) ∧
    x+3*(V.rotate kr).length < L.length ∧
    L.length < x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length ∧
    succOf P.length (TState.ofWord (ctxR T) (5*τ+3) A).labels = some f ∧
    OccAt (ctxR T) (5*τ+3) A f z ∧
    x+(V.rotate kr).length < f ∧ f < x+(V.rotate kr).length+τ*(a₀++a₁).length ∧
    x+(V.rotate kr).length+(w0 a₀ a₁ τ).length < f+2*(a₀++a₁).length ∧
    L.length < x+3*(V.rotate kr).length+2*(a₀++a₁).length ∧
    (FracPower (a₀++a₁) z → G = [] ∧ f < pp+2*(τ*(a₀++a₁).length)) ∧
    L.length ≤ f+z.length ∧
    (TState.ofWord (ctxR T) (5*τ+3) A).EssNonIso (ctxR T) P.length f

open private no_later exclude_four from BurnsideOdd.SpBroaderB in
open private compare_three isolate_same far_tails from BurnsideOdd.SpBroadD in
theorem exclude_three_at (dec : Wd m → Wd m → Dec10 m) (hT : T.toTower.RelSpecUpTo k)
    (hodd : n%2=1) (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {d : ℕ} (hd : 7*τ+4 ≤ d)
    {A B A' E' B' Z L M R L₁ R₁ V a₀ a₁ G P u S E : Wd m} {kr x pp : ℕ}
    (depth : d=11*τ+5)
    (iso : ¬ LeftIsoFail T A B A' E' B' V a₀ a₁ G L₁ R₁ Z L M R kr)
    (fw : FreeWin T dec d A B A' E' B' V a₀ a₁ G kr τ τ L₁ R₁ Z L M R)
    (can : A ∈ (rankData T (tieCR T) dec).Can) (lz : L <+: Z) (la : L <+: A)
    (scan : Z ∈ S47.SCan (ctxR T) ((n : ℚ)-d))
    (nr : NonRoot T V) (ht : Tight T V) (data : R78Data T V a₀ a₁ G kr τ)
    (turn : Turned T (tieCR T) Z P u S) (side : (ctxR T).Side E)
    (old : S71d.seg Z (P.length+u.length) pp = E)
    (pu : P.length+u.length ≤ pp) (px : pp ≤ x)
    (sideWord : S = E ++ Z.drop pp)
    (clip : L.length < x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length →
      ∃ B J : Wd m, V.rotate kr = B++J ∧ 0 < B.length ∧ B.length < τ*(a₀++a₁).length ∧
        S71d.seg Z pp x = J)
    (past : x+3*(V.rotate kr).length < L.length)
    (bound : x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length ≤ Z.length)
    (spell : S71d.seg Z x (x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length) =
      Pat (V.rotate kr) (w0 a₀ a₁ τ) 3)
    (period : FracPower (V.rotate kr)
      (S71d.seg Z pp (x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length))) : False := by
  let D := Loc4.patD_rotV T (ctxR_std T (by omega) (by omega)).ax nr data
  let Y := V.rotate kr
  let w := w0 a₀ a₁ τ
  let e := L.length
  have cut : x+3*Y.length < e := past
  have lim := length_pat Y w 3
  have long := length_pat Y w 2
  have hD : w.length ≤ Y.length := D.w_le
  have lenZ := lz.length_le
  have lenA := la.length_le
  change x+(Pat Y w 3).length ≤ Z.length at bound
  change S71d.seg Z x (x+(Pat Y w 3).length) = Pat Y w 3 at spell
  have z4 := eq_of_seg spell bound
  have preX : (Z.take x).length = x := by rw [List.length_take]; omega
  have z2 := pat_at D.eq (i := 0) (j := 2) (by decide : 0+2 ≤ 3) z4
  simp only [preX,Nat.zero_mul,Nat.add_zero] at z2
  change S71d.seg Z x (x+(Pat Y w 2).length) = Pat Y w 2 at z2
  have full := eq_of_seg z2 (by omega)
  have qpre : Z.take x ++ Pat Y w 2 <+: Z.take e :=
    List.prefix_of_prefix_length_le ⟨_,full.symm⟩ (List.take_prefix _ _) (by
      rw [List.length_append,preX,List.length_take]; omega)
  obtain ⟨X,eqX⟩ := qpre
  have Qz : (Z.take e).length = e := by rw [List.length_take]; omega
  have za : Z.take e = A.take e := by
    obtain ⟨Rz,eqz⟩ := lz
    obtain ⟨Ra,eqa⟩ := la
    rw [← eqz,← eqa,List.take_append_of_le_length (le_refl e),List.take_append_of_le_length (le_refl e)]
  have pref : P++u <+: Z.take e := List.prefix_of_prefix_length_le ⟨S,turn.1.1.symm⟩
    (List.take_prefix _ _) (by rw [Qz,List.length_append]; omega)
  obtain ⟨F,eqF⟩ := pref
  have ez : (P++u++F) ++ Z.drop e = Z := by rw [eqF,List.take_append_drop]
  have ea : (P++u++F) ++ A.drop e = A := by rw [eqF,za,List.take_append_drop]
  have es : F++Z.drop e = S := List.append_cancel_left (as := P++u)
    (by simpa only [List.append_assoc] using ez.trans turn.1.1)
  have hκ : ((n : ℚ)-d)+((7*τ+4 : ℕ) : ℚ) ≤ n := by
    have : ((7*τ+4 : ℕ) : ℚ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨HA,fix⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T dec hT hodd hτ hn can

  by_cases four : x+(Pat Y w 3).length ≤ L.length
  · exact exclude_four T dec hT hodd hτ hn hd can lz la scan nr ht data turn side old pu px four spell period
  have key := compare_three T hτ hn D (eqF.trans eqX.symm) (by rw [preX]; omega)
    (ez.symm ▸ GapMid.wordHyp_Z T hτ hκ scan) (ea.symm ▸ HA)
    (by rw [ez,es]; exact turn.1)
    (by
      intro i v vi later ends
      rw [eqF,Qz] at ends
      rw [ez] at vi
      exact no_later T (ctxR_std T (by omega) (by omega)).ax nr ht turn.1 side old
        (by omega) period vi later (ends.le.trans (Nat.lt_of_not_ge four).le))
    (by
      intro J hj f z sf hz lo hi reaches
      rw [eqF,Qz] at reaches
      rw [preX] at lo hi
      rcases hj with rfl | rfl
      · rw [ez] at hz
        by_cases ends : f+z.length ≤ x+(Pat Y w 3).length
        · exact (no_later T (ctxR_std T (by omega) (by omega)).ax nr ht turn.1 side old
            (by omega) period hz (by omega) ends).elim
        · have far := Inert.occ_rightK (ctxR_std T (by omega) (by omega)).ax D z4 hz
              (by rw [preX]; exact (Nat.le_add_right x _).trans lo.le) (by
                rw [preX]; change x+(3*Y.length+w.length) ≤ f+z.length
                rw [← lim]; exact (Nat.lt_of_not_ge ends).le)
          rw [preX,ctxR_τ] at far
          change x+(3*Y.length+w.length) < f+Y.length+τ*(a₀++a₁).length at far
          change f < x+Y.length+τ*(a₀++a₁).length at hi
          have ta := D.t_le
          change τ*(a₀++a₁).length ≤ w.length at ta
          omega
      · rw [ea] at sf hz ⊢
        subst d
        have p := pat_at D.eq (i := 1) (j := 2) (by decide : 1+2 ≤ 3) z4
        simp only [preX,Nat.one_mul] at p
        change S71d.seg Z (x+Y.length) (x+Y.length+(Pat Y w 2).length) = _ at p
        have pat := eq_of_seg p (by omega)
        have lpre : (Z.take (x+Y.length)).length = x+Y.length := by rw [List.length_take]; omega
        have tw : τ*(a₀++a₁).length ≤ w.length := D.t_le
        have tails := far_tails T (ctxR_std T (by omega) (by omega)).ax hτ nr data lz la pat
          (by rw [lpre]; change f < x+Y.length+w.length; change f < x+Y.length+_ at hi; omega)
          (by rw [lpre]; change x+Y.length+2*Y.length < L.length; change x+3*Y.length < L.length at past; omega)
          reaches hz
        rw [lpre] at tails
        by_cases pairRoom : FracPower (a₀++a₁) z ∧ pp+2*(τ*(a₀++a₁).length) ≤ f
        · have perA : FracPower Y (S71d.seg A pp e) := by
            rw [seg_pre_eq la lz (le_refl e)]
            exact S71.fracPower_infix period (S71d.seg_sub Z le_rfl (Nat.lt_of_not_ge four).le)
          have hu : (ctxR T).LongOcc (5*τ+3) ((P++u++F)++Z.drop e) P u (F++Z.drop e) := by
            rw [ez,es]; exact turn.1
          obtain ⟨S',near⟩ := L519.longOcc_common_prefix (R' := A.drop e) hu
            (by rw [eqF,Qz]; omega)
          rw [ea] at near
          apply isolate_same T hτ hn data.1 pairRoom.1 HA near hz sf perA lenA pu pairRoom.2
              (tw.trans hD) _ reaches
          change f < x+Y.length+τ*(a₀++a₁).length at hi; omega
        have sameCase (same : FracPower (a₀++a₁) z) : G=[] ∧ f < pp+2*(τ*(a₀++a₁).length) := by
          change x+Y.length < f at lo
          change f < x+Y.length+τ*(a₀++a₁).length at hi
          change x+3*Y.length < L.length at past
          have stop := Nat.lt_of_not_ge four
          rw [lim] at stop
          have fo := Sp718.far_overlap T (ctxR_std T (by omega) (by omega)).ax nr data la lz pat
            (by rw [lpre]; exact lo) (by rw [lpre]; change f < x+Y.length+w.length; clear * - hi tw; omega)
            (by rw [lpre]
                have yl : Y.length=V.length := List.length_rotate _ _
                clear * - yl past stop; omega)
            (by rw [lpre]; change L.length ≤ x+Y.length+2*V.length+w.length
                have yl : Y.length=V.length := List.length_rotate _ _
                clear * - yl past stop; omega)
            hz reaches data.1 same
          exact ⟨fo.2.2 ⟨0,by simp⟩,Nat.lt_of_not_ge (fun ge => pairRoom ⟨same,ge⟩)⟩
        exact fun hE => iso ⟨P, u, S, E, z, pp, x, f, turn, side, sideWord, pu, px, spell, period,
          clip (Nat.lt_of_not_ge four), past, Nat.lt_of_not_ge four, sf, hz, lo, hi, tails.1, (by
            change L.length < x+3*Y.length+2*(a₀++a₁).length
            have h := tails.2
            change L.length < x+Y.length+2*Y.length+2*(a₀++a₁).length at h; omega), sameCase,
          reaches, hE⟩)
    (show GapMid.pw (a₀++a₁) τ <+: w from List.prefix_append _ _)
  rw [ez,ea,fix] at key
  exact List.not_mem_nil (key.mp turn.2)

theorem left_three_at (hT : T.toTower.RelSpecUpTo k)
    (hodd : n%2=1) (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {d : ℕ} (hd : 7*τ+4 ≤ d)
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R S₀ S₁ U W : Wd m}
    {kr K s₀ s₁ s₃ pp qq : ℕ} (six : 6 ≤ K) (iso : ¬ LeftIsoFail T A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr) (depth : d=11*τ+5) (ht : Tight T V)
    (fw : FreeWin T dec d A B A' E B' V a₀ a₁ G kr τ τ L₁ R₁ Z L M R)
    (stE : Align.StretchE T (tieCR T) Z L M (Cw T dec A' E B') s₀ s₃ pp qq S₀ S₁)
    (cut₁ : s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)))
    (word : Cw T dec A' E B' = U ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) K ++ W)
    (p0 : min (max s₀ (q0 T dec A' E B' L₁)) (q0 T dec A' E B' L₁+τ*V.length) ≤ U.length)
    (p3 : U.length+(Pat (V.rotate kr) (w0 a₀ a₁ τ) K).length ≤
      min (max s₃ (q0 T dec A' E B' L₁)) (q0 T dec A' E B' L₁+τ*V.length))
    (late : q0 T dec A' E B' L₁ ≤ s₀+S₀.length)
    (cutL : U.length + 4*(V.rotate kr).length < s₁) : False := by
  obtain ⟨st,side⟩ := stE
  let Y := V.rotate kr
  let w := w0 a₀ a₁ τ
  let q := q0 T dec A' E B' L₁
  let v := τ * V.length
  let t := fun s => min (max s q) (q + v)
  have fw0 := fw
  obtain ⟨inst,nr,data,window,scan,anc,can,noLong⟩ := fw
  have hC := (hyps T (by omega) (by omega) (by omega)).1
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
  change U.length + (Pat Y w K).length ≤ t s₃ at p3
  change ¬ LongIn T _ q (q + v) at noLong
  let C := Cw T dec A' E B'
  change s₃ ≤ C.length at hs3C
  change C = U ++ Pat Y w K ++ W at word
  have atCore (i j : ℕ) (bound : i + j ≤ K) := pat_at hY (i := i) (j := j) bound word
  have zero : Pat Y w 0 = w := by simp [Pat, GapMid.pw]
  have startCore (i : ℕ) (hi : i ≤ K) :
      S71d.seg C (U.length + i*Y.length) (U.length + i*Y.length + w.length) = w := by
    simpa only [zero] using atCore i 0 (by omega)
  have len (j : ℕ) := length_pat Y w j
  have lK := len K
  have reach := Nat.mul_le_mul_right Y.length six
  change U.length + 4*Y.length < s₁ at cutL
  have lower : s₀ ≤ U.length ∧ q ≤ U.length := by dsimp only [t] at p0 p3; omega
  have upper : U.length + (Pat Y w K).length ≤ s₃ ∧
      U.length + (Pat Y w K).length ≤ q+v := by dsimp only [t] at p0 p3; omega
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
    have a := startCore 0 (Nat.zero_le _)
    simp only [Nat.zero_mul,Nat.add_zero] at a
    rw [← first, ← a]
    exact S71d.seg_sub C lower.1 bad
  have lastStart : U.length + K*Y.length < b := by
    by_contra! bad
    apply sideFree S₁ side1
    rw [← last, ← startCore K le_rfl]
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
  have j1 : j ≤ U.length+Y.length := by dsimp [j]; split <;> omega
  let x := pp+(j-c)
  have cj : c ≤ j := by dsimp [j]; split <;> omega
  have ax : x+c = pp+j := by dsimp [x]; omega
  have size := len 3
  have sy : j+(Pat Y w 3).length ≤ b := by omega
  have jj : S71d.seg C j (j+(Pat Y w 3).length) = Pat Y w 3 := by
    dsimp [j]; split
    · simpa only [Nat.zero_mul,Nat.add_zero] using atCore 0 3 (by omega)
    · simpa only [Nat.one_mul] using atCore 1 3 (by omega)
  have text := (align cj sy).symm.trans jj
  have toL : x+3*Y.length < L.length := by omega
  have clip (short : L.length < x+(Pat Y w 3).length) :
      ∃ B J : Wd m, Y = B++J ∧ 0 < B.length ∧ B.length < τ*(a₀++a₁).length ∧ seg Z pp x = J := by
    have clipped : ¬ c ≤ U.length := by
      intro intact
      have j0 : j = U.length := by simp [j,intact]
      omega
    have j0 : j=U.length+Y.length := by simp [j,clipped]
    have core0 := startCore 0 (Nat.zero_le _)
    simp only [Nat.zero_mul,Nat.add_zero] at core0
    have pow0 := (seg_split C (GapMid.pw (a₀++a₁) τ) a₀ (Nat.le_add_right _ _)
      (show U.length+w.length ≤ C.length by omega) core0).1
    rw [length_pw] at pow0
    have bound0 : c < U.length+τ*(a₀++a₁).length := by
      by_contra! end0
      have hit : GapMid.pw (a₀++a₁) τ <:+: S₀ := first ▸ pow0 ▸ seg_sub C lower.1 end0
      rcases side0 with rfl | ⟨E,hE,sub⟩
      · simpa [c] using clipped (by simp [c]; exact lower.1)
      · exact side_noPow T hC hE sub data.1 hit
    have atY := atCore 0 1 (by omega)
    simp only [Nat.zero_mul,Nat.add_zero,pat_one] at atY
    have wholeY := (seg_split C Y w (Nat.le_add_right _ _) (show U.length+(Y++w).length ≤ C.length by
      rw [List.length_append]; omega) atY).1
    have splitY : Y = seg C U.length c ++ seg C c j := by
      rw [← wholeY,j0,seg_append C (Nat.le_of_not_ge clipped) (by omega) (by omega)]
    have aligned := align (Nat.le_refl c) (show c+(j-c) ≤ b by omega)
    rw [Nat.sub_self,Nat.add_zero,Nat.add_sub_of_le cj] at aligned
    have blen := GapMid.length_seg C (Nat.le_of_not_ge clipped) (show c ≤ C.length by omega)
    exact ⟨_,_,splitY,by omega,by omega,aligned.symm⟩
  have lz : L <+: Z := ⟨M++R,by rw [anc.1,List.append_assoc]⟩
  apply exclude_three_at T dec hT hodd hτ hn hd depth iso fw0 inst.1.1 lz (anc.2.1.trans inst.1.2.2.1)
    scan nr ht data tr sideE sE (by omega) (by dsimp [x]; omega) sideWord clip toL (by change x+(Pat Y w 3).length ≤ Z.length; omega) text
  let e := x+(Pat Y w 3).length
  have pe : pp ≤ e := by dsimp [e,x]; omega
  have same := align (le_refl c) (show c+(e-pp) ≤ b by dsimp [e]; omega)
  rw [Nat.sub_self,Nat.add_zero,Nat.add_sub_of_le pe] at same
  change FracPower Y (S71d.seg Z pp e)
  rw [← same]
  have decomp := P719.decomp C A' B'
  change P719.dM C A' B' = _ at window
  rw [window] at decomp
  have whole : C = (P719.lcp C A' ++ L₁) ++ GapMid.pw V τ ++ (R₁ ++ P719.dQ C A' B') := by
    simpa only [List.append_assoc] using decomp
  have winSpell : S71d.seg C q (q+v) = GapMid.pw V τ := by
    apply S71d.seg_eq whole <;> simp [q,q0,off,v,C]
  apply S71b.fracPower_rotate nr.1.length_pos _ kr
  apply S71.fracPower_infix (show FracPower V (GapMid.pw V τ) from ⟨τ,List.infix_refl _⟩)
  rw [← winSpell]
  apply S71d.seg_sub C
  · change q ≤ s₀+S₀.length; exact late
  · dsimp [e] at *; omega

end BurnsideOdd.TightWide
