import BurnsideOdd.Lay15

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide
  BurnsideOdd.FinWide S47h BurnsideOdd.LayLarge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 3200000 in
theorem resultD_gen (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (hτ : 5 ≤ τ)
    (hn : 36*τ+17 ≤ n)
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr s₀ s₁ s₂ s₃ pp qq : ℕ}
    {S₀ S₁ U W P Q : Wd m} {K e iM : ℕ}
    (win : WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr τ s₀ s₃ pp qq S₀ S₁ U W)
    (sR : SeamZR T A' B' Z L M R) (tight : Tight T V)
    (cut₁ : s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)))
    (cut₂ : s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq))
    (word : Cw T dec A' E B' = P ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) K ++ Q)
    (heK : e + 6 ≤ K) (hiK : iM + 1 ≤ K)
    (hPw : P.length + K*V.length + (w0 a₀ a₁ τ).length ≤ q0 T dec A' E B' L₁ + τ*V.length)
    (hcj : s₀ + S₀.length ≤ P.length + e*V.length)
    (hbq : q0 T dec A' E B' L₁ + τ*V.length < s₀ + S₀.length + (qq - pp))
    (hq1 : q0 T dec A' E B' L₁ ≤ s₁) (hc1 : s₀ + S₀.length < s₁)
    (hm1 : s₁ ≤ P.length + iM*V.length)
    (hm2 : P.length + (iM+1)*V.length + (w0 a₀ a₁ τ).length ≤ s₂)
    (hs2a : P.length + e*V.length ≤ s₂) (hs2b : s₂ ≤ P.length + (e+2)*V.length) : False := by
  obtain ⟨fw,bad,stE,rightS,sx,frame,op,leftFl,rightBound,rightFrac,leftFrac⟩ := win
  have hd : 7*τ+4 ≤ 11*τ+5 := by omega
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have eqY : V.rotate kr = w0 a₀ a₁ τ ++ G := fw.2.2.1.2.2.2.1
  obtain ⟨wp, wy, vp⟩ := core_len T dec hτ hn fw
  have l1 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 1
  have l3 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 3
  have l12 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) K
  obtain ⟨form, inM⟩ := mid_data T dec bad fw stE.1 cut₁ cut₂
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have noFour : ¬ Pat (V.rotate kr) (w0 a₀ a₁ τ) 3 <:+: M :=
    midPieceBudget_holds T hC (by omega) M form V fw.2.1 a₀ a₁ G kr τ fw.2.2.1 M
      (List.infix_refl _)
  have bS := CoreWider.old_le_s3 T stE.1
  have hKe : e * V.length + 6 * V.length ≤ K * V.length := by
    have := Nat.mul_le_mul_right V.length heK; rw [Nat.add_mul] at this; exact this
  have hiM1 : (iM + 1) * V.length = iM * V.length + V.length := by ring
  have he2 : (e + 2) * V.length = e * V.length + 2 * V.length := by ring
  have eY1 : e * (V.rotate kr).length = e * V.length := by rw [List.length_rotate]
  have iY1 : iM * (V.rotate kr).length = iM * V.length := by rw [List.length_rotate]
  have rm := Nat.mod_lt kr vp
  obtain ⟨Ps, xs, ts, ws, Ss, ys, as, vs, Ys, Qs, us, ps, tg, hA'', hLP, has, hfw, hmax, hw, hQs,
    lx, ly, hshape, hBe, hSe, hright⟩ := sR
  have sideFree (S : Wd m) (hs : P719a.SideBitC (ctxR T) S) : ¬ w0 a₀ a₁ τ <:+: S := by
    intro hit
    have pow := (pw_infix_of_le (a₀ ++ a₁) (le_refl τ) a₀).trans hit
    rcases hs with rfl | ⟨F,hF,hs⟩
    · simpa using hit.length_le.trans_lt (by simpa using wp : ([] : Wd m).length < (w0 a₀ a₁ τ).length)
    · exact side_noPow T hC hF hs fw.2.2.1.1 pow
  have sp : P719a.SideBitC (ctxR T) ps := by
    rcases hright with h | ⟨t₁, t₂, hM, s1, s2⟩
    · exact h
    · exfalso
      have hp := pat_at eqY (i := iM) (j := 1) (by omega) word
      have sub : S71d.seg (Cw T dec A' E B') (P.length + iM*(V.rotate kr).length)
          (P.length + iM*(V.rotate kr).length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 1).length) <:+:
          S71d.seg (Cw T dec A' E B') s₁ s₂ := S71d.seg_sub _ (by omega) (by omega)
      rw [hp] at sub
      have e1 : Pat (V.rotate kr) (w0 a₀ a₁ τ) 1 = w0 a₀ a₁ τ ++ G ++ w0 a₀ a₁ τ := by
        change GapMid.pw (V.rotate kr) 1 ++ w0 a₀ a₁ τ = _
        simp [GapMid.pw, eqY]
      rw [e1] at sub
      have inT := sub.trans inM
      rw [hM] at inT
      rcases two_cores_split (w := w0 a₀ a₁ τ) (g := G) inT with h1 | h2
      · exact sideFree t₁ s1 h1
      · exact sideFree t₂ s2 h2
  have spS : S47.Short (ctxR T) τ ps := by
    have := sideBit_short hC (by rw [ctxR_τ]; omega) (by rw [ctxR_S, ctxR_τ]) sp
    rwa [ctxR_τ] at this
  have Mper := mid_per' T dec hτ hn fw stE cut₁ cut₂ hq1 (by omega) (by omega) (by omega)
  have aspos : 0 < as.length := (hC.root_primitive _ has).length_pos
  have fQ : FracPower as Qs := S47.frac_sub hfw ⟨xs, ys, by rw [hw]⟩
  have hQl : Qs.length < 4*τ*as.length := hQs as has Qs (List.infix_refl _) fQ
  have hwl : ws.length = xs.length + Qs.length + ys.length := by
    rw [hw]; simp only [List.length_append]
  have hnq : ((36 : ℚ)*τ+17) ≤ n := by exact_mod_cast hn
  have h3 : ((Qs.length : ℕ) : ℚ) < 4*(τ:ℚ)*as.length := by exact_mod_cast hQl
  have h4 : ((ws.length : ℕ) : ℚ) = xs.length + Qs.length + ys.length := by exact_mod_cast hwl
  have h5 : (0:ℚ) < as.length := by exact_mod_cast aspos
  have hy : (τ+1)*as.length ≤ ys.length := by
    rcases hshape with ⟨D₁, D₃, v', E₃, bb, hM, hPs, sD1, sD3, sE3, hbb, fv, lbb, hnw⟩ |
      ⟨p, hPs, sp', hbig⟩ | ⟨E₁, x₁, D₁, t₁, t₂, ρ, hPs, sE1, sD1, hM, s1, s2, fρ, hx1, hbig⟩
    · have fvY : FracPower (V.rotate kr) v' :=
        S71.fracPower_infix Mper (by rw [hM]; exact ⟨D₃, E₃, rfl⟩)
      have hv' : v'.length < (τ+2)*as.length := by
        by_contra! big
        exact not_tight_of_frac T hC fw.2.1.1 (fun h => fw.2.1.2.2.2 ((mem_root T).1 h)) kr hbb
          fvY fv (by rw [lbb]; exact big) tight
      rw [ctxR_n, ctxR_τ] at hnw
      have h1 : ((n : ℚ) * as.length) < ws.length + v'.length + 2*τ*as.length := by
        exact_mod_cast hnw
      have h2 : ((v'.length : ℕ) : ℚ) < ((τ:ℚ)+2)*as.length := by exact_mod_cast hv'
      have h6 : ((τ:ℚ)+1)*as.length ≤ ys.length := by nlinarith
      exact_mod_cast h6
    · rw [ctxR_n, ctxR_τ] at hbig
      have h1 : ((n : ℚ) * as.length) < ws.length + 2*τ*as.length := by exact_mod_cast hbig
      have h6 : ((τ:ℚ)+1)*as.length ≤ ys.length := by nlinarith
      exact_mod_cast h6
    · rw [ctxR_n, ctxR_τ] at hbig
      have h1 : ((n : ℚ) * as.length) < ws.length + 2*τ*as.length := by exact_mod_cast hbig
      have h6 : ((τ:ℚ)+1)*as.length ≤ ys.length := by nlinarith
      exact_mod_cast h6
  have st := stE.1
  obtain ⟨inst,nr,data,window,scan,anc,can,noLong⟩ := fw
  let Y := V.rotate kr
  have eY2 : e * Y.length = e * V.length := eY1
  let w := w0 a₀ a₁ τ
  have Dp : Loc4.PatD (ctxR T) Y w G (a₀ ++ a₁) := Loc4.patD_rotV T hC nr data
  have hY : Y = w ++ G := Dp.eq
  have tw : τ*(a₀++a₁).length ≤ w.length := by
    have := Dp.t_le; rw [ctxR_τ] at this; exact this
  have yl2 : Y.length = (V.rotate kr).length := rfl
  have wl : w.length = (w0 a₀ a₁ τ).length := rfl
  have p3 : (Pat Y w 3).length = (Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length := rfl
  have p12 : (Pat Y w K).length = (Pat (V.rotate kr) (w0 a₀ a₁ τ) K).length := rfl
  have size3 := length_pat Y w 3
  have size12 := length_pat Y w K
  have yp : 0 < Y.length := Dp.ypos
  obtain ⟨hs03,hs3C,hpq,hqZ,stretch,side0,side1,turnL,turnR⟩ := st
  let C := Cw T dec A' E B'
  change s₃ ≤ C.length at hs3C
  change C = P ++ Pat Y w K ++ Q at word
  let c := s₀ + S₀.length
  let b := c + (qq-pp)
  have hc : c = s₀ + S₀.length := rfl
  have hb : b = c + (qq-pp) := rfl
  have parts : S71d.seg C s₀ s₃ = S₀ ++ (S71d.seg Z pp qq ++ S₁) := by
    simpa only [List.append_assoc] using stretch
  obtain ⟨first,rest⟩ := GapMid.seg_split C S₀ _ hs03 hs3C parts
  have oldLen := GapMid.length_seg Z hpq hqZ
  have stretchLen := GapMid.length_seg C hs03 hs3C
  rw [parts, List.length_append, List.length_append, oldLen] at stretchLen
  have cs : c ≤ s₃ := by omega
  obtain ⟨old,last⟩ := GapMid.seg_split C (S71d.seg Z pp qq) S₁ cs hs3C rest
  rw [oldLen] at old last
  change S71d.seg C c b = S71d.seg Z pp qq at old
  change q0 T dec A' E B' L₁ + τ*V.length < b at hbq
  clear_value b c
  have bs : b ≤ s₃ := by omega
  have cb : c ≤ b := by omega
  have eqEnd : pp + (b-c) = qq := by clear * - hb hpq; omega
  have align {j l : ℕ} (lo : c ≤ j) (hi : j+l ≤ b) :=
    seg_aligned (W := C) (Z := Z) (g := pp) (bs.trans hs3C) cb (by rw [eqEnd]; exact hqZ)
      (by rw [eqEnd]; exact old) lo hi
  have c1 : pp ≤ WinLow.cut1 L pp qq := by unfold WinLow.cut1; omega
  have c2 : WinLow.cut1 L pp qq ≤ WinLow.cut2 L M pp qq := by unfold WinLow.cut2; omega
  have k2eq : WinLow.cut2 L M pp qq < qq → pp < WinLow.cut1 L pp qq →
      WinLow.cut2 L M pp qq = L.length + M.length := by
    intro h1 h2
    clear * - h1 h2
    unfold WinLow.cut2 WinLow.cut1 at *; omega
  generalize hk1 : WinLow.cut1 L pp qq = k1 at *
  generalize hk2 : WinLow.cut2 L M pp qq = k2 at *
  have s2eq : s₂ + pp = c + k2 := by clear * - cut₁ cut₂ c1 c2 hc; omega
  have s1eq : s₁ + pp = c + k1 := by clear * - cut₁ c1 hc; omega
  have k1pp : pp < k1 := by omega
  have k2q : k2 < qq := by omega
  have LM : k2 = L.length + M.length := k2eq k2q k1pp
  have size1 := length_pat Y w 1
  have size6 := length_pat Y w 6
  have p6 : (Pat Y w 6).length = (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length := rfl
  let j := P.length + e*Y.length
  have spell : S71d.seg C j (j+(Pat Y w 6).length) = Pat Y w 6 := by
    simpa only [j] using pat_at hY (i := e) (j := 6) (by omega) word
  have cj : c ≤ j := by dsimp [j]; omega
  have oldEnd : j + (Pat Y w 6).length ≤ b := by dsimp [j]; omega
  obtain ⟨x, hx⟩ : ∃ x, x = pp + (j - c) := ⟨_, rfl⟩
  have text : S71d.seg Z x (x+(Pat Y w 6).length) = Pat Y w 6 := by
    rw [hx]; exact (align cj oldEnd).symm.trans spell
  have tq : x + (Pat Y w 6).length < qq := by dsimp [j] at hx; omega
  have zfull := eq_of_seg text (by omega)
  have tx : (Z.take x).length = x := by rw [List.length_take]; omega
  have d8 := pat_at hY (i := 2) (j := 1) (by norm_num) zfull
  rw [tx] at d8
  have noD : ∀ cc, cc ∈ (ctxR T).Root → FracPower cc (Pat Y w 1) → False := by
    intro cc hcc fc
    have lt := S71b.frac_window_lt hC Dp.prim Dp.notRoot Dp.root (k := 0)
      (by rw [List.rotate_zero]; exact Dp.powY) hcc (Dp.frac 1) fc
    rw [size1, ctxR_τ] at lt
    omega
  have lz := anc.1
  have lenZ : Z.length = L.length + M.length + R.length := by
    rw [lz]; simp only [List.length_append]
  have rz : R <:+ Z := ⟨L ++ M, lz.symm⟩
  have rb : R <:+ B := anc.2.2.1.trans inst.1.2.2.2.1
  obtain ⟨r, hr⟩ : ∃ r, r = Z.length - R.length := ⟨_, rfl⟩
  have dropR : Z.drop r = R := by
    have e : r = (L ++ M).length := by rw [hr, lenZ, List.length_append]; omega
    rw [e, lz, List.drop_left]
  have r8 : r ≤ x + 2*Y.length := by dsimp [j] at hx; omega
  have xr : x ≤ r := by dsimp [j] at hx; omega
  obtain ⟨P₀,u₀,S₂,tr,hqP,sideR⟩ : ∃ P u S, Turned T (tieCR T) Z P u S ∧ qq ≤ P.length ∧
      SideBit T (S71d.seg Z qq P.length) := by
    rcases rightS with ⟨P',u,S,tr,hs,hpos⟩ | hh | hh
    · have hpP : pp < P'.length := by
        rcases hpos with hle | ⟨h1,h2,cc,hcc,fcc⟩
        · omega
        · by_contra! hP'
          have sub : S71d.seg Z (x + 2*Y.length) (x + 2*Y.length + (Pat Y w 1).length) <:+:
              S71d.seg Z P'.length qq := S71d.seg_sub Z (by omega) (by omega)
          rw [d8] at sub
          exact noD cc hcc (S71.fracPower_infix fcc sub)
      obtain ⟨g1,g2⟩ := hs hpP
      exact ⟨P',u,S,tr,g1,g2⟩
    · omega
    · omega
  obtain ⟨B₀, hB₀⟩ := inst.1.2.2.2.1
  have hB : B = B₀ ++ us ++ ys ++ Ss := by rw [← hB₀, hBe]; simp only [List.append_assoc]
  have sufR : Z.drop (Z.length - R.length) <:+ B := by rw [← hr, dropR]; exact rb
  refine PastWide.exclude_right_entry T dec hT hodd hτ hn (d := 11*τ+5) (by omega) inst.1.2.1 scan nr
    tight data tr text (by omega) sufR (by omega) ?_
  rintro ⟨-, jj, f, hf, h1, h2⟩
  obtain ⟨B₁, hB₁⟩ := rb
  have lB : B.length = B₁.length + R.length := by rw [← hB₁, List.length_append]
  have fe := hf.end_le
  have Fb : jj + f.length < B₁.length + (x + 2*Y.length + (Pat Y w 1).length - r) := by
    by_contra! hF
    obtain ⟨cf, hcf, fcf, -⟩ := hf.root
    have zd := eq_of_seg d8 (by omega)
    have hRd : R = (Z.take (x + 2*Y.length)).drop r ++ Pat Y w 1 ++
        Z.drop (x + 2*Y.length + (Pat Y w 1).length) := by
      rw [← dropR]
      conv_lhs => rw [zd]
      rw [List.append_assoc, List.drop_append_of_le_length (by rw [List.length_take]; omega),
        List.append_assoc]
    have sB : S71d.seg B (B₁.length + (x + 2*Y.length - r))
        (B₁.length + (x + 2*Y.length - r) + (Pat Y w 1).length) = Pat Y w 1 := by
      apply S71d.seg_eq (P := B₁ ++ (Z.take (x + 2*Y.length)).drop r)
        (Q := Z.drop (x + 2*Y.length + (Pat Y w 1).length))
      · rw [← hB₁, hRd]; simp only [List.append_assoc]
      · simp only [List.length_append, List.length_drop, List.length_take]; omega
      · simp only [List.length_append, List.length_drop, List.length_take]; omega
    have hf' := hf
    obtain ⟨Pz,Sz,ofr,ef⟩ := hf'
    have zseg : S71d.seg B jj (jj+f.length) = f :=
      S71d.seg_eq ofr.1 ef.symm (by rw [ef])
    have sub : Pat Y w 1 <:+: f := by
      rw [← sB, ← zseg]; exact S71d.seg_sub B (by omega) (by omega)
    exact noD cf hcf (S71.fracPower_infix fcf sub)
  have occ' := GapMid.occAt_winv T hC hf
  have per6 : FracPower (V.rotate kr) (S71d.seg Z x (x + (Pat Y w 6).length)) := by
    rw [text]; exact Dp.frac 6
  exact right_exit_false T hC hτ nr tight hB hSe rz spS hmax hw has hfw hy occ' (by omega)
    (by rw [winv_length]; omega) per6 (by omega) (by omega)

end BurnsideOdd.Lay15
