import BurnsideOdd.LayLargeO

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.LayLarge

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide
  BurnsideOdd.FinWide S47h

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 1600000 in
theorem four_past7_false' (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n)
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr s₀ s₁ s₂ s₃ pp qq : ℕ} {S₀ S₁ P Q : Wd m}
    (fw : FreeWin T dec (11*τ+5) A B A' E B' V a₀ a₁ G kr τ τ L₁ R₁ Z L M R)
    (ht : Tight T V)
    (stE : Align.StretchE T (tieCR T) Z L M (Cw T dec A' E B') s₀ s₃ pp qq S₀ S₁)
    (cut₁ : s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)))
    (cut₂ : s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq))
    (word : Cw T dec A' E B' = P ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 11 ++ Q)
    (lo : s₀ ≤ P.length)
    (hP0 : P.length < s₀ + S₀.length) (hc0 : s₀ + S₀.length < P.length + (w0 a₀ a₁ τ).length)
    (hb11 : P.length + 11*V.length < s₀ + S₀.length + (qq - pp))
    (m4 : P.length + 4*V.length < s₁) (m4' : s₁ < P.length + 4*V.length + (w0 a₀ a₁ τ).length)
    (m7w : P.length + 7*V.length + (w0 a₀ a₁ τ).length ≤ s₂)
    (m8' : s₂ < P.length + 8*V.length + (w0 a₀ a₁ τ).length)
    (hf : TightWide.LeftIsoFail T A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr)
    (s4 : SeamZ4 T A' Z L M) : False := by
  have hfc := leftIsoFailC_of T dec hτ hn fw ht hf
  obtain ⟨st,_⟩ := stE
  let Y := V.rotate kr
  let w := w0 a₀ a₁ τ
  obtain ⟨inst,nr,data,window,scan,anc,can,noLong⟩ := fw
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have D : Loc4.PatD (ctxR T) Y w G (a₀ ++ a₁) := Loc4.patD_rotV T hC nr data
  have hY : Y = w ++ G := D.eq
  have yp : 0 < Y.length := D.ypos
  have yl : Y.length = V.length := List.length_rotate _ _
  have yl' : Y.length = (V.rotate kr).length := rfl
  have wl : w.length = (w0 a₀ a₁ τ).length := rfl
  have wy : w.length ≤ Y.length := D.w_le
  have apos : 0 < (a₀++a₁).length := (hC.root_primitive _ data.1).length_pos
  have lw : (w0 a₀ a₁ τ).length = τ*(a₀++a₁).length + a₀.length := by
    change (GapMid.pw (a₀++a₁) τ ++ a₀).length = _
    rw [List.length_append, GapMid.length_pw]
  have lYG : (w0 a₀ a₁ τ ++ G).length = Y.length := by rw [← hY]
  have five : 5*(a₀++a₁).length ≤ τ*(a₀++a₁).length := Nat.mul_le_mul_right _ hτ
  obtain ⟨hs03,hs3C,hpq,hqZ,stretch,side0,side1,turnL,turnR⟩ := st
  let C := Cw T dec A' E B'
  change s₃ ≤ C.length at hs3C
  change C = P ++ Pat Y w 11 ++ Q at word
  have size3 := length_pat Y w 3
  have size11 := length_pat Y w 11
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
  change P.length + 11*V.length < b at hb11
  change c < P.length + w.length at hc0
  clear_value b c
  have bs : b ≤ s₃ := by omega
  have cb : c ≤ b := by omega
  have eqEnd : pp + (b-c) = qq := by rw [hb, Nat.add_sub_cancel_left]; exact Nat.add_sub_cancel' hpq
  have align {j l : ℕ} (lo : c ≤ j) (hi : j+l ≤ b) :=
    seg_aligned (W := C) (Z := Z) (g := pp) (bs.trans hs3C) cb (by rw [eqEnd]; exact hqZ)
      (by rw [eqEnd]; exact old) lo hi
  have c1 : pp ≤ WinLow.cut1 L pp qq := by unfold WinLow.cut1; omega
  have c2 : WinLow.cut1 L pp qq ≤ WinLow.cut2 L M pp qq := by unfold WinLow.cut2; omega
  have k1eq : WinLow.cut1 L pp qq < qq → pp < WinLow.cut1 L pp qq →
      WinLow.cut1 L pp qq = L.length := by
    intro h1 h2
    clear * - h1 h2
    unfold WinLow.cut1 at *; omega
  have k2eq : WinLow.cut2 L M pp qq < qq → pp < WinLow.cut1 L pp qq →
      WinLow.cut2 L M pp qq = L.length + M.length := by
    intro h1 h2
    clear * - h1 h2
    unfold WinLow.cut2 WinLow.cut1 at *; omega
  generalize hk1 : WinLow.cut1 L pp qq = k1 at cut₁ cut₂ c1 c2 k1eq k2eq
  generalize hk2 : WinLow.cut2 L M pp qq = k2 at cut₂ c2 k2eq
  have s2eq : s₂ + pp = c + k2 := by clear * - cut₁ cut₂ c1 c2 hc; omega
  have s1eq : s₁ + pp = c + k1 := by clear * - cut₁ c1 hc; omega
  have k1pp : pp < k1 := by omega
  have k2q : k2 < qq := by omega
  have k1q : k1 < qq := by omega
  have LM : k2 = L.length + M.length := k2eq k2q k1pp
  have Lk : k1 = L.length := k1eq k1q k1pp
  have spell : S71d.seg C (P.length + 5*Y.length) (P.length + 5*Y.length+(Pat Y w 3).length) =
      Pat Y w 3 := pat_at hY (i := 5) (j := 3) (by norm_num) word
  have cj : c ≤ P.length + 5*Y.length := by omega
  have oldEnd : P.length + 5*Y.length + (Pat Y w 3).length ≤ b := by omega
  obtain ⟨z5, hz5⟩ : ∃ z, z = pp + (P.length + 5*Y.length - c) := ⟨_, rfl⟩
  have text : S71d.seg Z z5 (z5+(Pat Y w 3).length) = Pat Y w 3 := by
    rw [hz5]; exact (align cj oldEnd).symm.trans spell
  have hz5Z : z5 + (Pat Y w 3).length ≤ Z.length := by omega
  rw [hY] at text hz5Z
  obtain ⟨cw1, -, -⟩ := core_words (by omega : 2 ≤ τ) text hz5Z
  have lz := anc.1
  have lenZ : Z.length = L.length + M.length + R.length := by
    rw [lz]; simp only [List.length_append]
  obtain ⟨Ps, xs, ts, ws, Ss, ys, as, vs, Ys, Qs, tg, hA'', hLP, has, hfw, hmax, hw, hQs, lx, ly,
    E₁, x₁, D₁, t₁, t₂, ρ, hPs, sE1, sD1, hM, sb1, sb2, fρ, hx1, hbig⟩ := s4
  have sideFree (S : Wd m) (hs : SideBit T S) : ¬ GapMid.pw (a₀++a₁) τ <:+: S := by
    intro hit
    rcases hs with rfl | ⟨F,hF,hs⟩
    · have := hit.length_le
      rw [GapMid.length_pw] at this
      simp only [List.length_nil] at this
      have : 0 < τ*(a₀++a₁).length := Nat.mul_pos (by omega) apos
      omega
    · exact side_noPow T hC hF hs data.1 hit
  have dec4 : Z = L ++ t₁ ++ t₂ ++ ρ ++ R := by rw [lz, hM]; simp only [List.append_assoc]
  have g1 : S71d.seg Z L.length (L.length + t₁.length) = t₁ :=
    GapMid.seg_eq (W := t₂ ++ ρ ++ R) (by rw [dec4]; simp only [List.append_assoc])
  have g2 : S71d.seg Z (L.length + t₁.length) (L.length + t₁.length + t₂.length) = t₂ := by
    have := GapMid.seg_eq (C := Z) (U := L ++ t₁) (M := t₂) (W := ρ ++ R)
      (by rw [dec4]; simp only [List.append_assoc])
    simpa only [List.length_append] using this
  have g3 : S71d.seg Z (L.length + t₁.length + t₂.length)
      (L.length + t₁.length + t₂.length + ρ.length) = ρ := by
    have := GapMid.seg_eq (C := Z) (U := L ++ t₁ ++ t₂) (M := ρ) (W := R)
      (by rw [dec4])
    simpa only [List.length_append] using this
  have lM : M.length = t₁.length + t₂.length + ρ.length := by
    rw [hM]; simp only [List.length_append]
  have powIn (i : ℕ) (hi : i ≤ 3) {p q : ℕ} (hp : p ≤ z5 + i*Y.length)
      (hq : z5 + i*Y.length + τ*(a₀++a₁).length ≤ q) :
      GapMid.pw (a₀++a₁) τ <:+: S71d.seg Z p q := by
    have h := cw1 i hi
    rw [lYG] at h
    rw [← h]; exact S71d.seg_sub Z hp hq
  have core5 : L.length ≤ z5 := by omega
  have hYlen : (w0 a₀ a₁ τ).length + G.length = Y.length := by
    rw [← lYG]; exact List.length_append.symm
  have hwτ : τ*(a₀++a₁).length ≤ (w0 a₀ a₁ τ).length := by omega
  have hz7 : z5 + 2*Y.length + (w0 a₀ a₁ τ).length ≤ L.length + M.length := by
    clear * - m7w s2eq LM hz5 cj yl hc
    omega
  clear k1eq k2eq
  have B2 : L.length + t₁.length < z5 + τ*(a₀++a₁).length := by
    by_contra! h
    exact sideFree t₁ sb1 (g1 ▸ powIn 0 (by norm_num) (by clear * - core5; omega)
      (by clear * - h; omega))
  have B2' : L.length + t₁.length + t₂.length < z5 + Y.length + τ*(a₀++a₁).length := by
    by_contra! h
    exact sideFree t₂ sb2 (g2 ▸ powIn 1 (by norm_num) (by clear * - B2 hYlen hwτ; omega)
      (by clear * - h; omega))
  have ρ7 : GapMid.pw (a₀++a₁) τ <:+: ρ := by
    rw [← g3]
    exact powIn 2 (by norm_num) (by clear * - B2' hYlen hwτ; omega)
      (by clear * - lM hz7 hYlen hwτ; omega)
  have hρ7 : FracPower as (GapMid.pw (a₀++a₁) τ) := S71.fracPower_infix fρ ρ7
  have ρne : ρ ≠ [] := by
    rintro rfl
    have := ρ7.length_le
    rw [GapMid.length_pw] at this
    simp only [List.length_nil] at this
    have : 0 < τ*(a₀++a₁).length := Nat.mul_pos (by omega) apos
    omega
  have fx1 := hx1 ρne
  obtain ⟨P',u',S',D',z,pp',x',f,h1,h2,h3,h4,h5,h6,h7,h8,hBase,hMid,h11,h12,hUpper,hTop,h15,hLarge,hWide,hWider,
    hE,cz,hcz,fcz,bigz,cnt,_⟩ := hfc
  have lz' : L <+: Z := ⟨M++R, by rw [anc.1, List.append_assoc]⟩
  have la : L <+: A := anc.2.1.trans inst.1.2.2.1
  have h6' : S71d.seg Z x' (x' + (Pat Y w 3).length) = Pat Y w 3 := h6
  rw [hY] at h6'
  have lp3 := length_pat (w0 a₀ a₁ τ ++ G) (w0 a₀ a₁ τ) 3
  have hx'Z : x' + (Pat (w0 a₀ a₁ τ ++ G) (w0 a₀ a₁ τ) 3).length ≤ Z.length := by
    have l1 := congrArg List.length h6'
    simp only [S71d.seg, List.length_drop, List.length_take] at l1
    have : 0 < (Pat (w0 a₀ a₁ τ ++ G) (w0 a₀ a₁ τ) 3).length := by
      rw [lp3, lYG]; omega
    omega
  obtain ⟨cz1, -, -⟩ := core_words (by omega : 2 ≤ τ) h6' hx'Z
  have hcore := cz1 2 (by norm_num)
  rw [lYG] at hcore
  have hBase' : x' + 3*Y.length < L.length := hBase
  have hTop' : f < x' + Y.length + τ*(a₀++a₁).length := hTop
  have e3 : x' + 2*Y.length + τ*(a₀++a₁).length ≤ L.length := by omega
  have share := seg_pre_eq la lz' e3 (i := x' + 2*Y.length)
  have h12' := h12
  obtain ⟨Pz,Sz,ofr,ef⟩ := h12'
  have zseg : S71d.seg A f (f+z.length) = z :=
    S71d.seg_eq ofr.1 ef.symm (by rw [ef] : f+z.length=Pz.length+z.length)
  have zα : GapMid.pw (a₀++a₁) τ <:+: z := by
    rw [← zseg, ← hcore, ← share]
    exact S71d.seg_sub A (by omega) (by omega)
  have hzc : FracPower cz (GapMid.pw (a₀++a₁) τ) := S71.fracPower_infix fcz zα
  have aspos : 0 < as.length := (hC.root_primitive _ has).length_pos
  have fQ : FracPower as Qs := S47.frac_sub hfw ⟨xs, ys, by rw [hw]⟩
  have hQl : Qs.length < 4*τ*as.length := hQs as has Qs (List.infix_refl _) fQ
  have hwl : ws.length = xs.length + Qs.length + ys.length := by
    rw [hw]; simp only [List.length_append]
  rw [ctxR_n, ctxR_τ] at hbig
  have xlong : (τ+1)*as.length ≤ xs.length := by
    have hnq : ((36 : ℚ)*τ+17) ≤ n := by exact_mod_cast hn
    have h1 : ((n : ℚ) * as.length) < ws.length + 2*τ*as.length := by exact_mod_cast hbig
    have h3 : ((Qs.length : ℕ) : ℚ) < 4*(τ:ℚ)*as.length := by exact_mod_cast hQl
    have h4 : ((ws.length : ℕ) : ℚ) = xs.length + Qs.length + ys.length := by exact_mod_cast hwl
    have h5 : (0:ℚ) < as.length := by exact_mod_cast aspos
    have h6 : ((τ:ℚ)+1)*as.length ≤ xs.length := by nlinarith
    exact_mod_cast h6
  obtain ⟨w₁, S₂, hAw, hmax₁⟩ := maxOcc_at T hC inst.1.2.2.1 hA'' hmax
    (show ws = xs ++ (Qs ++ ys) by rw [hw, List.append_assoc]) has hfw xlong
  have hAdec : A = L ++ E₁ ++ x₁ ++ D₁ ++ (w₁ ++ S₂) := by
    rw [hAw, hPs]; simp only [List.append_assoc]
  have sg1 : S71d.seg A L.length (L.length + E₁.length) = E₁ :=
    S71d.seg_eq (P := L) (M := E₁) (Q := x₁ ++ D₁ ++ (w₁ ++ S₂))
      (by rw [hAdec]; simp only [List.append_assoc]) rfl rfl
  have sg2 : S71d.seg A (L.length + E₁.length) (L.length + E₁.length + x₁.length) = x₁ :=
    S71d.seg_eq (P := L ++ E₁) (M := x₁) (Q := D₁ ++ (w₁ ++ S₂))
      (by rw [hAdec]; simp only [List.append_assoc]) (by simp only [List.length_append])
      (by simp only [List.length_append])
  have sg3 : S71d.seg A (L.length + E₁.length + x₁.length)
      (L.length + E₁.length + x₁.length + D₁.length) = D₁ :=
    S71d.seg_eq (P := L ++ E₁ ++ x₁) (M := D₁) (Q := w₁ ++ S₂)
      (by rw [hAdec]) (by simp only [List.length_append]) (by simp only [List.length_append])
  have lP : Ps.length = L.length + E₁.length + x₁.length + D₁.length := by
    rw [hPs]; simp only [List.length_append]
  have lA : A.length = Ps.length + w₁.length + S₂.length := by
    rw [hAw]; simp only [List.length_append]
  have shE : S47.Short (ctxR T) τ E₁ := (S47.side_short hC sE1).mono (le_refl τ)
  have shD : S47.Short (ctxR T) τ D₁ :=
    sideBit_short hC (show 1 ≤ (ctxR T).τ by rw [ctxR_τ]; omega) (le_refl τ) sD1
  have fl : f < L.length := by omega
  obtain ⟨yy, yz, yx, yyl⟩ := count_mid T hC h12 hcz fcz bigz cnt fl
    (Nat.le_add_right _ _) (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by omega)
    (by rw [sg1]; exact shE) (by rw [sg3]; exact shD) ⟨Ps, w₁, S₂, hAw, lP, hmax₁⟩
  rw [sg2] at yx
  have hy1 : FracPower cz yy := S71.fracPower_infix fcz yz
  have hy2 : FracPower (winv (ctxR T).inv as) yy := S71.fracPower_infix fx1 yx
  exact four_roots_false hC (S71c.rootNotInv_ctxR T (by omega) hC) hτ data.1 has hcz hρ7 hzc
    hy1 hy2 yyl

set_option maxHeartbeats 1600000 in
theorem coreJ_false (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (hτ : 5 ≤ τ)
    (hn : 36*τ+17 ≤ n)
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr s₀ s₁ s₂ s₃ pp qq K : ℕ}
    {S₀ S₁ U W P Q : Wd m}
    (win : WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr τ s₀ s₃ pp qq S₀ S₁ U W)
    (sR : SeamZR T A' B' Z L M R) (tight : Tight T V)
    (cut₁ : s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)))
    (cut₂ : s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq))
    (word : Cw T dec A' E B' = P ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) K ++ Q)
    {i jc : ℕ} (hiK : i + 1 ≤ K) (hjK : jc + 3 ≤ K) (lo1 : s₁ ≤ P.length + i*V.length)
    (hi1 : P.length + (i+1)*V.length + (w0 a₀ a₁ τ).length ≤ s₂)
    (mj : P.length + jc*V.length < s₂)
    (mj' : s₂ < P.length + jc*V.length + (w0 a₀ a₁ τ).length)
    (cj0 : s₀ + S₀.length ≤ P.length + jc*V.length)
    (oldEnd0 : P.length + jc*V.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length ≤
      s₀ + S₀.length + (qq - pp))
    (hq1 : q0 T dec A' E B' L₁ ≤ s₁) (h1 : s₀ + S₀.length < s₁)
    (hqj : q0 T dec A' E B' L₁ ≤ P.length + jc*V.length)
    (hbq : s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + τ*V.length) : False := by
  obtain ⟨fw,bad,stE,rightS,sx,frame,op,leftFl,rightBound,rightFrac,leftFrac⟩ := win
  have hd : 7*τ+4 ≤ 11*τ+5 := by omega
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have eqY : V.rotate kr = w0 a₀ a₁ τ ++ G := fw.2.2.1.2.2.2.1
  obtain ⟨wp, wy, vp⟩ := core_len T dec hτ hn fw
  have l1 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 1
  have l3 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 3
  have lK := length_pat (V.rotate kr) (w0 a₀ a₁ τ) K
  obtain ⟨form, inM⟩ := mid_data T dec bad fw stE.1 cut₁ cut₂
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have noFour : ¬ Pat (V.rotate kr) (w0 a₀ a₁ τ) 3 <:+: M :=
    midPieceBudget_holds T hC (by omega) M form V fw.2.1 a₀ a₁ G kr τ fw.2.2.1 M
      (List.infix_refl _)
  have bS := CoreWider.old_le_s3 T stE.1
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
      have hp := pat_at eqY (i := i) (j := 1) (by omega) word
      have iV : (i+1)*V.length = i*V.length + V.length := by ring
      have iY : i*(V.rotate kr).length = i*V.length := by rw [yl]
      have sub : S71d.seg (Cw T dec A' E B') (P.length + i*(V.rotate kr).length)
          (P.length + i*(V.rotate kr).length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 1).length) <:+:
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
  have Mper := mid_per' T dec hτ hn fw stE cut₁ cut₂ hq1 h1 (by omega) (by omega)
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
  let w := w0 a₀ a₁ τ
  have Dp : Loc4.PatD (ctxR T) Y w G (a₀ ++ a₁) := Loc4.patD_rotV T hC nr data
  have hY : Y = w ++ G := Dp.eq
  have tw : τ*(a₀++a₁).length ≤ w.length := by
    have := Dp.t_le; rw [ctxR_τ] at this; exact this
  have yl2 : Y.length = (V.rotate kr).length := rfl
  have wl : w.length = (w0 a₀ a₁ τ).length := rfl
  have p3 : (Pat Y w 3).length = (Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length := rfl
  have pK : (Pat Y w K).length = (Pat (V.rotate kr) (w0 a₀ a₁ τ) K).length := rfl
  have size3 := length_pat Y w 3
  have sizeK := length_pat Y w K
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
  clear_value b c
  have bs : b ≤ s₃ := by omega
  have cb : c ≤ b := by omega
  have eqEnd : pp + (b-c) = qq := by clear * - hb hpq; omega
  have align {j l : ℕ} (lo : c ≤ j) (hi : j+l ≤ b) :=
    seg_aligned (W := C) (Z := Z) (g := pp) (bs.trans hs3C) cb (by rw [eqEnd]; exact hqZ)
      (by rw [eqEnd]; exact old) lo hi
  let q := q0 T dec A' E B' L₁
  let v := τ * V.length
  have hq1' : q ≤ s₁ := hq1
  have hqj' : q ≤ P.length + jc*V.length := hqj
  have hbq' : b ≤ q + v := by change _ ≤ q0 T dec A' E B' L₁ + τ*V.length; omega
  have decomp := P719.decomp C A' B'
  change P719.dM C A' B' = _ at window
  rw [window] at decomp
  have whole : C = (P719.lcp C A' ++ L₁) ++ GapMid.pw V τ ++ (R₁ ++ P719.dQ C A' B') := by
    simpa only [List.append_assoc] using decomp
  have winSpell : S71d.seg C q (q+v) = GapMid.pw V τ := by
    apply S71d.seg_eq whole <;> simp [q,q0,off,v,C]
  have winFrac {i j : ℕ} (hi : q ≤ i) (hj : j ≤ q+v) : FracPower Y (S71d.seg C i j) := by
    apply S71b.fracPower_rotate nr.1.length_pos _ kr
    apply S71.fracPower_infix (show FracPower V (GapMid.pw V τ) from ⟨τ,List.infix_refl _⟩)
    rw [← winSpell]
    exact S71d.seg_sub C hi hj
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
  let j := P.length + jc*Y.length
  have jY : jc * Y.length = jc * V.length := by show jc * (V.rotate kr).length = _; rw [yl]
  have spell : S71d.seg C j (j+(Pat Y w 3).length) = Pat Y w 3 := by
    simpa only [j] using pat_at hY (i := jc) (j := 3) (by omega) word
  have cj : c ≤ j := by dsimp [j]; omega
  have oldEnd : j + (Pat Y w 3).length ≤ b := by dsimp [j]; omega
  obtain ⟨x, hx⟩ : ∃ x, x = pp + (j - c) := ⟨_, rfl⟩
  have text : S71d.seg Z x (x+(Pat Y w 3).length) = Pat Y w 3 := by
    rw [hx]; exact (align cj oldEnd).symm.trans spell
  have per : S71d.seg C j (j + (b - j)) = S71d.seg Z x (x + (b - j)) := by
    rw [hx]; exact align cj (by omega)
  have xq : x + (b - j) = qq := by omega
  have jb : j + (b - j) = b := by omega
  rw [xq, jb] at per
  have period : FracPower Y (S71d.seg Z x qq) := by
    rw [← per]; exact winFrac (by dsimp [j]; omega) (by omega)
  have lz := anc.1
  have lenZ : Z.length = L.length + M.length + R.length := by
    rw [lz]; simp only [List.length_append]
  have rz : R <:+ Z := ⟨L ++ M, lz.symm⟩
  have rb : R <:+ B := anc.2.2.1.trans inst.1.2.2.2.1
  have cutLo : x < Z.length - R.length := by dsimp [j] at hx; omega
  have cutHi : Z.length - R.length < x + w.length := by dsimp [j] at hx; omega
  obtain ⟨P₀,u₀,S₂,tr,hqP,sideR⟩ : ∃ P u S, Turned T (tieCR T) Z P u S ∧ qq ≤ P.length ∧
      SideBit T (S71d.seg Z qq P.length) := by
    rcases rightS with ⟨P,u,S,tr,hs,hpos⟩ | hh | hh
    · have hpP : pp < P.length := by
        rcases hpos with hle | ⟨h1,h2,cc,hcc,fcc⟩
        · omega
        · by_contra! hP
          have sub : S71d.seg Z x qq <:+: S71d.seg Z P.length qq :=
            S71d.seg_sub Z (by omega) le_rfl
          have fc : FracPower cc (S71d.seg Z x qq) := S71.fracPower_infix fcc sub
          have lt := S71b.frac_window_lt hC Dp.prim Dp.notRoot Dp.root (k := 0)
            (by rw [List.rotate_zero]; exact Dp.powY) hcc period fc
          rw [GapMid.length_seg Z (by omega) hqZ, ctxR_τ] at lt
          omega
      obtain ⟨g1,g2⟩ := hs hpP
      exact ⟨P,u,S,tr,g1,g2⟩
    · omega
    · omega
  obtain ⟨B₀, hB₀⟩ := inst.1.2.2.2.1
  have hB : B = B₀ ++ us ++ ys ++ Ss := by rw [← hB₀, hBe]; simp only [List.append_assoc]
  exact exclude_three_right T dec hT hodd hτ hn (d := 11*τ+5) (by omega) inst.1.2.1 rz rb scan nr
    tight data tr sideR rfl hqP (by omega) text period cutLo.le cutHi
    (fun f z sf hz lo' hi' reach t1 t2 _ => (right_exit_false T hC hτ nr tight hB hSe rz spS hmax hw
      has hfw hy hz (by omega) reach period (by omega) (by omega)).elim)

end BurnsideOdd.LayLarge
