import BurnsideOdd.Lay15D

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide
  BurnsideOdd.FinWide S47h BurnsideOdd.LayLarge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 1600000 in
theorem four_core8_gen (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n)
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr s₀ s₁ s₂ s₃ pp qq K : ℕ} {S₀ S₁ P Q : Wd m}
    (fw : FreeWin T dec (11*τ+5) A B A' E B' V a₀ a₁ G kr τ τ L₁ R₁ Z L M R)
    (ht : Tight T V)
    (stE : Align.StretchE T (tieCR T) Z L M (Cw T dec A' E B') s₀ s₃ pp qq S₀ S₁)
    (cut₁ : s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)))
    (cut₂ : s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq))
    (word : Cw T dec A' E B' = P ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) K ++ Q) (hK : 9 ≤ K)
    (hc6 : s₀ + S₀.length ≤ P.length + 6*V.length)
    (hbBase : P.length + 9*V.length + (w0 a₀ a₁ τ).length ≤ s₀ + S₀.length + (qq - pp))
    (hcs1 : s₀ + S₀.length < s₁) (m6 : s₁ ≤ P.length + 6*V.length)
    (m8w : P.length + 8*V.length + (w0 a₀ a₁ τ).length ≤ s₂)
    (hs2b : s₂ < s₀ + S₀.length + (qq - pp))
    {z cz : Wd m} {f : ℕ} (h12 : OccAt (ctxR T) (5*τ+3) A f z) (hcz : cz ∈ (ctxR T).Root)
    (fcz : FracPower cz z) (bigz : (5*τ+3)*cz.length ≤ z.length)
    (cnt : L.length < f + (τ+2)*cz.length) (fl : f < L.length)
    (zα : GapMid.pw (a₀++a₁) τ <:+: z)
    (s4 : SeamZ4 T A' Z L M) : False := by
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
  change C = P ++ Pat Y w K ++ Q at word
  have size3 := length_pat Y w 3
  have sizeK := length_pat Y w K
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
  have spell : S71d.seg C (P.length + 6*Y.length) (P.length + 6*Y.length+(Pat Y w 3).length) =
      Pat Y w 3 := pat_at hY (i := 6) (j := 3) (by omega) word
  have cj : c ≤ P.length + 6*Y.length := by omega
  have oldEnd : P.length + 6*Y.length + (Pat Y w 3).length ≤ b := by omega
  obtain ⟨z5, hz5⟩ : ∃ z, z = pp + (P.length + 6*Y.length - c) := ⟨_, rfl⟩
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
    clear * - m8w s2eq LM hz5 cj yl hc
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
  obtain ⟨yy, yz, yx, yyl⟩ := count_mid T hC h12 hcz fcz bigz cnt fl
    (Nat.le_add_right _ _) (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by omega)
    (by rw [sg1]; exact shE) (by rw [sg3]; exact shD) ⟨Ps, w₁, S₂, hAw, lP, hmax₁⟩
  rw [sg2] at yx
  have hy1 : FracPower cz yy := S71.fracPower_infix fcz yz
  have hy2 : FracPower (winv (ctxR T).inv as) yy := S71.fracPower_infix fx1 yx
  exact four_roots_false hC (S71c.rootNotInv_ctxR T (by omega) hC) hτ data.1 has hcz hρ7 hzc
    hy1 hy2 yyl

set_option maxHeartbeats 3200000 in
theorem early_end_gen (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (hτ : 5 ≤ τ)
    (hn : 36*τ+17 ≤ n)
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr s₀ s₁ s₂ s₃ pp qq K : ℕ}
    {S₀ S₁ U W Q : Wd m}
    (win : WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr τ s₀ s₃ pp qq S₀ S₁ U W)
    (sR : SeamZR T A' B' Z L M R) (tight : Tight T V)
    (early : s₀ ≤ q0 T dec A' E B' L₁) (inW : s₃ < q0 T dec A' E B' L₁ + τ*V.length)
    (cut₁ : s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)))
    (cut₂ : s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq))
    (word : Cw T dec A' E B' = U ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) K ++ Q) (hK : 9 ≤ K)
    (hcq : s₀ + S₀.length < q0 T dec A' E B' L₁)
    (m5 : U.length + 5*V.length < s₁) (m5' : s₁ < U.length + 5*V.length + (w0 a₀ a₁ τ).length)
    (m8w : U.length + 8*V.length + (w0 a₀ a₁ τ).length ≤ s₂)
    (mBase' : s₂ < U.length + 9*V.length + (w0 a₀ a₁ τ).length)
    (hbBase : U.length + 9*V.length + (w0 a₀ a₁ τ).length ≤ s₀ + S₀.length + (qq - pp)) : False := by

  obtain ⟨fw,bad,stE,rightS,sx,frame,op,leftFl,rightBound,rightFrac,leftFrac⟩ := win
  have hd : 7*τ+4 ≤ 11*τ+5 := by omega
  have yl0 : (V.rotate kr).length = V.length := List.length_rotate _ _
  obtain ⟨wp, wy, vp⟩ := core_len T dec hτ hn fw

  have rm := Nat.mod_lt kr vp
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have fw0 := fw
  have stE0 := stE
  have word0 := word
  have bS0 := CoreWider.old_le_s3 T stE.1
  have Mper := mid_per' T dec hτ hn fw stE cut₁ cut₂ (by omega) (by omega) (by omega) (by omega)
  obtain ⟨st,side⟩ := stE
  obtain ⟨inst,nr,data,window,scan,anc,can,noLong⟩ := fw
  let Y := V.rotate kr
  let w := w0 a₀ a₁ τ
  have D : Loc4.PatD (ctxR T) Y w G (a₀ ++ a₁) := Loc4.patD_rotV T hC nr data
  have hY : Y = w ++ G := D.eq
  have yl : Y.length = V.length := yl0
  have wl : w.length = (w0 a₀ a₁ τ).length := rfl
  have tw : τ*(a₀++a₁).length ≤ w.length := by have := D.t_le; rwa [ctxR_τ] at this
  have lYG : (w0 a₀ a₁ τ ++ G).length = Y.length := by rw [← hY]
  obtain ⟨hs03,hs3C,hpq,hqZ,stretch,side0,side1,turnL,turnR⟩ := st
  let C := Cw T dec A' E B'
  change s₃ ≤ C.length at hs3C
  change C = U ++ Pat Y w K ++ Q at word
  have size3 := length_pat Y w 3
  have size4 := length_pat Y w 4
  have size8 := length_pat Y w 8
  have sizeK := length_pat Y w K
  have p8 : (Pat Y w 8).length = (Pat (V.rotate kr) (w0 a₀ a₁ τ) 8).length := rfl
  have p4 : (Pat Y w 4).length = (Pat (V.rotate kr) (w0 a₀ a₁ τ) 4).length := rfl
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
  have cut := cut₁
  change s₁ = s₀ + (S₀.length + (max pp (min L.length qq) - pp)) at cut
  have ppL : pp < L.length := by omega
  have Lk : L.length = pp + (s₁ - c) := by omega
  obtain ⟨P,u,S,E₂,tr,sideE,sideWord⟩ := side ppL (by omega)
  have su := congrArg List.length tr.1.1
  rw [sideWord] at su
  simp only [List.length_append,List.length_drop] at su
  have sideEnd : P.length+u.length+E₂.length = pp := by omega
  obtain ⟨x, hx⟩ : ∃ x, x = pp + (U.length - c) := ⟨_, rfl⟩
  have jj : S71d.seg C U.length (U.length+(Pat Y w 8).length) = Pat Y w 8 := by
    simpa only [Nat.zero_mul,Nat.add_zero] using pat_at hY (i := 0) (j := 8) (by omega) word
  have cU : c ≤ U.length := by omega
  have sy : U.length+(Pat Y w 8).length ≤ b := by omega
  have z8 : S71d.seg Z x (x+(Pat Y w 8).length) = Pat Y w 8 := by
    rw [hx]; exact (align cU sy).symm.trans jj
  have zlen : x+(Pat Y w 8).length ≤ Z.length := by omega
  have px4 : x+(Pat Y w 4).length ≤ L.length := by omega
  obtain ⟨kind,seq,σ,i,vi,ci,f,z,_,_,_,_,_,hiZ,_,pi,ix,ent,fin,hci,fc,big,_,far,_,f0,f1,reach,_⟩ :=
    Sp718.Floor.Sp718.failed_in_prefix T dec hT hodd hτ hn hd anc.1 inst.1.1
      (anc.2.1.trans inst.1.2.2.1) scan nr tight data tr (by omega) px4 zlen z8
  change x+3*Y.length < f at f0
  change f < x+3*Y.length+w.length at f1
  change L.length ≤ f+z.length at reach
  obtain ⟨cz, hcz, fcz, bigz⟩ := far.root
  have bigz' : (5*τ+3)*cz.length ≤ z.length := bigz
  have lz : L <+: Z := ⟨M++R, by rw [anc.1, List.append_assoc]⟩
  have la : L <+: A := anc.2.1.trans inst.1.2.2.1
  have per8 : FracPower Y (S71d.seg Z x L.length) := by
    apply S71.fracPower_infix (D.frac 8)
    rw [← z8]; exact S71d.seg_sub Z le_rfl (by omega)
  have cnt := TwoWide.before_cut T hC nr tight lz la per8 (le_refl L.length) (by omega) (by omega)
    far hcz fcz reach
  have fl : f < L.length := by omega
  have zfull := eq_of_seg z8 zlen
  have tx : (Z.take x).length = x := by rw [List.length_take]; omega
  have t3 := pat_at hY (i := 1) (j := 3) (by norm_num) zfull
  rw [tx] at t3
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 = x + 1*Y.length := ⟨_, rfl⟩
  rw [← hx1] at t3
  have hx1Z : x1 + (Pat Y w 3).length ≤ Z.length := by omega
  rw [hY] at t3 hx1Z
  obtain ⟨cw1, -, -⟩ := core_words (by omega : 2 ≤ τ) t3 hx1Z
  have hcore := cw1 3 (by norm_num)
  rw [lYG] at hcore
  have e4 : x1 + 3*Y.length + τ*(a₀++a₁).length ≤ L.length := by omega
  have share := seg_pre_eq la lz e4 (i := x1 + 3*Y.length)
  have far' := far
  obtain ⟨Pz,Sz,ofr,ef⟩ := far'
  have zseg : S71d.seg A f (f+z.length) = z :=
    S71d.seg_eq ofr.1 ef.symm (by rw [ef] : f+z.length=Pz.length+z.length)
  have zα : GapMid.pw (a₀++a₁) τ <:+: z := by
    rw [← zseg, ← hcore, ← share]
    exact S71d.seg_sub A (by omega) (by omega)
  exact (seamZ_exit T dec hτ hn fw0 tight Mper sx).elim
    (fun ex => exit_count' T hτ hn far hcz fcz bigz' cnt fl reach ex)
    (fun s4 => four_core8_gen T dec hτ hn fw0 tight stE0 cut₁ cut₂ word0 hK (by omega) (by omega)
      (by omega) (by omega) m8w (by omega) far hcz fcz bigz' cnt fl zα s4)

def TightEarlyIn15CAt : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr s₀ s₁ s₂ s₃ pp qq : ℕ}
    {S₀ S₁ U W Q : Wd m},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr τ s₀ s₃ pp qq S₀ S₁ U W →
    SeamZR T A' B' Z L M R → Tight T V →
    s₀ ≤ q0 T dec A' E B' L₁ → s₃ < q0 T dec A' E B' L₁ + τ*V.length →
    s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)) →
    s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq) →
    Cw T dec A' E B' = U ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 11 ++ Q →
    V.length < kr % V.length + (w0 a₀ a₁ τ).length →
    U.length + 3*V.length < s₁ → s₁ < U.length + 5*V.length + (w0 a₀ a₁ τ).length →
    U.length + 7*V.length < s₂ → s₂ < U.length + 8*V.length + (w0 a₀ a₁ τ).length →
    U.length + 11*V.length < s₀ + S₀.length + (qq - pp) →
    s₀ + S₀.length + (qq - pp) < U.length + 11*V.length + (w0 a₀ a₁ τ).length →
    ((q0 T dec A' E B' L₁ ≤ s₀ + S₀.length ∧ s₁ ≤ U.length + 4*V.length ∧
        U.length + 7*V.length + (w0 a₀ a₁ τ).length ≤ s₂ ∧
        (U.length < s₀ + S₀.length ∨ s₁ < U.length + 3*V.length + (w0 a₀ a₁ τ).length)) ∨
      (s₀ + S₀.length < q0 T dec A' E B' L₁ ∧
        (U.length + 7*V.length + (w0 a₀ a₁ τ).length ≤ s₂ ∨ U.length + 5*V.length < s₁))) →
    False

set_option maxHeartbeats 3200000 in
theorem tightEarlyIn15R_ofC (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) (rI : TightEarlyIn15CAt T dec) : TightEarlyInLargeAtR T dec := by
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr s₀ s₃ pp qq S₀ S₁ U W win sR tight early inW
  have hτ : 5 ≤ τ := by omega
  have win0 := win
  obtain ⟨fw,bad,stE,rightS,sx,frame,op,leftFl,rightBound,rightFrac,leftFrac⟩ := win
  have hd : 7*τ+4 ≤ 11*τ+5 := by omega
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have eqY : V.rotate kr = w0 a₀ a₁ τ ++ G := fw.2.2.1.2.2.2.1
  obtain ⟨wp, wy, vp⟩ := core_len T dec hτ hn fw
  have tv : τ*V.length = 15*V.length := by rw [h]
  have frameTop : Cw T dec A' E B' = U ++ GapMid.pw (V.rotate kr) 14 ++ W := by
    have eTop : τ - 1 = 14 := by rw [h]
    rw [← eTop]; exact frame
  have rm := Nat.mod_lt kr vp
  have l3 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 3
  have l5 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 5
  have l8 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 8
  have l11 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 11
  have l12 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 12
  obtain ⟨S11, w11⟩ := pat_of_frame frameTop eqY (by norm_num : 11+1 ≤ 14)
  obtain ⟨s₁, cut₁⟩ : ∃ s₁, s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)) := ⟨_, rfl⟩
  obtain ⟨s₂, cut₂⟩ : ∃ s₂, s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq) := ⟨_, rfl⟩
  have lo : s₀ ≤ U.length := by omega
  have bS := CoreWider.old_le_s3 T stE.1
  obtain ⟨form, inM⟩ := mid_data T dec bad fw stE.1 cut₁ cut₂
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have noFour : ¬ Pat (V.rotate kr) (w0 a₀ a₁ τ) 3 <:+: M :=
    midPieceBudget_holds T hC (by omega) M form V fw.2.1 a₀ a₁ G kr τ fw.2.2.1 M
      (List.infix_refl _)
  have p0 : min (max s₀ (q0 T dec A' E B' L₁)) (q0 T dec A' E B' L₁ + τ*V.length) ≤ U.length := by
    omega
  have sp0 := pat_at eqY (i := 0) (j := 3) (by norm_num) w11
  simp only [Nat.zero_mul, Nat.add_zero] at sp0
  by_cases room : kr % V.length + (w0 a₀ a₁ τ).length ≤ V.length
  ·
    obtain ⟨S12, w12⟩ := pat_of_frame frameTop eqY (by norm_num : 12+1 ≤ 14)
    have hi : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 12).length ≤ s₃ := by omega
    have ob := old_bounds T dec hτ hn fw stE.1 w12 lo hi
    have p3 : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 12).length ≤
        min (max s₃ (q0 T dec A' E B' L₁)) (q0 T dec A' E B' L₁ + τ*V.length) := by omega
    by_cases r8 : s₂ ≤ U.length + 8*(V.rotate kr).length
    · exact right_at T dec hT hodd hτ hn hd tight fw stE rightS cut₁ cut₂
        (pat_at eqY (i := 8) (j := 3) (by norm_num) w12) (by omega) r8 (by omega) (by omega)
    have m4 : U.length + 4*(V.rotate kr).length < s₁ := by
      by_contra! c4
      exact mid_excl (i := 4) (b := 3) noFour inM eqY w12 (by norm_num) c4 (by omega)
    by_cases cq : q0 T dec A' E B' L₁ ≤ s₀ + S₀.length
    · by_cases c0 : s₀ + S₀.length ≤ U.length
      · exact left_at T dec hT hodd hτ hn hd tight fw stE cut₁ sp0 cq c0 (by omega) (by omega)
      by_cases l1 : U.length + 1*(V.rotate kr).length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length ≤ s₁
      · exact left_at T dec hT hodd hτ hn hd tight fw stE cut₁
          (pat_at eqY (i := 1) (j := 3) (by norm_num) w12) cq (by omega) l1 (by omega)
      have m8 : s₂ < U.length + 8*V.length + (w0 a₀ a₁ τ).length := by
        by_contra! c8
        exact mid_excl (i := 5) (b := 3) noFour inM eqY w12 (by norm_num) (by omega) (by omega)
      have Mper := mid_per' T dec hτ hn fw stE cut₁ cut₂ (by omega) (by omega) (by omega) (by omega)
      exact TightWide.left_three_at T dec hT hodd hτ hn (d := 11*τ+5) hd (K := 12) (by norm_num)
        (fun hf => (seamZ_exit T dec hτ hn fw tight Mper sx).elim
          (fun ex => exit_count T dec hτ hn fw tight hf ex)
          (fun s4 => four_past7_false' T dec hτ hn fw tight stE cut₁ cut₂ w11 lo (by omega) ob.1
            (by omega) (by omega) (by omega) (by omega) m8 hf s4))
        rfl tight fw stE cut₁ w12 p0 p3 cq (by rw [yl]; omega)
    have sp8 := pat_at eqY (i := 0) (j := 8) (by norm_num) w12
    simp only [Nat.zero_mul, Nat.add_zero] at sp8
    by_cases a5 : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length ≤ s₁
    · exact aligned_left T dec hT hodd hτ hn hd tight fw stE cut₁ sp8 (by omega) (by omega) a5
    have mBase : s₂ < U.length + 9*V.length + (w0 a₀ a₁ τ).length := by
      by_contra! cBase
      exact mid_excl (i := 6) (b := 3) noFour inM eqY w12 (by norm_num) (by omega) (by omega)
    by_cases c8 : s₂ < U.length + 8*V.length + (w0 a₀ a₁ τ).length
    · exact coreJ_false T dec hT hodd hτ hn win0 sR tight cut₁ cut₂ w12 (i := 6) (jc := 8)
        (by norm_num) (by norm_num) (by omega) (by omega) (by omega) c8 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    have m5 : U.length + 5*(V.rotate kr).length < s₁ := by
      by_contra! c5
      exact mid_excl (i := 5) (b := 3) noFour inM eqY w12 (by norm_num) c5 (by omega)
    exact early_end_gen T dec hT hodd hτ hn win0 sR tight early inW cut₁ cut₂ w12 (by norm_num)
      (by omega) (by omega) (by omega) (by omega) mBase (by omega)
  have hi : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 11).length ≤ s₃ := by omega
  have ob := old_bounds T dec hτ hn fw stE.1 w11 lo hi
  have p3 : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 11).length ≤
      min (max s₃ (q0 T dec A' E B' L₁)) (q0 T dec A' E B' L₁ + τ*V.length) := by omega
  by_cases r7 : s₂ ≤ U.length + 7*(V.rotate kr).length
  · exact right_at T dec hT hodd hτ hn hd tight fw stE rightS cut₁ cut₂
      (pat_at eqY (i := 7) (j := 3) (by norm_num) w11) (by omega) r7 (by omega) (by omega)
  have m3 : U.length + 3*(V.rotate kr).length < s₁ := by
    by_contra! c3
    exact mid_excl (i := 3) (b := 3) noFour inM eqY w11 (by norm_num) c3 (by omega)
  by_cases cq : q0 T dec A' E B' L₁ ≤ s₀ + S₀.length
  ·
    by_cases c0 : s₀ + S₀.length ≤ U.length ∧
        U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length ≤ s₁
    · exact left_at T dec hT hodd hτ hn hd tight fw stE cut₁ sp0 cq c0.1 c0.2 (by omega)
    by_cases l1 : U.length < s₀ + S₀.length ∧
        U.length + 1*(V.rotate kr).length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length ≤ s₁
    · exact left_at T dec hT hodd hτ hn hd tight fw stE cut₁
        (pat_at eqY (i := 1) (j := 3) (by norm_num) w11) cq (by omega) l1.2 (by omega)
    have m8 : s₂ < U.length + 8*V.length + (w0 a₀ a₁ τ).length := by
      by_contra! c8
      exact mid_excl (i := 5) (b := 3) noFour inM eqY w11 (by norm_num) (by omega) (by omega)
    by_cases a7 : s₂ < U.length + 7*V.length + (w0 a₀ a₁ τ).length
    · exact coreJ_false T dec hT hodd hτ hn win0 sR tight cut₁ cut₂ w11 (i := 5) (jc := 7)
        (by norm_num) (by norm_num) (by omega) (by omega) (by omega) a7 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    by_cases F : U.length + 11*V.length + (w0 a₀ a₁ τ).length ≤ s₀ + S₀.length + (qq - pp)
    · by_cases r8 : s₂ ≤ U.length + 8*(V.rotate kr).length
      · exact right_at T dec hT hodd hτ hn hd tight fw stE rightS cut₁ cut₂
          (pat_at eqY (i := 8) (j := 3) (by norm_num) w11) (by omega) r8 (by omega) (by omega)
      exact coreJ_false T dec hT hodd hτ hn win0 sR tight cut₁ cut₂ w11 (i := 5) (jc := 8)
        (by norm_num) (by norm_num) (by omega) (by omega) (by omega) m8 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    by_cases sTop : s₁ ≤ U.length + 4*V.length
    · exact rI win0 sR tight early inW cut₁ cut₂ w11 (by omega) (by omega) (by omega) (by omega) m8
        (by omega) (by omega) (Or.inl ⟨cq, sTop, by omega, by omega⟩)
    have Mper := mid_per' T dec hτ hn fw stE cut₁ cut₂ (by omega) (by omega) (by omega) (by omega)
    exact TightWide.left_three_at T dec hT hodd hτ hn (d := 11*τ+5) hd (K := 11) (by norm_num)
      (fun hf => (seamZ_exit T dec hτ hn fw tight Mper sx).elim
        (fun ex => exit_count T dec hτ hn fw tight hf ex)
        (fun s4 => four_past7_false' T dec hτ hn fw tight stE cut₁ cut₂ w11 lo (by omega) ob.1
          (by omega) (by omega) (by omega) (by omega) m8 hf s4))
      rfl tight fw stE cut₁ w11 p0 p3 cq (by rw [yl]; omega)
  have sp8 := pat_at eqY (i := 0) (j := 8) (by norm_num) w11
  simp only [Nat.zero_mul, Nat.add_zero] at sp8
  by_cases a5 : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length ≤ s₁
  · exact aligned_left T dec hT hodd hτ hn hd tight fw stE cut₁ sp8 (by omega) (by omega) a5
  have mBase : s₂ < U.length + 9*V.length + (w0 a₀ a₁ τ).length := by
    by_contra! cBase
    exact mid_excl (i := 6) (b := 3) noFour inM eqY w11 (by norm_num) (by omega) (by omega)
  by_cases c8 : s₂ < U.length + 8*V.length + (w0 a₀ a₁ τ).length
  · by_cases a7 : s₂ < U.length + 7*V.length + (w0 a₀ a₁ τ).length ∧ s₁ ≤ U.length + 5*V.length
    · exact coreJ_false T dec hT hodd hτ hn win0 sR tight cut₁ cut₂ w11 (i := 5) (jc := 7)
        (by norm_num) (by norm_num) (by omega) (by omega) (by omega) a7.1 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    by_cases F : U.length + 11*V.length + (w0 a₀ a₁ τ).length ≤ s₀ + S₀.length + (qq - pp)
    · by_cases r8 : s₂ ≤ U.length + 8*(V.rotate kr).length
      · exact right_at T dec hT hodd hτ hn hd tight fw stE rightS cut₁ cut₂
          (pat_at eqY (i := 8) (j := 3) (by norm_num) w11) (by omega) r8 (by omega) (by omega)
      exact coreJ_false T dec hT hodd hτ hn win0 sR tight cut₁ cut₂ w11 (i := 6) (jc := 8)
        (by norm_num) (by norm_num) (by omega) (by omega) (by omega) c8 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    exact rI win0 sR tight early inW cut₁ cut₂ w11 (by omega) (by omega) (by omega) (by omega) c8
      (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩)
  have m5 : U.length + 5*(V.rotate kr).length < s₁ := by
    by_contra! c5
    exact mid_excl (i := 5) (b := 3) noFour inM eqY w11 (by norm_num) c5 (by omega)
  exact early_end_gen T dec hT hodd hτ hn win0 sR tight early inW cut₁ cut₂ w11 (by norm_num)
    (by omega) (by omega) (by omega) (by omega) mBase (by omega)

end BurnsideOdd.Lay15
