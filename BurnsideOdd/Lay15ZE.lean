import BurnsideOdd.Lay15ZD

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide
  BurnsideOdd.FinWide S47h BurnsideOdd.LayLarge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 1600000 in
theorem four_past7_falseMid (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n)
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr s₀ s₁ s₂ s₃ pp qq : ℕ} {S₀ S₁ P Q : Wd m}
    (fw : FreeWin T dec (11*τ+5) A B A' E B' V a₀ a₁ G kr τ τ L₁ R₁ Z L M R)
    (ht : Tight T V)
    (stE : Align.StretchE T (tieCR T) Z L M (Cw T dec A' E B') s₀ s₃ pp qq S₀ S₁)
    (cut₁ : s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)))
    (cut₂ : s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq))
    (word : Cw T dec A' E B' = P ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 10 ++ Q)
    (lo : s₀ ≤ P.length)
    (hP0 : P.length < s₀ + S₀.length) (hc0 : s₀ + S₀.length < P.length + (w0 a₀ a₁ τ).length)
    (hb11 : P.length + 10*V.length < s₀ + S₀.length + (qq - pp))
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
  change C = P ++ Pat Y w 10 ++ Q at word
  have size3 := length_pat Y w 3
  have size11 := length_pat Y w 10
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
  change P.length + 10*V.length < b at hb11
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

def TightLateIn15C46At : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr s₀ s₁ s₂ s₃ pp qq : ℕ}
    {S₀ S₁ U W P Q : Wd m},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr τ s₀ s₃ pp qq S₀ S₁ U W →
    SeamZR T A' B' Z L M R → Tight T V →
    q0 T dec A' E B' L₁ < s₀ → s₃ < q0 T dec A' E B' L₁ + τ*V.length →
    s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)) →
    s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq) →
    Cw T dec A' E B' = P ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 10 ++ Q →
    (∃ J, P.length = U.length + J*V.length) →
    s₀ ≤ P.length → P.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 10).length ≤ s₃ →
    P.length < s₀ + S₀.length → s₀ + S₀.length < P.length + (w0 a₀ a₁ τ).length →
    P.length + 4*V.length < s₁ → s₁ < P.length + 4*V.length + (w0 a₀ a₁ τ).length →
    P.length + 6*V.length < s₂ → s₂ < P.length + 6*V.length + (w0 a₀ a₁ τ).length →
    P.length + 10*V.length < s₀ + S₀.length + (qq - pp) →
    s₀ + S₀.length + (qq - pp) < P.length + 10*V.length + (w0 a₀ a₁ τ).length →
    TightWide.LeftIsoFail T A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr → SeamZ4 T A' Z L M → False

set_option maxHeartbeats 1600000 in
theorem tightLateIn15R_of (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) (rRes : TightLateIn15C46At T dec) : TightLateIn15AtR T dec := by
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr s₀ s₃ pp qq J₀ S₀ S₁ U W win sR tight late inW st'
    sp' jb
  have hτ : 5 ≤ τ := by omega
  have win0 := win
  obtain ⟨fw,bad,stE,rightS,sx,frame,op,leftFl,rightBound,rightFrac,leftFrac⟩ := win
  have hd : 7*τ+4 ≤ 11*τ+5 := by omega
  obtain ⟨s₁, cut₁⟩ : ∃ s₁, s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)) := ⟨_, rfl⟩
  obtain ⟨s₂, cut₂⟩ : ∃ s₂, s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq) := ⟨_, rfl⟩
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have eqY : V.rotate kr = w0 a₀ a₁ τ ++ G := fw.2.2.1.2.2.2.1
  obtain ⟨wp, wy, vp⟩ := core_len T dec hτ hn fw
  obtain ⟨SMid, wMid, lP⟩ := core_word frame eqY (j := J₀) (K := 10) (by omega)
  have lJ : J₀ * (V.rotate kr).length = J₀ * V.length := by rw [yl]
  have mJ : (J₀+10)*V.length = J₀*V.length + 10*V.length := by ring
  have l1 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 1
  have l3 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 3
  have lMid := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 10
  have lo : s₀ ≤ (U ++ GapMid.pw (V.rotate kr) J₀).length := by omega
  have hi : (U ++ GapMid.pw (V.rotate kr) J₀).length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 10).length
      ≤ s₃ := by omega
  have ob := old_bounds T dec hτ hn fw stE.1 wMid lo hi
  have bS := CoreWider.old_le_s3 T stE.1
  obtain ⟨form, inM⟩ := mid_data T dec bad fw stE.1 cut₁ cut₂
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have noFour : ¬ Pat (V.rotate kr) (w0 a₀ a₁ τ) 3 <:+: M :=
    midPieceBudget_holds T hC (by omega) M form V fw.2.1 a₀ a₁ G kr τ fw.2.2.1 M
      (List.infix_refl _)
  have tv : τ*V.length = 15*V.length := by rw [h]
  obtain ⟨P0, hP0⟩ : ∃ P0, P0 = (U ++ GapMid.pw (V.rotate kr) J₀).length := ⟨_, rfl⟩
  rw [← hP0] at lo hi ob
  have rAt : ∀ jj, jj + 3 ≤ 10 → s₂ ≤ P0 + jj*V.length →
      P0 + jj*V.length + (3*V.length + (w0 a₀ a₁ τ).length) ≤ s₀ + S₀.length + (qq - pp) → False := by
    intro jj hjj h1 h2
    have sp := pat_at eqY (i := jj) (j := 3) hjj wMid
    rw [← hP0, yl] at sp
    exact right_at T dec hT hodd hτ hn hd tight fw stE rightS cut₁ cut₂ sp (by omega) h1
      (by rw [l3, yl]; omega) (by omega)
  have mx : ∀ ii, ii + 3 ≤ 10 → s₁ ≤ P0 + ii*V.length →
      P0 + ii*V.length + (3*V.length + (w0 a₀ a₁ τ).length) ≤ s₂ → False := by
    intro ii hii h1 h2
    exact mid_excl (i := ii) (b := 3) noFour inM eqY wMid hii (by rw [← hP0, yl]; exact h1)
      (by rw [← hP0, l3, yl]; omega)
  have cs1 : s₀ + S₀.length < s₁ := by
    by_contra! hc
    by_cases r6' : s₂ ≤ P0 + 6*V.length
    · exact rAt 6 (by norm_num) r6' (by omega)
    · exact mx 1 (by norm_num) (by omega) (by omega)
  have cTwo : ∀ ii jc, 3 ≤ ii → ii + 1 ≤ 10 → jc + 2 ≤ 10 → s₁ ≤ P0 + ii*V.length →
      P0 + (ii+1)*V.length + (w0 a₀ a₁ τ).length ≤ s₂ → s₂ ≤ P0 + jc*V.length →
      P0 + 7*V.length ≤ P0 + jc*V.length → False := by
    intro ii jc h0 h1 h2 h3 h4 h5 h6
    have i4 := Nat.mul_le_mul_right V.length (show 4 ≤ ii + 1 by omega)
    have jBase := Nat.mul_le_mul_right V.length (show jc ≤ 8 by omega)
    have j7 := Nat.mul_le_mul_right V.length (show 7 ≤ jc by
      by_contra! hc
      have := Nat.mul_le_mul_right V.length (show jc ≤ 6 by omega)
      omega)
    rw [hP0] at h3 h4 h5 h6
    exact coreTwo_false T dec hT hodd hτ hn win0 sR tight cut₁ cut₂ wMid (i := ii) (jc := jc)
      (by omega) (by omega) h3 h4 h5 (by omega) (by rw [l1, yl, ← hP0]; omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases r6 : s₂ ≤ P0 + 6*V.length
  · exact rAt 6 (by norm_num) r6 (by omega)
  by_cases l4 : P0 + 1*V.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length ≤ s₁
  · have sp := pat_at eqY (i := 1) (j := 3) (by norm_num) wMid
    rw [← hP0, yl] at sp
    exact left_at T dec hT hodd hτ hn hd tight fw stE cut₁ sp (by omega) (by omega) l4 (by omega)
  by_cases a3 : s₁ ≤ P0 + 3*V.length
  · by_cases b6 : P0 + 6*V.length + (w0 a₀ a₁ τ).length ≤ s₂
    · exact mx 3 (by norm_num) a3 (by omega)
    · exact cTwo 3 7 (by norm_num) (by norm_num) (by norm_num) a3 (by omega) (by omega) (by omega)
  by_cases a4 : s₁ ≤ P0 + 4*V.length
  · by_cases b7 : P0 + 7*V.length + (w0 a₀ a₁ τ).length ≤ s₂
    · exact mx 4 (by norm_num) a4 (by omega)
    · by_cases c7 : s₂ ≤ P0 + 7*V.length
      · exact cTwo 4 7 (by norm_num) (by norm_num) (by norm_num) a4 (by omega) c7 (by omega)
      · exact cTwo 4 8 (by norm_num) (by norm_num) (by norm_num) a4 (by omega) (by omega) (by omega)
  by_cases c0 : s₀ + S₀.length ≤ P0
  · have sp := pat_at eqY (i := 0) (j := 3) (by norm_num) wMid
    simp only [Nat.zero_mul, Nat.add_zero] at sp
    rw [← hP0] at sp
    exact left_at T dec hT hodd hτ hn hd tight fw stE cut₁ sp (by omega) c0 (by omega) (by omega)
  have m8 : s₂ < P0 + 8*V.length + (w0 a₀ a₁ τ).length := by
    by_contra! c8
    exact mx 5 (by norm_num) (by omega) (by omega)
  have Mper := mid_per T dec hτ hn fw stE cut₁ cut₂ late (by omega) (by omega) (by omega)
  exact TightWide.left_three_at T dec hT hodd hτ hn (d := 11*τ+5) hd (K := 10) (by norm_num)
    (fun hf => (seamZ_exit T dec hτ hn fw tight Mper sx).elim
      (fun ex => exit_count T dec hτ hn fw tight hf ex)
      (fun s4 => by
        by_cases b7 : P0 + 7*V.length + (w0 a₀ a₁ τ).length ≤ s₂
        · rw [hP0] at m8 b7 lo ob
          exact four_past7_falseMid T dec hτ hn fw tight stE cut₁ cut₂ wMid lo (by omega) ob.1 ob.2
            (by omega) (by omega) b7 m8 hf s4
        by_cases b6 : P0 + 6*V.length + (w0 a₀ a₁ τ).length ≤ s₂
        · by_cases c7 : s₂ ≤ P0 + 7*V.length
          · exact cTwo 5 7 (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) c7 (by omega)
          · exact cTwo 5 8 (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
        by_cases eMid : P0 + 10*V.length + (w0 a₀ a₁ τ).length ≤ s₀ + S₀.length + (qq - pp)
        · exact rAt 7 (by norm_num) (by omega) (by omega)
        rw [hP0] at lo hi ob r6 b6 eMid l4
        exact rRes win0 sR tight late inW cut₁ cut₂ wMid ⟨J₀, by rw [lP, yl]⟩ lo hi (by omega) ob.1 (by omega)
          (by omega) (by omega) (by omega) ob.2 (by omega) hf s4))
    rfl tight fw stE cut₁ wMid (by rw [← hP0]; omega) (by rw [← hP0]; omega) (by omega)
      (by rw [yl, ← hP0]; omega)

end BurnsideOdd.Lay15
