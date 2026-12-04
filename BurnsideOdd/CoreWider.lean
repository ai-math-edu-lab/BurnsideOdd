import BurnsideOdd.CoreBroadC

namespace BurnsideOdd.CoreWider

section Right
open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem right_fourWider (hT : T.toTower.RelSpecUpTo k)
    (hodd : n%2=1) (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {d : ℕ} (hd : 7*τ+4 ≤ d)
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R S₀ S₁ U W : Wd m}
    {kr N s₀ s₁ s₂ s₃ pp qq r : ℕ} (hr : 1 ≤ r) (ht : Tight T V)
    (fw : FreeWin T dec d A B A' E B' V a₀ a₁ G kr τ N L₁ R₁ Z L M R)
    (stE : Align.StretchE T (tieCR T) Z L M (Cw T dec A' E B') s₀ s₃ pp qq S₀ S₁)
    (rightS : (∃ P u S, Turned T (tieCR T) Z P u S ∧
          (pp < P.length → qq ≤ P.length ∧ SideBit T (S71d.seg Z qq P.length)) ∧
          (qq ≤ P.length ∨ (P.length ≤ qq ∧ qq ≤ P.length + u.length ∧
            ∃ c ∈ (ctxR T).Root, FracPower c (S71d.seg Z P.length qq)))) ∨
        pp = qq ∨ qq ≤ L.length + M.length)
    (cut₁ : s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)))
    (cut₂ : s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq))
    (word : Cw T dec A' E B' = U ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) (r+4) ++ W)
    (p0 : min (max s₀ (q0 T dec A' E B' L₁)) (q0 T dec A' E B' L₁+N*V.length) ≤ U.length)
    (p3 : U.length+(Pat (V.rotate kr) (w0 a₀ a₁ τ) (r+4)).length ≤
      min (max s₃ (q0 T dec A' E B' L₁)) (q0 T dec A' E B' L₁+N*V.length))
    (inOld : s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + N*V.length)
    (right : s₂ ≤ U.length + r*(V.rotate kr).length) : False := by
  obtain ⟨st,_⟩ := stE
  let Y := V.rotate kr
  let w := w0 a₀ a₁ τ
  let q := q0 T dec A' E B' L₁
  let v := N * V.length
  obtain ⟨inst,nr,data,window,scan,anc,can,noLong⟩ := fw
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have D : Loc4.PatD (ctxR T) Y w G (a₀ ++ a₁) := Loc4.patD_rotV T hC nr data
  have hY : Y = w ++ G := D.eq
  have yp : 0 < Y.length := D.ypos
  have wp : 0 < w.length :=
    (Nat.mul_pos (show 0 < (ctxR T).τ by rw [ctxR_τ]; omega)
      (hC.root_primitive _ D.root).length_pos).trans_le D.t_le
  have wy : w.length ≤ Y.length := D.w_le
  have tw : τ*(a₀++a₁).length ≤ w.length := by
    have := D.t_le; rw [ctxR_τ] at this; exact this
  have sideFree (S : Wd m) (hs : SideBit T S) : ¬ w <:+: S := by
    intro hit
    have pow := (pw_infix_of_le (a₀ ++ a₁) (le_refl τ) a₀).trans hit
    rcases hs with rfl | ⟨F,hF,hs⟩
    · simpa using hit.length_le.trans_lt (by simpa using wp : ([] : Wd m).length < w.length)
    · exact side_noPow T hC hF hs data.1 pow
  obtain ⟨hs03,hs3C,hpq,hqZ,stretch,side0,side1,turnL,turnR⟩ := st
  change min (max s₀ q) (q + v) ≤ U.length at p0
  change U.length + (Pat Y w (r+4)).length ≤ min (max s₃ q) (q + v) at p3
  change s₀ + S₀.length + (qq - pp) ≤ q + v at inOld
  change s₂ ≤ U.length + r*Y.length at right
  let C := Cw T dec A' E B'
  change s₃ ≤ C.length at hs3C
  change C = U ++ Pat Y w (r+4) ++ W at word
  have atCore (i j : ℕ) (bound : i + j ≤ r+4) := pat_at hY (i := i) (j := j) bound word
  have zero : Pat Y w 0 = w := by simp [Pat, GapMid.pw]
  have startCore (i : ℕ) (hi : i ≤ r+4) :
      S71d.seg C (U.length + i*Y.length) (U.length + i*Y.length + w.length) = w := by
    simpa only [zero] using atCore i 0 (by omega)
  have len (j : ℕ) := length_pat Y w j
  have lK := len (r+4)
  have size3 := len 3
  have lower : s₀ ≤ U.length ∧ q ≤ U.length := by clear * - p0 p3 lK wp; omega
  have upper : U.length + (Pat Y w (r+4)).length ≤ s₃ := by clear * - p0 p3 lK wp; omega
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
  change S71d.seg C b s₃ = S₁ at last
  have firstEnd : c < U.length + w.length := by
    by_contra! bad
    apply sideFree S₀ side0
    have a := startCore 0 (Nat.zero_le _)
    simp only [Nat.zero_mul,Nat.add_zero] at a
    rw [← first, ← a]
    exact S71d.seg_sub C lower.1 bad
  have lastStart : U.length + (r+4)*Y.length < b := by
    by_contra! bad
    apply sideFree S₁ side1
    rw [← last, ← startCore (r+4) le_rfl]
    exact S71d.seg_sub C bad (by rw [lK] at upper; omega)
  clear_value b c
  have bs : b ≤ s₃ := by omega
  have cb : c ≤ b := by omega
  have eqEnd : pp + (b-c) = qq := by omega
  have align {j l : ℕ} (lo : c ≤ j) (hi : j+l ≤ b) :=
    seg_aligned (W := C) (Z := Z) (g := pp) (bs.trans hs3C) cb (by rw [eqEnd]; exact hqZ)
      (by rw [eqEnd]; exact old) lo hi
  have decomp := P719.decomp C A' B'
  change P719.dM C A' B' = _ at window
  rw [window] at decomp
  have whole : C = (P719.lcp C A' ++ L₁) ++ GapMid.pw V N ++ (R₁ ++ P719.dQ C A' B') := by
    simpa only [List.append_assoc] using decomp
  have winSpell : S71d.seg C q (q+v) = GapMid.pw V N := by
    apply S71d.seg_eq whole <;> simp [q,q0,off,v,C]
  have winFrac {i j : ℕ} (hi : q ≤ i) (hj : j ≤ q+v) : FracPower Y (S71d.seg C i j) := by
    apply S71b.fracPower_rotate nr.1.length_pos _ kr
    apply S71.fracPower_infix (show FracPower V (GapMid.pw V N) from ⟨N,List.infix_refl _⟩)
    rw [← winSpell]
    exact S71d.seg_sub C hi hj
  have c1 : pp ≤ WinLow.cut1 L pp qq := by unfold WinLow.cut1; omega
  have c2 : WinLow.cut1 L pp qq ≤ WinLow.cut2 L M pp qq := by unfold WinLow.cut2; omega
  have LMof : WinLow.cut2 L M pp qq < qq → L.length + M.length ≤ WinLow.cut2 L M pp qq := by
    intro hlt
    clear * - hlt
    unfold WinLow.cut2 at hlt ⊢; omega
  generalize hk1 : WinLow.cut1 L pp qq = k1 at *
  generalize hk2 : WinLow.cut2 L M pp qq = k2 at *
  have s2eq : s₂ + pp = s₀ + S₀.length + k2 := by
    clear * - cut₁ cut₂ c1 c2; omega
  have rK : r*Y.length + 4*Y.length = (r+4)*Y.length := by ring
  have cut2lt : k2 < qq := by
    clear * - s2eq right lastStart hb hc hpq rK; omega
  have LM : L.length + M.length ≤ k2 := LMof cut2lt
  have rY : Y.length ≤ r*Y.length := Nat.le_mul_of_pos_left _ hr
  have long : 4*Y.length ≤ qq - pp := by clear * - lastStart firstEnd hb wy rK rY; omega
  obtain ⟨P₀,u₀,S₂,tr,hqP,sideR⟩ : ∃ P u S, Turned T (tieCR T) Z P u S ∧ qq ≤ P.length ∧
      SideBit T (S71d.seg Z qq P.length) := by
    rcases rightS with ⟨P,u,S,tr,hs,hpos⟩ | hh | hh
    · have hpP : pp < P.length := by
        rcases hpos with hle | ⟨h1,h2,cc,hcc,fcc⟩
        · omega
        · by_contra! hP
          obtain ⟨m0, hm0⟩ : ∃ m0, m0 = max c q := ⟨_, rfl⟩
          have sub : S71d.seg Z (pp + (m0 - c)) qq <:+: S71d.seg Z P.length qq :=
            S71d.seg_sub Z (by omega) le_rfl
          have fc : FracPower cc (S71d.seg Z (pp + (m0 - c)) qq) := S71.fracPower_infix fcc sub
          have al := align (j := m0) (l := b - m0) (by omega) (by omega)
          have e2 : pp + (m0 - c) + (b - m0) = qq := by omega
          rw [e2] at al
          have fy : FracPower Y (S71d.seg Z (pp + (m0 - c)) qq) := by
            rw [← al]; exact winFrac (by omega) (by omega)
          have lt := S71b.frac_window_lt hC D.prim D.notRoot D.root (k := 0)
            (by rw [List.rotate_zero, D.eq]; exact D.pow.trans (List.prefix_append _ _).isInfix)
            hcc fy fc
          rw [GapMid.length_seg Z (by omega) hqZ, ctxR_τ] at lt
          have yl : Y.length = V.length := List.length_rotate _ _
          clear * - lt yl hm0 lastStart firstEnd lower rK rY wy tw e2 hb
          omega
      obtain ⟨g1,g2⟩ := hs hpP
      exact ⟨P,u,S,tr,g1,g2⟩
    · omega
    · omega
  obtain ⟨j, hj⟩ : ∃ j, j = U.length + r*Y.length := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = pp + (j - c) := ⟨_, rfl⟩
  have cj : c ≤ j := by omega
  have sy : j + (Pat Y w 3).length ≤ b := by rw [size3]; clear * - hj lastStart rK wy; omega
  have jj : S71d.seg C j (j+(Pat Y w 3).length) = Pat Y w 3 := by
    rw [hj]; exact atCore r 3 (by omega)
  have text : S71d.seg Z x (x+(Pat Y w 3).length) = Pat Y w 3 := by
    rw [hx]; exact (align cj sy).symm.trans jj
  have per : S71d.seg C j (j + (b - j)) = S71d.seg Z x (x + (b - j)) := by
    rw [hx]; exact align cj (by omega)
  have xq : x + (b - j) = qq := by omega
  rw [xq] at per
  have period : FracPower Y (S71d.seg Z x qq) := by
    rw [← per]; exact winFrac (by omega) (by omega)
  have lz := anc.1
  have lenZ : Z.length = L.length + M.length + R.length := by
    rw [lz]; simp only [List.length_append]
  exact CoreBroad.exclude_four_right T dec hT hodd hτ hn hd (e := qq)
    (E := S71d.seg Z qq P₀.length) inst.1.2.1 ⟨L ++ M, lz.symm⟩
    (anc.2.2.1.trans inst.1.2.2.2.1) scan nr ht data tr sideR rfl hqP (by omega)
    (show x + (Pat Y w 3).length ≤ qq by omega)
    text period

set_option maxHeartbeats 1600000 in
theorem right_six4 (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {d : ℕ} (hd : 7 * τ + 4 ≤ d)
    {A B A'' E B'' V a₀ a₁ X₁ : Wd m} {kr N : ℕ} {L₁ R₁ X L₀ Mm R₀ : Wd m}
    {s₀ s₁ s₂ s₃ pp qq : ℕ} {S₀ S₁ U W : Wd m} {K' : ℕ} (ht : Tight T V)
    (hFW : FreeWin T dec d A B A'' E B'' V a₀ a₁ X₁ kr τ N L₁ R₁ X L₀ Mm R₀)
    (hSt : WinLow.Stretch T (RankR.tieCR T) X L₀ Mm (Cw T dec A'' E B'') s₀ s₃ pp qq S₀ S₁)
    (hs₁ : s₁ = s₀ + (S₀.length + (WinLow.cut1 L₀ pp qq - pp)))
    (hs₂ : s₂ = s₁ + (WinLow.cut2 L₀ Mm pp qq - WinLow.cut1 L₀ pp qq))
    (hUW : Cw T dec A'' E B'' = U ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) (K' + 9) ++ W)
    (p0 : min (max s₀ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length) ≤ U.length)
    (pR : s₂ ≤ U.length + (K' + 4) * (V.rotate kr).length)
    (p3 : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) (K' + 9)).length ≤
      min (max s₃ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length))
    (hold : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) (K' + 9)).length ≤
      s₀ + S₀.length + (qq - pp)) : False := by
  obtain ⟨hI, hV, hR, hw, hX, hanc, hcZ, hl⟩ := hFW
  have hXe := hanc.1
  subst hXe
  obtain ⟨hs03, hs3C, hpq, hqX, hseg, hS₀, hS₁, hleft, hright⟩ := hSt
  have hC := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hκ : ((n : ℚ) - d) + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ) := by
    have : ((7 * τ + 4 : ℕ) : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    linarith
  have D := Loc4.patD_rotV T hC hV hR
  have ha : a₀ ++ a₁ ∈ (RankR.ctxR T).Root := hR.1
  have hne : a₀ ++ a₁ ≠ [] := by
    intro h; exact hR.2.1 (List.append_eq_nil_iff.1 h).2
  have hnil := pw_nil_free (τ := τ) (a := a₀ ++ a₁) hne (by omega)
  have hside : ∀ S, SideBit T S → ¬ GapMid.pw (a₀ ++ a₁) τ <:+: S := by
    rintro S (rfl | ⟨D, hD, hSD⟩)
    · exact hnil
    · exact side_noPow T hC hD hSD ha
  have hinf : GapMid.pw (a₀ ++ a₁) τ <:+: w0 a₀ a₁ τ := pw_infix_of_le _ le_rfl a₀
  have hY : V.rotate kr = w0 a₀ a₁ τ ++ X₁ := hR.2.2.2.1
  have hYpos : 0 < (V.rotate kr).length := D.ypos
  have hwY : (w0 a₀ a₁ τ).length ≤ (V.rotate kr).length := by
    rw [hY]; exact (List.prefix_append _ _).length_le
  have hwτ : τ * (a₀ ++ a₁).length ≤ (w0 a₀ a₁ τ).length := by
    have := D.pow.length_le
    rwa [length_flatten_replicate, RankR.ctxR_τ] at this
  have hRB : R₀ <:+ B := hanc.2.2.1.trans hI.1.2.2.2.1
  have hc1 : pp ≤ WinLow.cut1 L₀ pp qq := by unfold WinLow.cut1; omega
  have hc2 : WinLow.cut1 L₀ pp qq ≤ WinLow.cut2 L₀ Mm pp qq := by unfold WinLow.cut2; omega
  have hc2m : min (L₀.length + Mm.length) qq ≤ WinLow.cut2 L₀ Mm pp qq := by
    unfold WinLow.cut2; omega
  have hs₂' : s₂ + pp = s₀ + S₀.length + WinLow.cut2 L₀ Mm pp qq := by
    rw [hs₂, hs₁]
    have e1 := Nat.add_sub_cancel' hc1
    have e2 := Nat.add_sub_cancel' hc2
    omega
  clear hs₁ hs₂
  generalize hCz : Cw T dec A'' E B'' = Cz at hseg hUW hl hs3C
  generalize hq₀ : q0 T dec A'' E B'' L₁ = q₀ at p0 p3 hl
  generalize hNV : N * V.length = NV at p0 p3 hl
  clear hq₀ hNV
  have hPl : ∀ j, (Pat (V.rotate kr) (w0 a₀ a₁ τ) j).length =
      j * (V.rotate kr).length + (w0 a₀ a₁ τ).length := fun j => GapMid.length_pat _ _ j
  have e0 : Pat (V.rotate kr) (w0 a₀ a₁ τ) 0 = w0 a₀ a₁ τ := by
    simp only [Pat, GapMid.pw, List.replicate_zero, List.flatten_nil, List.nil_append]
  have hCl := congrArg List.length hUW
  simp only [List.length_append] at hCl
  have hK6 := hPl 6
  have hKK := hPl (K' + 9)
  have hK5 := hPl 5
  have mBase : (K' + 9) * (V.rotate kr).length = K' * (V.rotate kr).length + 9 * (V.rotate kr).length :=
    Nat.add_mul _ _ _
  have m3 : (K' + 3) * (V.rotate kr).length = K' * (V.rotate kr).length + 3 * (V.rotate kr).length :=
    Nat.add_mul _ _ _
  have m4 : (K' + 4) * (V.rotate kr).length = K' * (V.rotate kr).length + 4 * (V.rotate kr).length :=
    Nat.add_mul _ _ _
  have hseg' : S71d.seg Cz s₀ s₃ = S₀ ++ (S71d.seg (L₀ ++ Mm ++ R₀) pp qq ++ S₁) := by
    rw [hseg, List.append_assoc]
  obtain ⟨e1, e2⟩ := GapMid.seg_split Cz S₀ _ hs03 hs3C hseg'
  have hXpq : (S71d.seg (L₀ ++ Mm ++ R₀) pp qq).length = qq - pp := GapMid.length_seg _ hpq hqX
  have hsl := GapMid.length_seg Cz hs03 hs3C
  rw [hseg', List.length_append, List.length_append, hXpq] at hsl
  obtain ⟨e3, e4⟩ := GapMid.seg_split Cz (S71d.seg (L₀ ++ Mm ++ R₀) pp qq) S₁ (by omega) hs3C e2
  rw [hXpq] at e3 e4
  have hLq0 : pp + (qq - pp) = qq := by clear * - hpq; omega
  have hs3eq : s₀ + S₀.length + (qq - pp) + S₁.length = s₃ := by clear * - hsl hs03; omega
  clear hsl
  generalize hLq : qq - pp = Lq at hXpq e3 e4 hLq0 hs3eq hold
  clear hLq
  have hU0 : s₀ ≤ U.length := by omega
  have hUq : q₀ ≤ U.length := by omega
  have hUq1 : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) (K' + 9)).length ≤ q₀ + NV := by omega
  have hUs3 : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) (K' + 9)).length ≤ s₃ := by omega
  have hw0 : S71d.seg Cz U.length (U.length + (w0 a₀ a₁ τ).length) = w0 a₀ a₁ τ := by
    have := pat_at hY (K := K' + 9) (i := 0) (j := 0) (by omega) hUW
    rw [e0, Nat.zero_mul, Nat.add_zero] at this
    exact this
  have hcU : s₀ + S₀.length < U.length + (w0 a₀ a₁ τ).length := by
    by_contra hcon
    apply hside S₀ hS₀
    refine hinf.trans ?_
    rw [← e1, ← hw0]
    exact S71d.seg_sub Cz hU0 (by omega)
  have hP6A := pat_at hY (K := K' + 9) (i := K' + 3) (j := 6) (by omega) hUW
  have hP5A := pat_at hY (K := K' + 9) (i := K' + 4) (j := 5) (by omega) hUW
  rw [m3] at hP6A
  rw [m4] at hP5A
  have key : ∀ δ, s₂ ≤ s₀ + S₀.length + δ + (V.rotate kr).length →
      s₀ + S₀.length + δ + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length ≤ s₀ + S₀.length + Lq →
      q₀ ≤ s₀ + S₀.length + δ →
      s₀ + S₀.length + δ + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length ≤ q₀ + NV →
      S71d.seg Cz (s₀ + S₀.length + δ) (s₀ + S₀.length + δ +
        (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length) = Pat (V.rotate kr) (w0 a₀ a₁ τ) 6 →
      S71d.seg Cz (s₀ + S₀.length + (δ + (V.rotate kr).length)) (s₀ + S₀.length +
        (δ + (V.rotate kr).length) + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length) =
          Pat (V.rotate kr) (w0 a₀ a₁ τ) 5 → False := by
    intro δ hcase hcq hq0x hq1x hs6 hs5
    have heq : S71d.seg Cz (s₀ + S₀.length) (s₀ + S₀.length + Lq) =
        S71d.seg (L₀ ++ Mm ++ R₀) pp (pp + (s₀ + S₀.length + Lq - (s₀ + S₀.length))) := by
      rw [e3, Nat.add_sub_cancel_left, hLq0]
    have hal6 := seg_aligned (by omega) (by omega) (by omega) heq (i := s₀ + S₀.length + δ)
      (ℓ := (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length) (by omega) hcq
    have hal5 := seg_aligned (by omega) (by omega) (by omega) heq
      (i := s₀ + S₀.length + (δ + (V.rotate kr).length))
      (ℓ := (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at hal6 hal5
    generalize hx₀ : pp + δ = x₀ at hal6 hal5
    have hx : pp + (δ + (V.rotate kr).length) = x₀ + (V.rotate kr).length := by
      rw [← hx₀, Nat.add_assoc]
    rw [hx] at hal5
    have hX6 : L₀ ++ Mm ++ R₀ = (L₀ ++ Mm ++ R₀).take x₀ ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 6 ++
        (L₀ ++ Mm ++ R₀).drop (x₀ + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length) :=
      eq_of_seg (by rw [← hal6, hs6]) (by omega)
    have hX5 : L₀ ++ Mm ++ R₀ = (L₀ ++ Mm ++ R₀).take (x₀ + (V.rotate kr).length) ++
        Pat (V.rotate kr) (w0 a₀ a₁ τ) 5 ++ (L₀ ++ Mm ++ R₀).drop (x₀ + (V.rotate kr).length +
          (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length) :=
      eq_of_seg (by rw [← hal5, hs5]) (by omega)
    have hXl : (L₀ ++ Mm ++ R₀).length = L₀.length + Mm.length + R₀.length := by
      simp only [List.length_append]
    have hd' : L₀.length + Mm.length ≤ x₀ + (V.rotate kr).length := by omega
    obtain ⟨P, u, S, hT', hxP, hxe⟩ : ∃ P u S, Turned T (RankR.tieCR T) (L₀ ++ Mm ++ R₀) P u S ∧
        x₀ + (V.rotate kr).length < P.length ∧
        x₀ + (V.rotate kr).length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length ≤
          P.length + u.length := by
      rcases hright with ⟨P, u, S, hT', h⟩ | h | h
      · refine ⟨P, u, S, hT', ?_⟩
        rcases h with h | ⟨h1, h2, c', hc', hfc⟩
        · exact ⟨by omega, by omega⟩
        · refine ⟨?_, by omega⟩
          by_contra hcon
          have hsub := S71d.seg_sub (L₀ ++ Mm ++ R₀) (i := P.length) (i' := x₀ + (V.rotate kr).length)
            (j := qq) (j' := x₀ + (V.rotate kr).length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length)
            (by omega) (by omega)
          rw [← hal5, hs5] at hsub
          have hlt : (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length <
              (V.rotate kr).length + (RankR.ctxR T).τ * (a₀ ++ a₁).length :=
            S71b.frac_window_lt hC D.prim D.notRoot D.root (k := 0)
            (by rw [List.rotate_zero, D.eq]; exact D.pow.trans (List.prefix_append _ _).isInfix) hc'
            (frac_pat D.eq 5) (S71.fracPower_infix hfc hsub)
          rw [RankR.ctxR_τ] at hlt
          omega
      · exfalso; omega
      · exfalso; omega
    have hno := noLong_transfer T (C := Cz) (X := L₀ ++ Mm ++ R₀) (x := x₀ + (V.rotate kr).length)
      (y := s₀ + S₀.length + (δ + (V.rotate kr).length))
      (ℓ := (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length) hal5 (by omega) (by omega) (by omega)
      (by omega) hl
    have hleZ := noFarX_right T hC hV hR ht (W := L₀ ++ Mm ++ R₀) (x₀ := x₀) hX6 (by omega)
    exact Sp718.Floor.RightX.oldWindowR T dec hT hodd hτ hn hκ hI.1.2.1 hRB hX hV hR hT'
      (by rw [List.length_append]; omega) hxP hxe hX5 hno hleZ
  refine key (U.length + (K' * (V.rotate kr).length + 3 * (V.rotate kr).length) -
    (s₀ + S₀.length)) (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · rw [show s₀ + S₀.length + (U.length + (K' * (V.rotate kr).length + 3 * (V.rotate kr).length) -
      (s₀ + S₀.length)) = U.length + (K' * (V.rotate kr).length + 3 * (V.rotate kr).length) by
        omega]
    exact hP6A
  · rw [show s₀ + S₀.length + (U.length + (K' * (V.rotate kr).length + 3 * (V.rotate kr).length) -
      (s₀ + S₀.length) + (V.rotate kr).length) =
        U.length + (K' * (V.rotate kr).length + 4 * (V.rotate kr).length) by omega]
    exact hP5A

theorem right_sideWider (hT : T.toTower.RelSpecUpTo k)
    (hodd : n%2=1) (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {d : ℕ} (hd : 7*τ+4 ≤ d)
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R S₀ S₁ U W : Wd m}
    {kr N s₀ s₁ s₂ s₃ pp qq K' : ℕ} (ht : Tight T V)
    (fw : FreeWin T dec d A B A' E B' V a₀ a₁ G kr τ N L₁ R₁ Z L M R)
    (stE : Align.StretchE T (tieCR T) Z L M (Cw T dec A' E B') s₀ s₃ pp qq S₀ S₁)
    (rightS : (∃ P u S, Turned T (tieCR T) Z P u S ∧
          (pp < P.length → qq ≤ P.length ∧ SideBit T (S71d.seg Z qq P.length)) ∧
          (qq ≤ P.length ∨ (P.length ≤ qq ∧ qq ≤ P.length + u.length ∧
            ∃ c ∈ (ctxR T).Root, FracPower c (S71d.seg Z P.length qq)))) ∨
        pp = qq ∨ qq ≤ L.length + M.length)
    (cut₁ : s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)))
    (cut₂ : s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq))
    (word : Cw T dec A' E B' = U ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) (K'+9) ++ W)
    (p0 : min (max s₀ (q0 T dec A' E B' L₁)) (q0 T dec A' E B' L₁+N*V.length) ≤ U.length)
    (p3 : U.length+(Pat (V.rotate kr) (w0 a₀ a₁ τ) (K'+9)).length ≤
      min (max s₃ (q0 T dec A' E B' L₁)) (q0 T dec A' E B' L₁+N*V.length))
    (right : s₂ ≤ U.length + (K'+4)*(V.rotate kr).length) : False := by
  by_cases hb : s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + N*V.length
  · have e : K' + 5 + 4 = K' + 9 := by omega
    have word' : Cw T dec A' E B' = U ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) (K'+5+4) ++ W := by
      rw [e]; exact word
    have p3' : U.length+(Pat (V.rotate kr) (w0 a₀ a₁ τ) (K'+5+4)).length ≤
        min (max s₃ (q0 T dec A' E B' L₁)) (q0 T dec A' E B' L₁+N*V.length) := by
      rw [e]; exact p3
    have m : (K'+4)*(V.rotate kr).length ≤ (K'+5)*(V.rotate kr).length :=
      Nat.mul_le_mul_right _ (by omega)
    exact right_fourWider T dec hT hodd hτ hn hd (r := K'+5) (by omega) ht fw stE rightS cut₁ cut₂
      word' p0 p3' hb (by omega)
  · exact right_six4 T dec hT hodd hτ hn hd ht fw stE.1 cut₁ cut₂ word p0 right p3
      (by clear * - hb p3; omega)

end Right

end BurnsideOdd.CoreWider
