import BurnsideOdd.Lay15ZJ
import BurnsideOdd.Lay15ZK
import BurnsideOdd.Lay15N

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide
  BurnsideOdd.FinWide S47h BurnsideOdd.LayLarge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 1600000 in
theorem right_turn_of (hC : (ctxR T).Axioms) {Z L M Y w G a : Wd m} {pp qq i j : ℕ}
    (Dp : Loc4.PatD (ctxR T) Y w G a)
    (rightS : RightS T Z L M pp qq) (hpq : pp < qq) (hLM : L.length + M.length < qq)
    (hi : pp ≤ i) (hij : i ≤ j) (hj : j ≤ qq) (hqZ : qq ≤ Z.length)
    (big : Y.length + τ * a.length ≤ j - i)
    (per : FracPower Y (S71d.seg Z i j)) :
    ∃ P u S, Turned T (tieCR T) Z P u S ∧ qq ≤ P.length := by
  rcases rightS with ⟨P₁,u,S,tr,hs,hpos⟩ | hh | hh
  · have hpP : pp < P₁.length := by
      rcases hpos with hle | ⟨h1,h2,cc,hcc,fcc⟩
      · omega
      · by_contra! hP
        have sub : S71d.seg Z i j <:+: S71d.seg Z P₁.length qq := S71d.seg_sub Z (by omega) hj
        have fc : FracPower cc (S71d.seg Z i j) := S71.fracPower_infix fcc sub
        have lt := S71b.frac_window_lt hC Dp.prim Dp.notRoot Dp.root (k := 0)
          (by rw [List.rotate_zero]; exact Dp.powY) hcc per fc
        rw [S71d.length_seg Z (by omega), ctxR_τ] at lt
        omega
    exact ⟨P₁, u, S, tr, (hs hpP).1⟩
  · omega
  · omega

set_option maxHeartbeats 3200000 in
theorem tightLatePast15E_holds (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) : TightLatePast15EAt T dec := by
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr s₀ s₁ s₂ s₃ pp qq S₀ S₁ U W P Q win sR tight
    late past cut₁ cut₂ word hP hs0 hroom hs1 hs1' hs2 hs2' bp a4 a6 ac lif s4
  have hτ : 5 ≤ τ := by omega
  obtain ⟨fw,bad,stE,rightS,sx,frame,op,leftFl,rightBound,rightFrac,leftFrac⟩ := win
  have hd : 7*τ+4 ≤ 11*τ+5 := by omega
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  obtain ⟨wp, wy, vp⟩ := core_len T dec hτ hn fw
  have rm := Nat.mod_lt kr vp
  have tv : τ*V.length = 15*V.length := by rw [h]
  have l1 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 1
  have l4 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 4
  have l11 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 11
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have ob := old_bounds T dec hτ hn fw stE.1 word (by omega) (by omega)
  have bS := CoreWider.old_le_s3 T stE.1
  have Mper := mid_per' T dec hτ hn fw stE cut₁ cut₂ (by omega) (by omega) (by omega) (by omega)
  obtain ⟨Ps, xs, ts, ws, Ss, ys, as, vs, Ys, Qs, us, ps, tg, hA'', hLP, has, hfw, hmax, hw, hQs,
    lx, ly, hshape, hBe, hSe, hright⟩ := sR
  obtain ⟨hx, hy⟩ := seam_ports T hτ hn hC fw.2.1 tight Mper has hfw hw hQs lx ly hshape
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
  obtain ⟨hs03,hs3C,hpq,hqZ,stretch,side0,side1,turnL,turnR⟩ := st
  let C := Cw T dec A' E B'
  change s₃ ≤ C.length at hs3C
  change C = P ++ Pat Y w 11 ++ Q at word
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
  have hq0 : q < s₀ := late
  have hqv : q + v = q0 T dec A' E B' L₁ + 15*V.length := by
    show q0 T dec A' E B' L₁ + τ*V.length = _; rw [tv]
  have hU : U.length = q + kr % V.length := op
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
  generalize hk1 : WinLow.cut1 L pp qq = k1 at *
  generalize hk2 : WinLow.cut2 L M pp qq = k2 at *
  have s2eq : s₂ + pp = c + k2 := by clear * - cut₁ cut₂ c1 c2 hc; omega
  have s1eq : s₁ + pp = c + k1 := by clear * - cut₁ c1 hc; omega
  have k1pp : pp < k1 := by omega
  have k2q : k2 < qq := by omega
  have k1q : k1 < qq := by omega
  have LL : k1 = L.length := k1eq k1q k1pp
  have LM : k2 = L.length + M.length := k2eq k2q k1pp
  obtain ⟨qe, hqe⟩ : ∃ qe, qe = pp + (q + v - c) := ⟨_, rfl⟩
  have per0 : S71d.seg C c (c + (q + v - c)) =
      S71d.seg Z (pp + (c - c)) (pp + (c - c) + (q + v - c)) := align le_rfl (by omega)
  have e1 : pp + (c - c) = pp := by omega
  have e3 : c + (q + v - c) = q + v := by omega
  rw [e1, e3, ← hqe] at per0
  have period : FracPower Y (S71d.seg Z pp qe) := by
    rw [← per0]; exact winFrac (by omega) le_rfl
  have qeq : qe ≤ qq := by omega
  have spAt : ∀ i jj, i + jj ≤ 11 → c ≤ P.length + i*V.length →
      P.length + i*V.length + (Pat Y w jj).length ≤ b →
      S71d.seg Z (pp + (P.length + i*V.length - c))
        (pp + (P.length + i*V.length - c) + (Pat Y w jj).length) = Pat Y w jj := by
    intro i jj hij h1 h2
    have sp := pat_at hY (i := i) (j := jj) hij word
    have iY : i * Y.length = i * V.length := by rw [yl2, yl]
    rw [iY] at sp
    exact (align h1 h2).symm.trans sp
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, x₁ = pp + (P.length + 1*V.length - c) := ⟨_, rfl⟩
  have sp1 := spAt 1 1 (by norm_num) (by omega) (by rw [l1, yl]; omega)
  rw [← hx₁] at sp1
  have p0 : Pat Y w 0 = w := by
    change GapMid.pw Y 0 ++ w = w; simp [GapMid.pw]
  have sp5 := spAt 5 0 (by norm_num) (by omega) (by rw [p0]; omega)
  rw [p0] at sp5
  have e5 : pp + (P.length + 5*V.length - c) = x₁ + 4*V.length := by omega
  rw [e5] at sp5
  have sp6 := spAt 6 4 (by norm_num) (by omega) (by rw [l4, yl]; omega)
  have e6 : pp + (P.length + 6*V.length - c) = x₁ + 5*V.length := by omega
  rw [e6] at sp6
  have sp7 := spAt 7 4 (by norm_num) (by omega) (by rw [l4, yl]; omega)
  have e7 : pp + (P.length + 7*V.length - c) = x₁ + 6*V.length := by omega
  rw [e7] at sp7
  have hx₁' : x₁ + c = pp + P.length + V.length := by omega
  have hqe' : qe + c = pp + q0 T dec A' E B' L₁ + 15*V.length := by omega
  have hcV : c ≤ P.length + V.length := by omega
  have hPq : P.length + (w0 a₀ a₁ τ).length < q0 T dec A' E B' L₁ + 4*V.length := by omega
  clear stretchLen oldLen hqe hx₁ e1 e3 e5 e6 e7 eqEnd cut₁ cut₂ c1 c2 k1eq k2eq ob bS
  have lz := anc.1
  have lenZ : Z.length = L.length + M.length + R.length := by
    rw [lz]; simp only [List.length_append]
  obtain ⟨P₀,u₀,S₂,tr,hqP⟩ := right_turn_of T hC Dp rightS (by omega) (by omega)
    (i := Z.length - R.length) (j := qe) (by omega) (by omega) qeq hqZ
    (by rw [yl2, yl]; omega) (S71.fracPower_infix period (S71d.seg_sub Z (by omega) le_rfl))
  obtain ⟨Pu, u, Su, E₂, trL, sideL, hSu⟩ := stE.2 (by omega) (by omega)
  have hAA : Ps ++ xs ++ ts <+: A := by rw [← hA'']; exact inst.1.2.2.1
  have hBB : us ++ ys ++ Ss <:+ B := by rw [← hBe]; exact inst.1.2.2.2.1
  have hLZ : L <+: Z := ⟨M ++ R, by rw [lz, List.append_assoc]⟩
  have lSs : R.length ≤ Ss.length := by rw [hSe, List.length_append]; omega
  have SB : Ss <:+ B := (List.suffix_append (us ++ ys) Ss).trans hBB
  apply c46_gen T dec hT hodd h hn inst.1.1 scan nr data tight tg hAA hLP hLZ has hfw hmax hw hx
    SB trL sideL hSu (by omega) period sp1 sp5 (by omega) (by omega) (by omega)
  ·
    intro r suf hr1 hr2
    have lr : (Z.drop r).length = Z.length - r := List.length_drop ..
    exact right_term_long T dec hT hodd hτ hn (d := 11*τ+5) hd (R := Z.drop r) (xs := pp)
      inst.1.2.1 (List.drop_suffix _ _) suf scan nr tight data tr hqP sp7 (by rw [l4, yl]; omega)
      (S71.fracPower_infix period (S71d.seg_sub Z le_rfl (by rw [l4, yl]; omega))) (by omega)
      (by rw [lr]; omega) (by rw [lr]; omega)
  ·
    intro SZ hr
    obtain ⟨B₀, hB₀⟩ := hBB
    have spN : S47.Short (ctxR T) τ ([] : Wd m) := by
      have := FinWide.sideBit_short hC (by rw [ctxR_τ]; omega) (by rw [ctxR_S, ctxR_τ])
        (Or.inl rfl : P719a.SideBitC (ctxR T) ([] : Wd m))
      rw [ctxR_τ] at this; exact this
    exact right_term_false T dec hT hodd hτ hn (d := 11*τ+5) hd (xs := pp) (ps := [])
      (B₀ := B₀) (us := us) (Ss := Ss) (R := Ss) inst.1.2.1 SZ SB scan nr tight data tr hqP sp6
      (by rw [l4, yl]; omega)
      (S71.fracPower_infix period (S71d.seg_sub Z le_rfl (by rw [l4, yl]; omega))) (by omega)
      hr (by omega) (by rw [← hB₀]; simp only [List.append_assoc]) rfl spN hmax hw has hfw hy

end BurnsideOdd.Lay15
