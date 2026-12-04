import BurnsideOdd.Lay15ZM
import BurnsideOdd.Lay15I
import BurnsideOdd.Lay15E

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide
  BurnsideOdd.FinWide S47h BurnsideOdd.LayLarge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 3200000 in
theorem tightEarlyIn15I2_holds (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) : TightEarlyIn15I2At T dec := by
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr s₀ s₁ s₂ s₃ pp qq S₀ S₁ U W Q win sR tight
    early inW cut₁ cut₂ word hroom hs1 hs1' hs2 hs2' hb1 hb2 alt
  have hτ : 5 ≤ τ := by omega
  obtain ⟨fw,bad,stE,rightS,sx,frame,op,leftFl,rightBound,rightFrac,leftFrac⟩ := win
  have hd : 7*τ+4 ≤ 11*τ+5 := by omega
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  obtain ⟨wp, wy, vp⟩ := core_len T dec hτ hn fw
  have rm := Nat.mod_lt kr vp
  have l1 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 1
  have hC := (hyps T (by omega) (by omega) (by omega)).1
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
  change C = U ++ Pat Y w 11 ++ Q at word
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
  have hcq : c < q := by rw [hc]; exact alt
  have hq3 : s₃ < q + v := inW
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
  obtain ⟨pq, hpq'⟩ : ∃ pq, pq = pp + (q - c) := ⟨_, rfl⟩
  have per0 : S71d.seg C q (q + (b - q)) = S71d.seg Z (pp + (q - c)) (pp + (q - c) + (b - q)) :=
    align hcq.le (by omega)
  have e1 : pp + (q - c) + (b - q) = qq := by omega
  have e2 : q + (b - q) = b := by omega
  rw [e1, e2, ← hpq'] at per0
  have period : FracPower Y (S71d.seg Z pq qq) := by
    rw [← per0]; exact winFrac le_rfl (by omega)
  have hbU : U.length + 11*V.length < b := by omega
  have hbU' : b < U.length + 11*V.length + (w0 a₀ a₁ τ).length := by omega
  have hb' : b + pp = c + qq := by omega
  have hpq2 : pq + c = pp + q := by omega
  have hbq : b < q + v := by omega
  clear stretchLen oldLen eqEnd cut₁ cut₂ c1 c2 k1eq k2eq bS e1 e2 hpq' hb1 hb2 hb
  have spAt : ∀ i jj, i + jj ≤ 11 → c ≤ U.length + i*V.length →
      U.length + i*V.length + (Pat Y w jj).length ≤ b →
      S71d.seg Z (pp + (U.length + i*V.length - c))
        (pp + (U.length + i*V.length - c) + (Pat Y w jj).length) = Pat Y w jj := by
    intro i jj hij h1 h2
    have sp := pat_at hY (i := i) (j := jj) hij word
    have iY : i * Y.length = i * V.length := by rw [yl2, yl]
    rw [iY] at sp
    exact (align h1 h2).symm.trans sp
  obtain ⟨x, hx₀⟩ : ∃ x, x = pp + (U.length - c) := ⟨_, rfl⟩
  have p0 : Pat Y w 0 = w := by
    change GapMid.pw Y 0 ++ w = w; simp [GapMid.pw]
  have sp6 := spAt 6 0 (by norm_num) (by omega) (by rw [p0]; omega)
  rw [p0] at sp6
  have e6 : pp + (U.length + 6*V.length - c) = x + 6*V.length := by omega
  rw [e6] at sp6
  have spBase := spAt 9 1 (by norm_num) (by omega) (by rw [l1, yl]; omega)
  have eBase : pp + (U.length + 9*V.length - c) = x + 9*V.length := by omega
  rw [eBase] at spBase
  have sp8 := spAt 0 8 (by norm_num) (by omega) (by
    have := length_pat Y w 8; rw [this, yl2, yl]; omega)
  have e0 : pp + (U.length + 0*V.length - c) = x := by omega
  rw [e0] at sp8
  have hx' : x + c = pp + U.length := by omega
  clear hx₀ e6 eBase e0
  have lzZ := anc.1
  have lenZ : Z.length = L.length + M.length + R.length := by
    rw [lzZ]; simp only [List.length_append]
  obtain ⟨Pu,u,Su,E₂,trL,sideE,sideWord⟩ := stE.2 (by omega) (by omega)
  have su := congrArg List.length trL.1.1
  rw [sideWord] at su
  simp only [List.length_append,List.length_drop] at su
  have sideEnd : Pu.length+u.length+E₂.length = pp := by omega
  have zlen : x+(Pat Y w 8).length ≤ Z.length := by
    have := length_pat Y w 8; rw [this, yl2, yl]; omega
  have px4 : x+(Pat Y w 4).length ≤ L.length := by
    have := length_pat Y w 4; rw [this, yl2, yl]; omega
  obtain ⟨kind,seq,σ,i,vi,ci,f,z,_,_,_,_,_,hiZ,_,pi,ix,ent,fin,hci,fc,big,_,far,_,f0,f1,reach,_⟩ :=
    Sp718.Floor.Sp718.failed_in_prefix T dec hT hodd hτ hn hd anc.1 inst.1.1
      (anc.2.1.trans inst.1.2.2.1) scan nr tight data trL (by omega) px4 zlen sp8
  change x+3*Y.length < f at f0
  change f < x+3*Y.length+w.length at f1
  change L.length ≤ f+z.length at reach
  obtain ⟨P₀,u₀,S₂,tr,hqP,sideR⟩ := right_turn_side_of T hC Dp rightS (by omega) (by omega)
    (i := Z.length - R.length) (j := qq) (by omega) (by omega) le_rfl hqZ
    (by rw [yl2, yl]; omega) (S71.fracPower_infix period (S71d.seg_sub Z (by omega) le_rfl))
  have hUq : U.length < q + V.length := by omega
  clear su
  have hAA : Ps ++ xs ++ ts <+: A := by rw [← hA'']; exact inst.1.2.2.1
  have hBB : us ++ ys ++ Ss <:+ B := by rw [← hBe]; exact inst.1.2.2.2.1
  have hLZ : L <+: Z := ⟨M ++ R, by rw [lzZ, List.append_assoc]⟩
  have lSs : R.length ≤ Ss.length := by rw [hSe, List.length_append]; omega
  have SB : Ss <:+ B := (List.suffix_append (us ++ ys) Ss).trans hBB
  have PA : Ps <+: A :=
    (List.prefix_append Ps xs).trans ((List.prefix_append (Ps ++ xs) ts).trans hAA)
  have hwx : xs.length ≤ ws.length := by rw [hw]; simp only [List.length_append]; omega
  have hτw : τ*as.length ≤ ws.length := by
    have : τ*as.length ≤ (τ+1)*as.length := Nat.mul_le_mul_right _ (by omega)
    omega
  have hvl := far.end_le
  have hve : S71d.seg A f (f + z.length) = z := by
    obtain ⟨P', S', hl, hP'⟩ := far
    exact S71d.seg_eq hl.1 hP'.symm (by omega)
  obtain ⟨cz, hcz, fcz, bigz⟩ := far.root
  have notR : V ∉ (ctxR T).Root := fun h => nr.2.2.2 ((mem_root T).1 h)
  have zIn : ∀ K, Z.take K <+: A → K ≤ qq → f + z.length ≤ K → False := by
    intro K pre hKq he
    obtain ⟨A₁, hA₁⟩ := pre
    have lK : (Z.take K).length = K := by rw [List.length_take]; omega
    have eq : S71d.seg A f (f + z.length) = S71d.seg Z f (f + z.length) :=
      S71d.seg_congr (c := K) (by rw [← hA₁, List.take_left' lK]) he
    have fY : FracPower (V.rotate kr) z := by
      rw [← hve, eq]
      exact S71.fracPower_infix period (S71d.seg_sub Z (by omega) (by omega))
    exact not_tight_of_frac T hC nr.1 notR kr hcz fY fcz
      (le_trans (Nat.mul_le_mul_right _ (by omega)) bigz) tight
  apply c46_abs T hT hτ hn (thr := x + 5*V.length + (w0 a₀ a₁ τ).length) (mc := x + 6*V.length)
    (rthr := x + 7*V.length) data tg hτw PA hLP hLZ SB sp6 (by omega) (by omega)
  ·
    intro K pre hK
    obtain ⟨K', hK'⟩ : ∃ K', K' = min K qq := ⟨_, rfl⟩
    have pre' : Z.take K' <+: A := by
      have e : Z.take K' = (Z.take K).take K' := by rw [List.take_take]; congr 1; omega
      rw [e]; exact (List.take_prefix _ _).trans pre
    by_cases he : f + z.length ≤ K'
    · exact zIn K' pre' (by omega) he
    · push Not at he
      obtain ⟨A₁, hA₁⟩ := pre'
      have lK : (Z.take K').length = K' := by rw [List.length_take]; omega
      have eq : S71d.seg A (x+4*V.length) (x+5*V.length+(w0 a₀ a₁ τ).length) =
          S71d.seg Z (x+4*V.length) (x+5*V.length+(w0 a₀ a₁ τ).length) :=
        S71d.seg_congr (c := K') (by rw [← hA₁, List.take_left' lK]) (by omega)
      have fA : FracPower cz (S71d.seg Z (x+4*V.length) (x+5*V.length+(w0 a₀ a₁ τ).length)) := by
        rw [← eq]
        apply S71.fracPower_infix fcz
        have hs := S71d.seg_sub A (i := f) (j := f + z.length) (i' := x+4*V.length)
          (j' := x+5*V.length+(w0 a₀ a₁ τ).length) (by omega) (by omega)
        rwa [hve] at hs
      have fY : FracPower Y (S71d.seg Z (x+4*V.length) (x+5*V.length+(w0 a₀ a₁ τ).length)) :=
        S71.fracPower_infix period (S71d.seg_sub Z (by omega) (by omega))
      have lt := S71b.frac_window_lt hC Dp.prim Dp.notRoot Dp.root (k := 0)
        (by rw [List.rotate_zero]; exact Dp.powY) hcz fY fA
      rw [S71d.length_seg Z (by omega), ctxR_τ] at lt
      omega
  ·
    intro K Dd hPK spD hLK hKt
    have pre : Z.take K <+: A := List.IsPrefix.trans ⟨Dd, hPK.symm⟩ PA
    by_cases he : f + z.length ≤ K
    · exact zIn K pre (by omega) he
    · push Not at he
      obtain ⟨A₁, hA₁⟩ := pre
      have lK : (Z.take K).length = K := by rw [List.length_take]; omega
      have perA : FracPower (V.rotate kr) (S71d.seg A f (Z.take K).length) := by
        rw [lK]
        have eq : S71d.seg A f K = S71d.seg Z f K :=
          S71d.seg_congr (c := K) (by rw [← hA₁, List.take_left' lK]) le_rfl
        rw [eq]; exact S71.fracPower_infix period (S71d.seg_sub Z (by omega) (by omega))
      exact left_exit_false T hC hτ nr tight hAA hPK spD hmax hw has hfw hx far
        (by rw [lK]; omega) (by rw [lK]; omega) perA
  ·
    intro r suf hr
    obtain ⟨r', hr'⟩ : ∃ r', r' = max r pq := ⟨_, rfl⟩
    have suf' : Z.drop r' <:+ B := by
      have e : Z.drop r' = (Z.drop r).drop (r' - r) := by rw [List.drop_drop]; congr 1; omega
      rw [e]; exact (List.drop_suffix _ _).trans suf
    have lr : (Z.drop r').length = Z.length - r' := List.length_drop ..
    exact c46_right_long T dec hT hodd hτ hn hd inst.1.2.1 (R := Z.drop r') (List.drop_suffix _ _)
      suf' scan nr tight data tr sideR rfl hqP spBase (by rw [l1, yl]; omega) period
      (by rw [lr]; omega) (by rw [lr]; omega)
  ·
    intro SZ hr
    obtain ⟨B₀, hB₀⟩ := hBB
    have spN : S47.Short (ctxR T) τ ([] : Wd m) := by
      have := FinWide.sideBit_short hC (by rw [ctxR_τ]; omega) (by rw [ctxR_S, ctxR_τ])
        (Or.inl rfl : P719a.SideBitC (ctxR T) ([] : Wd m))
      rw [ctxR_τ] at this; exact this
    exact right_two_false T dec hT hodd hτ hn hd (xs := pq) (ps := []) (B₀ := B₀) (us := us)
      (Ss := Ss) (R := Ss) inst.1.2.1 SZ SB scan nr tight data tr sideR rfl hqP spBase
      (by rw [l1, yl]; omega) period (by omega) (by omega) (by omega)
      (by rw [← hB₀]; simp only [List.append_assoc]) rfl spN hmax hw has hfw hy

end BurnsideOdd.Lay15
