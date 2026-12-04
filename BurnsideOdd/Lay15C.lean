import BurnsideOdd.Lay15B

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide
  BurnsideOdd.FinWide S47h BurnsideOdd.LayLarge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 3200000 in
theorem pat12_latePast (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (hτ : 5 ≤ τ)
    (hn : 36*τ+17 ≤ n)
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr s₀ s₃ pp qq : ℕ} {S₀ S₁ U W P S12 S11 : Wd m}
    (win : WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr τ s₀ s₃ pp qq S₀ S₁ U W)
    (sR : SeamZR T A' B' Z L M R) (tight : Tight T V)
    (late : q0 T dec A' E B' L₁ < s₀) (past : q0 T dec A' E B' L₁ + τ*V.length ≤ s₃)
    (w12 : Cw T dec A' E B' = P ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 12 ++ S12)
    (w11 : Cw T dec A' E B' = P ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 11 ++ S11)
    (hlo : s₀ ≤ P.length)
    (hPw : P.length + 12*V.length + (w0 a₀ a₁ τ).length ≤ q0 T dec A' E B' L₁ + τ*V.length) :
    False := by
  have win0 := win
  obtain ⟨fw,bad,stE,rightS,sx,frame,op,leftFl,rightBound,rightFrac,leftFrac⟩ := win
  have hd : 7*τ+4 ≤ 11*τ+5 := by omega
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have eqY : V.rotate kr = w0 a₀ a₁ τ ++ G := fw.2.2.1.2.2.2.1
  obtain ⟨wp, wy, vp⟩ := core_len T dec hτ hn fw
  have rm := Nat.mod_lt kr vp
  have l3 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 3
  have l11 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 11
  have l12 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 12
  obtain ⟨s₁, cut₁⟩ : ∃ s₁, s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)) := ⟨_, rfl⟩
  obtain ⟨s₂, cut₂⟩ : ∃ s₂, s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq) := ⟨_, rfl⟩
  have lo : s₀ ≤ P.length := by omega
  have hi : P.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 12).length ≤
      s₃ := by omega
  have ob := old_bounds T dec hτ hn fw stE.1 w12 lo hi
  have bS := CoreWider.old_le_s3 T stE.1
  obtain ⟨form, inM⟩ := mid_data T dec bad fw stE.1 cut₁ cut₂
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have noFour : ¬ Pat (V.rotate kr) (w0 a₀ a₁ τ) 3 <:+: M :=
    midPieceBudget_holds T hC (by omega) M form V fw.2.1 a₀ a₁ G kr τ fw.2.2.1 M
      (List.infix_refl _)
  by_cases r7 : s₂ ≤ P.length + (3+4)*(V.rotate kr).length
  · have l39 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) (3+9)
    exact CoreWider.right_sideWider T dec hT hodd hτ hn hd (K' := 3) tight fw stE rightS cut₁ cut₂ w12
      (by omega) (by omega) r7
  by_cases l1 : P.length + 1*(V.rotate kr).length +
      (Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length ≤ s₁
  · exact left_at T dec hT hodd hτ hn hd tight fw stE cut₁
      (pat_at eqY (i := 1) (j := 3) (by norm_num) w12) (by omega) (by omega) l1 (by omega)
  have m3 : P.length + 3*(V.rotate kr).length < s₁ := by
    by_contra! c3
    exact mid_excl (i := 3) (b := 3) noFour inM eqY w12 (by norm_num) c3 (by omega)
  have m8 : s₂ < P.length + 8*(V.rotate kr).length +
      (w0 a₀ a₁ τ).length := by
    by_contra! c8
    exact mid_excl (i := 5) (b := 3) noFour inM eqY w12 (by norm_num) (by omega) (by omega)
  have sp0 := pat_at eqY (i := 0) (j := 3) (by norm_num) w12
  simp only [Nat.zero_mul, Nat.add_zero] at sp0
  by_cases c7 : s₂ < P.length + 7*V.length + (w0 a₀ a₁ τ).length
  · by_cases bi : s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + τ*V.length
    · exact right_at T dec hT hodd hτ hn hd tight fw stE rightS cut₁ cut₂
        (pat_at eqY (i := 8) (j := 3) (by norm_num) w12) (by omega) (by omega) (by omega) bi
    by_cases sTop : s₁ ≤ P.length + 4*V.length
    · by_cases c3 : s₁ < P.length + 3*V.length + (w0 a₀ a₁ τ).length
      · exact resultD_gen T dec hT hodd hτ hn win0 sR tight cut₁ cut₂ w12 (K := 12) (e := 6) (iM := 5)
          (by norm_num) (by norm_num) hPw (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
      by_cases c0 : s₀ + S₀.length ≤ P.length
      · exact left_at T dec hT hodd hτ hn hd tight fw stE cut₁ sp0 (by omega) c0 (by omega)
          (by omega)
      exact resultD_gen T dec hT hodd hτ hn win0 sR tight cut₁ cut₂ w12 (K := 12) (e := 6) (iM := 5)
          (by norm_num) (by norm_num) hPw (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
    by_cases c0 : s₀ + S₀.length ≤ P.length
    · exact left_at T dec hT hodd hτ hn hd tight fw stE cut₁ sp0 (by omega) c0 (by omega)
        (by omega)
    have Mper := mid_per T dec hτ hn fw stE cut₁ cut₂ late (by omega) (by omega) (by omega)
    exact TightWide.left_three_at T dec hT hodd hτ hn (d := 11*τ+5) hd (K := 12) (by norm_num)
      (fun hf => (seamZ_exit T dec hτ hn fw tight Mper sx).elim
        (fun ex => exit_count T dec hτ hn fw tight hf ex)
        (fun s4 => resultD_gen T dec hT hodd hτ hn win0 sR tight cut₁ cut₂ w12 (K := 12) (e := 6)
          (iM := 5) (by norm_num) (by norm_num) hPw (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)))
      rfl tight fw stE cut₁ w12 (by omega) (by omega) (by omega) (by rw [yl]; omega)
  have m4 : P.length + 4*V.length < s₁ := by
    by_contra! c4
    exact mid_excl (i := 4) (b := 3) noFour inM eqY w12 (by norm_num) (by omega) (by omega)
  by_cases c0 : s₀ + S₀.length ≤ P.length
  · exact left_at T dec hT hodd hτ hn hd tight fw stE cut₁ sp0 (by omega) c0 (by omega) (by omega)
  have Mper := mid_per T dec hτ hn fw stE cut₁ cut₂ late (by omega) (by omega) (by omega)
  exact TightWide.left_three_at T dec hT hodd hτ hn (d := 11*τ+5) hd (K := 12) (by norm_num)
    (fun hf => (seamZ_exit T dec hτ hn fw tight Mper sx).elim
      (fun ex => exit_count T dec hτ hn fw tight hf ex)
      (fun s4 => four_past7_false T dec hτ hn fw tight stE cut₁ cut₂ late w11 lo (by omega) ob.1
        (by omega) m4 (by omega) (by omega) (by omega) hf s4))
    rfl tight fw stE cut₁ w12 (by omega) (by omega) (by omega) (by rw [yl]; omega)

def TightLatePast15CAt : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr s₀ s₁ s₂ s₃ pp qq : ℕ}
    {S₀ S₁ U W P Q : Wd m},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr τ s₀ s₃ pp qq S₀ S₁ U W →
    SeamZR T A' B' Z L M R → Tight T V →
    q0 T dec A' E B' L₁ < s₀ → q0 T dec A' E B' L₁ + τ*V.length ≤ s₃ →
    s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)) →
    s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq) →
    Cw T dec A' E B' = P ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 11 ++ Q →
    P.length = U.length + 2*V.length →
    U.length + V.length < s₀ →
    V.length < kr % V.length + (w0 a₀ a₁ τ).length →
    P.length + 2*V.length < s₁ → s₁ < P.length + 4*V.length + (w0 a₀ a₁ τ).length →
    P.length + 6*V.length < s₂ → s₂ < P.length + 7*V.length + (w0 a₀ a₁ τ).length →
    ((q0 T dec A' E B' L₁ + τ*V.length < s₀ + S₀.length + (qq - pp) ∧
        P.length + 4*V.length < s₁ ∧ s₂ < P.length + 6*V.length + (w0 a₀ a₁ τ).length ∧
        P.length < s₀ + S₀.length ∧
        TightWide.LeftIsoFail T A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr ∧ SeamZ4 T A' Z L M) ∨
      (q0 T dec A' E B' L₁ + τ*V.length < s₀ + S₀.length + (qq - pp) ∧
        P.length + 7*V.length < s₂ ∧ P.length + 3*V.length < s₁ ∧
        (s₁ < P.length + 3*V.length + (w0 a₀ a₁ τ).length ∨
          (P.length < s₀ + S₀.length ∧ s₁ ≤ P.length + 4*V.length) ∨
          (P.length < s₀ + S₀.length ∧ P.length + 4*V.length < s₁ ∧
            TightWide.LeftIsoFail T A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr ∧ SeamZ4 T A' Z L M))) ∨
      (P.length + 7*V.length < s₂ ∧ P.length + 3*V.length < s₁ ∧
        s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + τ*V.length ∧
        s₀ + S₀.length + (qq - pp) < P.length + 11*V.length + (w0 a₀ a₁ τ).length ∧
        (s₁ < P.length + 3*V.length + (w0 a₀ a₁ τ).length ∨ P.length < s₀ + S₀.length))) →
    False

set_option maxHeartbeats 3200000 in
theorem tightLatePast15R_ofC (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) (rC : TightLatePast15CAt T dec) : TightLatePastLargeAtR T dec := by
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr s₀ s₃ pp qq S₀ S₁ U W win sR tight late past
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
  have tail : kr % V.length + (w0 a₀ a₁ τ).length ≤ V.length →
      ∃ S, Cw T dec A' E B' = U ++ GapMid.pw (V.rotate kr) 14 ++ w0 a₀ a₁ τ ++ S := by
    intro room
    obtain ⟨inst,nr,data,window,scan,anc,can,noLong⟩ := fw
    have decomp := P719.decomp (Cw T dec A' E B') A' B'
    change P719.dM (Cw T dec A' E B') A' B' = _ at window
    rw [window] at decomp
    have whole : Cw T dec A' E B' = (P719.lcp (Cw T dec A' E B') A' ++ L₁) ++ GapMid.pw V (14+1) ++
        (R₁ ++ P719.dQ (Cw T dec A' E B') A' B') := by
      rw [show 14 + 1 = τ by omega]; simpa only [List.append_assoc] using decomp
    have hX : (P719.lcp (Cw T dec A' E B') A' ++ L₁).length = q0 T dec A' E B' L₁ := by
      simp [q0, off]
    exact frame_tail whole frameTop (by rw [op, hX]) rm
      (by rw [List.rotate_eq_drop_append_take_mod]; exact List.prefix_append _ _)
      (by rw [eqY]; exact List.prefix_append _ _) yl room
  have l3 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 3
  have l11 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 11
  have l12 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 12
  by_cases s1c : s₀ ≤ U.length + V.length
  ·
    obtain ⟨S12, w12, lP⟩ := core_word frameTop eqY (j := 1) (K := 12) (by norm_num)
    obtain ⟨S11, w11, -⟩ := core_word frameTop eqY (j := 1) (K := 11) (by norm_num)
    exact pat12_latePast T dec hT hodd hτ hn win0 sR tight late past w12 w11
      (by rw [lP, yl]; omega) (by rw [lP, yl]; omega)
  by_cases room : kr % V.length + (w0 a₀ a₁ τ).length ≤ V.length
  ·
    obtain ⟨S, hS⟩ := tail room
    have w12 : Cw T dec A' E B' = (U ++ GapMid.pw (V.rotate kr) 2) ++
        Pat (V.rotate kr) (w0 a₀ a₁ τ) 12 ++ S := by
      rw [hS, show (14:ℕ) = 2 + 12 from rfl, GapMid.pw_add]
      simp only [Pat, List.append_assoc]
    obtain ⟨S11, w11, lP⟩ := core_word frameTop eqY (j := 2) (K := 11) (by norm_num)
    exact pat12_latePast T dec hT hodd hτ hn win0 sR tight late past w12 w11
      (by rw [lP, yl]; omega) (by rw [lP, yl]; omega)
  obtain ⟨S11, w11, lP⟩ := core_word frameTop eqY (j := 2) (K := 11) (by norm_num)
  have lP' : (U ++ GapMid.pw (V.rotate kr) 2).length = U.length + 2*V.length := by
    rw [lP, yl]
  generalize U ++ GapMid.pw (V.rotate kr) 2 = P at w11 lP'
  obtain ⟨s₁, cut₁⟩ : ∃ s₁, s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)) := ⟨_, rfl⟩
  obtain ⟨s₂, cut₂⟩ : ∃ s₂, s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq) := ⟨_, rfl⟩
  have lo : s₀ ≤ P.length := by omega
  have hi : P.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 11).length ≤ s₃ := by omega
  have hPw : P.length + 11*V.length + (w0 a₀ a₁ τ).length ≤ q0 T dec A' E B' L₁ + τ*V.length := by
    omega
  have ob := old_bounds T dec hτ hn fw stE.1 w11 lo hi
  have bS := CoreWider.old_le_s3 T stE.1
  obtain ⟨form, inM⟩ := mid_data T dec bad fw stE.1 cut₁ cut₂
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have noFour : ¬ Pat (V.rotate kr) (w0 a₀ a₁ τ) 3 <:+: M :=
    midPieceBudget_holds T hC (by omega) M form V fw.2.1 a₀ a₁ G kr τ fw.2.2.1 M
      (List.infix_refl _)
  by_cases r6 : s₂ ≤ P.length + (2+4)*(V.rotate kr).length
  · have l29 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) (2+9)
    exact CoreWider.right_sideWider T dec hT hodd hτ hn hd (K' := 2) tight fw stE rightS cut₁ cut₂ w11
      (by omega) (by omega) r6
  by_cases l1 : P.length + 1*(V.rotate kr).length +
      (Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length ≤ s₁
  · exact left_at T dec hT hodd hτ hn hd tight fw stE cut₁
      (pat_at eqY (i := 1) (j := 3) (by norm_num) w11) (by omega) (by omega) l1 (by omega)
  have m2 : P.length + 2*(V.rotate kr).length < s₁ := by
    by_contra! c2
    exact mid_excl (i := 2) (b := 3) noFour inM eqY w11 (by norm_num) c2 (by omega)
  have m8 : s₂ < P.length + 8*(V.rotate kr).length +
      (w0 a₀ a₁ τ).length := by
    by_contra! c8
    exact mid_excl (i := 5) (b := 3) noFour inM eqY w11 (by norm_num) (by omega) (by omega)
  have sp0 := pat_at eqY (i := 0) (j := 3) (by norm_num) w11
  simp only [Nat.zero_mul, Nat.add_zero] at sp0
  by_cases c7 : s₂ < P.length + 7*V.length + (w0 a₀ a₁ τ).length
  · by_cases s27 : s₂ ≤ P.length + 7*V.length
    ·
      by_cases bi : s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + τ*V.length
      · exact right_at T dec hT hodd hτ hn hd tight fw stE rightS cut₁ cut₂
          (pat_at eqY (i := 7) (j := 3) (by norm_num) w11) (by omega) (by omega) (by omega) bi
      by_cases sTop : s₁ ≤ P.length + 4*V.length
      · exact resultD_gen T dec hT hodd hτ hn win0 sR tight cut₁ cut₂ w11 (K := 11) (e := 5)
          (iM := 4) (by norm_num) (by norm_num) hPw (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
      by_cases s26 : P.length + 6*V.length + (w0 a₀ a₁ τ).length ≤ s₂
      · exact resultD_gen T dec hT hodd hτ hn win0 sR tight cut₁ cut₂ w11 (K := 11) (e := 5)
          (iM := 5) (by norm_num) (by norm_num) hPw (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
      by_cases c0 : s₀ + S₀.length ≤ P.length
      · exact left_at T dec hT hodd hτ hn hd tight fw stE cut₁ sp0 (by omega) c0 (by omega)
          (by omega)
      have Mper := mid_per T dec hτ hn fw stE cut₁ cut₂ late (by omega) (by omega) (by omega)
      exact TightWide.left_three_at T dec hT hodd hτ hn (d := 11*τ+5) hd (K := 11) (by norm_num)
        (fun hf => (seamZ_exit T dec hτ hn fw tight Mper sx).elim
          (fun ex => exit_count T dec hτ hn fw tight hf ex)
          (fun s4 => rC win0 sR tight late past cut₁ cut₂ w11 lP' (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
            (Or.inl ⟨by omega, by omega, by omega, by omega, hf, s4⟩)))
        rfl tight fw stE cut₁ w11 (by omega) (by omega) (by omega) (by rw [yl]; omega)
    have m3 : P.length + 3*(V.rotate kr).length < s₁ := by
      by_contra! c3
      exact mid_excl (i := 3) (b := 3) noFour inM eqY w11 (by norm_num) c3 (by omega)
    by_cases bi : s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + τ*V.length
    · by_cases oe : P.length + 11*V.length + (w0 a₀ a₁ τ).length ≤ s₀ + S₀.length + (qq - pp)
      · exact right_at T dec hT hodd hτ hn hd tight fw stE rightS cut₁ cut₂
          (pat_at eqY (i := 8) (j := 3) (by norm_num) w11) (by omega) (by omega) (by omega) bi
      by_cases c3 : s₁ < P.length + 3*V.length + (w0 a₀ a₁ τ).length
      · exact rC win0 sR tight late past cut₁ cut₂ w11 lP' (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
          (Or.inr (Or.inr ⟨by omega, by omega, bi, by omega, Or.inl c3⟩))
      by_cases c0 : s₀ + S₀.length ≤ P.length
      · exact left_at T dec hT hodd hτ hn hd tight fw stE cut₁ sp0 (by omega) c0 (by omega)
          (by omega)
      exact rC win0 sR tight late past cut₁ cut₂ w11 lP' (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
        (Or.inr (Or.inr ⟨by omega, by omega, bi, by omega, Or.inr (by omega)⟩))
    by_cases sTop : s₁ ≤ P.length + 4*V.length
    · by_cases c3 : s₁ < P.length + 3*V.length + (w0 a₀ a₁ τ).length
      · exact rC win0 sR tight late past cut₁ cut₂ w11 lP' (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
          (Or.inr (Or.inl ⟨by omega, by omega, by omega, Or.inl c3⟩))
      by_cases c0 : s₀ + S₀.length ≤ P.length
      · exact left_at T dec hT hodd hτ hn hd tight fw stE cut₁ sp0 (by omega) c0 (by omega)
          (by omega)
      exact rC win0 sR tight late past cut₁ cut₂ w11 lP' (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
        (Or.inr (Or.inl ⟨by omega, by omega, by omega, Or.inr (Or.inl ⟨by omega, sTop⟩)⟩))
    by_cases c0 : s₀ + S₀.length ≤ P.length
    · exact left_at T dec hT hodd hτ hn hd tight fw stE cut₁ sp0 (by omega) c0 (by omega)
        (by omega)
    have Mper := mid_per T dec hτ hn fw stE cut₁ cut₂ late (by omega) (by omega) (by omega)
    exact TightWide.left_three_at T dec hT hodd hτ hn (d := 11*τ+5) hd (K := 11) (by norm_num)
      (fun hf => (seamZ_exit T dec hτ hn fw tight Mper sx).elim
        (fun ex => exit_count T dec hτ hn fw tight hf ex)
        (fun s4 => rC win0 sR tight late past cut₁ cut₂ w11 lP' (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
          (Or.inr (Or.inl ⟨by omega, by omega, by omega,
            Or.inr (Or.inr ⟨by omega, by omega, hf, s4⟩)⟩))))
      rfl tight fw stE cut₁ w11 (by omega) (by omega) (by omega) (by rw [yl]; omega)
  have m4 : P.length + 4*V.length < s₁ := by
    by_contra! c4
    exact mid_excl (i := 4) (b := 3) noFour inM eqY w11 (by norm_num) (by omega) (by omega)
  by_cases c0 : s₀ + S₀.length ≤ P.length
  · exact left_at T dec hT hodd hτ hn hd tight fw stE cut₁ sp0 (by omega) c0 (by omega) (by omega)
  have Mper := mid_per T dec hτ hn fw stE cut₁ cut₂ late (by omega) (by omega) (by omega)
  exact TightWide.left_three_at T dec hT hodd hτ hn (d := 11*τ+5) hd (K := 11) (by norm_num)
    (fun hf => (seamZ_exit T dec hτ hn fw tight Mper sx).elim
      (fun ex => exit_count T dec hτ hn fw tight hf ex)
      (fun s4 => four_past7_false T dec hτ hn fw tight stE cut₁ cut₂ late w11 lo (by omega) ob.1
        (by omega) m4 (by omega) (by omega) (by omega) hf s4))
    rfl tight fw stE cut₁ w11 (by omega) (by omega) (by omega) (by rw [yl]; omega)

end BurnsideOdd.Lay15
