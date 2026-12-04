import BurnsideOdd.Lay15C

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide
  BurnsideOdd.FinWide S47h BurnsideOdd.LayLarge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def TightEarlyPast15CAt : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr s₀ s₁ s₂ s₃ pp qq : ℕ}
    {S₀ S₁ U W Q : Wd m},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr τ s₀ s₃ pp qq S₀ S₁ U W →
    SeamZR T A' B' Z L M R → Tight T V →
    s₀ ≤ q0 T dec A' E B' L₁ → q0 T dec A' E B' L₁ + τ*V.length ≤ s₃ →
    s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)) →
    s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq) →
    Cw T dec A' E B' = U ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 13 ++ Q →
    V.length < kr % V.length + (w0 a₀ a₁ τ).length →
    U.length + 4*V.length < s₁ → s₁ < U.length + 5*V.length + (w0 a₀ a₁ τ).length →
    U.length + 9*V.length < s₂ → s₂ < U.length + 9*V.length + (w0 a₀ a₁ τ).length →
    (q0 T dec A' E B' L₁ + τ*V.length < s₀ + S₀.length + (qq - pp) ∨
      s₀ + S₀.length + (qq - pp) < U.length + 13*V.length + (w0 a₀ a₁ τ).length) →
    (s₀ + S₀.length < q0 T dec A' E B' L₁ ∨
      (s₁ < U.length + 4*V.length + (w0 a₀ a₁ τ).length ∧
        TightWide.LeftIsoFail T A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr ∧ SeamZ4 T A' Z L M)) →
    False

set_option maxHeartbeats 3200000 in
theorem tightEarlyPast15R_ofC (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) (rE : TightEarlyPast15CAt T dec) : TightEarlyPastLargeAtR T dec := by
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr s₀ s₃ pp qq S₀ S₁ U W win sR tight early past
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
  have lUpper := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 13
  have lTop := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 14
  have p0 : min (max s₀ (q0 T dec A' E B' L₁)) (q0 T dec A' E B' L₁ + τ*V.length) ≤ U.length := by
    omega
  obtain ⟨s₁, cut₁⟩ : ∃ s₁, s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)) := ⟨_, rfl⟩
  obtain ⟨s₂, cut₂⟩ : ∃ s₂, s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq) := ⟨_, rfl⟩
  obtain ⟨form, inM⟩ := mid_data T dec bad fw stE.1 cut₁ cut₂
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have noFour : ¬ Pat (V.rotate kr) (w0 a₀ a₁ τ) 3 <:+: M :=
    midPieceBudget_holds T hC (by omega) M form V fw.2.1 a₀ a₁ G kr τ fw.2.2.1 M
      (List.infix_refl _)
  have bS := CoreWider.old_le_s3 T stE.1
  by_cases room : kr % V.length + (w0 a₀ a₁ τ).length ≤ V.length
  ·
    obtain ⟨S, hS⟩ : ∃ S, Cw T dec A' E B' = U ++ GapMid.pw (V.rotate kr) 14 ++ w0 a₀ a₁ τ ++ S := by
      obtain ⟨inst,nr,data,window,scan,anc,can,noLong⟩ := fw
      have decomp := P719.decomp (Cw T dec A' E B') A' B'
      change P719.dM (Cw T dec A' E B') A' B' = _ at window
      rw [window] at decomp
      have whole : Cw T dec A' E B' = (P719.lcp (Cw T dec A' E B') A' ++ L₁) ++
          GapMid.pw V (14+1) ++ (R₁ ++ P719.dQ (Cw T dec A' E B') A' B') := by
        rw [show 14 + 1 = τ by omega]; simpa only [List.append_assoc] using decomp
      have hX : (P719.lcp (Cw T dec A' E B') A' ++ L₁).length = q0 T dec A' E B' L₁ := by
        simp [q0, off]
      exact frame_tail whole frameTop (by rw [op, hX]) rm
        (by rw [List.rotate_eq_drop_append_take_mod]; exact List.prefix_append _ _)
        (by rw [eqY]; exact List.prefix_append _ _) yl room
    have wTop : Cw T dec A' E B' = U ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 14 ++ S := by
      change _ = U ++ (GapMid.pw (V.rotate kr) 14 ++ w0 a₀ a₁ τ) ++ S
      rw [hS]; simp only [List.append_assoc]
    have lo : s₀ ≤ U.length := by omega
    have hi : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 14).length ≤ s₃ := by omega
    have ob := old_bounds T dec hτ hn fw stE.1 wTop lo hi
    have hPw : U.length + 14*V.length + (w0 a₀ a₁ τ).length ≤
        q0 T dec A' E B' L₁ + τ*V.length := by omega
    by_cases rBase : s₂ ≤ U.length + (5+4)*(V.rotate kr).length
    · have l59 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) (5+9)
      exact CoreWider.right_sideWider T dec hT hodd hτ hn hd (K' := 5) tight fw stE rightS cut₁ cut₂ wTop
        p0 (by omega) rBase
    have m5 : U.length + 5*(V.rotate kr).length < s₁ := by
      by_contra! c5
      exact mid_excl (i := 5) (b := 3) noFour inM eqY wTop (by norm_num) c5 (by omega)
    by_cases cq : q0 T dec A' E B' L₁ ≤ s₀ + S₀.length
    · exact left_at T dec hT hodd hτ hn hd tight fw stE cut₁
        (pat_at eqY (i := 1) (j := 3) (by norm_num) wTop) cq (by omega) (by omega) (by omega)
    have sp := pat_at eqY (i := 0) (j := 8) (by norm_num) wTop
    simp only [Nat.zero_mul, Nat.add_zero] at sp
    by_cases a5 : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length ≤ s₁
    · exact aligned_left T dec hT hodd hτ hn hd tight fw stE cut₁ sp (by omega) (by omega) a5
    have mBase : s₂ < U.length + 9*(V.rotate kr).length + (w0 a₀ a₁ τ).length := by
      by_contra! cBase
      exact mid_excl (i := 6) (b := 3) noFour inM eqY wTop (by norm_num) (by omega) (by omega)
    by_cases bi : s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + τ*V.length
    · exact right_at T dec hT hodd hτ hn hd tight fw stE rightS cut₁ cut₂
        (pat_at eqY (i := 10) (j := 3) (by norm_num) wTop) (by omega) (by omega) (by omega) bi
    exact resultD_gen T dec hT hodd hτ hn win0 sR tight cut₁ cut₂ wTop (K := 14) (e := 8) (iM := 6)
      (by norm_num) (by norm_num) hPw (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  obtain ⟨SUpper, wUpper⟩ := pat_of_frame frameTop eqY (by norm_num : 13+1 ≤ 14)
  have lo : s₀ ≤ U.length := by omega
  have hi : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 13).length ≤ s₃ := by omega
  have ob := old_bounds T dec hτ hn fw stE.1 wUpper lo hi
  have hPw : U.length + 13*V.length + (w0 a₀ a₁ τ).length ≤
      q0 T dec A' E B' L₁ + τ*V.length := by omega
  by_cases r8 : s₂ ≤ U.length + (4+4)*(V.rotate kr).length
  · have l49 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) (4+9)
    exact CoreWider.right_sideWider T dec hT hodd hτ hn hd (K' := 4) tight fw stE rightS cut₁ cut₂ wUpper
      p0 (by omega) r8
  have m4 : U.length + 4*(V.rotate kr).length < s₁ := by
    by_contra! c4
    exact mid_excl (i := 4) (b := 3) noFour inM eqY wUpper (by norm_num) c4 (by omega)
  by_cases cq4 : q0 T dec A' E B' L₁ ≤ s₀ + S₀.length ∧
      U.length + 4*V.length + (w0 a₀ a₁ τ).length ≤ s₁
  · exact left_at T dec hT hodd hτ hn hd tight fw stE cut₁
      (pat_at eqY (i := 1) (j := 3) (by norm_num) wUpper) cq4.1 (by omega) (by omega) (by omega)
  have sp := pat_at eqY (i := 0) (j := 8) (by norm_num) wUpper
  simp only [Nat.zero_mul, Nat.add_zero] at sp
  by_cases a5 : s₀ + S₀.length < q0 T dec A' E B' L₁ ∧
      U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length ≤ s₁
  · exact aligned_left T dec hT hodd hτ hn hd tight fw stE cut₁ sp (by omega) (by omega) a5.2
  have s15 : s₁ < U.length + 5*V.length + (w0 a₀ a₁ τ).length := by omega
  have mBase : s₂ < U.length + 9*(V.rotate kr).length + (w0 a₀ a₁ τ).length := by
    by_contra! cBase
    exact mid_excl (i := 6) (b := 3) noFour inM eqY wUpper (by norm_num) (by omega) (by omega)
  by_cases s29 : s₂ ≤ U.length + 9*V.length
  · by_cases bi : s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + τ*V.length
    · exact right_at T dec hT hodd hτ hn hd tight fw stE rightS cut₁ cut₂
        (pat_at eqY (i := 9) (j := 3) (by norm_num) wUpper) (by omega) (by omega) (by omega) bi
    exact resultD_gen T dec hT hodd hτ hn win0 sR tight cut₁ cut₂ wUpper (K := 13) (e := 7) (iM := 6)
      (by norm_num) (by norm_num) hPw (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  by_cases bi : s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + τ*V.length ∧
      U.length + 13*V.length + (w0 a₀ a₁ τ).length ≤ s₀ + S₀.length + (qq - pp)
  · exact right_at T dec hT hodd hτ hn hd tight fw stE rightS cut₁ cut₂
      (pat_at eqY (i := 10) (j := 3) (by norm_num) wUpper) (by omega) (by omega) (by omega) bi.1
  have bi' : q0 T dec A' E B' L₁ + τ*V.length < s₀ + S₀.length + (qq - pp) ∨
      s₀ + S₀.length + (qq - pp) < U.length + 13*V.length + (w0 a₀ a₁ τ).length := by omega
  by_cases cq : s₀ + S₀.length < q0 T dec A' E B' L₁
  · exact rE win0 sR tight early past cut₁ cut₂ wUpper (by omega) (by omega) s15 (by omega) (by omega)
      bi' (Or.inl cq)
  have Mper := mid_per' T dec hτ hn fw stE cut₁ cut₂ (by omega) (by omega) (by omega) (by omega)
  exact TightWide.left_three_at T dec hT hodd hτ hn (d := 11*τ+5) hd (K := 13) (by norm_num)
    (fun hf => (seamZ_exit T dec hτ hn fw tight Mper sx).elim
      (fun ex => exit_count T dec hτ hn fw tight hf ex)
      (fun s4 => rE win0 sR tight early past cut₁ cut₂ wUpper (by omega) (by omega) s15 (by omega)
        (by omega) bi' (Or.inr ⟨by omega, hf, s4⟩)))
    rfl tight fw stE cut₁ wUpper p0 (by omega) (by omega) (by rw [yl]; omega)

end BurnsideOdd.Lay15
