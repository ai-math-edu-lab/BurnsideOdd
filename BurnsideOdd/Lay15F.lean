import BurnsideOdd.Lay15E

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide
  BurnsideOdd.FinWide BurnsideOdd.LayLarge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def ProdTight15 (A B A' E B' V a₀ a₁ G L R : Wd m) (kr s₀ s₁ s₂ s₃ pp qq : ℕ) (S₀ S₁ U W : Wd m) :
    Prop :=
  Tight T V ∧
  FreeWin T dec (11*τ+5) A B A' E B' V a₀ a₁ G kr τ τ L R (A' ++ E ++ B') A' E B' ∧
  Align.StretchE T (tieCR T) (A' ++ E ++ B') A' E (Cw T dec A' E B') s₀ s₃ pp qq S₀ S₁ ∧
  RightS T (A' ++ E ++ B') A' E pp qq ∧
  s₁ = s₀+(S₀.length+(WinLow.cut1 A' pp qq-pp)) ∧
  s₂ = s₁+(WinLow.cut2 A' E pp qq-WinLow.cut1 A' pp qq) ∧
  S71d.seg (Cw T dec A' E B') s₁ s₂ <:+: E ∧
  ¬ Pat (V.rotate kr) (w0 a₀ a₁ τ) 0 <:+: E ∧
  Cw T dec A' E B' = U ++ GapMid.pw (V.rotate kr) 14 ++ W ∧
  U.length = q0 T dec A' E B' L + kr % V.length ∧
  s₀ ≤ q0 T dec A' E B' L + 2*V.length ∧
  q0 T dec A' E B' L + τ*V.length ≤ s₃ + 2*V.length ∧
  (s₃ ≤ q0 T dec A' E B' L + τ*V.length → ∃ b ∈ (ctxR T).Root,
    FracPower b (S71d.seg (Cw T dec A' E B') s₃ (q0 T dec A' E B' L + τ*V.length)))

theorem prodT15_ep (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) {A B A' E B' V a₀ a₁ G L R : Wd m} {kr s₀ s₁ s₂ s₃ pp qq : ℕ}
    {S₀ S₁ U W : Wd m}
    (D : ProdTight15 T dec A B A' E B' V a₀ a₁ G L R kr s₀ s₁ s₂ s₃ pp qq S₀ S₁ U W)
    (early : s₀ ≤ q0 T dec A' E B' L) (past : q0 T dec A' E B' L + τ*V.length ≤ s₃) : False := by
  obtain ⟨tight,fw,stE,rightS,cut₁,cut₂,mid,noM,frameTop,op,leftFl,rightBound,rightFrac⟩ := D
  have hd : 7*τ+4 ≤ 11*τ+5 := by omega
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have eqY : V.rotate kr = w0 a₀ a₁ τ ++ G := fw.2.2.1.2.2.2.1
  obtain ⟨wp, wy, vp⟩ := core_len T dec (by omega) hn fw
  have rm := Nat.mod_lt kr vp
  have tv : τ*V.length = 15*V.length := by rw [h]
  have l0 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 0
  have l3 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 3
  have l5 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 5
  have l8 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 8
  have lUpper := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 13
  have l49 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) (4+9)
  obtain ⟨SUpper, wUpper⟩ := pat_of_frame frameTop eqY (by norm_num : 13+1 ≤ 14)
  have ob := old_bounds T dec (by omega) hn fw stE.1 wUpper (by omega) (by omega)
  by_cases r8 : s₂ ≤ U.length + (4+4)*(V.rotate kr).length
  · exact CoreWider.right_sideWider T dec hT hodd (by omega) hn hd (K' := 4) tight fw stE rightS
      cut₁ cut₂ wUpper (by omega) (by omega) r8
  have s7 : U.length + 7*(V.rotate kr).length < s₁ := by
    by_contra! c7
    exact mid_excl (i := 7) (b := 0) noM mid eqY wUpper (by norm_num) c7 (by omega)
  by_cases qc : q0 T dec A' E B' L ≤ s₀ + S₀.length
  · exact left_at T dec hT hodd (by omega) hn hd tight fw stE cut₁
      (pat_at eqY (i := 1) (j := 3) (by norm_num) wUpper) qc (by omega) (by omega) (by omega)
  · have sp := pat_at eqY (i := 0) (j := 8) (by norm_num) wUpper
    simp only [Nat.zero_mul, Nat.add_zero] at sp
    exact aligned_left T dec hT hodd (by omega) hn hd tight fw stE cut₁ sp (by omega)
      (by omega) (by omega)

theorem prodT15_ei (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) {A B A' E B' V a₀ a₁ G L R : Wd m} {kr s₀ s₁ s₂ s₃ pp qq : ℕ}
    {S₀ S₁ U W : Wd m}
    (D : ProdTight15 T dec A B A' E B' V a₀ a₁ G L R kr s₀ s₁ s₂ s₃ pp qq S₀ S₁ U W)
    (early : s₀ ≤ q0 T dec A' E B' L) (inW : s₃ < q0 T dec A' E B' L + τ*V.length) : False := by
  obtain ⟨tight,fw,stE,rightS,cut₁,cut₂,mid,noM,frameTop,op,leftFl,rightBound,rightFrac⟩ := D
  have hd : 7*τ+4 ≤ 11*τ+5 := by omega
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have eqY : V.rotate kr = w0 a₀ a₁ τ ++ G := fw.2.2.1.2.2.2.1
  obtain ⟨wp, wy, vp⟩ := core_len T dec (by omega) hn fw
  have rm := Nat.mod_lt kr vp
  have tv : τ*V.length = 15*V.length := by rw [h]
  have bS := CoreWider.old_le_s3 T stE.1
  have l0 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 0
  have l3 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 3
  have l5 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 5
  have l8 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 8
  have l11 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 11
  obtain ⟨S11, w11⟩ := pat_of_frame frameTop eqY (by norm_num : 11+1 ≤ 14)
  have ob := old_bounds T dec (by omega) hn fw stE.1 w11 (by omega) (by omega)
  by_cases r7 : s₂ ≤ U.length + 7*(V.rotate kr).length
  · exact right_at T dec hT hodd (by omega) hn hd tight fw stE rightS cut₁ cut₂
      (pat_at eqY (i := 7) (j := 3) (by norm_num) w11) (by omega) r7 (by omega) (by omega)
  have s6 : U.length + 6*(V.rotate kr).length < s₁ := by
    by_contra! c6
    exact mid_excl (i := 6) (b := 0) noM mid eqY w11 (by norm_num) c6 (by omega)
  by_cases qc : q0 T dec A' E B' L ≤ s₀ + S₀.length
  · exact left_at T dec hT hodd (by omega) hn hd tight fw stE cut₁
      (pat_at eqY (i := 1) (j := 3) (by norm_num) w11) qc (by omega) (by omega) (by omega)
  · have sp := pat_at eqY (i := 0) (j := 8) (by norm_num) w11
    simp only [Nat.zero_mul, Nat.add_zero] at sp
    exact aligned_left T dec hT hodd (by omega) hn hd tight fw stE cut₁ sp (by omega)
      (by omega) (by omega)

theorem prodT15_li (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) {A B A' E B' V a₀ a₁ G L R : Wd m} {kr s₀ s₁ s₂ s₃ pp qq J₀ : ℕ}
    {S₀ S₁ U W : Wd m}
    (D : ProdTight15 T dec A B A' E B' V a₀ a₁ G L R kr s₀ s₁ s₂ s₃ pp qq S₀ S₁ U W)
    (late : q0 T dec A' E B' L < s₀) (inW : s₃ < q0 T dec A' E B' L + τ*V.length)
    (st' : s₀ ≤ U.length + J₀*V.length)
    (sp' : U.length + (J₀+10)*V.length + (w0 a₀ a₁ τ).length ≤ s₃) (jb : J₀ + 11 ≤ 14) :
    False := by
  obtain ⟨tight,fw,stE,rightS,cut₁,cut₂,mid,noM,frameTop,op,leftFl,rightBound,rightFrac⟩ := D
  have hd : 7*τ+4 ≤ 11*τ+5 := by omega
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have eqY : V.rotate kr = w0 a₀ a₁ τ ++ G := fw.2.2.1.2.2.2.1
  obtain ⟨wp, wy, vp⟩ := core_len T dec (by omega) hn fw
  have tv : τ*V.length = 15*V.length := by rw [h]
  have bS := CoreWider.old_le_s3 T stE.1
  have l0 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 0
  have l3 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 3
  have lMid := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 10
  obtain ⟨SMid, wMid, lP⟩ := core_word frameTop eqY (j := J₀) (K := 10) (by omega)
  have lJ : J₀ * (V.rotate kr).length = J₀ * V.length := by rw [yl]
  have mJ : (J₀+10)*V.length = J₀*V.length + 10*V.length := by ring
  have ob := old_bounds T dec (by omega) hn fw stE.1 wMid (by omega) (by omega)
  by_cases r6 : s₂ ≤ (U ++ GapMid.pw (V.rotate kr) J₀).length + 6*(V.rotate kr).length
  · exact right_at T dec hT hodd (by omega) hn hd tight fw stE rightS cut₁ cut₂
      (pat_at eqY (i := 6) (j := 3) (by norm_num) wMid) (by omega) r6 (by omega) (by omega)
  have s5 : (U ++ GapMid.pw (V.rotate kr) J₀).length + 5*(V.rotate kr).length < s₁ := by
    by_contra! c5
    exact mid_excl (i := 5) (b := 0) noM mid eqY wMid (by norm_num) c5 (by omega)
  exact left_at T dec hT hodd (by omega) hn hd tight fw stE cut₁
    (pat_at eqY (i := 1) (j := 3) (by norm_num) wMid) (by omega) (by omega) (by omega) (by omega)

theorem prodT15_lp (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) {A B A' E B' V a₀ a₁ G L R : Wd m} {kr s₀ s₁ s₂ s₃ pp qq : ℕ}
    {S₀ S₁ U W : Wd m}
    (D : ProdTight15 T dec A B A' E B' V a₀ a₁ G L R kr s₀ s₁ s₂ s₃ pp qq S₀ S₁ U W)
    (late : q0 T dec A' E B' L < s₀) (past : q0 T dec A' E B' L + τ*V.length ≤ s₃) : False := by
  obtain ⟨tight,fw,stE,rightS,cut₁,cut₂,mid,noM,frameTop,op,leftFl,rightBound,rightFrac⟩ := D
  have hd : 7*τ+4 ≤ 11*τ+5 := by omega
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have eqY : V.rotate kr = w0 a₀ a₁ τ ++ G := fw.2.2.1.2.2.2.1
  obtain ⟨wp, wy, vp⟩ := core_len T dec (by omega) hn fw
  have rm := Nat.mod_lt kr vp
  have tv : τ*V.length = 15*V.length := by rw [h]
  have l0 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 0
  have l3 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 3
  have l11 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 11
  have l29 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) (2+9)
  obtain ⟨S11, w11, lP2⟩ := core_word frameTop eqY (j := 2) (K := 11) (by norm_num)
  have ob := old_bounds T dec (by omega) hn fw stE.1 w11 (by omega) (by omega)
  by_cases r6 : s₂ ≤ (U ++ GapMid.pw (V.rotate kr) 2).length + (2+4)*(V.rotate kr).length
  · exact CoreWider.right_sideWider T dec hT hodd (by omega) hn hd (K' := 2) tight fw stE rightS
      cut₁ cut₂ w11 (by omega) (by omega) r6
  have s5 : (U ++ GapMid.pw (V.rotate kr) 2).length + 5*(V.rotate kr).length < s₁ := by
    by_contra! c5
    exact mid_excl (i := 5) (b := 0) noM mid eqY w11 (by norm_num) c5 (by omega)
  exact left_at T dec hT hodd (by omega) hn hd tight fw stE cut₁
    (pat_at eqY (i := 1) (j := 3) (by norm_num) w11) (by omega) (by omega) (by omega) (by omega)

end BurnsideOdd.Lay15
