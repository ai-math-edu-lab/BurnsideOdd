import BurnsideOdd.Lay15ZQ

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide
  BurnsideOdd.FinWide S47h BurnsideOdd.LayLarge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def SixMarkL15N : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq : ℕ}
    {S₀ S₁ U W U₀ W₀ a₀' a₁' : Wd m} {kr' j : ℕ},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W →
    τ+1 ≤ mm → G = [] → R78Data T V a₀' a₁' [] kr' mm → NoGapBrk a₀' a₁' (V.rotate kr') →
    Cw T dec A' E B' = U₀ ++ GapMid.pw (V.rotate kr') 14 ++ ((V.rotate kr').take 1 ++ W₀) →
    U₀.length = q0 T dec A' E B' L₁ + kr' % V.length →
    j + 6 ≤ τ - 1 →
    s₀ + S₀.length ≤ U₀.length + j * V.length →
    U₀.length + (j + 5) * V.length < s₀ + (S₀.length + (WinLow.cut1 L pp qq - pp)) →
    U₀.length + (j + 6) * V.length < s₀ + S₀.length + (qq - pp) → False

def FiveMarkL15N : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq : ℕ}
    {S₀ S₁ U W U₀ W₀ a₀' a₁' : Wd m} {kr' j : ℕ},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W →
    τ+1 ≤ mm → G = [] → q0 T dec A' E B' L₁ < s₀ →
    R78Data T V a₀' a₁' [] kr' mm → NoGapBrk a₀' a₁' (V.rotate kr') →
    Cw T dec A' E B' = U₀ ++ GapMid.pw (V.rotate kr') 14 ++ ((V.rotate kr').take 1 ++ W₀) →
    U₀.length = q0 T dec A' E B' L₁ + kr' % V.length →
    j + 5 ≤ τ - 1 →
    s₀ + S₀.length ≤ U₀.length + j * V.length →
    U₀.length + (j + 4) * V.length < s₀ + (S₀.length + (WinLow.cut1 L pp qq - pp)) →
    U₀.length + (j + 5) * V.length < s₀ + S₀.length + (qq - pp) → False

def SixMarkR15N : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq : ℕ}
    {S₀ S₁ U W U₀ W₀ a₀' a₁' : Wd m} {kr' j : ℕ},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W →
    τ+1 ≤ mm → G = [] → R78Data T V a₀' a₁' [] kr' mm → NoGapBrk a₀' a₁' (V.rotate kr') →
    Cw T dec A' E B' = U₀ ++ GapMid.pw (V.rotate kr') 14 ++ ((V.rotate kr').take 1 ++ W₀) →
    U₀.length = q0 T dec A' E B' L₁ + kr' % V.length →
    1 ≤ j → j + 5 ≤ τ - 1 →
    s₀ + (S₀.length + (WinLow.cut1 L pp qq - pp)) + (WinLow.cut2 L M pp qq - WinLow.cut1 L pp qq)
      ≤ U₀.length + j * V.length →
    U₀.length + (j + 5) * V.length < s₀ + S₀.length + (qq - pp) →
    s₀ + S₀.length ≤ U₀.length + (j - 1) * V.length → False

def FiveMarkR15N : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq : ℕ}
    {S₀ S₁ U W U₀ W₀ a₀' a₁' : Wd m} {kr' j : ℕ},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W →
    τ+1 ≤ mm → G = [] → R78Data T V a₀' a₁' [] kr' mm → NoGapBrk a₀' a₁' (V.rotate kr') →
    Cw T dec A' E B' = U₀ ++ GapMid.pw (V.rotate kr') 14 ++ ((V.rotate kr').take 1 ++ W₀) →
    U₀.length = q0 T dec A' E B' L₁ + kr' % V.length →
    s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + τ*V.length →
    1 ≤ j → j + 4 ≤ τ - 1 →
    s₀ + (S₀.length + (WinLow.cut1 L pp qq - pp)) + (WinLow.cut2 L M pp qq - WinLow.cut1 L pp qq)
      ≤ U₀.length + j * V.length →
    U₀.length + (j + 4) * V.length < s₀ + S₀.length + (qq - pp) →
    s₀ + S₀.length ≤ U₀.length + (j - 1) * V.length → False

def FourMarkR15SN : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq : ℕ}
    {S₀ S₁ U W U₀ W₀ a₀' a₁' : Wd m} {kr' j : ℕ},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W →
    SeamZR T A' B' Z L M R →
    τ+1 ≤ mm → G = [] → R78Data T V a₀' a₁' [] kr' mm → NoGapBrk a₀' a₁' (V.rotate kr') →
    Cw T dec A' E B' = U₀ ++ GapMid.pw (V.rotate kr') 14 ++ ((V.rotate kr').take 1 ++ W₀) →
    U₀.length = q0 T dec A' E B' L₁ + kr' % V.length →
    s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + τ*V.length →
    4 ≤ j → j + 3 ≤ τ - 1 →
    s₀ + S₀.length ≤ U₀.length + (j - 4) * V.length →
    U₀.length + (j - 4) * V.length < s₀ + (S₀.length + (WinLow.cut1 L pp qq - pp)) →
    s₀ + (S₀.length + (WinLow.cut1 L pp qq - pp)) ≤ U₀.length + (j - 3) * V.length →
    U₀.length + (j - 1) * V.length <
      s₀ + (S₀.length + (WinLow.cut1 L pp qq - pp)) + (WinLow.cut2 L M pp qq - WinLow.cut1 L pp qq) →
    s₀ + (S₀.length + (WinLow.cut1 L pp qq - pp)) + (WinLow.cut2 L M pp qq - WinLow.cut1 L pp qq)
      ≤ U₀.length + j * V.length →
    U₀.length + (j + 3) * V.length < s₀ + S₀.length + (qq - pp) → False

set_option maxHeartbeats 8000000 in
theorem noGap_count (h : τ = 15) (hn : 36*τ+17 ≤ n)
    (rL6 : SixMarkL15N T dec) (rL5 : FiveMarkL15N T dec) (rS6 : SixMarkR15N T dec)
    (rR5 : FiveMarkR15N T dec) (rF4 : FourMarkR15SN T dec)
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq : ℕ} {S₀ S₁ U W : Wd m}
    (win : WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W)
    (thick : τ+1 ≤ mm) (hG : G = [])
    (seam : s₃ < q0 T dec A' E B' L₁ + τ*V.length → SeamZR T A' B' Z L M R) : False := by
  have hτ : 5 ≤ τ := by omega
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have win0 := win
  obtain ⟨kr', a₀', a₁', U₀, W₀, data', brk, frame', hU₀⟩ := noGap_marks T dec h hn win0 thick hG
  obtain ⟨fw,bad,stE,rightS,sx,frame,op,leftFl,rightBound,rightFrac,leftFrac⟩ := win
  obtain ⟨wp, wy, vp⟩ := core_len T dec hτ hn fw
  have rm := Nat.mod_lt kr' vp
  have tv : τ*V.length = 15*V.length := by rw [h]
  obtain ⟨wh, hqL⟩ := win_whole T dec fw
  have lenC : q0 T dec A' E B' L₁ + τ*V.length ≤ (Cw T dec A' E B').length := by
    have := congrArg List.length wh
    simp only [List.length_append, GapMid.length_pw] at this hqL
    omega
  have stE0 := stE
  obtain ⟨st, side⟩ := stE
  obtain ⟨hs03,hs3C,hpq,hqZ,stretch,side0,side1,turnL,turnR⟩ := st
  have parts : S71d.seg (Cw T dec A' E B') s₀ s₃ = S₀ ++ (S71d.seg Z pp qq ++ S₁) := by
    simpa only [List.append_assoc] using stretch
  obtain ⟨first,rest⟩ := GapMid.seg_split (Cw T dec A' E B') S₀ _ hs03 hs3C parts
  have oldLen := GapMid.length_seg Z hpq hqZ
  have stretchLen := GapMid.length_seg (Cw T dec A' E B') hs03 hs3C
  rw [parts, List.length_append, List.length_append, oldLen] at stretchLen
  have cs : s₀ + S₀.length ≤ s₃ := by omega
  obtain ⟨old,last⟩ := GapMid.seg_split (Cw T dec A' E B') (S71d.seg Z pp qq) S₁ cs hs3C rest
  rw [oldLen] at old last
  obtain ⟨s₁, cut₁⟩ : ∃ s₁, s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)) := ⟨_, rfl⟩
  obtain ⟨s₂, cut₂⟩ : ∃ s₂, s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq) := ⟨_, rfl⟩
  have c1 : pp ≤ WinLow.cut1 L pp qq := by unfold WinLow.cut1; omega
  have c2 : WinLow.cut1 L pp qq ≤ WinLow.cut2 L M pp qq := by unfold WinLow.cut2; omega
  have c3 : WinLow.cut2 L M pp qq ≤ qq := by unfold WinLow.cut2 WinLow.cut1; omega
  obtain ⟨form, inM⟩ := mid_data T dec bad fw stE0.1 cut₁ cut₂
  have frameW : Cw T dec A' E B' = U₀ ++ GapMid.pw (V.rotate kr') 14 ++
      ((V.rotate kr').take 1 ++ W₀) := frame'
  have capS0 : markIdx15 (U₀.length+1) V.length (s₀ + S₀.length) ≤
      markIdx15 (U₀.length+1) V.length s₀ + 1 :=
    noGap_capSide T hC data' frameW vp (by omega) (by rw [first]; exact side0)
  have capS1 : markIdx15 (U₀.length+1) V.length s₃ ≤
      markIdx15 (U₀.length+1) V.length (s₀ + S₀.length + (qq - pp)) + 1 :=
    noGap_capSide T hC data' frameW vp hs3C (by rw [last]; exact side1)
  have capM : markIdx15 (U₀.length+1) V.length s₂ ≤ markIdx15 (U₀.length+1) V.length s₁ + 3 :=
    noGap_capMid T data' frameW vp (fun hh =>
      SpBroad.mid_no_three_thick T hC (by omega) form fw.2.1 data' thick (hh.trans inM))
  have capFL : q0 T dec A' E B' L₁ < s₀ →
      markIdx15 (U₀.length+1) V.length s₀ ≤
        markIdx15 (U₀.length+1) V.length (q0 T dec A' E B' L₁) + 1 := by
    intro late
    obtain ⟨b, hb, fb⟩ := leftFrac late
    exact noGap_capFrac T h hC data' thick brk frameW vp hb (by omega) fb
  have capFR : s₃ < q0 T dec A' E B' L₁ + τ*V.length →
      markIdx15 (U₀.length+1) V.length (q0 T dec A' E B' L₁ + τ*V.length) ≤
        markIdx15 (U₀.length+1) V.length s₃ + 1 := by
    intro inW
    obtain ⟨b, hb, fb⟩ := rightFrac inW.le
    exact noGap_capFrac T h hC data' thick brk frameW vp hb lenC fb
  have hb15 := markIdx15_le (U := U₀.length+1) (B := s₀ + S₀.length + (qq - pp)) vp
  have capSixL : markIdx15 (U₀.length+1) V.length s₁ ≤
        markIdx15 (U₀.length+1) V.length (s₀ + S₀.length) + 5 ∨
      (markIdx15 (U₀.length+1) V.length (s₀ + S₀.length + (qq - pp)) ≤
          markIdx15 (U₀.length+1) V.length s₁ ∧
        markIdx15 (U₀.length+1) V.length s₁ ≤
          markIdx15 (U₀.length+1) V.length (s₀ + S₀.length) + 6) := by
    by_contra! hc
    have hs115 := markIdx15_le (U := U₀.length+1) (B := s₁) vp
    obtain ⟨jj, hjj⟩ : ∃ jj, jj = markIdx15 (U₀.length+1) V.length (s₀ + S₀.length) := ⟨_, rfl⟩
    rw [← hjj] at hc
    have m0 := mark15_ge (U := U₀.length+1) (B := s₀ + S₀.length) (j := jj) vp (by omega) (by omega)
    have m5 := mark15_lt (U := U₀.length+1) (B := s₁) (j := jj + 5) vp (by omega)
    have m6 : U₀.length + 1 - 1 + (jj + 6) * V.length < s₀ + S₀.length + (qq - pp) := by
      by_cases h7 : jj + 6 < markIdx15 (U₀.length+1) V.length s₁
      · have := mark15_lt (U := U₀.length+1) (B := s₁) (j := jj + 6) vp h7
        clear * - this cut₁ c1 c2 c3 cut₂
        omega
      · exact mark15_lt (U := U₀.length+1) (B := s₀ + S₀.length + (qq - pp)) (j := jj + 6) vp
          (by omega)
    rw [cut₁] at m5
    exact rL6 win0 thick hG data' brk frameW hU₀ (j := jj) (by omega) (by omega) (by omega)
      (by omega)
  have capFiveL : q0 T dec A' E B' L₁ < s₀ →
      markIdx15 (U₀.length+1) V.length s₁ ≤
        markIdx15 (U₀.length+1) V.length (s₀ + S₀.length) + 4 ∨
      markIdx15 (U₀.length+1) V.length (s₀ + S₀.length + (qq - pp)) ≤
        markIdx15 (U₀.length+1) V.length (s₀ + S₀.length) + 5 := by
    intro late
    by_contra! hc
    obtain ⟨h1, h2⟩ := hc
    obtain ⟨jj, hjj⟩ : ∃ jj, jj = markIdx15 (U₀.length+1) V.length (s₀ + S₀.length) := ⟨_, rfl⟩
    rw [← hjj] at h1 h2
    have m0 := mark15_ge (U := U₀.length+1) (B := s₀ + S₀.length) (j := jj) vp (by omega) (by omega)
    have m4 := mark15_lt (U := U₀.length+1) (B := s₁) (j := jj + 4) vp (by omega)
    have m5 := mark15_lt (U := U₀.length+1) (B := s₀ + S₀.length + (qq - pp)) (j := jj + 5) vp
      (by omega)
    rw [cut₁] at m4
    exact rL5 win0 thick hG late data' brk frameW hU₀ (j := jj) (by omega) (by omega) (by omega)
      (by omega)
  have capSixR : markIdx15 (U₀.length+1) V.length (s₀ + S₀.length + (qq - pp)) ≤
        markIdx15 (U₀.length+1) V.length s₂ + 5 ∨
      markIdx15 (U₀.length+1) V.length s₂ ≤ markIdx15 (U₀.length+1) V.length (s₀ + S₀.length) := by
    by_contra! hc
    obtain ⟨h1, h2⟩ := hc
    obtain ⟨jj, hjj⟩ : ∃ jj, jj = markIdx15 (U₀.length+1) V.length s₂ := ⟨_, rfl⟩
    rw [← hjj] at h1 h2
    have m0 := mark15_ge (U := U₀.length+1) (B := s₂) (j := jj) vp (by omega) (by omega)
    have m5 := mark15_lt (U := U₀.length+1) (B := s₀ + S₀.length + (qq - pp)) (j := jj + 5) vp
      (by omega)
    have mm1 := mark15_ge (U := U₀.length+1) (B := s₀ + S₀.length) (j := jj - 1) vp (by omega)
      (by omega)
    rw [cut₂, cut₁] at m0
    exact rS6 win0 thick hG data' brk frameW hU₀ (j := jj) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  have capSixR2 : markIdx15 (U₀.length+1) V.length (s₀ + S₀.length + (qq - pp)) ≤
      markIdx15 (U₀.length+1) V.length s₂ + 6 := by
    by_contra! hc
    obtain ⟨jj, hjj⟩ : ∃ jj, jj = markIdx15 (U₀.length+1) V.length s₂ := ⟨_, rfl⟩
    rw [← hjj] at hc
    have m0 := mark15_ge (U := U₀.length+1) (B := s₂) (j := jj + 1) vp (by omega) (by omega)
    have m5 := mark15_lt (U := U₀.length+1) (B := s₀ + S₀.length + (qq - pp)) (j := jj + 1 + 5) vp
      (by omega)
    have mm1 := mark15_ge (U := U₀.length+1) (B := s₂) (j := jj) vp (by omega) (by omega)
    rw [cut₂, cut₁] at m0 mm1
    exact rS6 win0 thick hG data' brk frameW hU₀ (j := jj + 1) (by omega) (by omega) (by omega)
      (by omega) (by simp only [Nat.add_sub_cancel]; clear * - mm1 cut₁ c1 c2; omega)
  have capFiveR : s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + τ*V.length →
      markIdx15 (U₀.length+1) V.length (s₀ + S₀.length + (qq - pp)) ≤
        markIdx15 (U₀.length+1) V.length s₂ + 4 ∨
      markIdx15 (U₀.length+1) V.length s₂ ≤ markIdx15 (U₀.length+1) V.length (s₀ + S₀.length) := by
    intro bIn
    by_contra! hc
    obtain ⟨h1, h2⟩ := hc
    obtain ⟨jj, hjj⟩ : ∃ jj, jj = markIdx15 (U₀.length+1) V.length s₂ := ⟨_, rfl⟩
    rw [← hjj] at h1 h2
    have m0 := mark15_ge (U := U₀.length+1) (B := s₂) (j := jj) vp (by omega) (by omega)
    have m4 := mark15_lt (U := U₀.length+1) (B := s₀ + S₀.length + (qq - pp)) (j := jj + 4) vp
      (by omega)
    have mm1 := mark15_ge (U := U₀.length+1) (B := s₀ + S₀.length) (j := jj - 1) vp (by omega)
      (by omega)
    rw [cut₂, cut₁] at m0
    exact rR5 win0 thick hG data' brk frameW hU₀ bIn (j := jj) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  have capFourS : s₃ < q0 T dec A' E B' L₁ + τ*V.length →
      s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + τ*V.length →
      ¬ (markIdx15 (U₀.length+1) V.length s₂ + 4 ≤
          markIdx15 (U₀.length+1) V.length (s₀ + S₀.length + (qq - pp)) ∧
        markIdx15 (U₀.length+1) V.length s₁ + 3 ≤ markIdx15 (U₀.length+1) V.length s₂ ∧
        markIdx15 (U₀.length+1) V.length (s₀ + S₀.length) + 4 ≤
          markIdx15 (U₀.length+1) V.length s₂ ∧
        markIdx15 (U₀.length+1) V.length s₂ < markIdx15 (U₀.length+1) V.length s₁ + 4) := by
    intro inW bIn hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    obtain ⟨jj, hjj⟩ : ∃ jj, jj = markIdx15 (U₀.length+1) V.length s₂ := ⟨_, rfl⟩
    rw [← hjj] at h1 h2 h3 h4
    have a4 := mark15_ge (U := U₀.length+1) (B := s₀ + S₀.length) (j := jj - 4) vp (by omega)
      (by omega)
    have b4 := mark15_lt (U := U₀.length+1) (B := s₁) (j := jj - 4) vp (by omega)
    have a3 := mark15_ge (U := U₀.length+1) (B := s₁) (j := jj - 3) vp (by omega) (by omega)
    have b1 := mark15_lt (U := U₀.length+1) (B := s₂) (j := jj - 1) vp (by omega)
    have m0 := mark15_ge (U := U₀.length+1) (B := s₂) (j := jj) vp (by omega) (by omega)
    have m3 := mark15_lt (U := U₀.length+1) (B := s₀ + S₀.length + (qq - pp)) (j := jj + 3) vp
      (by omega)
    rw [cut₁] at b4 a3
    rw [cut₂, cut₁] at b1 m0
    exact rF4 win0 (seam inW) thick hG data' brk frameW hU₀ bIn (j := jj) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have i0 := markIdx15_zero (U := U₀.length+1) (B := q0 T dec A' E B' L₁) vp (by omega)
  have i15 := markIdx15_15 (U := U₀.length+1) (B := q0 T dec A' E B' L₁ + τ*V.length) vp (by omega)
  have o1 := markIdx15_mono (U := U₀.length+1) vp (show s₀ ≤ s₀ + S₀.length by omega)
  have o2 := markIdx15_mono (U := U₀.length+1) vp (show s₀ + S₀.length ≤ s₁ by omega)
  have o3 := markIdx15_mono (U := U₀.length+1) vp (show s₁ ≤ s₂ by omega)
  have o4 := markIdx15_mono (U := U₀.length+1) vp
    (show s₂ ≤ s₀ + S₀.length + (qq - pp) by clear * - cut₁ cut₂ c1 c2 c3; omega)
  have o5 := markIdx15_mono (U := U₀.length+1) vp (show s₀ + S₀.length + (qq - pp) ≤ s₃ by omega)
  have h15t := markIdx15_le (U := U₀.length+1) (B := s₃) vp
  have h15s0 := markIdx15_le (U := U₀.length+1) (B := s₀) vp
  by_cases early : s₀ ≤ q0 T dec A' E B' L₁
  · have z0 := markIdx15_mono (U := U₀.length+1) vp early
    by_cases past : q0 T dec A' E B' L₁ + τ*V.length ≤ s₃
    · have z3 := markIdx15_mono (U := U₀.length+1) vp past
      have bIn : s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + τ*V.length := by
        have hle : markIdx15 (U₀.length+1) V.length (s₀ + S₀.length + (qq - pp)) ≤ 14 := by omega
        have := mark15_ge (U := U₀.length+1) (B := s₀ + S₀.length + (qq - pp)) (j := 14) vp le_rfl hle
        omega
      have f5 := capFiveR bIn
      omega
    · have inW : s₃ < q0 T dec A' E B' L₁ + τ*V.length := by omega
      have fR := capFR inW
      have f5 := capFiveR (by omega)
      have f4 := capFourS inW (by omega)
      omega
  · have late : q0 T dec A' E B' L₁ < s₀ := by omega
    have fL := capFL late
    have f5L := capFiveL late
    by_cases past : q0 T dec A' E B' L₁ + τ*V.length ≤ s₃
    · have z3 := markIdx15_mono (U := U₀.length+1) vp past
      by_cases bIn : s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + τ*V.length
      · have f5 := capFiveR bIn
        omega
      · have ib := markIdx15_15 (U := U₀.length+1) (B := s₀ + S₀.length + (qq - pp)) vp (by omega)
        omega
    · have inW : s₃ < q0 T dec A' E B' L₁ + τ*V.length := by omega
      have fR := capFR inW
      have f5 := capFiveR (by omega)
      have f4 := capFourS inW (by omega)
      omega

def Residual15N5 : Prop :=
  SixMarkL15N T dec ∧ FiveMarkL15N T dec ∧ SixMarkR15N T dec ∧ FiveMarkR15N T dec ∧
  FourMarkR15SN T dec

theorem thickNoGapEarlyPast15_ofN (h : τ = 15) (hn : 36*τ+17 ≤ n) (res : Residual15N5 T dec) :
    ThickNoGapEarlyPast15At T dec := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := res
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W win thick hm hG early past
  exact noGap_count T dec h hn r1 r2 r3 r4 r5 win thick hG (fun hin => absurd past (by omega))

theorem thickNoGapEarlyIn15R_ofN (h : τ = 15) (hn : 36*τ+17 ≤ n) (res : Residual15N5 T dec) :
    ThickNoGapEarlyIn15AtR T dec := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := res
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W win sR thick hG early inW
  exact noGap_count T dec h hn r1 r2 r3 r4 r5 win thick hG (fun _ => sR)

theorem thickNoGapLatePast15_ofN (h : τ = 15) (hn : 36*τ+17 ≤ n) (res : Residual15N5 T dec) :
    ThickNoGapLatePast15At T dec := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := res
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W win thick hG late past
  exact noGap_count T dec h hn r1 r2 r3 r4 r5 win thick hG (fun hin => absurd past (by omega))

theorem thickNoGapLateIn15R_ofN (h : τ = 15) (hn : 36*τ+17 ≤ n) (res : Residual15N5 T dec) :
    ThickNoGapLateIn15AtR T dec := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := res
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq J₀ S₀ S₁ U W win sR thick hG late inW
    st' sp' jb
  exact noGap_count T dec h hn r1 r2 r3 r4 r5 win thick hG (fun _ => sR)

theorem residual15N4R_of_N5 (h : τ = 15) (hn : 36*τ+17 ≤ n) (res : Residual15N5 T dec) :
    Residual15N4R T dec :=
  ⟨thickNoGapEarlyPast15_ofN T dec h hn res, thickNoGapEarlyIn15R_ofN T dec h hn res,
    thickNoGapLatePast15_ofN T dec h hn res, thickNoGapLateIn15R_ofN T dec h hn res⟩

theorem burnside_infinite_15_ofN5 {m n : ℕ} (hm : 2 ≤ m) (hodd : n % 2 = 1) (hn : 557 ≤ n)
    (res : ∀ (k : ℕ) (s : Final5.Stage3 m n 15 (k+1)), Residual15N5 s.val (s.val.dec (k+1))) :
    Infinite (Burnside m n) :=
  burnside_infinite_15_ofN4R hm hodd hn fun k s =>
    residual15N4R_of_N5 s.val _ rfl (by omega) (res k s)

end BurnsideOdd.Lay15
