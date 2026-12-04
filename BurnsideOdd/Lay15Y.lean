import BurnsideOdd.Lay15X

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide
  BurnsideOdd.FinWide BurnsideOdd.LayLarge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def FiveMarkR15 : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq : ℕ}
    {S₀ S₁ U W U₀ W₀ : Wd m} {j : ℕ},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W →
    τ+1 ≤ mm → G ≠ [] →
    Cw T dec A' E B' = U₀ ++ GapMid.pw (V.rotate kr) (τ-1) ++ W₀ →
    q0 T dec A' E B' L₁ < U₀.length → U₀.length ≤ q0 T dec A' E B' L₁ + V.length →
    s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + τ*V.length →
    1 ≤ j → j + 4 ≤ τ - 1 →
    s₀ + (S₀.length + (WinLow.cut1 L pp qq - pp)) + (WinLow.cut2 L M pp qq - WinLow.cut1 L pp qq)
      ≤ U₀.length - 1 + j * V.length →
    U₀.length - 1 + (j + 4) * V.length < s₀ + S₀.length + (qq - pp) →
    s₀ + S₀.length ≤ U₀.length - 1 + (j - 1) * V.length → False

def FourMarkR15S : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq : ℕ}
    {S₀ S₁ U W U₀ W₀ : Wd m} {j : ℕ},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W →
    SeamZR T A' B' Z L M R →
    τ+1 ≤ mm → G ≠ [] →
    Cw T dec A' E B' = U₀ ++ GapMid.pw (V.rotate kr) (τ-1) ++ W₀ →
    q0 T dec A' E B' L₁ < U₀.length → U₀.length ≤ q0 T dec A' E B' L₁ + V.length →
    s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + τ*V.length →
    4 ≤ j → j + 3 ≤ τ - 1 →
    s₀ + S₀.length ≤ U₀.length - 1 + (j - 4) * V.length →
    U₀.length - 1 + (j - 4) * V.length < s₀ + (S₀.length + (WinLow.cut1 L pp qq - pp)) →
    s₀ + (S₀.length + (WinLow.cut1 L pp qq - pp)) ≤ U₀.length - 1 + (j - 3) * V.length →
    U₀.length - 1 + (j - 1) * V.length <
      s₀ + (S₀.length + (WinLow.cut1 L pp qq - pp)) + (WinLow.cut2 L M pp qq - WinLow.cut1 L pp qq) →
    s₀ + (S₀.length + (WinLow.cut1 L pp qq - pp)) + (WinLow.cut2 L M pp qq - WinLow.cut1 L pp qq)
      ≤ U₀.length - 1 + j * V.length →
    U₀.length - 1 + (j + 3) * V.length < s₀ + S₀.length + (qq - pp) → False

set_option maxHeartbeats 8000000 in
theorem thickGap15_marksS (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) (rL : FiveMarkL15 T dec) (rS : SixMarkR15 T dec) (rR : FiveMarkR15 T dec)
    (rF : FourMarkR15S T dec)
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq : ℕ} {S₀ S₁ U W : Wd m}
    (win : WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W)
    (seam : SeamZR T A' B' Z L M R) (thick : τ+1 ≤ mm) (hG : G ≠ [])
    (hcase : (s₀ ≤ q0 T dec A' E B' L₁ ∧ s₃ < q0 T dec A' E B' L₁ + τ*V.length) ∨
      (q0 T dec A' E B' L₁ < s₀ ∧ q0 T dec A' E B' L₁ + τ*V.length ≤ s₃) ∨
      (q0 T dec A' E B' L₁ < s₀ ∧ s₃ < q0 T dec A' E B' L₁ + τ*V.length)) : False := by
  have hτ : 5 ≤ τ := by omega
  have hd : 7*τ+4 ≤ 11*τ+5 := by omega
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have win0 := win
  obtain ⟨fw,bad,stE,rightS,sx,frame,op,leftFl,rightBound,rightFrac,leftFrac⟩ := win
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have eqY : V.rotate kr = w0 a₀ a₁ mm ++ G := fw.2.2.1.2.2.2.1
  obtain ⟨wp, wy, vp⟩ := core_len T dec hτ hn fw
  have hGl : 1 ≤ G.length := List.length_pos_of_ne_nil hG
  have hYl : V.length = (w0 a₀ a₁ mm).length + G.length := by
    rw [← yl, eqY, List.length_append]
  have tv : τ*V.length = 15*V.length := by rw [h]
  obtain ⟨U₀, W₀, frame0, hU0, hU0'⟩ := frame_base15 T dec (by omega) win0 vp
  have frameTop : Cw T dec A' E B' = U₀ ++ GapMid.pw (V.rotate kr) 14 ++ W₀ := by
    have eTop : τ - 1 = 14 := by rw [h]
    rw [← eTop]; exact frame0
  have stE0 := stE
  obtain ⟨st, side⟩ := stE
  have st0 := st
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
  have bS := CoreWider.old_le_s3 T stE0.1
  obtain ⟨g₀,g₁,h₀,h₁,Xp,e0,hg₁,hgT,mid,e1,hXp,hh₀,hhT⟩ :=
    WinLow.assembleSpace3 T (tieCR T) fw.2.2.2.2.2.1.1 st0.1 st0.2.1 st0.2.2.1 st0.2.2.2.1
      st0.2.2.2.2.1 st0.2.2.2.2.2.2.2.1 st0.2.2.2.2.2.2.2.2 cut₁ cut₂
  have lay : RunCls.Layout T Z L M (Cw T dec A' E B') s₀ s₁ s₂ s₃ g₀ g₁ h₀ h₁ S₀ Xp S₁ :=
    ⟨e0,st0.2.2.2.2.2.1,hg₁,hgT,mid,e1,st0.2.2.2.2.2.2.1,hXp,hh₀,hhT⟩
  obtain ⟨left, -, right⟩ := Sp718.Floor.RouteB36.W.RouteB36.S.RunCls.side_factsS
    T dec hk hT hodd hτ hn hd thick fw lay
  have lenUj : ∀ j, (U₀ ++ GapMid.pw (V.rotate kr) j).length = U₀.length + j * V.length := by
    intro j; rw [List.length_append, GapMid.length_pw, yl]
  have patIn : ∀ j K x y, j + K + 1 ≤ 14 → x ≤ U₀.length + j * V.length →
      U₀.length + j * V.length + (K * V.length + (w0 a₀ a₁ mm).length) ≤ y →
      Pat (V.rotate kr) (w0 a₀ a₁ mm) K <:+: S71d.seg (Cw T dec A' E B') x y := by
    intro j K x y hjK hx hy
    obtain ⟨S, hw, -⟩ := core_word frameTop eqY (j := j) (K := K) hjK
    have e := S71d.seg_eq hw rfl rfl
    rw [← e]
    apply S71d.seg_sub _ (by rw [lenUj]; exact hx)
    rw [lenUj, length_pat, yl]; exact hy
  have coreIn : ∀ j x y, j ≤ 13 → x ≤ U₀.length + j * V.length →
      U₀.length + j * V.length + (w0 a₀ a₁ mm).length ≤ y →
      w0 a₀ a₁ mm <:+: S71d.seg (Cw T dec A' E B') x y := by
    intro j x y hj hx hy
    have := patIn j 0 x y (by omega) hx (by omega)
    rwa [GapMid.pat_zero] at this
  have coreGIn : ∀ j x y, j ≤ 13 → x ≤ U₀.length + j * V.length →
      U₀.length + j * V.length + (w0 a₀ a₁ mm).length + 1 ≤ y →
      w0 a₀ a₁ mm ++ G.take 1 <:+: S71d.seg (Cw T dec A' E B') x y := by
    intro j x y hj hx hy
    have hw1 : Cw T dec A' E B' = (U₀ ++ GapMid.pw (V.rotate kr) j) ++ (w0 a₀ a₁ mm ++ G.take 1) ++
        (G.drop 1 ++ (GapMid.pw (V.rotate kr) (13 - j) ++ W₀)) := by
      have eY : w0 a₀ a₁ mm ++ G.take 1 ++ G.drop 1 = V.rotate kr := by
        rw [List.append_assoc, List.take_append_drop, eqY]
      have p1 : GapMid.pw (V.rotate kr) 1 = V.rotate kr := by simp [GapMid.pw]
      rw [frameTop, show (14:ℕ) = j + (1 + (13 - j)) by omega, GapMid.pw_add, GapMid.pw_add, p1]
      conv_lhs => rw [← eY]
      conv_rhs => rw [← eY]
      simp only [List.append_assoc]
    have e := S71d.seg_eq hw1 rfl rfl
    rw [← e]
    apply S71d.seg_sub _ (by rw [lenUj]; exact hx)
    rw [lenUj, List.length_append, List.length_take]; omega
  have sideFree (S : Wd m) (hs : SideBit T S) : ¬ w0 a₀ a₁ mm <:+: S := by
    intro hit
    have pow := (pw_infix_of_le (a₀ ++ a₁) fw.2.2.1.2.2.1 a₀).trans hit
    rcases hs with rfl | ⟨F,hF,hs⟩
    · simpa using hit.length_le.trans_lt (by simpa using wp : ([] : Wd m).length < (w0 a₀ a₁ mm).length)
    · exact side_noPow T hC hF hs fw.2.2.1.1 pow
  have hq0 : q0 T dec A' E B' L₁ = off T (tieCR T) dec A' E B' + L₁.length := rfl
  have capL : markIdx15 U₀.length V.length s₁ ≤ markIdx15 U₀.length V.length s₀ + 6 :=
    cap15_of vp (fun j hj h1 h2 => by
      simp only [Nat.add_mul] at h2
      have j8 := Nat.mul_le_mul_right V.length (show j ≤ 8 by omega)
      exact left (patIn j 5 _ _ (by omega) (min_le_of_left_le (max_le (by omega) (by omega)))
        (le_min (le_trans (by omega) (le_max_left _ _)) (by omega))))
  have capM : markIdx15 U₀.length V.length s₂ ≤ markIdx15 U₀.length V.length s₁ + 3 :=
    cap15_of vp (fun j hj h1 h2 => by
      simp only [Nat.add_mul] at h2
      exact SpBroad.mid_no_three_thick T hC (by omega) form fw.2.1 fw.2.2.1 thick
        ((patIn j 2 s₁ s₂ (by omega) (by omega) (by omega)).trans inM))
  have capR : markIdx15 U₀.length V.length s₃ ≤ markIdx15 U₀.length V.length s₂ + 6 :=
    cap15_of vp (fun j hj h1 h2 => by
      simp only [Nat.add_mul] at h2
      have j8 := Nat.mul_le_mul_right V.length (show j ≤ 8 by omega)
      exact right (patIn j 5 _ _ (by omega) (min_le_of_left_le (max_le (by omega) (by omega)))
        (le_min (le_trans (by omega) (le_max_left _ _)) (by omega))))
  have capS0 : markIdx15 U₀.length V.length (s₀ + S₀.length) ≤
      markIdx15 U₀.length V.length s₀ + 1 :=
    cap15_of vp (fun j hj h1 h2 => by
      simp only [Nat.add_mul] at h2
      exact sideFree S₀ side0 (first ▸ coreIn j _ _ (by omega) (by omega) (by omega)))
  have capS1 : markIdx15 U₀.length V.length s₃ ≤
      markIdx15 U₀.length V.length (s₀ + S₀.length + (qq - pp)) + 1 :=
    cap15_of vp (fun j hj h1 h2 => by
      simp only [Nat.add_mul] at h2
      exact sideFree S₁ side1 (last ▸ coreIn j _ _ (by omega) (by omega) (by omega)))
  have capFL : q0 T dec A' E B' L₁ < s₀ →
      markIdx15 U₀.length V.length s₀ ≤ markIdx15 U₀.length V.length (q0 T dec A' E B' L₁) + 1 := by
    intro late
    obtain ⟨b, hb, fb⟩ := leftFrac late
    exact cap15_of vp (fun j hj h1 h2 => by
      simp only [Nat.add_mul] at h2
      exact CoreWider.thick_max_right T hC (by omega) fw.2.2.1 thick hG hb
        (S71.fracPower_infix fb (coreGIn j _ _ (by omega) (by omega) (by omega))))
  have capFR : s₃ < q0 T dec A' E B' L₁ + τ*V.length →
      markIdx15 U₀.length V.length (q0 T dec A' E B' L₁ + τ*V.length) ≤
        markIdx15 U₀.length V.length s₃ + 1 := by
    intro inW
    obtain ⟨b, hb, fb⟩ := rightFrac inW.le
    exact cap15_of vp (fun j hj h1 h2 => by
      simp only [Nat.add_mul] at h2
      exact CoreWider.thick_max_right T hC (by omega) fw.2.2.1 thick hG hb
        (S71.fracPower_infix fb (coreGIn j _ _ (by omega) (by omega) (by omega))))
  have capFiveL : q0 T dec A' E B' L₁ < s₀ →
      markIdx15 U₀.length V.length s₁ ≤ markIdx15 U₀.length V.length (s₀ + S₀.length) + 4 ∨
      markIdx15 U₀.length V.length (s₀ + S₀.length + (qq - pp)) ≤
        markIdx15 U₀.length V.length (s₀ + S₀.length) + 5 := by
    intro late
    by_contra! hc
    obtain ⟨h1, h2⟩ := hc
    have hb15 := markIdx15_le (U := U₀.length) (B := s₀ + S₀.length + (qq - pp)) vp
    obtain ⟨jj, hjj⟩ : ∃ jj, jj = markIdx15 U₀.length V.length (s₀ + S₀.length) := ⟨_, rfl⟩
    rw [← hjj] at h1 h2
    have m0 := mark15_ge (U := U₀.length) (B := s₀ + S₀.length) (j := jj) vp (by omega) (by omega)
    have m4 := mark15_lt (U := U₀.length) (B := s₁) (j := jj + 4) vp (by omega)
    have m5 := mark15_lt (U := U₀.length) (B := s₀ + S₀.length + (qq - pp)) (j := jj + 5) vp
      (by omega)
    rw [cut₁] at m4
    exact rL win0 thick hG late frame0 hU0 hU0' (j := jj) (by omega) m0 m4 m5
  have capSixR : markIdx15 U₀.length V.length (s₀ + S₀.length + (qq - pp)) ≤
        markIdx15 U₀.length V.length s₂ + 5 ∨
      markIdx15 U₀.length V.length s₂ ≤ markIdx15 U₀.length V.length (s₀ + S₀.length) := by
    by_contra! hc
    obtain ⟨h1, h2⟩ := hc
    have hb15 := markIdx15_le (U := U₀.length) (B := s₀ + S₀.length + (qq - pp)) vp
    obtain ⟨jj, hjj⟩ : ∃ jj, jj = markIdx15 U₀.length V.length s₂ := ⟨_, rfl⟩
    rw [← hjj] at h1 h2
    have m0 := mark15_ge (U := U₀.length) (B := s₂) (j := jj) vp (by omega) (by omega)
    have m5 := mark15_lt (U := U₀.length) (B := s₀ + S₀.length + (qq - pp)) (j := jj + 5) vp
      (by omega)
    have mm1 := mark15_ge (U := U₀.length) (B := s₀ + S₀.length) (j := jj - 1) vp (by omega)
      (by omega)
    rw [cut₂, cut₁] at m0
    exact rS win0 thick hG frame0 hU0 hU0' (j := jj) (by omega) (by omega) m0 m5 mm1
  have capFiveR : s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + τ*V.length →
      markIdx15 U₀.length V.length (s₀ + S₀.length + (qq - pp)) ≤
        markIdx15 U₀.length V.length s₂ + 4 ∨
      markIdx15 U₀.length V.length s₂ ≤ markIdx15 U₀.length V.length (s₀ + S₀.length) := by
    intro bIn
    by_contra! hc
    obtain ⟨h1, h2⟩ := hc
    have hb15 := markIdx15_le (U := U₀.length) (B := s₀ + S₀.length + (qq - pp)) vp
    obtain ⟨jj, hjj⟩ : ∃ jj, jj = markIdx15 U₀.length V.length s₂ := ⟨_, rfl⟩
    rw [← hjj] at h1 h2
    have m0 := mark15_ge (U := U₀.length) (B := s₂) (j := jj) vp (by omega) (by omega)
    have m4 := mark15_lt (U := U₀.length) (B := s₀ + S₀.length + (qq - pp)) (j := jj + 4) vp
      (by omega)
    have mm1 := mark15_ge (U := U₀.length) (B := s₀ + S₀.length) (j := jj - 1) vp (by omega)
      (by omega)
    rw [cut₂, cut₁] at m0
    exact rR win0 thick hG frame0 hU0 hU0' bIn (j := jj) (by omega) (by omega) m0 m4 mm1
  have capFourS : s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + τ*V.length →
      ¬ (markIdx15 U₀.length V.length s₂ + 4 ≤
          markIdx15 U₀.length V.length (s₀ + S₀.length + (qq - pp)) ∧
        markIdx15 U₀.length V.length s₁ + 3 ≤ markIdx15 U₀.length V.length s₂ ∧
        markIdx15 U₀.length V.length (s₀ + S₀.length) + 4 ≤ markIdx15 U₀.length V.length s₂ ∧
        markIdx15 U₀.length V.length s₂ < markIdx15 U₀.length V.length s₁ + 4) := by
    intro bIn hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    have hb15 := markIdx15_le (U := U₀.length) (B := s₀ + S₀.length + (qq - pp)) vp
    obtain ⟨jj, hjj⟩ : ∃ jj, jj = markIdx15 U₀.length V.length s₂ := ⟨_, rfl⟩
    rw [← hjj] at h1 h2 h3 h4
    have a4 := mark15_ge (U := U₀.length) (B := s₀ + S₀.length) (j := jj - 4) vp (by omega)
      (by omega)
    have b4 := mark15_lt (U := U₀.length) (B := s₁) (j := jj - 4) vp (by omega)
    have a3 := mark15_ge (U := U₀.length) (B := s₁) (j := jj - 3) vp (by omega) (by omega)
    have b1 := mark15_lt (U := U₀.length) (B := s₂) (j := jj - 1) vp (by omega)
    have m0 := mark15_ge (U := U₀.length) (B := s₂) (j := jj) vp (by omega) (by omega)
    have m3 := mark15_lt (U := U₀.length) (B := s₀ + S₀.length + (qq - pp)) (j := jj + 3) vp
      (by omega)
    rw [cut₁] at b4 a3
    rw [cut₂, cut₁] at b1 m0
    exact rF win0 seam thick hG frame0 hU0 hU0' bIn (j := jj) (by omega) (by omega) a4 b4 a3 b1 m0 m3
  have i0 := markIdx15_zero (U := U₀.length) (B := q0 T dec A' E B' L₁) vp (by omega)
  have i15 := markIdx15_15 (U := U₀.length) (B := q0 T dec A' E B' L₁ + τ*V.length) vp (by omega)
  have o1 := markIdx15_mono (U := U₀.length) vp (show s₀ ≤ s₀ + S₀.length by omega)
  have o2 := markIdx15_mono (U := U₀.length) vp (show s₀ + S₀.length ≤ s₁ by omega)
  have o3 := markIdx15_mono (U := U₀.length) vp (show s₁ ≤ s₂ by omega)
  have o4 := markIdx15_mono (U := U₀.length) vp
    (show s₂ ≤ s₀ + S₀.length + (qq - pp) by clear * - cut₁ cut₂ c1 c2 c3; omega)
  have o5 := markIdx15_mono (U := U₀.length) vp (show s₀ + S₀.length + (qq - pp) ≤ s₃ by omega)
  have h15s := markIdx15_le (U := U₀.length) (B := s₀ + S₀.length + (qq - pp)) vp
  rcases hcase with ⟨early, inW⟩ | ⟨late, past⟩ | ⟨late, inW⟩
  · have z0 := markIdx15_mono (U := U₀.length) vp early
    have fR := capFR inW
    have f5 := capFiveR (by omega)
    have f4 := capFourS (by omega)
    omega
  · have i3 := markIdx15_mono (U := U₀.length) vp past
    have fL := capFL late
    have f5L := capFiveL late
    have h15t := markIdx15_le (U := U₀.length) (B := s₃) vp
    by_cases bIn : s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + τ*V.length
    · have f5 := capFiveR bIn
      omega
    · have ib := markIdx15_15 (U := U₀.length) (B := s₀ + S₀.length + (qq - pp)) vp (by omega)
      have f6 := capSixR
      omega
  · have fL := capFL late
    have fR := capFR inW
    have f5L := capFiveL late
    have f5 := capFiveR (by omega)
    have f4 := capFourS (by omega)
    omega

theorem thickGapEarlyIn15R_ofS (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1)
    (h : τ = 15) (hn : 36*τ+17 ≤ n) (rL : FiveMarkL15 T dec) (rS : SixMarkR15 T dec)
    (rR : FiveMarkR15 T dec) (rF : FourMarkR15S T dec) : ThickGapEarlyIn15AtR T dec := by
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W win seam thick hG early inW
  exact thickGap15_marksS T dec hk hT hodd h hn rL rS rR rF win seam thick hG (Or.inl ⟨early, inW⟩)

theorem thickGapLatePast15R_ofS (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1)
    (h : τ = 15) (hn : 36*τ+17 ≤ n) (rL : FiveMarkL15 T dec) (rS : SixMarkR15 T dec)
    (rR : FiveMarkR15 T dec) (rF : FourMarkR15S T dec) : ThickGapLatePast15AtR T dec := by
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W win seam thick hG late past
  exact thickGap15_marksS T dec hk hT hodd h hn rL rS rR rF win seam thick hG
    (Or.inr (Or.inl ⟨late, past⟩))

theorem thickGapLateIn15R_ofS (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1)
    (h : τ = 15) (hn : 36*τ+17 ≤ n) (rL : FiveMarkL15 T dec) (rS : SixMarkR15 T dec)
    (rR : FiveMarkR15 T dec) (rF : FourMarkR15S T dec) : ThickGapLateIn15AtR T dec := by
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq J₀ S₀ S₁ U W win seam thick hG late inW
    _ _ _
  exact thickGap15_marksS T dec hk hT hodd h hn rL rS rR rF win seam thick hG
    (Or.inr (Or.inr ⟨late, inW⟩))

end BurnsideOdd.Lay15
