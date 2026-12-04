import BurnsideOdd.AlignD
import BurnsideOdd.L718B
import BurnsideOdd.N38B
import BurnsideOdd.CntMidC
import BurnsideOdd.CntMidE

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace RouteAlt

open RankCtx Ind S71 S71b S71c S71d L510 TurnProp GapMid L718 RunCls

section Window

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 1600000 in
theorem window_word718N (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {κ : ℚ} (hκ0 : κ ≤ (n : ℚ) - (9 * (τ : ℚ) + 5))
    (d : ℕ) (hd : 7 * τ + 4 ≤ d) (hκd : κ = (n : ℚ) - d)
    (G : Align.SpaceStructRem8E T (RankR.tieCR T) dec κ) (SD : SeamDataA T dec d)
    {A B A'' E B'' V a₀ a₁ X₁ : Wd m} {kr mm : ℕ}
    (hI : Inst T (RankR.tieCR T) dec A B A'' E B'') (hV : NonRoot T V)
    (hR : R78Data T V a₀ a₁ X₁ kr mm) {Bnd N : ℕ} {L₁ R₁ : Wd m}
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L₁ ++ GapMid.pw V N ++ R₁)
    (hlong : ∀ X L₀ Mm R₀ : Wd m, X ∈ S47.SCan (RankR.ctxR T) κ →
      AnchorD T d A'' E B'' X L₀ Mm R₀ → (RankR.ctxR T).WordHyp (5 * τ + 3) X →
      cZ T (RankR.tieCR T) dec A'' E B'' = RankR.canRw T (RankR.tieCR T) X →
      LongIn T (cZ T (RankR.tieCR T) dec A'' E B'')
        (off T (RankR.tieCR T) dec A'' E B'' + L₁.length)
        (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length) → N ≤ Bnd) :
    N ≤ max 22 Bnd := by
  subst hκd
  by_cases hN : N ≤ 5
  · exact le_max_of_le_left (by omega)
  have hC := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hκ : ((n : ℚ) - d) + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ) := by
    push_cast
    have : (0 : ℚ) ≤ τ := by positivity
    linarith
  have hVR : V ∉ (RankR.ctxR T).Root := fun h => hV.2.2.2 ((RankR.mem_root T).1 h)
  have ha : a₀ ++ a₁ ∈ (RankR.ctxR T).Root := hR.1
  have hne : a₀ ++ a₁ ≠ [] := by
    intro h; exact hR.2.1 (List.append_eq_nil_iff.1 h).2
  have hnil := pw_nil_free (τ := τ) (a := a₀ ++ a₁) hne (by omega)
  have hinf : GapMid.pw (a₀ ++ a₁) τ <:+: GapMid.pw (a₀ ++ a₁) mm ++ a₀ :=
    pw_infix_of_le _ hR.2.2.1 a₀
  have hside : ∀ S, SideBit T S → ¬ GapMid.pw (a₀ ++ a₁) τ <:+: S := by
    rintro S (rfl | ⟨D, hD, hSD⟩)
    · exact hnil
    · exact side_noPow T hC hD hSD ha
  have hY : V.rotate kr = (GapMid.pw (a₀ ++ a₁) mm ++ a₀) ++ X₁ := hR.2.2.2.1
  have hYpos : 0 < (V.rotate kr).length := (S71.primitive_rotate hV.1 kr).length_pos
  have hYl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have hw₀V : (GapMid.pw (a₀ ++ a₁) mm ++ a₀).length ≤ V.length := by
    rw [← hYl, hY]; simp only [List.length_append]; omega
  obtain ⟨X, L₀, M, R₀, hX, hXe, hMb, hL₀, hR₀, hcZ, hanc⟩ : ∃ X L₀ M R₀ : Wd m,
      X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - d) ∧ X = L₀ ++ M ++ R₀ ∧
      (∀ F, F <:+: M → ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 3 <:+: F) ∧
      L₀ <+: A'' ∧ R₀ <:+ B'' ∧
      cZ T (RankR.tieCR T) dec A'' E B'' = RankR.canRw T (RankR.tieCR T) X ∧
      AnchorD T d A'' E B'' X L₀ M R₀ := by
    by_cases hZ : A'' ++ E ++ B'' ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - d)
    · refine ⟨A'' ++ E ++ B'', A'', E, B'', hZ, rfl, fun F hF => ?_, List.prefix_refl _,
        List.suffix_refl _, P719a.canEqAt_ext T dec hτ hn hodd hT _ (S47.scan_mono hκ0 hZ),
        rfl, List.prefix_refl _, List.suffix_refl _, Or.inl ⟨hZ, rfl, rfl, rfl⟩⟩
      exact pat3_of_noPow hinf (fun h => E_noPow T hk (by omega) hC hI.1.2.2.2.2.1 ha (h.trans hF))
    · obtain ⟨X, L₀, M, R₀, hX, hcZ, hanc⟩ := SD A B A'' E B'' hI hZ
      have hForm : P719a.MidForm (RankR.ctxR T) M := by
        rcases hanc.2.2.2 with ⟨hZ', -⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hF⟩
        · exact absurd hZ' hZ
        · exact hF
      exact ⟨X, L₀, M, R₀, hX, hanc.1, fun F hF =>
        midPieceBudget_holds T hC (by omega) M hForm V hV a₀ a₁ X₁ kr mm hR F hF,
        hanc.2.1, hanc.2.2.1, hcZ, hanc⟩
  by_cases hl : LongIn T (cZ T (RankR.tieCR T) dec A'' E B'')
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length)
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length)
  · exact le_max_of_le_right (hlong X L₀ M R₀ hX hanc (wordHyp_Z T hτ hκ hX) hcZ hl)
  have hr : ¬ RemHitW T (RankR.tieCR T) X (cZ T (RankR.tieCR T) dec A'' E B'')
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length)
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length) :=
    noRemHitW_of_noLong T (RankR.tieCR T) hl
  obtain ⟨s₀, s₃, J₀, J₁, pp, qq, S₀, S₁, hJ, hJ1, hJ3, hin, hStE⟩ :=
    G A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ X L₀ M R₀ hI hV hR hw (by omega) hX hXe hL₀ hR₀ hcZ hr
  have hSt := hStE.1
  obtain ⟨s₁, hs₁⟩ : ∃ s, s = s₀ + (S₀.length + (WinLow.cut1 L₀ pp qq - pp)) := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s, s = s₁ + (WinLow.cut2 L₀ M pp qq - WinLow.cut1 L₀ pp qq) := ⟨_, rfl⟩
  obtain ⟨g₀, g₁, h₀, h₁, Xp, e0, hg₁, hgT, hF, e1, hXp, hh₀, hhT⟩ :=
    WinLow.assembleSpace3 T (RankR.tieCR T) hXe hSt.1 hSt.2.1 hSt.2.2.1 hSt.2.2.2.1
      hSt.2.2.2.2.1 hSt.2.2.2.2.2.2.2.1 hSt.2.2.2.2.2.2.2.2 hs₁ hs₂
  have hS₁ := hSt.2.2.2.2.2.2.1
  have hFW : FreeWin T dec d A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ X L₀ M R₀ :=
    ⟨hI, hV, hR, hw, hX, hanc, hcZ, hl⟩
  have c0 : ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6 <:+:
      S71d.seg (cZ T (RankR.tieCR T) dec A'' E B'')
        (min (max s₀ (off T (RankR.tieCR T) dec A'' E B'' + L₁.length))
          (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length))
        (min (max s₁ (off T (RankR.tieCR T) dec A'' E B'' + L₁.length))
          (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length)) :=
    Align.left_facts T dec hk hT hodd hτ hn hd hFW hStE hs₁
  subst hXe
  have hRB : R₀ <:+ B := hR₀.trans hI.1.2.2.2.1
  have hq1C : off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length ≤
      (cZ T (RankR.tieCR T) dec A'' E B'').length := by
    have e := P719.decomp (cZ T (RankR.tieCR T) dec A'' E B'') A'' B''
    have hm : P719.dM (cZ T (RankR.tieCR T) dec A'' E B'') A'' B'' =
        P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' := rfl
    rw [hm, hw] at e
    have hoff : off T (RankR.tieCR T) dec A'' E B'' =
        (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'').length := rfl
    have hl' := congrArg List.length e
    simp only [List.length_append, length_pw] at hl'
    rw [hoff]; omega
  generalize hCw : cZ T (RankR.tieCR T) dec A'' E B'' = Cw at hl hq1C e0 hF e1 hin hcZ c0
  generalize hq₀ : off T (RankR.tieCR T) dec A'' E B'' + L₁.length = q₀ at hl hq1C hin c0
  generalize hq₁ : q₀ + N * V.length = q₁ at hl hq1C c0
  have hXlen : (L₀ ++ M ++ R₀).length = L₀.length + M.length + R₀.length := by
    simp only [List.length_append]
  have holdR : ∀ x, h₀ ≤ x → x < h₀ + (S71d.seg (L₀ ++ M ++ R₀) h₀ h₁).length →
      x + (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6).length ≤
        h₀ + (S71d.seg (L₀ ++ M ++ R₀) h₀ h₁).length + Xp.length →
      L₀ ++ M ++ R₀ = (L₀ ++ M ++ R₀).take x ++ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6 ++
        (L₀ ++ M ++ R₀).drop (x + (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6).length) →
      (∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ M ++ R₀) b v → x < b →
        b + v.length < x + (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6).length → False) →
      False := by
    intro x hx hx1 hxe hZx hno
    have hh : h₀ < h₁ := by
      by_contra hc
      rw [seg_nil_of_le _ (by omega : h₁ ≤ h₀), List.length_nil] at hx1
      omega
    obtain ⟨P, u, S, hT', hPE, hPh, hXp'⟩ := hhT hh
    have hlZ := congrArg List.length hT'.1.1
    simp only [List.length_append] at hlZ
    have hlen : (S71d.seg (L₀ ++ M ++ R₀) h₀ h₁).length = h₁ - h₀ :=
      S71d.length_seg _ (by simp only [List.length_append]; omega)
    have hxe' : x + (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6).length ≤
        P.length + u.length := by
      rcases hXp' with rfl | ⟨hP1, e, rfl, he, heX⟩
      · simp only [List.length_nil] at hxe; omega
      · have := S71d.length_seg (L₀ ++ M ++ R₀) (i := h₁) heX
        rw [hlen, this] at hxe
        exact aux_le2 hxe hh hP1 he
    exact oldWindowR6 T dec hT hodd hτ hn hκ hI.1.2.1 hRB hX hV hR hT'
      (by simp only [List.length_append]; omega) (by omega) hxe' hZx hno
  have hqq : q₀ ≤ q₁ := by omega
  obtain ⟨t₀, ht₀, a00, a01, a02, a03, a04⟩ := clip_exists hqq s₀
  obtain ⟨t₁, ht₁, aMid, a11, a12, aUpper, aTop⟩ := clip_exists hqq s₁
  obtain ⟨t₂, ht₂, aBroader, a21, a22, a23, a24⟩ := clip_exists hqq s₂
  obtain ⟨t₃, ht₃, a30, a31, a32, a33, a34⟩ := clip_exists hqq s₃
  have hclipM := seg_clip Cw hqq s₁ s₂
  rw [← ht₁, ← ht₂] at hclipM
  rw [← ht₀, ← ht₁] at c0
  clear ht₀ ht₁ ht₂ ht₃
  have cM : ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 3 <:+: S71d.seg Cw t₁ t₂ := by
    exact hMb _ (hclipM.trans hF)
  have hXp6 : ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6 <:+: Xp := by
    rcases hXp with rfl | ⟨c, hc, hf⟩
    · intro h
      have := h.length_le
      rw [GapMid.length_pat] at this
      simp only [List.length_nil] at this
      omega
    · exact WinLow.pat_mono (by omega)
        (piece_budget T hC hV.1 hVR hR.1 hR.2.2.1 hR.2.2.2.1 hc hf)
  have hO : 0 < (S71d.seg (L₀ ++ M ++ R₀) h₀ h₁).length →
      ∃ f, h₀ ≤ f ∧ S71d.seg (L₀ ++ M ++ R₀) h₀ h₁ ++ Xp = S71d.seg (L₀ ++ M ++ R₀) h₀ f ∧
        f ≤ (L₀ ++ M ++ R₀).length := by
    intro hpos
    have hh : h₀ < h₁ := by
      by_contra hc
      rw [seg_nil_of_le _ (by omega : h₁ ≤ h₀), List.length_nil] at hpos
      omega
    obtain ⟨P, u, S, hT', hPE, hPh, hXp'⟩ := hhT hh
    have hlZ := congrArg List.length hT'.1.1
    simp only [List.length_append] at hlZ
    rcases hXp' with rfl | ⟨hP1, e, rfl, he, heX⟩
    · exact ⟨h₁, by omega, List.append_nil _, by omega⟩
    · by_cases he1 : h₁ ≤ e
      · exact ⟨e, by omega, seg_append (L₀ ++ M ++ R₀) (by omega) he1 heX, heX⟩
      · refine ⟨h₁, by omega, ?_, by omega⟩
        rw [seg_nil_of_le _ (by omega : e ≤ h₁), List.append_nil]
  have c1 : ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 7 <:+: S71d.seg Cw t₂ t₃ :=
    right_side T hY hYpos hinf (hside S₁ hS₁) e1 (clip_pair aBroader a21 a22 a23 a24 a30 a31 a32 a33 a34)
      aBroader a31 (by omega) hl hXp6 hO holdR
  have hin' : ∀ j, J₀ ≤ j → j < J₁ →
      t₀ ≤ q₀ + kr % V.length + j * V.length ∧
      q₀ + kr % V.length + j * V.length + (GapMid.pw (a₀ ++ a₁) mm ++ a₀).length ≤ t₃ := by
    intro j hj1 hj2
    exact hin_clip (hin j hj1 hj2) (Nat.mod_lt _ hV.1.length_pos) hw₀V (aux_lt2 hj2 hJ1) a00 a01 a02 a03 a04
      a30 a31 a32 a33 a34 hq₁
  rw [← hCw] at c0 cM c1
  have := count_window T (RankR.tieCR T) dec hV.1.length_pos (by omega) hR hw hJ1 hJ3
    (by rw [hq₀]; exact hin') c0 cM c1
  exact le_max_of_le_left (by omega)

end Window

section Mid

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem gapMid_word38N (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 23 ≤ τ) (d : ℕ) (hd : 11 * τ + 5 ≤ d) (hn : 2 * d + 14 * τ + 2 ≤ n)
    (h38 : 38 * τ + 18 ≤ n) {b : ℕ}
    (hτb : b + 11 ≤ τ) (HC : CoverSplitL T dec d b)
    {A B A'' E B'' : Wd m} (hI : Inst T (RankR.tieCR T) dec A B A'' E B'') {V : Wd m}
    (hV : NonRoot T V) (h78 : R78 (RankR.ctxR T) V) :
    ¬ (List.replicate τ V).flatten <:+:
      P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' := by
  have hdq : ((11 * τ + 5 : ℕ) : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hdBase : (9 * (τ : ℚ) + 5) ≤ (d : ℚ) := by push_cast at hdq; linarith
  have G := Align.spaceStructRem8E_holds T (RankR.tieCR T) dec (κ := (n : ℚ) - d) (by omega)
    (by omega) (by linarith)
  have SD := seamDataA_holds_n T dec (by omega) d (by omega) hn (by omega) hodd hT
  rintro ⟨L₁, R₁, hw⟩
  obtain ⟨a₀, a₁, X₁, kr, mm, ha, ha₁, hmm, hrot, hmax⟩ := h78
  have hR : R78Data T V a₀ a₁ X₁ kr mm := ⟨ha, ha₁, hmm, hrot, hmax⟩
  have := window_word718N T dec hk hT hodd (by omega) (by omega) (by linarith) d (by omega) rfl G SD
    hI hV hR (Bnd := b + 10) (N := τ) hw.symm
    (fun X L₀ Mm R₀ hX hanc hWX hcZ hl =>
      remBoundL4S T dec (by omega) (by omega) (by omega) (by omega) HC hI hV hR hw.symm hX
        hanc hWX hcZ hl)
  rcases le_max_iff.1 this with h | h <;> omega

theorem gapMidAct38N (hk : 2 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 23 ≤ τ) (d : ℕ) (hd : 11 * τ + 5 ≤ d) (hn : 2 * d + 14 * τ + 2 ≤ n)
    (h38 : 38 * τ + 18 ≤ n) {b : ℕ}
    (hτb : b + 11 ≤ τ) (HC : CoverSplitL T dec d b) :
    P719a.GapMidAct T (RankR.rankData T (RankR.tieCR T) dec)
      (CyclFree T (RankR.rankData T (RankR.tieCR T) dec)) := by
  intro A B A'' E B'' hH hAct hne V hVp hVc hVrel hV
  have hlow : ∀ j, 1 ≤ j → j ≤ k → (List.replicate n V).flatten ∉ T.Rel j := by
    intro j h1 h2
    have := hVrel j h1 (by omega)
    rwa [setData_rel_of_le T _ h2] at this
  have htop : (List.replicate n V).flatten ∉ RankR.relDef T := by
    have := hVrel (k + 1) (by omega) le_rfl
    rw [setData_rel_succ] at this
    exact this
  have hNR : NonRoot T V := ⟨hVp, hVc, hlow, htop⟩
  exact gapMid_word38N T dec (by omega) hT hodd hτ d hd hn h38 hτb HC ⟨hH, hAct, hne⟩ hNR
    (r78_ctxR T hk (RankR.hyps T (by omega) (by omega) (by omega)).1 (by omega) (by omega)
      hVc hVp hlow htop) hV

end Mid

section Rank2

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)

include hT in
theorem gapMidAct38N_rank2 (hI3 : Final5.Inv3 T) (hodd : n % 2 = 1) (hτl : 12 ≤ τ)
    (hτw : 23 ≤ τ) {b' : ℕ}
    (hτb : b' + 13 ≤ τ) (d : ℕ) (hd : 11 * τ + 5 ≤ d) (hn : 2 * d + 14 * τ + 2 ≤ n)
    (h38 : 38 * τ + 18 ≤ n)
    (HZ : ZoneCountL T (T.dec 1) d b') :
    P719a.GapMidAct T (Final.DF T) (CyclFree T (Final.DF T)) :=
  LetterY6.gapMidAct_rank2_of_r78'' T hT hI3 hodd hτl (by omega)
    (fun _ _ _ _ _ _ hI hNR h78 =>
      gapMid_word38N T (T.dec 1) le_rfl hT hodd hτw d hd hn h38 (b := b' + 2) (by omega)
        (coverSplitL_of_zones T (T.dec 1) (by omega) (by omega) (by omega) HZ) hI hNR h78)

end Rank2

section Top

variable {m n τ : ℕ}

theorem infinite_of_zonesL_alt (hm : 2 ≤ m) (hτ : 23 ≤ τ) {b' : ℕ} (hτb : b' + 13 ≤ τ)
    (hodd : n % 2 = 1) (d : ℕ) (hd : 11 * τ + 5 ≤ d) (hn : 2 * d + 14 * τ + 2 ≤ n)
    (h38 : 38 * τ + 18 ≤ n)
    (HZ : ∀ (k : ℕ) (T : TowerFull m n τ 0 ((k + 1 : ℕ) : ℕ∞)), T.toTower.RelSpecUpTo (k + 1) →
      Final5.Inv3 T → ZoneCountL T (T.dec (k + 1)) d b') :
    Infinite (Burnside m n) := by
  refine NLow2.infinite_of_mid7'' hm (by omega) h38 hodd fun k T hT hI => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact gapMidAct38N_rank2 T hT hI hodd (by omega) hτ hτb d hd hn h38 (HZ 0 T hT hI)
  · exact gapMidAct38N T (T.dec (k + 1)) (by omega) hT hodd hτ d hd hn h38 (b := b' + 2)
      (by omega) (coverSplitL_of_zones T (T.dec (k + 1)) (by omega) (by omega) (by omega)
        (HZ k T hT hI))

end Top

end RouteAlt

end BurnsideOdd
