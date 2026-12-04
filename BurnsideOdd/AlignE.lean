import BurnsideOdd.AlignD
import BurnsideOdd.RunClsG
import BurnsideOdd.Deep38C
import BurnsideOdd.CntMidC
import BurnsideOdd.CntMidE

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Align

open RankCtx Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Deep38

section DefsC

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def FreeCrossB8CE (d K : ℕ) : Prop :=
  ∀ (A B A'' E B'' V a₀ a₁ X₁ : Wd m) (kr mm N : ℕ) (L₁ R₁ X L₀ Mm R₀ : Wd m)
    (s₀ s₁ s₂ s₃ pp qq : ℕ) (S₀ S₁ U W : Wd m),
    (τ + 1 ≤ mm ∨ Tight T V) →
    FreeWin T dec d A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ X L₀ Mm R₀ →
    StretchE T (RankR.tieCR T) X L₀ Mm (Cw T dec A'' E B'') s₀ s₃ pp qq S₀ S₁ →
    s₁ = s₀ + (S₀.length + (WinLow.cut1 L₀ pp qq - pp)) →
    s₂ = s₁ + (WinLow.cut2 L₀ Mm pp qq - WinLow.cut1 L₀ pp qq) →
    Cw T dec A'' E B'' = U ++ Pat (V.rotate kr) (w0 a₀ a₁ mm) K ++ W →
    min (max s₀ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length) ≤ U.length →
    U.length < min (max s₁ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length) →
    min (max s₂ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length) <
      U.length + (Pat (V.rotate kr) (w0 a₀ a₁ mm) K).length →
    U.length + (Pat (V.rotate kr) (w0 a₀ a₁ mm) K).length ≤
      min (max s₃ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length) → False

def RunClsAll8CE (d K Mc Ms Mo Mb : ℕ) : Prop :=
  FreeCrossL T dec d K ∧ FreeCrossR T dec d K ∧ FreeCrossB8CE T dec d K ∧
    ChainRunL T dec d Mc ∧ ChainRunR T dec d Mc ∧ StraddleRun T dec d Ms ∧
    OneEndRunL T dec d Mo ∧ OneEndRunR T dec d Mo ∧ UnreachedRun T dec d Mb

end DefsC

section Window

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 1600000 in
theorem window_cls8CE (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) (d : ℕ)
    (hκ0 : (n : ℚ) - d ≤ (n : ℚ) - (9 * (τ : ℚ) + 5))
    (G : SpaceStructRem8E T (RankR.tieCR T) dec ((n : ℚ) - d)) (SD : SeamDataA T dec d)
    {K Mc Ms Mo Mb N₀ : ℕ} (hK : 7 ≤ K) (hKN : K + 4 ≤ N₀) (hMc : Mc + 2 ≤ N₀)
    (hMs : Ms + 2 ≤ N₀) (hMo : Mo + 2 ≤ N₀) (hMb : Mb + 2 ≤ N₀)
    (HR : RunClsAll8CE T dec d K Mc Ms Mo Mb)
    {A B A'' E B'' V a₀ a₁ X₁ : Wd m} {kr mm : ℕ}
    (hI : Inst T (RankR.tieCR T) dec A B A'' E B'') (hV : NonRoot T V)
    (hR : R78Data T V a₀ a₁ X₁ kr mm) (hch : τ + 1 ≤ mm ∨ Tight T V) {N : ℕ} {L₁ R₁ : Wd m}
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L₁ ++ GapMid.pw V N ++ R₁) :
    N ≤ N₀ := by
  obtain ⟨HXL, HXR, HXB, HCL, HCR, HS, HOL, HOR, HU⟩ := HR
  by_cases hN : N ≤ 5
  · omega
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
  obtain ⟨X, L₀, M, R₀, hX, hXe, hMb', hL₀, hR₀, hcZ, hanc⟩ : ∃ X L₀ M R₀ : Wd m,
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
  ·
    obtain ⟨p, u, hF⟩ := family_of_long T (RankR.tieCR T) dec (by omega) (by omega) (by omega)
      hV hR (by omega) hw hl
    have hLW : LongWin T dec d A B A'' E B'' V N L₁ R₁ X L₀ M R₀ :=
      ⟨hI, hV, ⟨a₀, a₁, X₁, kr, mm, hR⟩, hw, hX, hanc, wordHyp_Z T hτ hκ hX, hcZ, hl⟩
    have hM1 : 1 ≤ N - 2 := by omega
    by_cases c1 : ReachL T (Cw T dec A'' E B'') (q0 T dec A'' E B'' L₁)
        (p + (N - 2 - 1) * V.length)
    · have := HCL A B A'' E B'' V N L₁ R₁ X L₀ M R₀ p (N - 2) u hLW hM1 hF c1
      omega
    by_cases c2 : ReachR T (Cw T dec A'' E B'') (q0 T dec A'' E B'' L₁ + N * V.length)
        (p + u.length)
    · have := HCR A B A'' E B'' V N L₁ R₁ X L₀ M R₀ p (N - 2) u hLW hM1 hF c2
      omega
    by_cases c3 : ReachL T (Cw T dec A'' E B'') (q0 T dec A'' E B'' L₁) p <;>
    by_cases c4 : ReachR T (Cw T dec A'' E B'') (q0 T dec A'' E B'' L₁ + N * V.length)
        (p + (N - 2 - 1) * V.length + u.length)
    · have := HS A B A'' E B'' V N L₁ R₁ X L₀ M R₀ p (N - 2) u hLW hM1 hF ⟨c3, c4, c1, c2⟩
      omega
    · have := HOL A B A'' E B'' V N L₁ R₁ X L₀ M R₀ p (N - 2) u hLW hM1 hF ⟨c3, c1, c4⟩
      omega
    · have := HOR A B A'' E B'' V N L₁ R₁ X L₀ M R₀ p (N - 2) u hLW hM1 hF ⟨c4, c2, c3⟩
      omega
    · have := HU A B A'' E B'' V N L₁ R₁ X L₀ M R₀ p (N - 2) u hLW hM1 hF ⟨c3, c4⟩
      omega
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
  have hS₀ := hSt.2.2.2.2.2.1
  have hS₁ := hSt.2.2.2.2.2.2.1
  have hFW : FreeWin T dec d A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ X L₀ M R₀ :=
    ⟨hI, hV, hR, hw, hX, hanc, hcZ, hl⟩
  have hLay : Layout T X L₀ M (Cw T dec A'' E B'') s₀ s₁ s₂ s₃ g₀ g₁ h₀ h₁ S₀ Xp S₁ :=
    ⟨e0, hS₀, hg₁, hgT, hF, e1, hS₁, hXp, hh₀, hhT⟩
  subst hXe
  have hLA : L₀ <+: A := hL₀.trans hI.1.2.2.1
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
  generalize hCw : cZ T (RankR.tieCR T) dec A'' E B'' = Cw at hl hq1C e0 hF e1 hin hcZ
  generalize hq₀ : off T (RankR.tieCR T) dec A'' E B'' + L₁.length = q₀ at hl hq1C hin
  generalize hq₁ : q₀ + N * V.length = q₁ at hl hq1C
  have hXlen : (L₀ ++ M ++ R₀).length = L₀.length + M.length + R₀.length := by
    simp only [List.length_append]
  have hold : ∀ x, g₀ ≤ x →
      x + (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6).length ≤ g₁ →
      L₀ ++ M ++ R₀ = (L₀ ++ M ++ R₀).take x ++ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6 ++
        (L₀ ++ M ++ R₀).drop (x + (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6).length) →
      (∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ M ++ R₀) b v → x < b →
        b + v.length < x + (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6).length → False) →
      False := by
    intro x hx hxe hZx hno
    have hP6 : 0 < (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6).length := by
      rw [GapMid.length_pat]; omega
    obtain ⟨P, u, S, hT', hPu⟩ := hgT (by omega)
    exact oldWindowL6 T dec hT hodd hτ hn hκ hI.1.1 hLA hX hV hR hT' (by omega) (by omega) hZx hno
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
  have c0 : ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 7 <:+: S71d.seg Cw t₀ t₁ :=
    left_side T hY hYpos hinf (hside S₀ hS₀) e0 (by rw [hXlen]; omega)
      (clip_pair a00 a01 a02 a03 a04 aMid a11 a12 aUpper aTop) a00 a11 (by omega) hl hold
  have cM : ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 3 <:+: S71d.seg Cw t₁ t₂ := by
    exact hMb' _ (hclipM.trans hF)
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
  subst ht₀ ht₁ ht₂ ht₃ hq₁ hq₀ hCw
  have hP0 : 0 < (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) K).length := by
    rw [GapMid.length_pat]
    have := Nat.mul_le_mul_right (V.rotate kr).length (show 1 ≤ K by omega)
    omega
  have hnoK : ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) K <:+:
      S71d.seg (cZ T (RankR.tieCR T) dec A'' E B'')
        (min (max s₀ (off T (RankR.tieCR T) dec A'' E B'' + L₁.length))
          (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length))
        (min (max s₃ (off T (RankR.tieCR T) dec A'' E B'' + L₁.length))
          (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length)) := by
    intro hP
    obtain ⟨U, W, hUW, hU0, hU3⟩ := infix_seg_split hP (List.ne_nil_of_length_pos hP0)
    have hsegP : ∀ a b, a ≤ U.length →
        U.length + (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) K).length ≤ b →
        Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) K <:+:
          S71d.seg (cZ T (RankR.tieCR T) dec A'' E B'') a b := by
      intro a b h1 h2
      rw [← GapMid.seg_eq hUW]
      exact S71d.seg_sub _ h1 h2
    by_cases y1 : U.length + (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) K).length ≤
        min (max s₁ (off T (RankR.tieCR T) dec A'' E B'' + L₁.length))
          (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length)
    · exact WinLow.pat_mono hK c0 (hsegP _ _ hU0 y1)
    by_cases x2 : min (max s₂ (off T (RankR.tieCR T) dec A'' E B'' + L₁.length))
          (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length) ≤ U.length
    · exact WinLow.pat_mono hK c1 (hsegP _ _ x2 hU3)
    by_cases y2 : U.length + (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) K).length ≤
        min (max s₂ (off T (RankR.tieCR T) dec A'' E B'' + L₁.length))
          (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length)
    · by_cases x1 : min (max s₁ (off T (RankR.tieCR T) dec A'' E B'' + L₁.length))
          (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length) ≤ U.length
      · exact WinLow.pat_mono (by omega) cM (hsegP _ _ x1 y2)
      · exact HXL A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ _ L₀ M R₀ s₀ s₁ s₂ s₃ g₀ g₁ h₀ h₁ S₀ Xp
          S₁ U W hFW hLay hUW ⟨hU0, by dsimp only [q0, w0]; omega, by dsimp only [q0, w0]; omega, y2⟩
    · by_cases x1 : min (max s₁ (off T (RankR.tieCR T) dec A'' E B'' + L₁.length))
          (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length) ≤ U.length
      · exact HXR A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ _ L₀ M R₀ s₀ s₁ s₂ s₃ g₀ g₁ h₀ h₁ S₀ Xp
          S₁ U W hFW hLay hUW ⟨x1, by dsimp only [q0, w0]; omega, by dsimp only [q0, w0]; omega, hU3⟩
      · exact HXB A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ _ L₀ M R₀ s₀ s₁ s₂ s₃ pp qq S₀
          S₁ U W hch hFW hStE hs₁ hs₂ hUW hU0 (by dsimp only [q0, w0]; omega) (by dsimp only [q0, w0]; omega) hU3
  have hw'' : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' =
      L₁ ++ GapMid.pw V (N - 1 + 1) ++ R₁ := by rw [Nat.sub_add_cancel (by omega)]; exact hw
  obtain ⟨Ub, Wb, hCb, hUb⟩ := block_of_mid T (RankR.tieCR T) dec kr hV.1.length_pos hw''
  have hJK : J₁ ≤ J₀ + K := by
    refine count_one (st := fun j => off T (RankR.tieCR T) dec A'' E B'' + L₁.length +
      kr % V.length + j * V.length) (ℓ := (GapMid.pw (a₀ ++ a₁) mm ++ a₀).length) hin' ?_
    intro j hj hs hs'
    apply hnoK
    have e2 : (j + K) * V.length = j * V.length + K * V.length := Nat.add_mul _ _ _
    refine pat_in_seg (K := N - 1) (j := j) (w := K) hCb hY (by omega) ?_ ?_
    · rw [hUb, hYl]; exact hs
    · rw [hUb, hYl]; omega
  exact fin_count hJ1 hJ3 hJK hKN

end Window

section Assemble

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem freeCrossB8CE_of_STightE (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {d : ℕ} (hd : 7 * τ + 4 ≤ d) {K : ℕ} (hK : 16 ≤ K)
    (H : FreeCrossB8STightE T dec d K) : FreeCrossB8CE T dec d K := by
  intro A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ X L₀ Mm R₀ s₀ s₁ s₂ s₃ pp qq S₀ S₁ U W hch hFW
    hSt hs₁ hs₂ hUW p0 p1 p2 p3
  rcases hch with hm | ht
  · exact freeCrossB8M_holds T dec hk hT hodd hτ hn hd (by omega) A B A'' E B'' V a₀ a₁ X₁ kr mm N
      L₁ R₁ X L₀ Mm R₀ s₀ s₁ s₂ s₃ pp qq S₀ S₁ U W hm hFW hSt.1 hs₁ hs₂ hUW p0 p1 p2 p3
  · by_cases hP : A'' ++ E ++ B'' ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - d)
    · exact freeCrossB8P_holds T dec hk hT hodd hτ hn hd hK A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁
        X L₀ Mm R₀ s₀ s₁ s₂ s₃ pp qq S₀ S₁ U W hP hFW hSt.1 hs₁ hs₂ hUW p0 p1 p2 p3
    · have hmτ := tight_mm T ht hFW.2.2.1
      subst hmτ
      exact H A B A'' E B'' V a₀ a₁ X₁ kr N L₁ R₁ X L₀ Mm R₀ s₀ s₁ s₂ s₃ pp qq S₀ S₁ U W ht hP hFW
        hSt hs₁ hs₂ hUW p0 p1 p2 p3

end Assemble

section Mid

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem gapMid_cls8C38E (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ5 : 5 ≤ τ) (d : ℕ) (hd : 11 * τ + 5 ≤ d) (hn : 2 * d + 14 * τ + 2 ≤ n)
    (hW : 38 * τ + 18 ≤ n) {K Mc Ms Mo Mb N₀ : ℕ} (hK : 7 ≤ K) (hKN : K + 4 ≤ N₀)
    (hMc : Mc + 2 ≤ N₀) (hMs : Ms + 2 ≤ N₀) (hMo : Mo + 2 ≤ N₀) (hMb : Mb + 2 ≤ N₀)
    (hτN : N₀ + 1 ≤ τ) (HR : RunClsAll8CE T dec d K Mc Ms Mo Mb)
    {A B A'' E B'' : Wd m} (hI : Inst T (RankR.tieCR T) dec A B A'' E B'') {V : Wd m}
    (hV : NonRoot T V) (h78 : R78 (RankR.ctxR T) V) :
    ¬ (List.replicate τ V).flatten <:+:
      P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' := by
  have hdq : ((11 * τ + 5 : ℕ) : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hdBase : (9 * (τ : ℚ) + 5) ≤ (d : ℚ) := by push_cast at hdq; linarith
  have G := spaceStructRem8E_holds T (RankR.tieCR T) dec (κ := (n : ℚ) - d) (by omega)
    (by omega) (by linarith)
  have SD := seamDataA_holds_n T dec (by omega) d (by omega) hn hW hodd hT
  rintro ⟨L₁, R₁, hw⟩
  obtain ⟨a₀, a₁, X₁, kr, mm, hR, hch⟩ :=
    r78_choice T (RankR.hyps T (by omega) (by omega) (by omega)).1 h78
  have := window_cls8CE T dec hk hT hodd hτ5 hW d (by linarith) G SD hK hKN hMc hMs hMo hMb
    HR hI hV hR hch (N := τ) hw.symm
  omega

theorem gapMidAct_cls8C38E (hk : 2 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ5 : 5 ≤ τ) (d : ℕ) (hd : 11 * τ + 5 ≤ d) (hn : 2 * d + 14 * τ + 2 ≤ n)
    (hW : 38 * τ + 18 ≤ n) {K Mc Ms Mo Mb N₀ : ℕ} (hK : 7 ≤ K) (hKN : K + 4 ≤ N₀)
    (hMc : Mc + 2 ≤ N₀) (hMs : Ms + 2 ≤ N₀) (hMo : Mo + 2 ≤ N₀) (hMb : Mb + 2 ≤ N₀)
    (hτN : N₀ + 1 ≤ τ) (HR : RunClsAll8CE T dec d K Mc Ms Mo Mb) :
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
  exact gapMid_cls8C38E T dec (by omega) hT hodd hτ5 d hd hn hW hK hKN hMc hMs hMo hMb hτN HR
    ⟨hH, hAct, hne⟩ hNR
    (r78_ctxR T hk (RankR.hyps T (by omega) (by omega) (by omega)).1 (by omega) (by omega)
      hVc hVp hlow htop) hV

end Mid

section Rank2

open GapMid2 RankR

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)

include hT in
theorem gapMidAct_cls_rank2_8C38E (hI3 : Final5.Inv3 T) (hodd : n % 2 = 1) (hτl : 18 ≤ τ)
    (d : ℕ) (hd : 11 * τ + 5 ≤ d) (hn : 2 * d + 14 * τ + 2 ≤ n) (hW : 38 * τ + 18 ≤ n)
    {K Mc Ms Mo Mb N₀ : ℕ} (hK : 7 ≤ K) (hKN : K + 4 ≤ N₀)
    (hMc : Mc + 2 ≤ N₀) (hMs : Ms + 2 ≤ N₀) (hMo : Mo + 2 ≤ N₀) (hMb : Mb + 2 ≤ N₀)
    (hτN : N₀ + 1 ≤ τ) (HR : RunClsAll8CE T (T.dec 1) d K Mc Ms Mo Mb) :
    P719a.GapMidAct T (Final.DF T) (CyclFree T (Final.DF T)) :=
  Letter6.gapMidAct_rank2_of_r78' T hT hI3 hodd hτl hW
    (fun _ _ _ _ _ _ hI hNR h78 =>
      gapMid_cls8C38E T (T.dec 1) le_rfl hT hodd (by omega) d hd hn hW hK hKN hMc hMs hMo hMb hτN
        HR hI hNR h78)

end Rank2

section Top

variable {m n τ : ℕ}

theorem infinite_of_runCls8C38E (hm : 2 ≤ m) (hτl : 18 ≤ τ) {N₀ : ℕ} (hτN : N₀ + 1 ≤ τ)
    (hodd : n % 2 = 1) (d : ℕ) (hd : 11 * τ + 5 ≤ d) (hn : 2 * d + 14 * τ + 2 ≤ n)
    (hW : 38 * τ + 18 ≤ n)
    {K Mc Ms Mo Mb : ℕ} (hK : 7 ≤ K) (hKN : K + 4 ≤ N₀)
    (hMc : Mc + 2 ≤ N₀) (hMs : Ms + 2 ≤ N₀) (hMo : Mo + 2 ≤ N₀) (hMb : Mb + 2 ≤ N₀)
    (HR : ∀ (k : ℕ) (T : TowerFull m n τ 0 ((k + 1 : ℕ) : ℕ∞)), T.toTower.RelSpecUpTo (k + 1) →
      Final5.Inv3 T → RunClsAll8CE T (T.dec (k + 1)) d K Mc Ms Mo Mb) :
    Infinite (Burnside m n) := by
  refine NLow2.infinite_of_mid7'' hm (by omega) hW hodd fun k T hT hI => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact gapMidAct_cls_rank2_8C38E T hT hI hodd hτl d hd hn hW hK hKN hMc hMs hMo hMb hτN
      (HR 0 T hT hI)
  · exact gapMidAct_cls8C38E T (T.dec (k + 1)) (by omega) hT hodd (by omega) d hd hn hW hK hKN hMc
      hMs hMo hMb hτN (HR k T hT hI)

theorem infinite_of_freeCrossB8CE_d38 (hm : 2 ≤ m) (hτl : 18 ≤ τ) {N₀ : ℕ} (hτN : N₀ + 1 ≤ τ)
    (hodd : n % 2 = 1) (hW : 38 * τ + 18 ≤ n) {b' : ℕ} (hbN : b' + 12 ≤ N₀) {K : ℕ}
    (hK : 11 ≤ K) (hKN : K + 4 ≤ N₀) (HZ : Deep38.CountD38 m n τ b')
    (HO : ∀ (k : ℕ) (T : TowerFull m n τ 0 ((k + 1 : ℕ) : ℕ∞)), T.toTower.RelSpecUpTo (k + 1) →
      Final5.Inv3 T → FreeCrossB8CE T (T.dec (k + 1)) ((n - 14 * τ - 4) / 2) K) :
    Infinite (Burnside m n) :=
  infinite_of_runCls8C38E hm hτl hτN hodd ((n - 14 * τ - 4) / 2) (by omega) (by omega) hW
    (K := K) (Mc := 5) (Ms := b' + 10) (Mo := b' + 5) (Mb := b') (by omega) hKN (by omega)
    (by omega) (by omega) (by omega)
    (fun k T hT hI =>
      ⟨freeCrossL_holds T (T.dec (k + 1)) (by omega) hT hodd (by omega) hW (by omega) hK,
        freeCrossR_holds T (T.dec (k + 1)) (by omega) hT hodd (by omega) hW (by omega) hK,
        HO k T hT hI,
        chainRunL5 T (T.dec (k + 1)) (by omega) (by omega) (by omega) (by omega) _,
        chainRunR5 T (T.dec (k + 1)) (by omega) (by omega) (by omega) (by omega) _,
        straddleRun_of_zonesMid T (T.dec (k + 1)) (by omega) (by omega) (by omega) (by omega)
          (HZ k T hT hI),
        oneEndRunL_of_zones5 T (T.dec (k + 1)) (by omega) (by omega) (by omega) (by omega)
          (HZ k T hT hI),
        oneEndRunR_of_zones5 T (T.dec (k + 1)) (by omega) (by omega) (by omega) (by omega)
          (HZ k T hT hI),
        unreachedRun_of_zones T (T.dec (k + 1)) (HZ k T hT hI)⟩)

theorem infinite_of_tightSE_count_d38 (hm : 2 ≤ m) {K : ℕ} (hK : 16 ≤ K) (hτK : K + 5 ≤ τ)
    {b' : ℕ} (hτb : b' + 13 ≤ τ) (hodd : n % 2 = 1) (hW : 38 * τ + 18 ≤ n)
    (HZ : Deep38.CountD38 m n τ b')
    (HT : ∀ (k : ℕ) (T : TowerFull m n τ 0 ((k + 1 : ℕ) : ℕ∞)), T.toTower.RelSpecUpTo (k + 1) →
      Final5.Inv3 T → FreeCrossB8STightE T (T.dec (k + 1)) ((n - 14 * τ - 4) / 2) K) :
    Infinite (Burnside m n) :=
  infinite_of_freeCrossB8CE_d38 hm (by omega) (N₀ := max (K + 4) (b' + 12)) (by omega) hodd hW
    (b' := b') (by omega) (K := K) (by omega) (by omega) HZ fun k T hT hI =>
      freeCrossB8CE_of_STightE T (T.dec (k + 1)) (by omega) hT hodd (by omega) hW (by omega) hK
        (HT k T hT hI)

end Top

end Align

end BurnsideOdd
