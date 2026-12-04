import BurnsideOdd.L718
import BurnsideOdd.WinLowC

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace L718

open RankCtx Ind S71 S71b S71c L510 GapMid

section Window

theorem aux_le2 {x l h₀ h₁ e p q : ℕ} (hxe : x + l ≤ h₀ + (h₁ - h₀) + (e - h₁)) (hh : h₀ < h₁)
    (hP1 : h₁ = p) (he : e ≤ p + q) : x + l ≤ p + q := by omega

theorem aux_lt2 {j J N : ℕ} (h1 : j < J) (h2 : J ≤ N - 1) : j + 2 ≤ N := by omega

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 800000 in
theorem window_word718 (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {κ : ℚ} (hκ0 : κ ≤ (n : ℚ) - (9 * (τ : ℚ) + 5))
    (d : ℕ) (hκd : κ = (n : ℚ) - d)
    (G : WinLow.SpaceStructRem7 T (RankR.tieCR T) dec κ) (SD : SeamDataA T dec d)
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
    N ≤ max 23 Bnd := by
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
  obtain ⟨s₀, s₁, s₂, s₃, J₀, J₁, g₀, g₁, h₀, h₁, S₀, Xp, S₁, hJ, hJ1, hJ3, hin,
    e0, hS₀, hg₁, hgT, hF, e1, hS₁, hXp, hh₀, hhT⟩ :=
    G A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ X L₀ M R₀ hI hV hR hw (by omega) hX hXe hL₀ hR₀ hcZ hr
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
  clear ht₀ ht₁ ht₂ ht₃
  have c0 : ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 7 <:+: S71d.seg Cw t₀ t₁ :=
    left_side T hY hYpos hinf (hside S₀ hS₀) e0 (by rw [hXlen]; omega)
      (clip_pair a00 a01 a02 a03 a04 aMid a11 a12 aUpper aTop) a00 a11 (by omega) hl hold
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

end L718

end BurnsideOdd
