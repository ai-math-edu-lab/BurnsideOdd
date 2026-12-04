import BurnsideOdd.RunClsHB

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace RunCls

open RankCtx Ind S71 S71b S71c S71d L510 GapMid L718

section Sides

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem left_side5s {Cw X S₀ Y w₀ X₁ a : Wd m} {s₀ s₁ g₀ g₁ t₀ t₁ q₀ q₁ : ℕ}
    (hY : Y = w₀ ++ X₁) (hYpos : 0 < Y.length) (ha : a <:+: w₀) (hS : ¬ a <:+: S₀)
    (e0 : S71d.seg Cw s₀ s₁ = S₀ ++ S71d.seg X g₀ g₁) (hg₁ : g₁ ≤ X.length)
    (hlt : t₀ < t₁ → s₀ ≤ t₀ ∧ t₁ ≤ s₁) (hq₀ : q₀ ≤ t₀) (hq₁ : t₁ ≤ q₁) (hC : t₁ ≤ Cw.length)
    (hl : ¬ LongIn T Cw q₀ q₁)
    (hold : ∀ x, g₀ ≤ x → x + (Pat Y w₀ 4).length ≤ g₁ →
      X = X.take x ++ Pat Y w₀ 4 ++ X.drop (x + (Pat Y w₀ 4).length) →
      (∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) X b v → x < b →
        b + v.length < x + (Pat Y w₀ 4).length → False) → False) :
    ¬ Pat Y w₀ 5 <:+: S71d.seg Cw t₀ t₁ := by
  intro hpat
  have hP7 : (Pat Y w₀ 5).length = 5 * Y.length + w₀.length := GapMid.length_pat Y w₀ 5
  have hP6 : (Pat Y w₀ 4).length = 4 * Y.length + w₀.length := GapMid.length_pat Y w₀ 4
  have hYw : Y.length = w₀.length + X₁.length := by rw [hY, List.length_append]
  obtain ⟨y, hy0, hy1, hCy⟩ := GapMid.pat_window (w := []) (Y := Pat Y w₀ 5)
    (by omega) hC (by rw [List.append_nil]; exact hpat)
  obtain ⟨hs0, hs1⟩ := hlt (by omega)
  have hCl : y + (Pat Y w₀ 5).length ≤ Cw.length := by omega
  have e0' : S71d.seg Cw s₀ (min s₁ Cw.length) = S₀ ++ S71d.seg X g₀ g₁ := by
    rw [seg_min_len]; exact e0
  obtain ⟨h1, h2⟩ := GapMid.seg_split Cw S₀ (S71d.seg X g₀ g₁)
    (show s₀ ≤ min s₁ Cw.length by omega) (Nat.min_le_right _ _) e0'
  have hOl : (S71d.seg X g₀ g₁).length = g₁ - g₀ := S71d.length_seg X hg₁
  have hsl : (S71d.seg Cw s₀ (min s₁ Cw.length)).length = min s₁ Cw.length - s₀ :=
    S71d.length_seg Cw (Nat.min_le_right _ _)
  rw [e0', List.length_append, hOl] at hsl
  have eP : Pat Y w₀ 5 = Y ++ Pat Y w₀ 4 := by simp only [Pat, pw_succ, List.append_assoc]
  have hty : (Cw.take y).length = y := by rw [List.length_take]; omega
  by_cases hc : y + w₀.length ≤ s₀ + S₀.length
  · apply hS
    refine ha.trans ?_
    have hw0 : S71d.seg Cw y (y + w₀.length) = w₀ := by
      refine S71d.seg_eq (P := Cw.take y)
        (Q := X₁ ++ Pat Y w₀ 4 ++ Cw.drop (y + (Pat Y w₀ 5).length)) ?_ hty.symm (by rw [hty])
      refine hCy.trans ?_
      rw [eP, hY]; simp only [List.append_assoc]
    rw [← h1, ← hw0]
    exact S71d.seg_sub Cw (by omega) (by omega)
  · have hG6 : S71d.seg Cw (y + Y.length) (y + Y.length + (Pat Y w₀ 4).length) = Pat Y w₀ 4 := by
      refine S71d.seg_eq (P := Cw.take y ++ Y)
        (Q := Cw.drop (y + (Pat Y w₀ 5).length)) ?_ (by rw [List.length_append, hty])
        (by rw [List.length_append, hty])
      refine hCy.trans ?_
      rw [eP]; simp only [List.append_assoc]
    have hg01 : g₀ ≤ g₁ := by omega
    have heq : S71d.seg Cw (s₀ + S₀.length) (min s₁ Cw.length) =
        S71d.seg X g₀ (g₀ + (min s₁ Cw.length - (s₀ + S₀.length))) := by
      rw [h2, show g₀ + (min s₁ Cw.length - (s₀ + S₀.length)) = g₁ by omega]
    have hal := seg_aligned (Nat.min_le_right _ _) (by omega) (by omega) heq
      (i := y + Y.length) (ℓ := (Pat Y w₀ 4).length) (by omega) (by omega)
    generalize hx : g₀ + (y + Y.length - (s₀ + S₀.length)) = x at hal
    have hxl : x + (Pat Y w₀ 4).length ≤ g₁ := by omega
    refine hold x (by omega) hxl (eq_of_seg (by rw [← hal, hG6]) (by omega)) ?_
    exact noLong_transfer T hal (by omega) (by omega) (by omega) (by omega) hl

theorem right_side5s {Cw X S₁ Xp Y w₀ X₁ a : Wd m} {s₂ s₃ h₀ h₁ t₂ t₃ q₀ q₁ : ℕ}
    (hY : Y = w₀ ++ X₁) (hYpos : 0 < Y.length) (ha : a <:+: w₀) (hS : ¬ a <:+: S₁)
    (e1 : S71d.seg Cw s₂ s₃ = S71d.seg X h₀ h₁ ++ Xp ++ S₁)
    (hlt : t₂ < t₃ → s₂ ≤ t₂ ∧ t₃ ≤ s₃) (hq₀ : q₀ ≤ t₂) (hq₁ : t₃ ≤ q₁) (hC : t₃ ≤ Cw.length)
    (hl : ¬ LongIn T Cw q₀ q₁)
    (hXp : ¬ Pat Y w₀ 4 <:+: Xp)
    (hO : 0 < (S71d.seg X h₀ h₁).length →
      ∃ f, h₀ ≤ f ∧ S71d.seg X h₀ h₁ ++ Xp = S71d.seg X h₀ f ∧ f ≤ X.length)
    (hold : ∀ x, h₀ ≤ x → x < h₀ + (S71d.seg X h₀ h₁).length →
      x + (Pat Y w₀ 4).length ≤ h₀ + (S71d.seg X h₀ h₁).length + Xp.length →
      X = X.take x ++ Pat Y w₀ 4 ++ X.drop (x + (Pat Y w₀ 4).length) →
      (∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) X b v → x < b →
        b + v.length < x + (Pat Y w₀ 4).length → False) → False) :
    ¬ Pat Y w₀ 5 <:+: S71d.seg Cw t₂ t₃ := by
  intro hpat
  have hP7 : (Pat Y w₀ 5).length = 5 * Y.length + w₀.length := GapMid.length_pat Y w₀ 5
  have hP6 : (Pat Y w₀ 4).length = 4 * Y.length + w₀.length := GapMid.length_pat Y w₀ 4
  have hYw : Y.length = w₀.length + X₁.length := by rw [hY, List.length_append]
  obtain ⟨y, hy0, hy1, hCy⟩ := GapMid.pat_window (w := []) (Y := Pat Y w₀ 5)
    (by omega) hC (by rw [List.append_nil]; exact hpat)
  obtain ⟨hs0, hs1⟩ := hlt (by omega)
  have hCl : y + (Pat Y w₀ 5).length ≤ Cw.length := by omega
  have e1' : S71d.seg Cw s₂ (min s₃ Cw.length) = (S71d.seg X h₀ h₁ ++ Xp) ++ S₁ := by
    rw [seg_min_len]; exact e1
  obtain ⟨h1, h2⟩ := GapMid.seg_split Cw (S71d.seg X h₀ h₁ ++ Xp) S₁
    (show s₂ ≤ min s₃ Cw.length by omega) (Nat.min_le_right _ _) e1'
  have hsl : (S71d.seg Cw s₂ (min s₃ Cw.length)).length = min s₃ Cw.length - s₂ :=
    S71d.length_seg Cw (Nat.min_le_right _ _)
  rw [e1', List.length_append] at hsl
  have eP : Pat Y w₀ 5 = Pat Y w₀ 4 ++ (X₁ ++ w₀) := by
    simp only [Pat, pw_succ', hY, List.append_assoc]
  have hty : (Cw.take y).length = y := by rw [List.length_take]; omega
  generalize hOdef : S71d.seg X h₀ h₁ ++ Xp = O at h1 h2 hsl
  by_cases hc : s₂ + O.length ≤ y + (Pat Y w₀ 4).length + X₁.length
  · apply hS
    refine ha.trans ?_
    have hw0 : S71d.seg Cw (y + (Pat Y w₀ 4).length + X₁.length)
        (y + (Pat Y w₀ 4).length + X₁.length + w₀.length) = w₀ := by
      refine S71d.seg_eq (P := Cw.take y ++ Pat Y w₀ 4 ++ X₁)
        (Q := Cw.drop (y + (Pat Y w₀ 5).length)) ?_
        (by simp only [List.length_append, hty]) (by simp only [List.length_append, hty])
      refine hCy.trans ?_
      rw [eP]; simp only [List.append_assoc]
    rw [← h2, ← hw0]
    exact S71d.seg_sub Cw (by omega) (by omega)
  · have hG6 : S71d.seg Cw y (y + (Pat Y w₀ 4).length) = Pat Y w₀ 4 := by
      refine S71d.seg_eq (P := Cw.take y)
        (Q := X₁ ++ w₀ ++ Cw.drop (y + (Pat Y w₀ 5).length)) ?_ hty.symm (by rw [hty])
      refine hCy.trans ?_
      rw [eP]; simp only [List.append_assoc]
    have hlam : (S71d.seg X h₀ h₁ ++ Xp).length = (S71d.seg X h₀ h₁).length + Xp.length :=
      List.length_append
    rw [hOdef] at hlam
    by_cases hc2 : y < s₂ + (S71d.seg X h₀ h₁).length
    · obtain ⟨f, hf0, hfO, hfX⟩ := hO (by omega)
      rw [hOdef] at hfO
      have hOl : O.length = f - h₀ := by rw [hfO]; exact S71d.length_seg X hfX
      have heq : S71d.seg Cw s₂ (s₂ + O.length) =
          S71d.seg X h₀ (h₀ + (s₂ + O.length - s₂)) := by
        rw [h1, hfO, show h₀ + (s₂ + (S71d.seg X h₀ f).length - s₂) = f by
          rw [← hfO, hOl]; omega]
      have hal := seg_aligned (by omega) (by omega) (by omega) heq
        (i := y) (ℓ := (Pat Y w₀ 4).length) (by omega) (by omega)
      generalize hx : h₀ + (y - s₂) = x at hal
      refine hold x (by omega) (by omega) (by omega)
        (eq_of_seg (by rw [← hal, hG6]) (by omega)) ?_
      exact noLong_transfer T hal (by omega) (by omega) (by omega) (by omega) hl
    · apply hXp
      have e2 : S71d.seg Cw s₂ (s₂ + O.length) = S71d.seg X h₀ h₁ ++ Xp := by rw [h1, hOdef]
      obtain ⟨-, h4⟩ := GapMid.seg_split Cw (S71d.seg X h₀ h₁) Xp (by omega) (by omega) e2
      rw [← h4, ← hG6]
      exact S71d.seg_sub Cw (by omega) (by omega)

end Sides

section Side

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 1600000 in
theorem side_factsS (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {d : ℕ} (hd : 7 * τ + 4 ≤ d)
    {A B A'' E B'' V a₀ a₁ X₁ : Wd m} {kr mm N : ℕ} {L₁ R₁ X L₀ M R₀ : Wd m}
    {s₀ s₁ s₂ s₃ g₀ g₁ h₀ h₁ : ℕ} {S₀ Xp S₁ : Wd m} (hm : τ + 1 ≤ mm)
    (hFW : FreeWin T dec d A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ X L₀ M R₀)
    (hLay : Layout T X L₀ M (Cw T dec A'' E B'') s₀ s₁ s₂ s₃ g₀ g₁ h₀ h₁ S₀ Xp S₁) :
    let q₀ := off T (RankR.tieCR T) dec A'' E B'' + L₁.length
    let q₁ := q₀ + N * V.length
    ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5 <:+:
        S71d.seg (cZ T (RankR.tieCR T) dec A'' E B'') (min (max s₀ q₀) q₁) (min (max s₁ q₀) q₁) ∧
      ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 3 <:+:
        S71d.seg (cZ T (RankR.tieCR T) dec A'' E B'') (min (max s₁ q₀) q₁) (min (max s₂ q₀) q₁) ∧
      ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5 <:+:
        S71d.seg (cZ T (RankR.tieCR T) dec A'' E B'') (min (max s₂ q₀) q₁) (min (max s₃ q₀) q₁) := by
  intro q₀' q₁'
  obtain ⟨hI, hV, hR, hw, hX, hanc, hcZ, hl⟩ := hFW
  obtain ⟨e0, hS₀, hg₁, hgT, hF, e1, hS₁, hXp, hh₀, hhT⟩ := hLay
  dsimp only [Cw, q0] at e0 hF e1 hcZ hl
  have hC := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hκ : ((n : ℚ) - d) + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ) := by
    have : ((7 * τ + 4 : ℕ) : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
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
  have hMb' : ∀ F, F <:+: M → ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 3 <:+: F := by
    rcases hanc.2.2.2 with ⟨-, -, hME, -⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hForm⟩
    · intro F hF'
      subst hME
      exact pat3_of_noPow hinf (fun h => E_noPow T hk (by omega) hC hI.1.2.2.2.2.1 ha (h.trans hF'))
    · exact fun F hF' => midPieceBudget_holds T hC (by omega) M hForm V hV a₀ a₁ X₁ kr mm hR F hF'
  have hXe := hanc.1
  have hL₀ := hanc.2.1
  have hR₀ := hanc.2.2.1
  subst hXe
  have hLA : L₀ <+: A := hL₀.trans hI.1.2.2.1
  have hRB : R₀ <:+ B := hR₀.trans hI.1.2.2.2.1
  have hq1C : off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length ≤
      (cZ T (RankR.tieCR T) dec A'' E B'').length := by
    have e := P719.decomp (cZ T (RankR.tieCR T) dec A'' E B'') A'' B''
    have hm' : P719.dM (cZ T (RankR.tieCR T) dec A'' E B'') A'' B'' =
        P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' := rfl
    rw [hm', hw] at e
    have hoff : off T (RankR.tieCR T) dec A'' E B'' =
        (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'').length := rfl
    have hl' := congrArg List.length e
    simp only [List.length_append, length_pw] at hl'
    rw [hoff]; omega
  generalize hCw : cZ T (RankR.tieCR T) dec A'' E B'' = Cw at hl hq1C e0 hF e1 hcZ
  generalize hq₀ : off T (RankR.tieCR T) dec A'' E B'' + L₁.length = q₀ at hl hq1C
  generalize hq₁ : q₀ + N * V.length = q₁ at hl hq1C
  have hXlen : (L₀ ++ M ++ R₀).length = L₀.length + M.length + R₀.length := by
    simp only [List.length_append]
  have hold : ∀ x, g₀ ≤ x →
      x + (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4).length ≤ g₁ →
      L₀ ++ M ++ R₀ = (L₀ ++ M ++ R₀).take x ++ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4 ++
        (L₀ ++ M ++ R₀).drop (x + (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4).length) →
      (∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ M ++ R₀) b v → x < b →
        b + v.length < x + (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4).length → False) →
      False := by
    intro x hx hxe hZx hno
    have hP4 : 0 < (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4).length := by
      rw [GapMid.length_pat]; omega
    obtain ⟨P, u, S, hT', hPu⟩ := hgT (by omega)
    exact Loc4H.oldWindowL4s T dec hT hodd hτ hn hκ hI.1.1 hLA hX hV hR hm hT' (by omega)
      (by omega) hZx hno
  have holdR : ∀ x, h₀ ≤ x → x < h₀ + (S71d.seg (L₀ ++ M ++ R₀) h₀ h₁).length →
      x + (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4).length ≤
        h₀ + (S71d.seg (L₀ ++ M ++ R₀) h₀ h₁).length + Xp.length →
      L₀ ++ M ++ R₀ = (L₀ ++ M ++ R₀).take x ++ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4 ++
        (L₀ ++ M ++ R₀).drop (x + (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4).length) →
      (∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ M ++ R₀) b v → x < b →
        b + v.length < x + (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4).length → False) →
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
    have hxe' : x + (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4).length ≤
        P.length + u.length := by
      rcases hXp' with rfl | ⟨hP1, e, rfl, he, heX⟩
      · simp only [List.length_nil] at hxe; omega
      · have := S71d.length_seg (L₀ ++ M ++ R₀) (i := h₁) heX
        rw [hlen, this] at hxe
        exact aux_le2 hxe hh hP1 he
    exact Loc4H.oldWindowR4s T dec hT hodd hτ hn hκ hI.1.2.1 hRB hX hV hR hm hT'
      (by simp only [List.length_append]; omega) (by omega) hxe' hZx hno
  have hqq : q₀ ≤ q₁ := by omega
  obtain ⟨t₀, ht₀, a00, a01, a02, a03, a04⟩ := clip_exists hqq s₀
  obtain ⟨t₁, ht₁, aMid, a11, a12, aUpper, aTop⟩ := clip_exists hqq s₁
  obtain ⟨t₂, ht₂, aBroader, a21, a22, a23, a24⟩ := clip_exists hqq s₂
  obtain ⟨t₃, ht₃, a30, a31, a32, a33, a34⟩ := clip_exists hqq s₃
  have hclipM := seg_clip Cw hqq s₁ s₂
  rw [← ht₁, ← ht₂] at hclipM
  have c0 : ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5 <:+: S71d.seg Cw t₀ t₁ :=
    left_side5s T hY hYpos hinf (hside S₀ hS₀) e0 (by rw [hXlen]; omega)
      (clip_pair a00 a01 a02 a03 a04 aMid a11 a12 aUpper aTop) a00 a11 (by omega) hl hold
  have cM : ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 3 <:+: S71d.seg Cw t₁ t₂ := by
    exact hMb' _ (hclipM.trans hF)
  have hXp4 : ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 4 <:+: Xp := by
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
  have c1 : ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5 <:+: S71d.seg Cw t₂ t₃ :=
    right_side5s T hY hYpos hinf (hside S₁ hS₁) e1 (clip_pair aBroader a21 a22 a23 a24 a30 a31 a32 a33 a34)
      aBroader a31 (by omega) hl hXp4 hO holdR
  subst ht₀ ht₁ ht₂ ht₃ hq₁ hq₀ hCw
  exact ⟨c0, cM, c1⟩

end Side

section Cross

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def FreeCrossB8M (d K : ℕ) : Prop :=
  ∀ (A B A'' E B'' V a₀ a₁ X₁ : Wd m) (kr mm N : ℕ) (L₁ R₁ X L₀ Mm R₀ : Wd m)
    (s₀ s₁ s₂ s₃ pp qq : ℕ) (S₀ S₁ U W : Wd m),
    τ + 1 ≤ mm →
    FreeWin T dec d A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ X L₀ Mm R₀ →
    WinLow.Stretch T (RankR.tieCR T) X L₀ Mm (Cw T dec A'' E B'') s₀ s₃ pp qq S₀ S₁ →
    s₁ = s₀ + (S₀.length + (WinLow.cut1 L₀ pp qq - pp)) →
    s₂ = s₁ + (WinLow.cut2 L₀ Mm pp qq - WinLow.cut1 L₀ pp qq) →
    Cw T dec A'' E B'' = U ++ Pat (V.rotate kr) (w0 a₀ a₁ mm) K ++ W →
    min (max s₀ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length) ≤ U.length →
    U.length < min (max s₁ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length) →
    min (max s₂ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length) <
      U.length + (Pat (V.rotate kr) (w0 a₀ a₁ mm) K).length →
    U.length + (Pat (V.rotate kr) (w0 a₀ a₁ mm) K).length ≤
      min (max s₃ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length) → False

theorem freeCrossB8M_holds (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {d : ℕ} (hd : 7 * τ + 4 ≤ d) {K : ℕ} (hK : 15 ≤ K) :
    FreeCrossB8M T dec d K := by
  intro A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ X L₀ Mm R₀ s₀ s₁ s₂ s₃ pp qq S₀ S₁ U W hm hFW hSt
    hs₁ hs₂ hUW p0 p1 p2 p3
  obtain ⟨g₀, g₁, h₀, h₁, Xp, e0, hg₁, hgT, hF, e1, hXp, hh₀, hhT⟩ :=
    WinLow.assembleSpace3 T (RankR.tieCR T) hFW.2.2.2.2.2.1.1 hSt.1 hSt.2.1 hSt.2.2.1
      hSt.2.2.2.1 hSt.2.2.2.2.1 hSt.2.2.2.2.2.2.2.1 hSt.2.2.2.2.2.2.2.2 hs₁ hs₂
  have hLay : Layout T X L₀ Mm (Cw T dec A'' E B'') s₀ s₁ s₂ s₃ g₀ g₁ h₀ h₁ S₀ Xp S₁ :=
    ⟨e0, hSt.2.2.2.2.2.1, hg₁, hgT, hF, e1, hSt.2.2.2.2.2.2.1, hXp, hh₀, hhT⟩
  obtain ⟨c0, cM, c1⟩ := side_factsS T dec hk hT hodd hτ hn hd hm hFW hLay
  exact cross_core2 (a := 5) (b := 3) (c := 5) hFW.2.2.1.2.2.2.1 hUW (by omega) p0 p3 c0 cM c1

end Cross

end RunCls

end BurnsideOdd
