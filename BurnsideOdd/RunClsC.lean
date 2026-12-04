import BurnsideOdd.RunClsB

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace RunCls

open RankCtx Ind S71 S71b S71c S71d L510 GapMid L718

section PatSplit

variable {α : Type*}

theorem pat_pre {Y w₀ X₁ : List α} (hY : Y = w₀ ++ X₁) {a K : ℕ} (h : a < K) :
    Pat Y w₀ K = Pat Y w₀ a ++ (X₁ ++ Pat Y w₀ (K - a - 1)) := by
  obtain ⟨l, rfl⟩ : ∃ l, K = a + (l + 1) := ⟨K - a - 1, by omega⟩
  rw [show a + (l + 1) - a - 1 = l by omega]
  simp only [Pat, GapMid.pw_add, GapMid.pw_succ, hY, List.append_assoc]

theorem pat_suf (Y w₀ : List α) {c K : ℕ} (h : c ≤ K) :
    Pat Y w₀ K = GapMid.pw Y c ++ Pat Y w₀ (K - c) := by
  obtain ⟨l, rfl⟩ : ∃ l, K = c + l := ⟨K - c, by omega⟩
  rw [show c + l - c = l by omega]
  simp only [Pat, GapMid.pw_add, List.append_assoc]

end PatSplit

section Side

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 1600000 in
theorem side_facts (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {d : ℕ} (hd : 7 * τ + 4 ≤ d)
    {A B A'' E B'' V a₀ a₁ X₁ : Wd m} {kr mm N : ℕ} {L₁ R₁ X L₀ M R₀ : Wd m}
    {s₀ s₁ s₂ s₃ g₀ g₁ h₀ h₁ : ℕ} {S₀ Xp S₁ : Wd m}
    (hFW : FreeWin T dec d A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ X L₀ M R₀)
    (hLay : Layout T X L₀ M (Cw T dec A'' E B'') s₀ s₁ s₂ s₃ g₀ g₁ h₀ h₁ S₀ Xp S₁) :
    let q₀ := off T (RankR.tieCR T) dec A'' E B'' + L₁.length
    let q₁ := q₀ + N * V.length
    ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 7 <:+:
        S71d.seg (cZ T (RankR.tieCR T) dec A'' E B'') (min (max s₀ q₀) q₁) (min (max s₁ q₀) q₁) ∧
      ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 3 <:+:
        S71d.seg (cZ T (RankR.tieCR T) dec A'' E B'') (min (max s₁ q₀) q₁) (min (max s₂ q₀) q₁) ∧
      ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 7 <:+:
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
    have hm : P719.dM (cZ T (RankR.tieCR T) dec A'' E B'') A'' B'' =
        P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' := rfl
    rw [hm, hw] at e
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
  subst ht₀ ht₁ ht₂ ht₃ hq₁ hq₀ hCw
  exact ⟨c0, cM, c1⟩

end Side

section Core

variable {α : Type*}

theorem cross_core {C U W Y w₀ X₁ : List α} {K a b t₀ t₁ t₂ : ℕ} (hY : Y = w₀ ++ X₁)
    (hC : C = U ++ Pat Y w₀ K ++ W) (hab : a + 1 + b ≤ K) (h0 : t₀ ≤ U.length)
    (hy : U.length + (Pat Y w₀ K).length ≤ t₂)
    (cA : ¬ Pat Y w₀ a <:+: S71d.seg C t₀ t₁) (cB : ¬ Pat Y w₀ b <:+: S71d.seg C t₁ t₂) :
    False := by
  have hYl : Y.length = w₀.length + X₁.length := by rw [hY, List.length_append]
  by_cases hA : U.length + (Pat Y w₀ a).length ≤ t₁
  · apply cA
    have e : C = U ++ Pat Y w₀ a ++ (X₁ ++ Pat Y w₀ (K - a - 1) ++ W) := by
      rw [hC, pat_pre hY (a := a) (K := K) (by omega)]; simp only [List.append_assoc]
    rw [← GapMid.seg_eq e]
    exact S71d.seg_sub _ h0 hA
  · apply cB
    have e : C = (U ++ GapMid.pw Y (a + 1)) ++ Pat Y w₀ (K - (a + 1)) ++ W := by
      rw [hC, pat_suf Y w₀ (show a + 1 ≤ K by omega)]; simp only [List.append_assoc]
    have hsub : Pat Y w₀ b <:+: Pat Y w₀ (K - (a + 1)) := by
      have h := pat_suf Y w₀ (show K - (a + 1) - b ≤ K - (a + 1) by omega)
      rw [show K - (a + 1) - (K - (a + 1) - b) = b by omega] at h
      exact ⟨_, [], by rw [List.append_nil, h]⟩
    refine hsub.trans ?_
    rw [← GapMid.seg_eq e]
    have hPa := GapMid.length_pat Y w₀ a
    have hPK := GapMid.length_pat Y w₀ K
    have hPK' := GapMid.length_pat Y w₀ (K - (a + 1))
    have hpw := GapMid.length_pw Y (a + 1)
    have e1 : (a + 1) * Y.length = a * Y.length + Y.length := Nat.succ_mul _ _
    have e2 : (a + 1) * Y.length + (K - (a + 1)) * Y.length = K * Y.length := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
    apply S71d.seg_sub
    · simp only [List.length_append]; omega
    · simp only [List.length_append]; omega

end Core

section Cross

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem freeCrossL_holds (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {d : ℕ} (hd : 7 * τ + 4 ≤ d) {K : ℕ} (hK : 11 ≤ K) :
    FreeCrossL T dec d K := by
  intro A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ X L₀ Mm R₀ s₀ s₁ s₂ s₃ g₀ g₁ h₀ h₁ S₀ Xp S₁ U W
    hFW hLay hUW hpos
  obtain ⟨c0, cM, -⟩ := side_facts T dec hk hT hodd hτ hn hd hFW hLay
  obtain ⟨hx0, -, -, hy2⟩ := hpos
  exact cross_core (a := 7) (b := 3) hFW.2.2.1.2.2.2.1 hUW (by omega) hx0 hy2 c0 cM

theorem freeCrossR_holds (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {d : ℕ} (hd : 7 * τ + 4 ≤ d) {K : ℕ} (hK : 11 ≤ K) :
    FreeCrossR T dec d K := by
  intro A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ X L₀ Mm R₀ s₀ s₁ s₂ s₃ g₀ g₁ h₀ h₁ S₀ Xp S₁ U W
    hFW hLay hUW hpos
  obtain ⟨-, cM, c1⟩ := side_facts T dec hk hT hodd hτ hn hd hFW hLay
  obtain ⟨hx0, -, -, hy2⟩ := hpos
  exact cross_core (a := 3) (b := 7) hFW.2.2.1.2.2.2.1 hUW (by omega) hx0 hy2 cM c1

end Cross

end RunCls

end BurnsideOdd
