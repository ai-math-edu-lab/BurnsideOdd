import BurnsideOdd.Tau10.RowConstruction_seam

namespace BurnsideOdd.TenRows.RowConstruction

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}

theorem low_rem (ax : (ctxR T).Axioms) {Y Z P w S a v L₀ D₁ D₂ D₃ v' E₁ E₂ E₃ R₀ : Wd m}
    (tg : S47h.TurnG (ctxR T) Y Z P w S a v)
    (T2 : (ctxR T).Type2 P S v L₀ D₁ D₂ D₃ v' E₁ E₂ E₃ R₀) :
    n * a.length < w.length + v'.length + 20 * a.length ∧
      ∃ b ∈ (ctxR T).Root, b.length = a.length ∧ FracPower b v' := by
  have ha := tg.root
  have hap := (ax.root_primitive a ha).length_pos
  have sD2 : (ctxR T).Side D₂ := ⟨D₁, D₂, D₃, T2.triD, Or.inr (Or.inl rfl)⟩
  have sE1 : (ctxR T).Side E₁ := ⟨E₁, E₂, E₃, T2.triE, Or.inl rfl⟩
  have lv : v.length = D₂.length + v'.length + E₁.length := by
    rw [T2.hv]; simp only [List.length_append]
  rcases tg.compl with hv | hv
  · have hvl := hv.length
    have hb := ax.root_inv a ha
    have hbl : (winv (ctxR T).inv a).length = a.length := winv_length _ _
    have hvb : v <+: (List.replicate (ctxR T).n (winv (ctxR T).inv a)).flatten :=
      ⟨_, hv.append_winv⟩
    have hvf : FracPower (winv (ctxR T).inv a) v := ⟨(ctxR T).n, hvb.isInfix⟩
    have lD2 : D₂.length < (ctxR T).S * a.length := by
      have := CanAlt.frac_in_side ax sD2 hb (S47.frac_sub hvf ⟨[], v' ++ E₁, by
        rw [T2.hv]; simp only [List.nil_append, List.append_assoc]⟩) (List.infix_refl _)
      rwa [hbl] at this
    have lE1 : E₁.length < (ctxR T).S * a.length := by
      have := CanAlt.frac_in_side ax sE1 hb (S47.frac_sub hvf ⟨D₂ ++ v', [], by
        rw [T2.hv]; simp only [List.append_nil]⟩) (List.infix_refl _)
      rwa [hbl] at this
    change w.length + v.length = n * a.length at hvl
    change D₂.length < 10 * a.length at lD2
    change E₁.length < 10 * a.length at lE1
    exact ⟨by omega, winv (ctxR T).inv a, hb, hbl, S47.frac_sub hvf ⟨D₂, E₁, T2.hv.symm⟩⟩
  · obtain ⟨hw, N, hN⟩ := hv
    have hvf : FracPower a v := ⟨N, hN.isInfix⟩
    have hwl : w.length = (ctxR T).n * a.length + v.length := by
      rw [hw, List.length_append, length_flatten_replicate]
    change w.length = n * a.length + v.length at hwl
    exact ⟨by omega, a, ha, rfl, S47.frac_sub hvf ⟨D₂, E₁, T2.hv.symm⟩⟩

theorem head_short10 (ax : (ctxR T).Axioms) {X P' u' S' b : Wd m} {f pp e : ℕ}
    (hb : b ∈ (ctxR T).Root) (fp : f ≤ pp) (pe : pp < e) (eX : e ≤ X.length)
    (hW : FracPower b (seg X f e))
    (occ : (ctxR T).LongOcc 53 X P' u' S') (stop : P'.length + u'.length ≤ pp)
    (gap : S47.Short (ctxR T) 10 (seg X (P'.length + u'.length) pp)) :
    pp - f < 21 * b.length := by
  obtain ⟨hX, hmax, a', ha', fu, big⟩ := occ
  have hbl := (ax.root_primitive b hb).length_pos
  have hal' := (ax.root_primitive a' ha').length_pos
  have lX := congrArg List.length hX
  simp only [List.length_append] at lX
  have g1 : pp - max f (P'.length + u'.length) < 10 * b.length := by
    have sub : seg X (max f (P'.length + u'.length)) pp <:+: seg X (P'.length + u'.length) pp :=
      S71d.seg_sub X (le_max_right _ _) le_rfl
    have fr : FracPower b (seg X (max f (P'.length + u'.length)) pp) :=
      S47.frac_sub hW (S71d.seg_sub X (le_max_left _ _) pe.le)
    have := gap b hb _ sub fr
    rwa [GapMid.length_seg X (by omega) (by omega)] at this
  by_cases fE : P'.length + u'.length ≤ f
  · rw [max_eq_left fE] at g1; omega
  rw [max_eq_right (by omega)] at g1
  have eu : seg X P'.length (P'.length + u'.length) = u' := GapMid.seg_eq hX
  have eS : seg X (P'.length + u'.length) X.length = S' := by
    have := GapMid.seg_eq (C := X) (U := P' ++ u') (M := S') (W := []) (by rw [hX]; simp)
    rw [lX]; simpa only [List.length_append] using this
  let h := max f P'.length
  have su := GapMid.seg_append X (show P'.length ≤ h by omega)
    (show h ≤ P'.length + u'.length by omega) (show P'.length + u'.length ≤ X.length by omega)
  rw [eu] at su
  have sS := GapMid.seg_append X (show P'.length + u'.length ≤ P'.length + u'.length + 1 by omega)
    (show P'.length + u'.length + 1 ≤ X.length by omega) le_rfl
  rw [eS] at sS
  have qne : seg X (P'.length + u'.length) (P'.length + u'.length + 1) ≠ [] := by
    intro h0
    have := GapMid.length_seg X (show P'.length + u'.length ≤ P'.length + u'.length + 1 by omega)
      (show P'.length + u'.length + 1 ≤ X.length by omega)
    rw [h0] at this; simp at this
  have hmax' : (ctxR T).MaxOcc P' (seg X P'.length h ++ seg X h (P'.length + u'.length))
      (seg X (P'.length + u'.length) (P'.length + u'.length + 1) ++
        seg X (P'.length + u'.length + 1) X.length) := by
    rw [su, sS]; exact hmax
  have fu' : FracPower a' (seg X P'.length h ++ seg X h (P'.length + u'.length)) := by
    rw [su]; exact fu
  have fq' : FracPower b (seg X h (P'.length + u'.length) ++
      seg X (P'.length + u'.length) (P'.length + u'.length + 1)) := by
    rw [GapMid.seg_append X (show h ≤ P'.length + u'.length by omega)
      (show P'.length + u'.length ≤ P'.length + u'.length + 1 by omega)
      (show P'.length + u'.length + 1 ≤ X.length by omega)]
    exact S47.frac_sub hW (S71d.seg_sub X (by omega) (by omega))
  have key := (ax.overlap_lt hmax' qne ha' fu' hb fq').2
  rw [ctxR_τ, GapMid.length_seg X (show h ≤ P'.length + u'.length by omega)
    (show P'.length + u'.length ≤ X.length by omega)] at key
  have m1 := Nat.mul_le_mul_left (10+1) (Nat.min_le_left a'.length b.length)
  have m2 := Nat.mul_le_mul_left (10+1) (Nat.min_le_right a'.length b.length)
  by_cases fP : P'.length ≤ f
  · have : h = f := max_eq_left fP
    omega
  · have : h = P'.length := max_eq_right (by omega)
    omega

theorem tail_short10 (ax : (ctxR T).Axioms) {X P' u' S' a : Wd m} {f qq e : ℕ}
    (ha : a ∈ (ctxR T).Root) (fq : f < qq) (qe : qq ≤ e) (eX : e ≤ X.length)
    (hW : FracPower a (seg X f e))
    (occ : (ctxR T).LongOcc 53 X P' u' S') (after : qq ≤ P'.length)
    (gap : S47.Short (ctxR T) 10 (seg X qq P'.length)) :
    e - qq < 21 * a.length := by
  obtain ⟨hX, hmax, a', ha', fu, big⟩ := occ
  have hal := (ax.root_primitive a ha).length_pos
  have hal' := (ax.root_primitive a' ha').length_pos
  have lX := congrArg List.length hX
  simp only [List.length_append] at lX
  have g1 : min e P'.length - qq < 10 * a.length := by
    have sub : seg X qq (min e P'.length) <:+: seg X qq P'.length :=
      S71d.seg_sub X le_rfl (Nat.min_le_right _ _)
    have fr : FracPower a (seg X qq (min e P'.length)) :=
      S47.frac_sub hW (S71d.seg_sub X fq.le (Nat.min_le_left _ _))
    have := gap a ha _ sub fr
    rwa [GapMid.length_seg X (by omega) (by omega)] at this
  by_cases eg : e ≤ P'.length
  · rw [min_eq_left eg] at g1; omega
  rw [min_eq_right (by omega)] at g1
  have g0 : 1 ≤ P'.length := by omega
  have eP : seg X 0 P'.length = P' := by
    have := GapMid.seg_eq (C := X) (U := []) (M := P') (W := u' ++ S') (by rw [hX]; simp)
    simpa using this
  have eu : seg X P'.length (P'.length + u'.length) = u' := GapMid.seg_eq hX
  have sP := GapMid.seg_append X (show 0 ≤ P'.length - 1 by omega)
    (show P'.length - 1 ≤ P'.length by omega) (show P'.length ≤ X.length by omega)
  rw [eP] at sP
  have q0ne : seg X (P'.length - 1) P'.length ≠ [] := by
    intro h0
    have := GapMid.length_seg X (show P'.length - 1 ≤ P'.length by omega) (show P'.length ≤ X.length by omega)
    rw [h0] at this; simp at this; omega
  let h := min e (P'.length + u'.length)
  have su := GapMid.seg_append X (show P'.length ≤ h by omega) (show h ≤ P'.length + u'.length by omega)
    (show P'.length + u'.length ≤ X.length by omega)
  rw [eu] at su
  have hmax' : (ctxR T).MaxOcc (seg X 0 (P'.length - 1) ++ seg X (P'.length - 1) P'.length)
      (seg X P'.length h ++ seg X h (P'.length + u'.length)) S' := by
    rw [sP, su]; exact hmax
  have fu' : FracPower a' (seg X P'.length h ++ seg X h (P'.length + u'.length)) := by
    rw [su]; exact fu
  have fq' : FracPower a (seg X (P'.length - 1) P'.length ++ seg X P'.length h) := by
    rw [GapMid.seg_append X (show P'.length - 1 ≤ P'.length by omega) (show P'.length ≤ h by omega)
      (show h ≤ X.length by omega)]
    exact S47.frac_sub hW (S71d.seg_sub X (by omega) (by omega))
  have key := (ax.overlap_lt_left hmax' q0ne ha' fu' ha fq').2
  rw [ctxR_τ, GapMid.length_seg X (show P'.length ≤ h by omega) (show h ≤ X.length by omega)] at key
  have m1 := Nat.mul_le_mul_left (10+1) (Nat.min_le_left a'.length a.length)
  have m2 := Nat.mul_le_mul_left (10+1) (Nat.min_le_right a'.length a.length)
  by_cases eu' : e ≤ P'.length + u'.length
  · have : h = e := min_eq_left eu'
    omega
  · have : h = P'.length + u'.length := min_eq_right (by omega)
    omega

end BurnsideOdd.TenRows.RowConstruction
