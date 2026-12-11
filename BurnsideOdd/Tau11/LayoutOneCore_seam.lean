import BurnsideOdd.Tau11.LayoutOneCore_red

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLONE

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E

section Words

variable {m n k : ℕ} {T : TowerFull m n 11 0 (k : ℕ∞)}

theorem seam12_of (hn : 413 ≤ n) {A'' E B'' Z L M R P w S a v A₀ B₀ x t y u Y Q : Wd m}
    (seam : SeamEW T A'' E B'' Z L M R A₀ B₀ P x t w S y u a v Y Q)
    (hv : ∀ v' b, v' <:+: M → b ∈ (ctxR T).Root → FracPower b v' → b.length = a.length →
      v'.length < 60 * a.length) :
    12 * a.length ≤ x.length ∧ 12 * a.length ≤ y.length := by
  have ax : (ctxR T).Axioms := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨-, -, -, -, -, -, -, eZ, -, -, -, -, -, ha, hfw, -, hw, hQ, -, lx, ly, -, hsh, -⟩ := seam
  have hal := (ax.root_primitive a ha).length_pos
  have hw82 : n * a.length < w.length + 82 * a.length := by
    rcases hsh with ⟨D₁, D₃, v', E₃, b, hM, -, -, -, -, hb, fb, hbl, hlo⟩ | ⟨p, -, -, hlo⟩ |
        ⟨E₁, x₁, D₁, t₁, t₂, ρ, -, -, -, -, -, -, -, -, hlo⟩
    · have := hv v' b ⟨D₃, E₃, hM.symm⟩ hb fb hbl
      change n * a.length < w.length + v'.length + 2 * 11 * a.length at hlo
      omega
    · change n * a.length < w.length + 2 * 11 * a.length at hlo
      omega
    · change n * a.length < w.length + 2 * 11 * a.length at hlo
      omega
  have fQ : FracPower a Q := S47.frac_sub hfw ⟨x, y, hw.symm⟩
  have hQl : Q.length < 4 * 11 * a.length := hQ a ha Q (List.infix_refl _) fQ
  have hwl : w.length = x.length + Q.length + y.length := by
    rw [hw, List.length_append, List.length_append]
  have qw : ((n * a.length : ℕ) : ℚ) < (w.length : ℚ) + 82 * a.length := by exact_mod_cast hw82
  have qQ : (Q.length : ℚ) < 44 * a.length := by exact_mod_cast (by omega : Q.length < 44 * a.length)
  have qwl : (w.length : ℚ) = x.length + Q.length + y.length := by exact_mod_cast hwl
  have h413 : (413 : ℚ) * a.length ≤ (n : ℚ) * a.length :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg _)
  have a0 : (0 : ℚ) < a.length := by exact_mod_cast hal
  push_cast at lx ly qw
  refine ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    have h' : (x.length : ℚ) < 12 * a.length := by exact_mod_cast h
    nlinarith
  · by_contra h
    push Not at h
    have h' : (y.length : ℚ) < 12 * a.length := by exact_mod_cast h
    nlinarith

theorem tail_short11 (ax : (ctxR T).Axioms) {X P' u' S' a : Wd m} {f qq e : ℕ}
    (ha : a ∈ (ctxR T).Root) (fq : f < qq) (qe : qq ≤ e) (eX : e ≤ X.length)
    (hW : FracPower a (seg X f e))
    (occ : (ctxR T).LongOcc 58 X P' u' S') (after : qq ≤ P'.length)
    (gap : S47.Short (ctxR T) 11 (seg X qq P'.length)) :
    e - qq < 23 * a.length := by
  obtain ⟨hX, hmax, a', ha', fu, big⟩ := occ
  have hal := (ax.root_primitive a ha).length_pos
  have hal' := (ax.root_primitive a' ha').length_pos
  have lX := congrArg List.length hX
  simp only [List.length_append] at lX
  have g1 : min e P'.length - qq < 11 * a.length := by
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
  have m1 := Nat.mul_le_mul_left (11+1) (Nat.min_le_left a'.length a.length)
  have m2 := Nat.mul_le_mul_left (11+1) (Nat.min_le_right a'.length a.length)
  by_cases eu' : e ≤ P'.length + u'.length
  · have : h = e := min_eq_left eu'
    omega
  · have : h = P'.length + u'.length := min_eq_right (by omega)
    omega

theorem mid_short11 {X L₀ M R₀ : Wd m} (hX : X = L₀ ++ M ++ R₀) {s k₁ k₂ : ℕ}
    (ls : L₀.length ≤ s) (se : s ≤ L₀.length + M.length)
    (h1 : S47.Short (ctxR T) k₁ (seg X L₀.length s))
    (h2 : S47.Short (ctxR T) k₂ (seg X s (L₀.length + M.length))) :
    S47.Short (ctxR T) (k₁ + k₂) M := by
  have lX := congrArg List.length hX
  simp only [List.length_append] at lX
  have eM : seg X L₀.length (L₀.length + M.length) = M := GapMid.seg_eq hX
  rw [← eM, ← GapMid.seg_append X ls se (by omega)]
  exact h1.append h2

end Words

section Win
open CLPREP.Sp11 (PWin)
variable {m n r : ℕ}

theorem b_le_s3 (d : PWin m n r) : d.b ≤ d.s₃ := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := d.stretch.1
  have l := congrArg List.length h5
  simp only [List.length_append] at l
  rw [GapMid.length_seg _ h1 h2, GapMid.length_seg _ h3 h4] at l
  dsimp only [PWin.b, PWin.c]
  omega

end Win

end BurnsideOdd.CLONE
