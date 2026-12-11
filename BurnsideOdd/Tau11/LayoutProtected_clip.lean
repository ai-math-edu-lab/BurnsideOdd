import BurnsideOdd.Tau11.LayoutProtected_bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPROT

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E S47h
open CLPREP.Sp11 (PWin)
open CLPREP (cntL cntR c0 c1 c2 c3 c4 cutAt ArmL ArmR ClipL ClipR natArms Slot)

theorem seam_long11 {m n r : ℕ} (d : PWin m n r) (hn : 413 ≤ n)
    {P w S a v A₀ B₀ x t y u Y Q : Wd m}
    (seam : SeamEW d.T d.left d.middle d.right d.X d.l₀ d.mid d.r₀ A₀ B₀ P x t w S y u a v Y Q)
    (vis : d.near < d.l₀.length ∧ d.l₀.length + d.mid.length ≤ d.far) :
    n * a.length < w.length + 35 * a.length ∧ n * a.length < 2 * x.length + 226 * a.length ∧
      n * a.length < 2 * y.length + 226 * a.length := by
  have ax : (ctxR d.T).Axioms := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨-, -, -, -, -, -, -, eZ, -, -, -, -, -, ha, hfw, -, hw, hQ, -, lx, ly, -, hsh, -⟩ := seam
  have hal := (ax.root_primitive a ha).length_pos
  obtain ⟨h1, h2⟩ := vis
  have sh := d.raw_short hn (by omega)
  have sm := GapMid.seg_eq eZ
  have inRaw : d.mid <:+: seg d.X d.near d.far := by
    rw [← sm]; exact seg_sub d.X h1.le h2
  have hw35 : n * a.length < w.length + 35 * a.length := by
    rcases hsh with ⟨D₁, D₃, v', E₃, b, hM, -, -, -, -, hb, fb, hbl, hlo⟩ | ⟨p, -, -, hlo⟩ |
        ⟨E₁, x₁, D₁, t₁, t₂, ρ, -, -, -, -, -, -, -, -, hlo⟩
    · have vin : v' <:+: seg d.X d.near d.far :=
        (show v' <:+: d.mid from ⟨D₃, E₃, hM.symm⟩).trans inRaw
      have := sh b hb v' vin fb
      rw [hbl] at this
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
  have qw : ((n * a.length : ℕ) : ℚ) < (w.length : ℚ) + 35 * a.length := by exact_mod_cast hw35
  have qQ : (Q.length : ℚ) < 44 * a.length := by exact_mod_cast (by omega : Q.length < 44 * a.length)
  have qwl : (w.length : ℚ) = x.length + Q.length + y.length := by exact_mod_cast hwl
  push_cast at lx ly qw
  refine ⟨hw35, ?_, ?_⟩
  · by_contra h
    push Not at h
    have h' : ((2 * x.length + 226 * a.length : ℕ) : ℚ) ≤ ((n * a.length : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at h'
    nlinarith
  · by_contra h
    push Not at h
    have h' : ((2 * y.length + 226 * a.length : ℕ) : ℚ) ≤ ((n * a.length : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at h'
    nlinarith

theorem seam_long12 {m n r : ℕ} (d : PWin m n r) (hn : 413 ≤ n)
    {P w S a v A₀ B₀ x t y u Y Q : Wd m}
    (seam : SeamEW d.T d.left d.middle d.right d.X d.l₀ d.mid d.r₀ A₀ B₀ P x t w S y u a v Y Q)
    (vis : d.near < d.l₀.length ∧ d.l₀.length + d.mid.length ≤ d.far) :
    12 * a.length ≤ x.length ∧ 12 * a.length ≤ y.length := by
  obtain ⟨-, hx, hy⟩ := seam_long11 d hn seam vis
  have := Nat.mul_le_mul_right a.length hn
  constructor <;> omega

section Loss

variable {m n k : ℕ} {T : TowerFull m n 11 0 (k : ℕ∞)}

theorem short_mono11 {i j : ℕ} {p : Wd m} (h : i ≤ j) (sp : S47.Short (ctxR T) i p) :
    S47.Short (ctxR T) j p :=
  fun c hc x hx fx => lt_of_lt_of_le (sp c hc x hx fx) (Nat.mul_le_mul_right _ h)

theorem side11 (ax : (ctxR T).Axioms) {p D₂ D₃ : Wd m} (tri : (ctxR T).Tri p D₂ D₃) :
    S47.Short (ctxR T) 11 p :=
  FinWide.sideBit_short ax (by change 1 ≤ 11; decide) le_rfl
    (Or.inr ⟨p, ⟨p, D₂, D₃, tri, Or.inl rfl⟩, List.infix_refl _⟩)

def KBranch (C : RankCtx (Fin m × Bool)) (P L₀ R₀ w S a W₃ W₄ : Wd m) : Prop :=
  ∃ E₁ E₂ K₁ D₁ D₂ D₃ s : Wd m, P = L₀ ++ (E₁ ++ K₁ ++ D₁) ∧ C.Tri D₁ D₂ D₃ ∧ C.Tri E₁ E₂ W₃ ∧
    s <:+ w ∧ s ++ S = winv C.inv (K₁ ++ D₃) ++ E₂ ++ (W₄ ++ R₀) ∧
    s.length + C.n * a.length < w.length + C.τ * a.length ∧ W₄ ≠ [] ∧ R₀ = S ∧
    w.length < (C.n + C.τ) * a.length

theorem lossL_of_shape11 (ax : (ctxR T).Axioms) {P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ : Wd m}
    (h : ShapeA (ctxR T) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨
      ShapeB3 (ctxR T) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄) :
    (∃ p, P = L₀ ++ p ∧ S47.Short (ctxR T) 22 p) ∨ KBranch (ctxR T) P L₀ R₀ w S a W₃ W₄ := by
  have s22 {p : Wd m} (h : S47.Short (ctxR T) 11 p) : S47.Short (ctxR T) 22 p :=
    short_mono11 (by norm_num) h
  rcases h with hA | hB3
  · rcases hA with ⟨hL, -⟩ | ⟨D₁, D₂, E₁, E₂, T2, -⟩ | ⟨p, hP, hM, hW2, hR, hW4, -, -, hwl, hpt⟩
    · exact Or.inl ⟨[], by rw [hL, List.append_nil], S47.short_nil ax (by decide)⟩
    · exact Or.inl ⟨D₁, T2.hL, s22 (side11 ax T2.triD)⟩
    · rcases hpt with ⟨D₂, D₃, t', E₁, E₂, triD, -, -, -⟩ |
        ⟨hQ1, e', D₁, D₂, D₃, E₁, E₂, triD, triE, hpe, he' | ⟨K, s, hK, hs, hsS, hsl, -⟩⟩
      · exact Or.inl ⟨p, hP, s22 (side11 ax triD)⟩
      · have se : S47.Short (ctxR T) 11 e' :=
          FinWide.sideBit_short ax (by change 1 ≤ 11; decide) le_rfl
            (Or.inr ⟨E₁, ⟨E₁, E₂, W₃, triE, Or.inl rfl⟩, he'.isInfix⟩)
        exact Or.inl ⟨p, hP, by rw [hpe]; exact se.append (side11 ax triD)⟩
      · rcases List.append_eq_append_iff.mp hK with ⟨a', hE, -⟩ | ⟨c', he', hKc⟩
        · have se : S47.Short (ctxR T) 11 e' :=
            FinWide.sideBit_short ax (by change 1 ≤ 11; decide) le_rfl
              (Or.inr ⟨E₁, ⟨E₁, E₂, W₃, triE, Or.inl rfl⟩, ⟨[], a', by rw [hE]; simp⟩⟩)
          exact Or.inl ⟨p, hP, by rw [hpe]; exact se.append (side11 ax triD)⟩
        · refine Or.inr ⟨E₁, E₂, c', D₁, D₂, D₃, s, by rw [hP, hpe, he'], triD, triE, hs,
            by rw [← hKc]; exact hsS, hsl, hW4, hR, hwl⟩
  · obtain ⟨p, D₂, D₃, t', E₁, E₂, hP, -, -, -, -, -, triD, -⟩ := hB3
    exact Or.inl ⟨p, hP, s22 (side11 ax triD)⟩

theorem lossR_of_shapeA11 (ax : (ctxR T).Axioms) {P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ : Wd m}
    (h : ShapeA (ctxR T) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄) :
    ∃ F, S = F ++ R₀ ∧ S47.Short (ctxR T) 11 F := by
  rcases h with ⟨-, -, hR, -⟩ | ⟨D₁, D₂, E₁, E₂, T2, -⟩ | ⟨p, -, -, -, hR, -⟩
  · exact ⟨[], by rw [hR, List.nil_append], S47.short_nil ax (by decide)⟩
  · exact ⟨E₂, T2.hR, FinWide.sideBit_short ax (by change 1 ≤ 11; decide) le_rfl
      (Or.inr ⟨E₂, ⟨E₁, E₂, W₃, T2.triE, Or.inr (Or.inl rfl)⟩, List.infix_refl _⟩)⟩
  · exact ⟨[], by rw [hR, List.nil_append], S47.short_nil ax (by decide)⟩

end Loss

end BurnsideOdd.CLPROT
