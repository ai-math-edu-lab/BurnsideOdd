import BurnsideOdd.Sp12QSeam

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12Q

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Loc4 Sp12X Sp12E Sp12U Sp12P

theorem arms_arith {m : ℕ} {q e s₀ sl pp qq : ℕ} {L₀ M : Wd m} (pq : pp ≤ qq)
    (v1 : clamp q e (s₀ + sl) < clamp q e (s₀ + (sl + (WinLow.cut1 L₀ pp qq - pp))))
    (v2 : clamp q e (s₀ + sl + (WinLow.cut2 L₀ M pp qq - pp)) < clamp q e (s₀ + sl + (qq - pp))) :
    pp + (max q (s₀ + sl) - (s₀ + sl)) < L₀.length ∧
      L₀.length + M.length ≤ pp + (min e (s₀ + sl + (qq - pp)) - (s₀ + sl)) := by
  unfold clamp WinLow.cut2 WinLow.cut1 at *
  omega

theorem mid_in_raw {m n r : ℕ} (d : Sp12P.Window m n r)
    (vis : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀) :
    d.near < d.l₀.length ∧ d.l₀.length + d.mid.length ≤ d.far :=
  arms_arith d.stretch.1.2.2.1 vis.1 vis.2

theorem seam_long {m n r : ℕ} (d : Sp12P.Window m n r) (hn : 449 ≤ n)
    {P w S a v A₀ B₀ x t y u Y Q : Wd m}
    (seam : SeamEW d.T d.left d.middle d.right d.X d.l₀ d.mid d.r₀ A₀ B₀ P x t w S y u a v Y Q)
    (vis : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀) :
    n * a.length < w.length + 38 * a.length ∧ n * a.length < 2 * x.length + 246 * a.length ∧
      n * a.length < 2 * y.length + 246 * a.length := by
  have ax : (ctxR d.T).Axioms := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨-, -, -, -, -, -, -, eZ, -, -, -, -, -, ha, hfw, -, hw, hQ, -, lx, ly, -, hsh, -⟩ := seam
  have hal := (ax.root_primitive a ha).length_pos
  obtain ⟨h1, h2⟩ := mid_in_raw d vis
  have sh := d.raw_short hn (by omega)
  have sm := GapMid.seg_eq eZ
  have inRaw : d.mid <:+: seg d.X d.near d.far := by
    rw [← sm]; exact seg_sub d.X h1.le h2
  have hw38 : n * a.length < w.length + 38 * a.length := by
    rcases hsh with ⟨D₁, D₃, v', E₃, b, hM, -, -, -, -, hb, fb, hbl, hlo⟩ | ⟨p, -, -, hlo⟩ |
        ⟨E₁, x₁, D₁, t₁, t₂, ρ, -, -, -, -, -, -, -, -, hlo⟩
    · have vin : v' <:+: seg d.X d.near d.far :=
        (show v' <:+: d.mid from ⟨D₃, E₃, hM.symm⟩).trans inRaw
      have := sh b hb v' vin fb
      rw [hbl] at this
      change n * a.length < w.length + v'.length + 2 * 12 * a.length at hlo
      omega
    · change n * a.length < w.length + 2 * 12 * a.length at hlo
      omega
    · change n * a.length < w.length + 2 * 12 * a.length at hlo
      omega
  have fQ : FracPower a Q := S47.frac_sub hfw ⟨x, y, hw.symm⟩
  have hQl : Q.length < 4 * 12 * a.length := hQ a ha Q (List.infix_refl _) fQ
  have hwl : w.length = x.length + Q.length + y.length := by
    rw [hw, List.length_append, List.length_append]
  have qw : ((n * a.length : ℕ) : ℚ) < (w.length : ℚ) + 38 * a.length := by exact_mod_cast hw38
  have qQ : (Q.length : ℚ) < 48 * a.length := by exact_mod_cast (by omega : Q.length < 48 * a.length)
  have qwl : (w.length : ℚ) = x.length + Q.length + y.length := by exact_mod_cast hwl
  push_cast at lx ly qw
  refine ⟨hw38, ?_, ?_⟩
  · by_contra h
    push Not at h
    have h' : ((2 * x.length + 246 * a.length : ℕ) : ℚ) ≤ ((n * a.length : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at h'
    nlinarith
  · by_contra h
    push Not at h
    have h' : ((2 * y.length + 246 * a.length : ℕ) : ℚ) ≤ ((n * a.length : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at h'
    nlinarith

theorem seam_longUpper {m n r : ℕ} (d : Sp12P.Window m n r) (hn : 449 ≤ n)
    {P w S a v A₀ B₀ x t y u Y Q : Wd m}
    (seam : SeamEW d.T d.left d.middle d.right d.X d.l₀ d.mid d.r₀ A₀ B₀ P x t w S y u a v Y Q)
    (vis : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀) :
    13 * a.length ≤ x.length ∧ 13 * a.length ≤ y.length := by
  obtain ⟨-, hx, hy⟩ := seam_long d hn seam vis
  have := Nat.mul_le_mul_right a.length hn
  constructor <;> omega

end BurnsideOdd.Sp12Q
