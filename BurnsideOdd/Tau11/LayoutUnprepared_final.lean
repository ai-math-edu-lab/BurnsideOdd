import BurnsideOdd.Tau11.LayoutUnprepared_anch_right

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLUnprep

open L510 RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X

def MissingArm11 (m n : ℕ) : Prop :=
  ∀ r (d : UWin m n r), ¬ d.c<d.q → ¬ d.ev<d.b →
    (d.qq ≤ d.l₀.length+d.mid.length → d.nl ≤ 2) ∧ (d.l₀.length ≤ d.pp → d.nr ≤ 2)

theorem missingArm11 {m n : ℕ} (odd : n%2=1) (floor : 413 ≤ n) : MissingArm11 m n := by
  classical
  intro r d kl kr
  obtain ⟨I0, I6, st1, st2, st3, st4, st5, st6, hcount, hI0, hI6, h1, h2, h3, h4, h5, h6,
    nlF, nrF, c2, c5, al, ar, le, re, two, kR, kL⟩ :=
    unprep_count11 d.T (le_refl 11) odd (by omega) (by omega : 1 ≤ r+1+1)
      d.stage.property.1 d.valid d.direct
  obtain ⟨A₁,B₁,-,-,-,ca,cb,hL,hE,hR,-⟩ := selected_suffix11 d.T floor d.valid.2.1
  have sel : d.Selected A₁ B₁ := ⟨ca,cb,hL,hE,hR⟩
  obtain ⟨tL,tR⟩ := anchThreeBound odd floor d sel
  have hω : armMarks d.T d.dec d.left d.middle d.right d.V d.a₀ d.a₁ d.L d.l₀ d.mid d.kr d.mm
      d.s₀ d.pp d.qq d.S₀ = d.nl + d.nr := rfl
  change 1 ≤ I0 → d.leftEnd at le
  change 1 ≤ I6 → d.rightEnd at re
  change d.leftEnd → d.rightEnd → False at two
  have ends : I0 + I6 ≤ 1 := by
    by_contra! big
    exact two (le (by omega)) (re (by omega))
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have D := d.patData floor
  have wp : 0 < d.w.length := by
    have := D.t_le; have := (ax.root_primitive _ D.root).length_pos; rw [ctxR_τ] at *; omega
  have pq := d.stretch.1.2.2.1
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have l0 := length_pat d.Y d.w 0
  constructor
  · intro early
    exfalso
    have c2e : WinLow.cut2 d.l₀ d.mid d.pp d.qq = d.qq := by
      unfold WinLow.cut2 WinLow.cut1; omega
    have k := kR c2e
    change 11 - 1 ≤ I0 + armMarks d.T d.dec d.left d.middle d.right d.V d.a₀ d.a₁ d.L d.l₀ d.mid
      d.kr d.mm d.s₀ d.pp d.qq d.S₀ + I6 + _ at k
    rw [hω] at k
    have nr0 : d.nr = 0 := by
      by_contra! h
      obtain ⟨t,other,after⟩ := d.right_place floor (K:=0) (by omega)
      have := other.le_far
      omega
    have := tL kl
    omega
  · intro early
    exfalso
    have c1e : WinLow.cut1 d.l₀ d.pp d.qq = d.pp := by
      unfold WinLow.cut1; omega
    have k := kL c1e
    change 11 - 1 ≤ I0 + armMarks d.T d.dec d.left d.middle d.right d.V d.a₀ d.a₁ d.L d.l₀ d.mid
      d.kr d.mm d.s₀ d.pp d.qq d.S₀ + I6 + _ at k
    rw [hω] at k
    have nl0 : d.nl = 0 := by
      by_contra! h
      obtain ⟨t,other,room⟩ := d.left_place floor (K:=0) (by omega)
      have := other.near_le
      omega
    have := tR kr
    omega

end BurnsideOdd.CLUnprep
