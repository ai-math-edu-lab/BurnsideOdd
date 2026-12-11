import BurnsideOdd.Tau11.LayoutUnprepared_kernel_right

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLUnprep

open L510 RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X

theorem exclusion11 {m n : ℕ} (odd : n%2=1) (floor : 413 ≤ n) {r : ℕ} (d : UWin m n r) : False := by
  have miss : MissingArm11 m n := missingArm11 odd floor
  classical
  obtain ⟨I0, I6, st1, st2, st3, st4, st5, st6, hcount, hI0, hI6, h1, h2, h3, h4, h5, h6,
    nlF, nrF, c2, c5, al, ar, le, re, two, -, -⟩ :=
    unprep_count11 d.T (le_refl 11) odd (by omega) (by omega : 1 ≤ r+1+1)
      d.stage.property.1 d.valid d.direct
  obtain ⟨A₁,B₁,D,F,tail,ca,cb,hL,hE,hR,hD,hF,ht,-,-,-,-,save⟩ :=
    selected_suffix11 d.T floor d.valid.2.1
  have sel : d.Selected A₁ B₁ := ⟨ca,cb,hL,hE,hR⟩
  subst hD hF ht
  change ¬ d.readL A₁ B₁ ∨ ¬ d.readR A₁ B₁ at save
  have hω : armMarks d.T d.dec d.left d.middle d.right d.V d.a₀ d.a₁ d.L d.l₀ d.mid d.kr d.mm
      d.s₀ d.pp d.qq d.S₀ = d.nl + d.nr := rfl
  change 11 - 1 ≤ I0 + armMarks d.T d.dec d.left d.middle d.right d.V d.a₀ d.a₁ d.L d.l₀ d.mid
      d.kr d.mm d.s₀ d.pp d.qq d.S₀ + I6 + (st1 + st2 + st3 + st4 + st5 + st6) at hcount
  rw [hω] at hcount
  change ¬ d.q < d.s₀ → I0 = 0 ∧ st1 = 0 at nlF
  change ¬ d.s₃ < d.ev → I6 = 0 ∧ st6 = 0 at nrF
  change d.c ≤ d.q → st2 = 0 at c2
  change d.ev ≤ d.b → st5 = 0 at c5
  change d.q < d.s₀ → d.q ≤ d.c at al
  change d.s₃ < d.ev → d.b ≤ d.ev at ar
  change 1 ≤ I0 → d.leftEnd at le
  change 1 ≤ I6 → d.rightEnd at re
  change d.leftEnd → d.rightEnd → False at two
  have hn := floor
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have D := d.patData hn
  have wp : 0 < d.w.length := by
    have := D.t_le; have := (ax.root_primitive _ D.root).length_pos; rw [ctxR_τ] at *; omega
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  obtain ⟨tL,tR⟩ := anchThreeBound odd floor d sel
  obtain ⟨fL,fR⟩ := farSave11 odd floor r d A₁ B₁ sel
  obtain ⟨cL,cR,sL,sR⟩ := clipNorm11 odd floor r d A₁ B₁ sel
  have reachR : 1 ≤ d.nr → d.l₀.length+d.mid.length < d.qq := by
    intro h
    obtain ⟨t,other,after⟩ := d.right_place hn (K:=0) h
    have := other.le_far; have := length_pat d.Y d.w 0
    omega
  have reachL : 1 ≤ d.nl → d.pp < d.l₀.length := by
    intro h
    obtain ⟨t,other,room⟩ := d.left_place hn (K:=0) h
    have := other.near_le; have := length_pat d.Y d.w 0
    omega
  have readL : ¬ d.c<d.q → 1 ≤ d.nl → 1 ≤ d.nr → d.readL A₁ B₁ := fun kl p q =>
    d.anch_one_left odd hn sel kl p q
  have readR : ¬ d.ev<d.b → 1 ≤ d.nr → 1 ≤ d.nl → d.readR A₁ B₁ := fun kr p q =>
    d.anch_one_right odd hn sel kr p q
  have ends : I0 + I6 ≤ 1 := by
    by_contra! big
    exact two (le (by omega)) (re (by omega))
  by_cases kl : d.c<d.q <;> by_cases kr : d.ev<d.b
  ·
    obtain ⟨e1,e1'⟩ := nlF (fun h => by have := al h; omega)
    obtain ⟨e6,e6'⟩ := nrF (fun h => by have := ar h; omega)
    have e2 := c2 kl.le
    have e5 := c5 kr.le
    have nlc := cL kl
    have nrc := cR kr
    have sum : d.ol + d.orr ≤ 3 := by
      rcases ol_cases d kl with ⟨o1,g1⟩|⟨o1,g1⟩ <;> rcases orr_cases d kr with ⟨o2,g2⟩|⟨o2,g2⟩
      · omega
      · omega
      · omega
      · exact (two g1 g2).elim
    have lo : 1 ≤ d.ol ∧ d.ol ≤ 2 := by rcases ol_cases d kl with ⟨o1,_⟩|⟨o1,_⟩ <;> omega
    have ro : 1 ≤ d.orr ∧ d.orr ≤ 2 := by rcases orr_cases d kr with ⟨o2,_⟩|⟨o2,_⟩ <;> omega
    by_cases bl : 2 ≤ d.nl
    · by_cases br : 2 ≤ d.nr
      · rcases save with h|h
        · have := sL kl br h; omega
        · have := sR kr bl h; omega
      · omega
    · omega
  ·
    obtain ⟨e1,e1'⟩ := nlF (fun h => by have := al h; omega)
    have e2 := c2 kl.le
    have nlc := cL kl
    have nrc := tR kr
    have big : 2 ≤ d.nl := by
      by_contra! small
      omega
    have blk : d.BlockL := Or.inr ⟨kl, big⟩
    have three : d.nr ≤ 2 := by
      by_contra! h
      exact d.anch_three_right odd hn sel kr (by omega) blk
    have i6 : d.leftEnd → I6 = 0 := fun g => by
      by_contra! h; exact two g (re (by omega))
    have sv : 1 ≤ d.nr → d.nl ≤ d.ol + 1 := by
      intro p
      have nL : ¬ d.readL A₁ B₁ := by
        rcases save with h|h
        · exact h
        · exact absurd (readR kr p (by omega)) h
      by_cases one : d.nr = 1
      · exact fR kr one kl nL
      · exact sL kl (by omega) nL
    rcases ol_cases d kl with ⟨ov,g1⟩|⟨ov,g1⟩
    · by_cases z : d.nr = 0
      · omega
      · have := sv (by omega); omega
    · have := i6 g1
      by_cases z : d.nr = 0
      · omega
      · have := sv (by omega); omega
  ·
    obtain ⟨e6,e6'⟩ := nrF (fun h => by have := ar h; omega)
    have e5 := c5 kr.le
    have nrc := cR kr
    have nlc := tL kl
    have big : 2 ≤ d.nr := by
      by_contra! small
      omega
    have blk : d.BlockR := Or.inr ⟨kr, big⟩
    have three : d.nl ≤ 2 := by
      by_contra! h
      exact d.anch_three_left odd hn sel kl (by omega) blk
    have i0 : d.rightEnd → I0 = 0 := fun g => by
      by_contra! h; exact two (le (by omega)) g
    have sv : 1 ≤ d.nl → d.nr ≤ d.orr + 1 := by
      intro p
      have nR : ¬ d.readR A₁ B₁ := by
        rcases save with h|h
        · exact absurd (readL kl p (by omega)) h
        · exact h
      by_cases one : d.nl = 1
      · exact fL kl one kr nR
      · exact sR kr (by omega) nR
    rcases orr_cases d kr with ⟨ov,g2⟩|⟨ov,g2⟩
    · by_cases z : d.nl = 0
      · omega
      · have := sv (by omega); omega
    · have := i0 g2
      by_cases z : d.nl = 0
      · omega
      · have := sv (by omega); omega
  ·
    have zero : d.nl = 0 ∨ d.nr = 0 := by
      by_contra! both
      rcases save with h|h
      · exact h (readL kl (by omega) (by omega))
      · exact h (readR kr (by omega) (by omega))
    have capL : d.nl ≤ 2 := by
      by_contra! big
      by_cases bey : d.l₀.length+d.mid.length < d.qq
      · exact d.anch_three_left odd hn sel kl (by omega) (Or.inl ⟨kr, bey⟩)
      · have := (miss r d kl kr).1 (by omega); omega
    have capR : d.nr ≤ 2 := by
      by_contra! big
      by_cases bey : d.pp < d.l₀.length
      · exact d.anch_three_right odd hn sel kr (by omega) (Or.inl ⟨kl, bey⟩)
      · have := (miss r d kl kr).2 (by omega); omega
    omega

theorem unpreparedGeometry11 {m n : ℕ} (odd : n%2=1) (floor : 413 ≤ n) :
    AssemblyGeometry.UnpreparedGeometry m n := by
  intro k s w cuts tight pass prep
  obtain ⟨g⟩ := cuts
  exact (exclusion11 odd floor
    (⟨s, w.A, w.B, w.left, w.side, w.right, w.V, w.a₀, w.a₁, w.G, w.L, w.R, g.X, g.left,
      g.middle, g.right, g.sL, g.sR, w.kr, w.mm, g.s₀, g.s₃, g.pp, g.qq, g.win.1, tight, prep,
      g.guards⟩ : UWin m n k)).elim

end BurnsideOdd.CLUnprep
