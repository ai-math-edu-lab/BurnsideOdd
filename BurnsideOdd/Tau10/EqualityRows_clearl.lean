import BurnsideOdd.Tau10.EqualityRows_clear
import BurnsideOdd.Tau10.EqualityRows_rightend

namespace BurnsideOdd.TenRows.EqualityRows

open WindowBranches RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {A B : Wd m}

def EntryL (g : ProductCuts w) (j : ℕ) : Prop :=
  ∀ i v, OccAt (ctxR s.val) 53 g.X i v → i < g.pp + (w.q - g.raw) →
    i + v.length < g.pp + (w.q - g.raw) + 2*w.V.length →
    i + v.length ≤ g.pp + (start w (j-1) - g.raw)

theorem entryL_of_three {j : ℕ} (hq : g.raw ≤ w.q) (h3 : 3 ≤ j) : EntryL g j := by
  intro i v _ _ he
  have e : start w (j-1) = start w (j-3) + 2*w.V.length := by
    simp only [start]
    have : j - 1 = (j-3) + 2 := by omega
    rw [this, Nat.add_mul]
    omega
  have : w.q ≤ start w (j-3) := by simp only [start]; omega
  omega

set_option maxHeartbeats 1000000 in
theorem left_clip (odd : n%2=1) (floor : 377 ≤ n) (tight : Tight s.val w.V)
    (c : Ordinary g A B) (pos : c.Positioned) {j : ℕ} (pa : PosAt c j)
    (hend : start w (j+4) + w.mark.length ≤ g.rawEnd)
    (cl : g.raw < w.q ∧ w.q < rawCut g c.l) (j1 : 1 ≤ j)
    (f : FactorTurn s A c.P c.x c.b) {P u S D : Wd m}
    (on : Turned s.val (tieCR s.val) g.X P u S) (len : P.length+u.length+D.length = g.pp)
    (entry : EntryL g j) :
    ClipRest s g.X f.W (commonL c) P := by
  obtain ⟨lo,hi,beginWin,endWin,sp0,sp1,dz2,s2,sp3,sp4⟩ := pa
  obtain ⟨t, rfl⟩ : ∃ t, j = t+1 := ⟨j-1, by omega⟩
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have fits := pat.w_le
  rw [List.length_rotate] at fits
  change w.mark.length ≤ w.V.length at fits
  obtain ⟨ld,dp,pe,_⟩ := c.recut_lengths
  obtain ⟨pq,qX,_,_⟩ := raw_coordinates g
  have hrE : g.rawEnd = g.raw + (g.qq - g.pp) := rfl
  have z1 : start w (t+1) = start w t + w.V.length := by
    simp only [start, Nat.add_mul, Nat.one_mul]; omega
  have z3 : start w (t+1+2) = start w t + 3*w.V.length := by
    simp only [start, Nat.add_mul]; omega
  have z2' : start w (t+2) = start w t + 2*w.V.length := by
    simp only [start, Nat.add_mul]; omega
  have z3' : start w (t+3) = start w t + 3*w.V.length := by
    simp only [start, Nat.add_mul]; omega
  have z4' : start w (t+4) = start w t + 4*w.V.length := by
    simp only [start, Nat.add_mul]; omega
  have z5 : start w (t+1+4) = start w t + 5*w.V.length := by
    simp only [start, Nat.add_mul]; omega
  have zq : w.q ≤ start w t := by simp only [start]; omega
  have tsub : t + 1 - 1 = t := by omega
  unfold EntryL at entry
  rw [tsub] at entry
  simp only [rawCut] at s2 cl
  obtain ⟨U,F,d,hpre,sep,hd,ppU,hU,_,hZ⟩ := left_separators c floor (j := t) lo hi
    (by omega) (by simp only [rawCut]; omega) (by omega)
  refine ⟨U, F, d, hpre, sep, hd, ?_, ?_⟩
  · have hP : P.length ≤ g.pp := by omega
    simp only [List.length_append]
    omega
  have hp : c.p = c.armL.length + c.sideL.length + c.center.length := rfl
  have hcl0 : (commonL c).length = c.armL.length + c.sideL.length + c.center.length := by
    simp only [commonL, List.length_append]
  have hcl : (commonL c).length = c.p := by rw [hcl0, hp]
  obtain ⟨r, hW⟩ := left_common c odd floor tight pos f
  letI := fbOrd m
  have core := clip_core (C := ctxR s.val) (θ := 53) (by decide) (commonL_X c) hW
    (Q := g.pp + (w.q - g.raw)) (E := g.pp + (start w (t+1+4) - g.raw) + w.mark.length)
    (E' := g.pp + (start w (t+3) - g.raw) + w.mark.length) (v := w.V.length) (U := U)
    (Z := U ++ F ++ GapMid.pw d 10)
    (by rw [hcl]; omega) (by omega) (by omega) (by omega)
    (fun a b h1 h2 h3 => (stream_facts floor tight (by omega) h2 (by omega)
      (by simp only [rawCut]; omega) (by simp only [rawCut]; omega)).1)
    (fun a b h1 h2 h3 => (stream_facts floor tight (by omega) (by omega) (by omega)
      (by simp only [rawCut]; omega) (by simp only [rawCut]; omega)).2 (by omega))
    (fun i v o h1 h2 => by rw [hU]; exact entry i v o h1 h2)
  exact core

end BurnsideOdd.TenRows.EqualityRows
