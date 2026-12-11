import BurnsideOdd.Tau11.LayoutClip_main
import BurnsideOdd.Sp12DC

namespace BurnsideOdd.LayoutClip
open AssemblyGeometry RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls LayoutCuts LayoutOrdinary

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)} {w : AssemblyGeometry.Window s}
  {g : ProductCuts w} {A B : Wd m}

abbrev LEw (w : AssemblyGeometry.Window s) : Prop :=
  Sp12D.LeftEnd s.val (s.val.dec (k+1)) w.left w.side w.right w.V w.a₀ w.a₁ w.L w.kr w.mm

abbrev REw (w : AssemblyGeometry.Window s) : Prop :=
  Sp12D.RightEnd s.val (s.val.dec (k+1)) w.left w.side w.right w.V w.L w.kr

theorem entryL_of_noCharge (floor : 413 ≤ n) {j : ℕ} (hq : g.raw < w.q) (j2 : 2 ≤ j)
    (hz : markStart w (j-1) ≤ g.rawEnd) (hs : markStart w (j-1) ≤ w.q + 11*w.V.length)
    (charge : ¬ LEw w) : EntryL g j := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have fits := pat.w_le
  rw [List.length_rotate] at fits
  change w.mark.length ≤ w.V.length at fits
  obtain ⟨pq,qX,_,_⟩ := raw_coordinates g
  have hrE : g.rawEnd = g.raw + (g.qq - g.pp) := rfl
  have z1 : markStart w (j-1) = w.q + w.kr % w.V.length + (j-2)*w.V.length + w.V.length := by
    simp only [markStart]
    have : j - 1 = (j-2) + 1 := by omega
    rw [this, Nat.add_mul, Nat.one_mul]; omega
  intro i v o hi he
  by_contra hc
  push_neg at hc
  obtain ⟨c0, hc0, fc, _⟩ := o.root
  have sub := occ_seg o (a := g.pp + (w.q - g.raw)) (b := g.pp + (markStart w (j-1) - g.raw))
    (le_of_lt hi) (le_of_lt hc)
  have fr := S47.frac_sub fc sub
  rw [raw_word g (by omega) (by omega) (by omega)] at fr
  have e1 : rawCut g (g.pp + (w.q - g.raw)) = w.q := by simp only [rawCut]; omega
  have e2 : rawCut g (g.pp + (markStart w (j-1) - g.raw)) = markStart w (j-1) := by
    simp only [rawCut]; omega
  rw [e1, e2] at fr
  exact charge ⟨markStart w (j-1), by change w.q + w.kr % w.V.length + w.mark.length ≤ _; omega,
    hs, c0, hc0, fr⟩

theorem entryR_of_noCharge (floor : 413 ≤ n) {j : ℕ} (j3 : j ≤ 3) (hraw : g.raw ≤ markStart w j)
    (m6 : markStart w (j+6) + w.mark.length ≤ w.q + 11*w.V.length)
    (hs : w.q + 11*w.V.length < g.rawEnd) (charge : ¬ REw w) : EntryR g j := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have fits := pat.w_le
  rw [List.length_rotate] at fits
  change w.mark.length ≤ w.V.length at fits
  obtain ⟨pq,qX,_,_⟩ := raw_coordinates g
  have hrE : g.rawEnd = g.raw + (g.qq - g.pp) := rfl
  have z6 : markStart w (j+6) = markStart w (j+5) + w.V.length := by
    simp only [markStart, Nat.add_mul]; omega
  have z5 : markStart w j ≤ markStart w (j+5) := ms_mono (by omega)
  have zBase : markStart w (j+6) ≤ markStart w 9 := ms_mono (by omega)
  intro i v o hi he
  by_contra hc
  push_neg at hc
  obtain ⟨c0, hc0, fc, _⟩ := o.root
  obtain ⟨xs, hxs⟩ : ∃ x, x = g.pp + (w.q + 11*w.V.length - g.raw) := ⟨_, rfl⟩
  obtain ⟨x5, hx5⟩ : ∃ x, x = g.pp + (markStart w (j+5) - g.raw) := ⟨_, rfl⟩
  obtain ⟨x6, hx6⟩ : ∃ x, x = g.pp + (markStart w (j+6) - g.raw) := ⟨_, rfl⟩
  rw [← hxs] at hi
  rw [← hx5] at hc
  have sub := occ_seg o (a := g.X.length - xs) (b := g.X.length - (x5 + w.mark.length))
    (le_of_lt hi) (le_of_lt hc)
  have fr := S47.frac_sub fc sub
  have eI : inverseWord s g.X = winv (ctxR s.val).inv g.X := rfl
  rw [eI, LayLarge.seg_winv _ _ (by omega) (by omega),
    show g.X.length - (g.X.length - (x5 + w.mark.length)) = x5 + w.mark.length by omega,
    show g.X.length - (g.X.length - xs) = xs by omega] at fr
  have fr2 := fracPower_winv (ctxR s.val).inv fr
  rw [winv_winv ax.inv_inv] at fr2
  have fr3 := S47.frac_sub fr2 (S71d.seg_sub g.X (show x5 + w.mark.length ≤ x6 by omega) le_rfl)
  rw [raw_word g (by omega) (by omega) (by omega)] at fr3
  have e1 : rawCut g x6 = markStart w (j+6) := by simp only [rawCut]; omega
  have e2 : rawCut g xs = w.q + 11*w.V.length := by simp only [rawCut]; omega
  rw [e1, e2] at fr3
  exact charge ⟨markStart w (j+6), by change markStart w (j+6) ≤ markStart w 9; exact zBase,
    _, ax.root_inv _ hc0, fr3⟩

theorem right_six {c : LayoutCuts.Seam g A B} {j : ℕ} (pa : PosAt c j)
    (cnt : 2 ≤ (Sp12D.inside (markStart w) w.mark.length 10 (rawCut g c.e)
      (min (w.q+11*w.V.length) g.rawEnd)).card) :
    markStart w (j+6) + w.mark.length ≤ w.q+11*w.V.length := by
  obtain ⟨_,_,_,_,_,_,_,_,_,sp4⟩ := pa
  by_contra h6
  have sub : Sp12D.inside (markStart w) w.mark.length 10 (rawCut g c.e)
      (min (w.q+11*w.V.length) g.rawEnd) ⊆ {j+5} := by
    intro i hi
    simp only [Sp12D.inside, Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨_, h1, h2⟩ := hi
    have := min_le_left (w.q+11*w.V.length) g.rawEnd
    have hji : j + 5 ≤ i := by
      by_contra hij
      have := ms_mono (w := w) (show i ≤ j+4 by omega)
      omega
    have hi6 : i < j + 6 := by
      by_contra hij
      have := ms_mono (w := w) (show j+6 ≤ i by omega)
      omega
    simp only [Finset.mem_singleton]
    omega
  have := Finset.card_le_card sub
  simp only [Finset.card_singleton] at this
  omega

theorem right_j3 {c : LayoutCuts.Seam g A B} {j : ℕ} (pa : PosAt c j)
    (cnt : 2 ≤ (Sp12D.inside (markStart w) w.mark.length 10 (rawCut g c.e)
      (min (w.q+11*w.V.length) g.rawEnd)).card)
    (noMid : ¬ (rawCut g c.e ≤ markStart w 10 ∧
      markStart w 10 + w.mark.length ≤ min (w.q+11*w.V.length) g.rawEnd)) : j ≤ 3 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,sp4⟩ := pa
  by_contra hj
  have sub : Sp12D.inside (markStart w) w.mark.length 10 (rawCut g c.e)
      (min (w.q+11*w.V.length) g.rawEnd) ⊆ {9} := by
    intro i hi
    simp only [Sp12D.inside, Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hiMid, h1, h2⟩ := hi
    have hji : j + 5 ≤ i := by
      by_contra hij
      have := ms_mono (w := w) (show i ≤ j+4 by omega)
      omega
    have : i ≠ 10 := by
      rintro rfl
      exact noMid ⟨h1, h2⟩
    simp only [Finset.mem_singleton]
    omega
  have := Finset.card_le_card sub
  simp only [Finset.card_singleton] at this
  omega

theorem clipL0 (odd : n%2=1) (floor : 413 ≤ n) (tight : Tight s.val w.V)
    (c : LayoutCuts.Seam g A B) (pl : Placed c) {j : ℕ} (pa : PosAt c j)
    (hend : markStart w (j+4) + w.mark.length ≤ g.rawEnd)
    (f : FactorTurn s A c.P c.x c.b) {P u S D : Wd m}
    (on : Turned s.val (tieCR s.val) g.X P u S) (len : P.length+u.length+D.length = g.pp)
    (flank : ¬ w.q < g.s₀)
    (charge : (Sp12D.inside (markStart w) w.mark.length 10 (max g.raw w.q)
      (rawCut g c.l)).card = 2 → ¬ LEw w) :
    ClipRest s g.X f.W (commonL c) P := by
  have cl : g.raw < w.q ∧ w.q < rawCut g c.l := pl.1.resolve_left flank
  refine clipL odd floor tight c pl pa hend f on len flank (fun h => ?_)
  obtain ⟨j2, c2⟩ := left_open_two c pl pa flank h
  have pa' := pa
  obtain ⟨lo,hi,start,stop,sp0,_⟩ := pa'
  obtain ⟨ld,dp,pe,_⟩ := c.recut_lengths
  obtain ⟨pq,qX,_,_⟩ := raw_coordinates g
  have hrE : g.rawEnd = g.raw + (g.qq - g.pp) := rfl
  have mj : markStart w (j-1) ≤ markStart w j := ms_mono (by omega)
  have m4 : markStart w j ≤ markStart w (j+4) := ms_mono (by omega)
  simp only [rawCut] at sp0
  exact entryL_of_noCharge floor cl.1 (by omega) (by omega) (by omega) (charge c2)

theorem clipR0 (odd : n%2=1) (floor : 413 ≤ n) (tight : Tight s.val w.V)
    (c : LayoutCuts.Seam g A B) (pl : Placed c) {j : ℕ} (pa : PosAt c j)
    (hraw : g.raw ≤ markStart w j)
    (f : FactorTurn s (inverseWord s B) (inverseWord s c.S) (inverseWord s c.y) c.reflectedRoot)
    {P u S : Wd m} (on : Turned s.val (tieCR s.val) g.X P u S) (hqq : g.qq ≤ P.length)
    (flank : ¬ g.s₃ < w.q + 11*w.V.length)
    (charge : (Sp12D.inside (markStart w) w.mark.length 10 (rawCut g c.e)
      (min (w.q+11*w.V.length) g.rawEnd)).card = 2 →
      ¬ REw w ∧ ¬ (rawCut g c.e ≤ markStart w 10 ∧
        markStart w 10 + w.mark.length ≤ min (w.q+11*w.V.length) g.rawEnd)) :
    ClipRest s (inverseWord s g.X) f.W (commonR c) (inverseWord s S) := by
  have cr : rawCut g c.e < w.q + 11*w.V.length ∧ w.q + 11*w.V.length < g.rawEnd :=
    pl.2.1.resolve_left flank
  refine clipR odd floor tight c pl pa hraw f on hqq flank (fun h7 => ?_)
  have c2 := right_open_two c pl pa flank h7
  obtain ⟨nr, nMid⟩ := charge c2
  exact entryR_of_noCharge floor (right_j3 pa (by omega) nMid) hraw (right_six pa (by omega)) cr.2 nr

end BurnsideOdd.LayoutClip
