import BurnsideOdd.Tau10.EqualityRows_losses
import BurnsideOdd.Tau10.EqualityRows_guards

namespace BurnsideOdd.TenRows.EqualityRows

open Classical WindowBranches RankR Ind S71 S71b S71c S71d GapMid Sp12E RunCls

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def rawPos (a : Layout w) (t : ℕ) := a.cuts.pp + (t-a.cuts.raw)

theorem raw_read (a : Layout w) {b e : ℕ} (lo : a.cuts.raw≤b) (ord : b≤e) (hi : e≤a.cuts.rawEnd) :
    seg a.cuts.X (rawPos a b) (rawPos a e) = seg (output w) b e := by
  have st := a.cuts.win.1.2.2.2.1.2.1.1
  have pq := st.2.2.1
  unfold ProductCuts.rawEnd at hi
  have h := MiddlePhase.transport st (a:=rawPos a b) (b:=rawPos a e) (by unfold rawPos;omega)
    (by unfold rawPos;omega) (by unfold rawPos;omega)
  change seg (output w) (a.cuts.raw+(rawPos a b-a.cuts.pp))
    (a.cuts.raw+(rawPos a e-a.cuts.pp))=_ at h
  have id (t : ℕ) (lt : a.cuts.raw≤t) : a.cuts.raw+(rawPos a t-a.cuts.pp)=t := by unfold rawPos;omega
  rwa [id b lo,id e (lo.trans ord),eq_comm] at h

theorem clipped_stream {p} (r : RealizedRow w p) (floor : 377≤n) {b e : ℕ}
    (lo : r.a.cuts.raw≤b) (ord : b≤e) (hi : e≤r.a.cuts.rawEnd) (bl : w.q≤b) (en : e≤stop w) :
    S47.Short (ctxR s.val) 12 (seg r.a.cuts.X (rawPos r.a b) (rawPos r.a e)) := by
  rw [raw_read _ lo ord hi]
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have window := (WindowStream.pre_window s.val w.pre).1
  change seg (output w) w.q (stop w) = GapMid.pw w.V 10 at window
  have sub := seg_sub (output w) bl en
  rw [window] at sub
  intro c hc z hz fz
  have pow : FracPower w.V z := ⟨10,hz.trans sub⟩
  by_contra! large
  exact not_tight_of_frac s.val ax w.pre.2.1.1 (fun v => w.pre.2.1.2.2.2 ((mem_root _).1 v))
    0 hc (by simpa using pow) fz large r.hypotheses.1

theorem housed_nonfraction (a : Layout w) (floor : 377≤n) {I : Span}
    (many : 1<(I.marks w).card) (lo : a.cuts.raw≤I.lo) (hi : I.hi≤a.cuts.rawEnd) :
    ¬ (ctxR s.val).IsFrac (seg a.cuts.X (rawPos a I.lo) (rawPos a I.hi)) := by
  let f := (I.marks w).orderEmbOfCardLe (k:=2) many
  have mem (i : Fin 2) : f i ∈ I.marks w := Finset.orderEmbOfCardLe_mem _ _ _
  obtain ⟨_,l,_⟩ := Finset.mem_filter.mp (mem 0)
  obtain ⟨g,_,t⟩ := Finset.mem_filter.mp (mem 1)
  change I.lo ≤ start w (f 0) at l
  change start w (f 1)+w.mark.length ≤ I.hi at t
  have inc : f 0 < f 1 := f.strictMono (by decide)
  have ord := marks_order (w:=w) inc
  have e1 := Nat.mul_le_mul_right w.V.length (show f 0+1 ≤ f 1 by omega)
  have z : start w (f 0+1)+w.mark.length ≤ start w (f 1)+w.mark.length := by unfold start;omega
  have read := pattern_read (w:=w) (f 0) 1 (z.trans (Finset.mem_filter.mp g).2)
  have sub := seg_sub (output w) l (z.trans t)
  rw [read] at sub
  rw [raw_read a lo (by omega) hi]
  intro ⟨c,hc,fc⟩
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have D := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have h := frac_window_lt ax D.prim D.notRoot D.root (k:=0) (by simpa using D.powY)
    hc (D.frac 1) (S47.frac_sub fc sub)
  rw [length_pat,Nat.one_mul] at h
  have := D.t_le
  omega

theorem inner_witness {p} (r : RealizedRow w p) (one : r.b.arms=1) (clips : r.b.clips=1) (four : r.b.marks=4) :
    ∃ d, r.a.clipped d ∧ ¬r.a.clipped (!d) ∧ 1<((r.a.arm d).marks w).card ∧
      r.a.entry d true (r.trims.inner d) := by
  have c := r.counts
  simp only [Budget.tuple,Prod.mk.injEq] at c
  have dead (d : Bool) (off : ¬(r.a.arm d).lo < (r.a.arm d).hi) : net r.trims d=0 := by
    have emp : ((r.a.arm d).marks w)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have b := (Finset.mem_filter.mp hi).2
      change (r.a.arm d).lo ≤ start w i ∧ start w i+w.mark.length ≤ (r.a.arm d).hi at b
      have := mark_positive (w:=w);omega
    simp [net,emp]
  have b := c.2.2.1
  have count := c.2.2.2.2.2
  have make (d : Bool) (big : net r.trims d=4) : r.a.clipped d ∧
       1<((r.a.arm d).marks w).card ∧ r.a.entry d true (r.trims.inner d) := by
    have clip : r.a.clipped d := by
      by_contra no
      have := r.armCap d
      simp [no,big] at this
    have inner : r.trims.inner d ≠ 0 := fun eq => by have := r.noInner d clip eq;omega
    exact ⟨clip,by unfold net at big;omega,((r.trims.maxInner d clip).1).resolve_left inner⟩
  have other (d : Bool) (cl : r.a.clipped d) : ¬r.a.clipped (!d) := by
    intro both
    have cc := c.2.1
    cases d <;> simp_all [bit]
  by_cases ll : (r.a.arm false).lo < (r.a.arm false).hi
  · have rr : ¬(r.a.arm true).lo < (r.a.arm true).hi := by
      intro yes
      simp [Span.live,bit,ll,yes,one] at b
    obtain ⟨cl,m,h⟩ := make false (by have := dead true rr;omega)
    exact ⟨false,cl,other false cl,m,h⟩
  · obtain ⟨cl,m,h⟩ := make true (by have := dead false ll;omega)
    exact ⟨true,cl,other true cl,m,h⟩

end

end BurnsideOdd.TenRows.EqualityRows
