import BurnsideOdd.Tau11.LayoutKernel_caps

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLK7

open L510 RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X
open CLUnprep (inverse_can guard_entry_bound11 occ_segment pair_hit shared_span common_seg)
open CLPREP.Sp11 (PWin)
open CLPREP.Sp11.PWin
open CLPROT (ol orr flippedSeg left_escape right_escape)

section Tests
variable {m n r : ℕ}

theorem left_test_reader2 (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) {A tail : Wd m}
    (can : A ∈ (rankData d.T (tieCR d.T) d.dec).Can) (eq : A=d.l₀++[]++tail)
    {K : ℕ} (pair : (ol d)+1≤K)
    (inner : (ol d)+3≤K ∨ ((1<d.nr ∨ (¬ d.ev<d.b ∧ ∃ t, PWin.Placement d 0 t ∧ d.l₀.length+d.mid.length≤t)) ∧
      ¬ CLJOINT.Reader (ctxR d.T) A d.l₀)) :
    d.nl ≤ K := by
  classical
  by_contra! many
  obtain ⟨p,pl,room⟩ := d.left_place hn many
  have len := length_pat d.Y d.w K
  have pos := Nat.mul_pos (by omega : 0<K) (d.patData hn).ypos
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have lo := pl.near_le
  have en := pl.le_far
  obtain ⟨P,u,S,tr,bf,sd⟩ := d.left_guard hn (by omega : 1≤K) (ppf.trans lo) (le_min (by omega) room)
  have lz : d.l₀ <+: d.X := ⟨_,by rw [d.fw.2.2.2.2.2.1.1,List.append_assoc]⟩
  apply arm_test_reader d.T d.stage.property.1 odd hn (d.patData hn) pl.spell lz eq room en lo ppf (fe.trans qe)
    (d.raw_short hn (by omega)) d.fw.2.2.2.2.1 can tr bf sd pair
  · by_cases clip : d.c<d.q
    · by_cases mark : d.leftEnd
      · left;simp [ol,CLUnprep.outer,clip,mark]
      · right;right
        exact ⟨by simp [ol,CLUnprep.outer,clip,mark],fun c hc fc => mark (pl.left clip c hc fc)⟩
    · right;left;dsimp [near];omega
  · rcases inner with h|⟨two,noread⟩
    · exact Or.inl h
    obtain ⟨t,other,after⟩ : ∃ t, PWin.Placement d 0 t ∧ d.l₀.length+d.mid.length≤t := by
      rcases two with h|⟨_,h⟩
      · exact d.right_place hn (K:=0) (by omega)
      · exact h
    have stop := other.le_far
    right;refine ⟨by omega,?_,noread⟩
    rcases two with two|⟨anch,_⟩
    · left
      obtain ⟨t,other,after⟩ := d.right_place hn two
      have stop := other.le_far
      intro c hc fc
      apply CLPREP.Sp11.not_fraction (hyps d.T (by omega) (by decide) (by omega)).1 (d.patData hn) le_rfl hc
      rw [←other.spell]
      exact S47.frac_sub fc (seg_sub _ (by omega) stop)
    · right
      intro b v oc hb hbl hfar
      exact right_escape d hn anch (by omega) pl room other after oc hb hbl hfar

theorem placeMid (d : PWin m n r) (hn : 413≤n) (lo : d.c ≤ d.start 10)
    (hi : d.start 10 + d.w.length ≤ d.b) (fits : d.start 10 + d.w.length ≤ d.ev)
    (anch : ¬ d.ev < d.b) :
    PWin.Placement d 0 (d.pp+(d.start 10-d.c)) := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have D := d.patData hn
  have yl : d.Y.length=d.V.length := List.length_rotate ..
  have l0 := length_pat d.Y d.w 0
  have l1 := length_pat d.Y d.w 1
  rw [yl] at l1
  have sMid : d.start 10 = d.start 9 + d.V.length := by
    simp only [start]; ring
  have qBase : d.q ≤ d.start 9 := by simp only [start]; omega
  refine ⟨by dsimp [near];omega,by dsimp [far];omega,?_,?_,?_⟩
  · have sp := d.pat_spell hn (j:=10) (K:=0) (by omega)
    exact (d.align lo (by omega)).symm.trans sp
  · intro clip c hc fc
    exfalso
    have fBase : d.start 9 + (Pat d.Y d.w 1).length ≤ d.ev := by omega
    have sp := d.pat_spell hn (j:=9) (K:=1) fBase
    have cBase : d.c ≤ d.start 9 := by omega
    have m := d.mapped (i:=d.start 9) (e:=d.start 9+(Pat d.Y d.w 1).length) cBase (by omega) (by omega)
    rw [sp] at m
    apply CLPREP.Sp11.not_fraction ax D (le_refl 1) hc
    rw [m]
    apply S47.frac_sub fc (seg_sub _ ?_ ?_)
    · dsimp [near]; omega
    · omega
  · intro clip; exact absurd clip anch

end Tests

section Caps

open RankCtx RankR Ind GapMid RunCls Sp12C S71 S71d Sp12D Sp12E AssemblyGeometry CLPREP

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}

theorem kernel_protL' (odd : n%2=1) (floor : 413 ≤ n) (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    (tight : Tight s.val w.V) {A₀ W₁ W₂ W₃ W₄ : Wd m}
    (hM : g.middle.length = W₁.length + W₂.length + W₃.length + W₄.length)
    (can : A₀ ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1+1))).Can) (la : g.left <+: A₀)
    (clip : ClipL w g)
    (opp : 1 < (pwin w g tight).nr ∨
      (¬ (pwin w g tight).ev < (pwin w g tight).b ∧ (0 < (pwin w g tight).nr ∨ MMidR w g W₁ W₂ W₃ W₄)))
    (noR : ¬ CLJOINT.Reader (ctxR s.val) A₀ g.left) :
    cntL w g ≤ 3 ∧ (cntL w g = 3 → LE w) := by
  classical
  let d := pwin w g tight
  have opp' : 1 < d.nr ∨ (¬ d.ev < d.b ∧ ∃ t, PWin.Placement d 0 t ∧ d.l₀.length+d.mid.length≤t) := by
    rcases opp with h | ⟨anch, h | hMid⟩
    · exact Or.inl h
    · exact Or.inr ⟨anch, d.right_place floor (K:=0) h⟩
    · obtain ⟨h1, h2⟩ := hMid
      have wp : 0 < w.mark.length := by
        have ax := (RankR.hyps s.val (by omega) (by decide) (by omega)).1
        have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
        have len := pat.t_le
        have pos := (ax.root_primitive _ pat.root).length_pos
        change 11*(w.a₀++w.a₁).length ≤ w.mark.length at len
        omega
      simp only [c4, cutAt, Sp12E.mPos, AssemblyGeometry.ProductCuts.rawEnd, AssemblyGeometry.ProductCuts.raw] at h1 h2
      have hx : g.left.length + W₁.length + W₂.length + W₃.length + W₄.length =
          g.left.length + g.middle.length := by omega
      rw [hx] at h1
      have pq : g.pp ≤ g.qq := d.stretch.1.2.2.1
      refine Or.inr ⟨anch, _, placeMid d floor ?_ ?_ ?_ anch, ?_⟩
      · change g.s₀ + g.sL.length ≤ w.q + w.kr % w.V.length + 10*w.V.length; omega
      · change w.q + w.kr % w.V.length + 10*w.V.length + w.mark.length ≤ g.s₀ + g.sL.length + (g.qq - g.pp)
        omega
      · change w.q + w.kr % w.V.length + 10*w.V.length + w.mark.length ≤ w.q + 11*w.V.length
        omega
      · change g.left.length + g.middle.length ≤
          g.pp + (w.q + w.kr % w.V.length + 10*w.V.length - (g.s₀ + g.sL.length))
        omega
  obtain ⟨rest, hrest⟩ := la
  have test := left_test_reader2 d odd floor can (tail := rest) (by simp [← hrest]; rfl)
    (K := CLPROT.ol d + 1) le_rfl (Or.inr ⟨opp', noR⟩)
  have hnl : d.nl = (inside (fun j => w.q + w.kr % w.V.length + j*w.V.length) w.mark.length 9
      (clamp w.q (w.q+11*w.V.length) g.raw) (clamp w.q (w.q+11*w.V.length) (c0 g))).card := by
    show (inside _ _ (11 - 2) (clamp _ _ (g.s₀ + g.sL.length))
      (clamp _ _ (g.s₀ + (g.sL.length + (WinLow.cut1 g.left g.pp g.qq - g.pp))))).card = _
    rw [Sp12E.mPos_cut1]; rfl
  unfold ClipL at clip
  have dc : d.c < d.q := clip.1
  have olv : CLPROT.ol d = if LE w then 2 else 1 := by
    simp only [CLPROT.ol, CLUnprep.outer, if_pos dc]; rfl
  have le := inside_le_succ (z := fun j => w.q + w.kr % w.V.length + j*w.V.length)
    (ℓ := w.mark.length) (N := 9) (q := w.q) (e := w.q + 11*w.V.length) (c := g.raw) (l := c0 g)
  change cntL w g ≤ _ at le
  rw [← hnl] at le
  split_ifs at le with hMid
  · have full := inside_full (z := fun j => w.q + w.kr % w.V.length + j*w.V.length)
      (ℓ := w.mark.length) (N := 9) (a := clamp w.q (w.q+11*w.V.length) g.raw)
      (b := clamp w.q (w.q+11*w.V.length) (c0 g)) (fun j hj => by
        have := Nat.mul_le_mul_right w.V.length hj
        simp only [clamp]; omega)
    rw [← hnl] at full
    split_ifs at olv <;> omega
  · split_ifs at olv with hle
    · exact ⟨by omega, fun _ => hle⟩
    · exact ⟨by omega, fun h => by omega⟩

end Caps

end BurnsideOdd.CLK7
