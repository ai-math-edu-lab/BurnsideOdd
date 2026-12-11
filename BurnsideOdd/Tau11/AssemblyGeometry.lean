import BurnsideOdd.Tau11.AssemblyGeometryData
import BurnsideOdd.Tau11.LayoutRemnant
import BurnsideOdd.R557E
import BurnsideOdd.Tau11.ReductionRankTwo
import BurnsideOdd.Tau11.CountEleven_finish
import BurnsideOdd.Tau11.SpliceEleven
import BurnsideOdd.Sp12DB
import BurnsideOdd.Sp12CB

namespace BurnsideOdd.AssemblyGeometry
open RankR RankCtx Ind Final GapMid RunCls Sp12C S71 S47h

structure Window {m n k : ℕ} (s : Final5.Stage3 m n 11 (k+1)) where
  A : Wd m
  B : Wd m
  left : Wd m
  side : Wd m
  right : Wd m
  V : Wd m
  a₀ : Wd m
  a₁ : Wd m
  G : Wd m
  L : Wd m
  R : Wd m
  kr : ℕ
  mm : ℕ
  pre : Pre s.val (tieCR s.val) (s.val.dec (k+1))
    A B left side right V a₀ a₁ G kr mm 11 L R
  choice : 12 ≤ mm ∨ Tight s.val V

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)}

abbrev Window.prefix (w : Window s) := PrefInst s.val (s.val.dec (k+1)) w.left w.side w.right
abbrev Window.prepared (w : Window s) := Prep s.val w.left w.side w.right
noncomputable abbrev Window.q (w : Window s) := q0 s.val (s.val.dec (k+1)) w.left w.side w.right w.L
abbrev Window.mark (w : Window s) := w0 w.a₀ w.a₁ w.mm
abbrev Window.passing (w : Window s) := ∃ i, Passes (ctxR s.val) (w.V.rotate i)

structure ProductCuts (w : Window s) where
  X : Wd m
  left : Wd m
  middle : Wd m
  right : Wd m
  s₀ : ℕ
  s₃ : ℕ
  pp : ℕ
  qq : ℕ
  sL : Wd m
  sR : Wd m
  win : Sp12E.ProdWinE s.val w.A w.B w.left w.side w.right w.V w.a₀ w.a₁ w.G w.L w.R
    w.kr w.mm X left middle right s₀ s₃ pp qq sL sR
  guards : Sp12AO.GuardsS2 s.val (s.val.dec (k+1)) w.left w.side w.right w.V w.L
    X left middle s₀ s₃ pp qq

theorem hasCuts (odd : n%2=1) (floor : 413≤n) (w : Window s) (h : ¬w.prefix) :
    Nonempty (ProductCuts w) := by
  have prod := ((act_iff s.val (s.val.dec (k+1)) w.left w.side w.right).1 w.pre.1.2.1).resolve_right h
  obtain ⟨X,l,M,r,b,e,p,q,L,R,win,g⟩ := Sp12AO.prodWinES2_exists s.val
    (by decide) odd (by omega) s.property.1 w.pre prod h
  exact ⟨⟨X,l,M,r,b,e,p,q,L,R,win,g⟩⟩

def GridBound (q phase v len : ℕ) : Prop :=
  let z := fun j => q + phase % v + j*v
  ∃ (K : ℕ) (cut : ℕ → ℕ), (∀ i, i < K → cut i ≤ cut (i+1)) ∧
    cut 0 = q ∧ cut K = q + 11*v ∧
    (∑ i ∈ Finset.range K, (Sp12D.inside z len 9 (cut i) (cut (i+1))).card) +
      (Sp12D.straddled z len 9 K cut).card ≤ 9

theorem noGrid {q i v len : ℕ} (pos : 0<len) (fits : len≤v) (h : GridBound q i v len) : False := by
  rcases h with ⟨K,cut,mono,h0,hK,cap⟩
  let z := fun j : ℕ => q + i%v + j*v
  have step (j : ℕ) : z (j+1) = z j + v := by simp [z, Nat.add_mul, Nat.add_assoc]
  have off := Nat.mod_lt i (by omega : 0<v)
  have lo : cut 0 ≤ z 0 := by simp [z,h0]
  have hi : z 9 + len ≤ cut K := by dsimp [z]; omega
  exact (by decide : ¬ 9 + 1 ≤ 9) ((Sp12D.tile_count step pos fits mono lo hi).trans cap)

def PrefixGeometry (m n : ℕ) : Prop :=
  ∀ k (s : Final5.Stage3 m n 11 (k+1)) (w : Window s), w.prefix → ¬w.prepared →
    GridBound w.q w.kr w.V.length w.mark.length ∨
    ∃ i, Passes (ctxR s.val) (w.V.rotate i) ∧ GridBound w.q i w.V.length w.V.length

def RankTwoCover (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 11 1) (w : Window s), ProductCuts w →
    ∃ ts : List (Wd m × Bool),
      (ts.map Prod.fst).flatten = GapMid.pw w.V 11 ∧ ts.length ≤ 14 ∧
      (ts.filter Prod.snd).length ≤ 5 ∧
      ∀ t ∈ ts, if t.2 then ∃ b ∈ (ctxR s.val).Root, FracPower b t.1 else P719a.Lr t.1

theorem rankTwoConflict {s : Final5.Stage3 m n 11 1} (floor : 413 ≤ n)
    (w : Window s) (g : ProductCuts w) (physical : RankTwoCover m n) : False := by
  obtain ⟨ts,word,len,periodic,tile⟩ := physical s w g
  have ax := (RankR.hyps s.val (by omega) (by decide) (by omega)).1
  have nr := w.pre.2.1
  have data := w.pre.2.2.1
  have pat := Loc4.patD_rotV s.val ax nr data
  have mark : GapMid.pw (w.a₀++w.a₁) 11 <:+: w.V.rotate w.kr :=
    pat.pow.trans (pat.eq ▸ (List.prefix_append _ _).isInfix)
  have vp := nr.1.length_pos
  let z := w.V[0]'vp
  let c := cyclicChanges z w.V
  have lower : 21 ≤ c := mark_changes z mark (ax.root_primitive _ data.1)
    (Low.root_len_two s.val (by omega) data.1)
  have caps (t) (ht : t ∈ ts) (x) : changes x t.1 ≤ (if t.2 then 2*c else 0)+1 := by
    have ty := tile t ht
    cases hb : t.2 <;> simp only [hb, Bool.false_eq_true, ite_false, ite_true, zero_add] at ty ⊢
    · exact unary_changes x ty
    · obtain ⟨b,hb',frac⟩ := ty
      obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp ht
      have inf : t.1 <:+: GapMid.pw w.V 11 := by
        refine ⟨(l.map Prod.fst).flatten,(r.map Prod.fst).flatten,?_⟩
        rw [← word, eq]
        simp [List.append_assoc]
      have fv : FracPower w.V t.1 := ⟨11,inf⟩
      have bound := S71b.frac_window_lt_two ax nr.1
        (fun h => nr.2.2.2 ((RankR.mem_root s.val).1 h)) data.1 mark hb' fv frac
      exact short_periodic_changes z x vp fv bound.le
  have cap := changes_cover ts c caps (w.V.getLastD z)
  rw [word, changes_laps _ (last_idem z w.V)] at cap
  change 11*c ≤ _ at cap
  have bound := Nat.mul_le_mul_right (2*c) periodic
  omega

def PassingGeometry (m n : ℕ) : Prop :=
  ∀ k (s : Final5.Stage3 m n 11 (k+1+1)) (w : Window s), ProductCuts w → w.passing →
    ∃ i, Passes (ctxR s.val) (w.V.rotate i) ∧ GridBound w.q i w.V.length w.V.length

def ProductCuts.raw {w : Window s} (g : ProductCuts w) := g.s₀ + g.sL.length

def ProductCuts.rawEnd {w : Window s} (g : ProductCuts w) := g.raw + (g.qq - g.pp)

def ActualArms (w : Window s) (g : ProductCuts w) (b : Budget) (l r : ℕ) : Prop :=
  let stop := w.q + 11*w.V.length
  let z := fun j => w.q + w.kr % w.V.length + j*w.V.length
  let la := max w.q g.raw
  let lb := min stop l
  let ra := max w.q r
  let rb := min stop g.rawEnd
  g.raw ≤ l ∧ l ≤ r ∧ r ≤ g.rawEnd ∧
    b.flanks = (if w.q < g.s₀ then 1 else 0) + (if g.s₃ < stop then 1 else 0) ∧
    b.clips = (if g.raw < w.q ∧ w.q < l then 1 else 0) +
      (if r < stop ∧ stop < g.rawEnd then 1 else 0) ∧
    b.arms = (if la < lb then 1 else 0) + (if ra < rb then 1 else 0) ∧
    ∃ o ≤ b.clips, b.marks + o = (Sp12D.inside z w.mark.length 10 la lb).card +
      (Sp12D.inside z w.mark.length 10 ra rb).card

def MarkGrid (w : Window s) := GridBound w.q w.kr w.V.length w.mark.length

theorem noMarkGrid (floor : 413≤n) (w : Window s) (h : MarkGrid w) : False := by
  have ax := (RankR.hyps s.val (by omega) (by decide) (by omega)).1
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have len := pat.t_le
  have pos := (ax.root_primitive _ pat.root).length_pos
  have fits := pat.w_le
  rw [List.length_rotate] at fits
  change 11*(w.a₀++w.a₁).length ≤ w.mark.length at len
  have hp : 0 < w.mark.length := by omega
  exact noGrid hp fits h

def UnpreparedGeometry (m n : ℕ) : Prop :=
  ∀ k (s : Final5.Stage3 m n 11 (k+1+1)) (w : Window s), Nonempty (ProductCuts w) →
    Tight s.val w.V → ¬w.passing → ¬w.prepared →
    MarkGrid w ∨ ∃ (g : ProductCuts w) (b : Budget) (l r : ℕ),
      ActualArms w g b l r ∧ b.sides ≤ 1 ∧ b.periodic = 0 ∧ b.marks ≤ 2+2*b.clips

def EqualEnd (clipped : Prop) (whole : ℕ) : Prop :=
  (clipped → whole = 2 ∨ whole = 3) ∧ (¬clipped → whole = 0)

end BurnsideOdd.AssemblyGeometry
