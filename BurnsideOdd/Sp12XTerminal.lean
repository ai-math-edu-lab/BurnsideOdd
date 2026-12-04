import BurnsideOdd.Sp12XCover

namespace BurnsideOdd.Sp12X

open RankCtx RankR Ind S71d GapMid Sp12C RunCls

variable {m n : ℕ} (T : TowerFull m n 12 0 (1 : ℕ∞))

structure RankPlacement (A' E B' V : Wd m) (q : ℕ) where
  X : Wd m
  L : Wd m
  d : Wd m
  f : Wd m
  e : Wd m
  R : Wd m
  s : ℕ
  t : ℕ
  pp : ℕ
  qq : ℕ
  D₀ : Wd m
  D₁ : Wd m
  scan : X ∈ S47.SCan (ctxR T) ((n:ℚ)-137)
  old : X = L ++ (d++f++e) ++ R
  inLeft : L <+: A'
  inRight : R <:+ B'
  canon : Cw T (T.dec 1) A' E B' = canRw T (tieCR T) X
  leftRun : P719a.Lr d
  poor : GapMid2.Poor T f
  rightRun : P719a.Lr e
  cut : RunCutAt T (tieCR T) X L (d++f++e) (Cw T (T.dec 1) A' E B') q (q+12*V.length)
    s t pp qq D₀ D₁

variable {T} {A' E B' V : Wd m} {q : ℕ}

namespace RankPlacement

noncomputable section

variable (g : RankPlacement T A' E B' V q)

def leftText := leftWing (Cw T (T.dec 1) A' E B') g.D₀ g.L q g.s g.pp g.qq
def midText := midSlice g.L (g.d++g.f++g.e) g.pp g.qq
def rightText := rightWing (Cw T (T.dec 1) A' E B') g.D₁ g.L (g.d++g.f++g.e) g.R
  (q+12*V.length) g.t g.pp g.qq
def fromCut := q-min q g.s
def toCut := q+12*V.length-min q g.s
def leftPart := seg g.leftText g.fromCut g.toCut
def seamPart := seg g.midText (g.fromCut-g.leftText.length) (g.toCut-g.leftText.length)
def rightPart := seg g.rightText (g.fromCut-(g.leftText.length+g.midText.length))
  (g.toCut-(g.leftText.length+g.midText.length))

theorem spell (win : seg (Cw T (T.dec 1) A' E B') q (q+12*V.length) = GapMid.pw V 12)
    (len : q+12*V.length ≤ (Cw T (T.dec 1) A' E B').length) :
    GapMid.pw V 12 = g.leftPart ++ g.seamPart ++ g.rightPart := by
  obtain ⟨st,tl,_,_,pq,_,eq,_⟩ := g.cut
  have w := window_eq win (by omega) len st tl pq eq g.old
  change GapMid.pw V 12 = seg (g.leftText++g.midText++g.rightText) g.fromCut g.toCut at w
  have le : g.fromCut ≤ g.toCut := by unfold fromCut toCut; omega
  rwa [seg_concat _ _ le,seg_concat _ _ le,List.length_append] at w

theorem seamCover (root : ∃ c, c ∈ (ctxR T).Root) : Cover (ctxR T) g.seamPart 1 3 :=
  middle_cover root rfl g.leftRun g.poor g.rightRun ((seg_infix ..).trans (seg_infix ..))

end

end RankPlacement

theorem rankTwo_placement (s : Final5.Stage3 m n 12 1) (odd : n%2=1) (hn : 449 ≤ n)
    {A B A' E B' V a₀ a₁ G pre suf : Wd m} {kr mm}
    (h : Pre s.val (tieCR s.val) (s.val.dec 1) A B A' E B' V a₀ a₁ G kr mm 12 pre suf)
    (prod : ProdInst s.val (s.val.dec 1) A' E B') :
    Nonempty (RankPlacement s.val A' E B' V (q0 s.val (s.val.dec 1) A' E B' pre)) := by
  obtain ⟨X,L,d,f,e,R,scan,eq,lr,poor,rr,lp,rs,can⟩ := rankTwo_middle s odd hn h.1 prod
  have spell : X = L ++ (d++f++e) ++ R := by simpa only [List.append_assoc] using eq
  obtain ⟨u,v,pp,qq,D₀,D₁,cut⟩ := rankTwo_stretch s odd hn h scan spell lp rs can
  exact ⟨⟨X,L,d,f,e,R,u,v,pp,qq,D₀,D₁,scan,spell,lp,rs,can,lr,poor,rr,cut⟩⟩

def TerminalArmCovers (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 12 1) {A B A' E B' V a₀ a₁ G pre suf : Wd m} {kr mm},
    Pre s.val (tieCR s.val) (s.val.dec 1) A B A' E B' V a₀ a₁ G kr mm 12 pre suf →
    ProdInst s.val (s.val.dec 1) A' E B' → (13 ≤ mm ∨ Tight s.val V) →
    let placements := RankPlacement s.val A' E B' V (q0 s.val (s.val.dec 1) A' E B' pre)
    Nonempty placements → ∃ g : placements,
      Cover (ctxR s.val) g.leftPart 2 3 ∧ Cover (ctxR s.val) g.rightPart 2 3

theorem rankTwoProduct_of_terminalArms (odd : n%2=1) (hn : 449 ≤ n) (arms : TerminalArmCovers m n) :
    RankTwoProduct m n 12 := by
  apply rankTwoProduct_of_runCover odd hn
  intro s A B A' E B' V a₀ a₁ G pre suf kr mm h prod mark _
  obtain ⟨g,hl,hr⟩ := arms s h prod mark (rankTwo_placement s odd hn h prod)
  obtain ⟨win,len⟩ := pre_window s.val h
  rw [g.spell win len]
  exact ((hl.append (g.seamCover ⟨_,h.2.2.1.1⟩)).append hr).fiveNine

end BurnsideOdd.Sp12X
