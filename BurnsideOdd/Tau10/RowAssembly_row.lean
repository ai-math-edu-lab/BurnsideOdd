import BurnsideOdd.Tau10.LayoutReduction_final
import BurnsideOdd.Tau11.LayoutBlock_seam
import BurnsideOdd.Tau11.LayoutKernel_stretch

namespace BurnsideOdd.TenRows

open Classical WindowBranches RankCtx RankR Ind S71 S71c S71d GapMid RunCls Sp12C Sp12E S47h

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

abbrev output (w : WindowBranches.Window s) := Cw s.val (s.val.dec (k+1)) w.left w.side w.right

def stop (w : WindowBranches.Window s) := w.q + 10*w.V.length

def start (w : WindowBranches.Window s) (i : ℕ) := w.q + w.kr % w.V.length + i*w.V.length

def delta (w : WindowBranches.Window s) := if w.kr % w.V.length ≤ w.G.length then 1 else 0

def grid (w : WindowBranches.Window s) := (Finset.range 10).filter fun i => start w i + w.mark.length ≤ stop w

def housed (w : WindowBranches.Window s) (lo hi : ℕ) :=
  (grid w).filter fun i => lo ≤ start w i ∧ start w i + w.mark.length ≤ hi

def project (g : ProductCuts w) (i : ℕ) := g.raw + (min i g.qq - g.pp)

def visible (w : WindowBranches.Window s) (i : ℕ) := max w.q (min i (stop w))

abbrev labels (g : ProductCuts w) :=
  (ctxR s.val).canCfgW 53 (RankR.thr n 10) mSeq (tieCR s.val g.X) g.X

structure EditHistory (g : ProductCuts w) where
  initial : ℕ
  block : ℕ → CanAlt.Blk (Fin m × Bool)
  gap : ℕ
  bound : gap ≤ (labels g).length
  ok : ∀ i < (labels g).length, CanAlt.BlkOK (ctxR s.val) 53 g.X ((labels g).getD i 0) (block i)
  facingTurn : ∀ i < (labels g).length, (i+1 = gap ∨ i = gap) →
    let C := ctxR s.val
    let st := TState.ofWord C 53 g.X
    let σ := labels g
    let b := block i
    ∃ P₀ x₀ P x core y S root₀ root₁ root v L d₁ d₂ e₁ e₂ R,
      st.Occ C (σ.getD i 0) P₀ x₀ core y S root₀ ∧
      (st.run C (σ.take i)).Occ C (σ.getD i 0) P x core y S root₁ ∧
      root ∈ C.Root ∧ C.IsCompl root (x ++ core ++ y) v ∧
      C.Type2 P S v L d₁ d₂ b.D b.v e₁ e₂ b.E R ∧
      (st.run C (σ.take (i+1))).word = L ++ b.D ++ b.v ++ b.E ++ R ∧
      (i+1 = gap → S = e₂ ++ g.X.drop g.pp) ∧
      (i = gap → g.pp < P₀.length → d₁ = seg g.X g.qq P₀.length)
  result : output w = CanAlt.altWord g.X initial block (labels g).length
  beginning : gap = 0 → g.s₀ = g.pp ∧ g.sL = [] ∧ g.pp = min initial g.left.length
  before : 0 < gap → let b := block (gap-1);
                       g.s₀ = (CanAlt.altWord g.X initial block (gap-1) ++ b.D ++
                         b.v.take (keptR b)).length ∧
                       g.sL = b.E.take (b.ℓ - b.D.length - b.v.length) ∧
                       g.pp = b.p
  afterGap : gap < (labels g).length → g.qq = (if gap = 0 then initial else (block (gap-1)).q) ∧
    g.sR = (block gap).D ∧
    g.s₃ = (CanAlt.altWord g.X initial block gap).length + (block gap).D.length ∧
    Sp12AO.NextSpellR (ctxR s.val) 53 g.X ((labels g).getD gap 0)
      (if gap = 0 then 0 else (block (gap-1)).p) g.qq
  ending : gap = (labels g).length → g.sR = [] ∧ g.qq = max g.pp (g.left.length + g.middle.length) ∧
    (output w).drop g.s₃ = g.X.drop g.qq
  leftLanding : Sp12AO.K7L.LandLS s.val (tieCR s.val) g.X g.left (output w) g.s₀ g.pp g.sL
  rightLanding : Sp12AO.K7L.LandRS s.val (tieCR s.val) g.X g.left g.middle (output w)
    g.s₃ g.pp g.qq g.sR

structure Operands (w : WindowBranches.Window s) where
  A : Wd m
  B : Wd m
  fixedA : A ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can
  fixedB : B ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can
  selector : let d := s.val.dec (k+1) A B
             d.A' = w.left ∧ d.D₃ = w.side ∧ d.B' = w.right

structure Spelling (m : ℕ) where
  near : Wd m
  side₁ : Wd m
  ordinary : Wd m
  side₂ : Wd m
  forward : Wd m
  far : Wd m
  deriving DecidableEq

def Spelling.words (p : Spelling m) := [p.near,p.side₁,p.ordinary,p.side₂,p.forward,p.far]

inductive Family | U | F | P | E deriving DecidableEq, Repr

structure PrepInput (g : ProductCuts w) (o : Operands w) where
  P : Wd m
  x : Wd m
  t : Wd m
  u : Wd m
  S : Wd m
  y : Wd m
  z : Wd m
  a : Wd m
  v : Wd m
  Y : Wd m
  core : Wd m
  seam : SeamEW s.val w.left w.side w.right g.X g.left g.middle g.right
    o.A o.B P x t u S y z a v Y core
  deep : (n-115)*a.length < u.length
  phase : ∃ N, u <+: (List.replicate N a).flatten

def twoOriginal (g : ProductCuts w) : Prop :=
  visible w g.raw < visible w (project g g.left.length) ∧
  visible w (project g (g.left.length + g.middle.length)) < visible w g.rawEnd

def PreparedSpelling (g : ProductCuts w) (o : Operands w) (p : Spelling m)
    (emptyType4 : Bool) : Prop :=
  ∃ h : PrepInput g o,
    (emptyType4 = false ∧ g.left = h.P ∧ g.right = h.S ∧ g.middle = h.v ∧
      p = ⟨h.P,[],h.v,[],[],h.S⟩ ∧ n*h.a.length ≤ h.u.length) ∨
    (∃ d₁ d₂ d₃ rem e₁ e₂ e₃ v₀ Y,
      emptyType4 = false ∧ s.val.TurnP1 (k+1) h.a h.P g.left d₁ d₂ d₃ v₀ Y ∧
      (ctxR s.val).Type2 h.P h.S h.v g.left d₁ d₂ d₃ rem e₁ e₂ e₃ g.right ∧
      g.middle = d₃ ++ rem ++ e₃ ∧ h.u.length < n*h.a.length ∧
      (if twoOriginal g then
        p = ⟨g.left ++ P719.lcp d₃ d₁, P719.dM d₃ d₁ d₂,
          P719.dQ d₃ d₁ d₂ ++ rem ++ P719.lcp e₃ e₁, P719.dM e₃ e₁ e₂, [],
          P719.dQ e₃ e₁ e₂ ++ g.right⟩
       else p = ⟨g.left,d₃,rem,e₃,[],g.right⟩)) ∨
    (∃ pre d e ρ, h.P = g.left ++ pre ∧ g.middle = d ++ e ++ ρ ∧
      p = ⟨g.left,d,[],e,ρ,g.right⟩ ∧ ρ <:+ h.u ∧ FracPower h.a ρ ∧
      (ρ = [] ∨ g.right = h.S) ∧ n*h.a.length < h.u.length + 20*h.a.length ∧
      h.u.length < (n+10)*h.a.length ∧
      PieceT (ctxR s.val) h.a h.u h.S g.left d e (ρ ++ g.right) pre ∧
      (emptyType4 = true ↔ d = [] ∧ ρ = []) ∧
      (ρ = [] → d ≠ [] → CLB3.RTC (ctxR s.val) h.a h.u h.S g.right) ∧
      (ρ ≠ [] → d ≠ [] → ∃ d₂ d₃ v₀ Y e₁ e₂ K tail,
        s.val.TurnP1 (k+1) h.a h.P g.left pre d₂ d₃ v₀ Y ∧
        (ctxR s.val).Tri e₁ e₂ e ∧ h.u = FreeGroup.invRev v₀ ++ tail ∧
        d₃ = d ++ e₁ ++ K ∧ tail = FreeGroup.invRev K ++ e₂ ++ ρ ∧
        FreeGroup.reduce (g.left ++ d ++ e₁ ++ (e₂ ++ (ρ ++ h.S))) =
          g.left ++ d ++ e₁ ++ (e₂ ++ (ρ ++ h.S))))

def UnpreparedSpelling (g : ProductCuts w) (o : Operands w) (p : Spelling m) : Prop :=
  let d := s.val.dec (k+1) o.A o.B
  p = ⟨w.left,w.side,[],[],[],w.right⟩ ∧
  (g.left,g.middle,g.right) = (w.left,w.side,w.right) ∧
  o.A = w.left ++ d.D₁ ++ d.X ∧ o.B = FreeGroup.invRev d.X ++ d.D₂ ++ w.right ∧
  (ctxR s.val).Tri d.D₁ d.D₂ w.side ∧
  FreeGroup.reduce (o.A ++ o.B) = (w.left ++ d.D₁) ++ (d.D₂ ++ w.right)

structure Span where
  lo : ℕ
  hi : ℕ
  deriving DecidableEq

def Span.size (I : Span) := I.hi-I.lo

def Span.marks (I : Span) (w : WindowBranches.Window s) := housed w I.lo I.hi

def bit (P : Prop) [Decidable P] : ℕ := if P then 1 else 0

def Span.live (I : Span) := bit (I.lo < I.hi)

structure Layout (w : WindowBranches.Window s) where
  cuts : ProductCuts w
  ops : Operands w
  edits : EditHistory cuts
  p : Spelling m
  spell : cuts.X = p.words.flatten
  sharedL : p.near <+: ops.A
  sharedR : p.far <:+ ops.B
  copy : seg (output w) cuts.raw cuts.rawEnd = seg cuts.X cuts.pp cuts.qq
  endSide : cuts.rawEnd + cuts.sR.length = cuts.s₃

namespace Layout

variable (a : Layout w)

def bd (i : ℕ) := project a.cuts ((a.p.words.take i).flatten.length)

def span (l r : ℕ) : Span := ⟨visible w l, visible w r⟩

def slot (i : ℕ) := span (w := w) (a.bd i) (a.bd (i+1))

def flank (right : Bool) : Span :=
  if right then span (w := w) a.cuts.s₃ (stop w) else span (w := w) w.q a.cuts.s₀

def arm (right : Bool) := a.slot (if right then 5 else 0)

def clipped (right : Bool) : Prop :=
  if right then a.bd 5 < stop w ∧ stop w < a.cuts.rawEnd
  else a.cuts.raw < w.q ∧ w.q < a.bd 1

def pieces : List Span :=
  [a.flank false, span (w := w) a.cuts.s₀ a.cuts.raw] ++
  (List.range 6).map a.slot ++ [span (w := w) a.cuts.rawEnd a.cuts.s₃, a.flank true]

def ordered := a.pieces.filter (fun I => I.lo < I.hi)

def firstSplit (i : ℕ) : Option ℕ :=
  (a.ordered.map Span.hi).find? fun c =>
    start w i < c ∧ c < start w i + w.mark.length

def splits := (grid w).filter fun i => (a.firstSplit i).isSome

def middleHousing := ((a.slot 2).marks w ∪ (a.slot 4).marks w).card

def rawWord (right : Bool) := if right then FreeGroup.invRev a.cuts.X else a.cuts.X

def operand (right : Bool) := if right then FreeGroup.invRev a.ops.B else a.ops.A

def armOrigin (right : Bool) :=
  let u := a.arm right
  if right then a.cuts.X.length - (a.cuts.pp + (u.hi-a.cuts.raw))
  else a.cuts.pp + (u.lo-a.cuts.raw)

def entry (right inner : Bool) (len : ℕ) : Prop :=
  let lo := a.armOrigin right
  let hi := lo + (a.arm right).size
  ∃ (fromFactor : Bool) (P u S : Wd m),
    (ctxR s.val).LongOcc 53 (if fromFactor then a.operand right else a.rawWord right) P u S ∧
    (if inner then P.length < hi ∧ hi ≤ P.length+u.length
     else P.length ≤ lo ∧ lo < P.length+u.length) ∧
    len = min hi (P.length+u.length) - max lo P.length ∧ 0 < len

def longest (right inner : Bool) (len : ℕ) : Prop :=
  (len = 0 ∨ a.entry right inner len) ∧ ∀ d, a.entry right inner d → d ≤ len

def outerSpan (right : Bool) (len : ℕ) : Span :=
  let I := a.arm right
  if right then ⟨I.hi-len,I.hi⟩ else ⟨I.lo,I.lo+len⟩

end Layout

structure Trims (a : Layout w) where
  outer : Bool → ℕ
  inner : Bool → ℕ
  maxOuter : ∀ r, a.clipped r → a.longest r false (outer r)
  maxInner : ∀ r, a.clipped r → a.longest r true (inner r)
  elsewhere : ∀ r, ¬ a.clipped r → outer r = 0 ∧ inner r = 0

def debit {a : Layout w} (t : Trims a) (r : Bool) :=
  if a.clipped r then (a.outerSpan r (t.outer r)).marks w else ∅

def terminal {a : Layout w} (t : Trims a) (r : Bool) := debit t r ∪ (a.flank r).marks w

def net {a : Layout w} (t : Trims a) (r : Bool) := ((a.arm r).marks w).card - (debit t r).card

abbrev Tuple := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def Budget.tuple (b : WindowBranches.Budget) : Tuple :=
  (b.flanks,b.clips,b.arms,b.sides,b.periodic,b.marks)

def readerMark (a : Layout w) (r : Bool) (i : ℕ) : Span :=
  let x := a.cuts.pp + (start w i - a.cuts.raw)
  let y := x + w.mark.length
  if r then ⟨a.cuts.X.length-y,a.cuts.X.length-x⟩ else ⟨x,y⟩

def UDonor (a : Layout w) (r : Bool) : Prop :=
  let d := s.val.dec (k+1) a.ops.A a.ops.B
  ∃ i j, j ∈ (a.arm r).marks w ∧ i ∈ (a.arm r).marks w ∧
    (if r then i = j+1 else j = i+1) ∧
    (∀ z ∈ (a.arm r).marks w, if r then j ≤ z else z ≤ j) ∧
    ∃ P u S root L, (ctxR s.val).LongOcc 53 (a.operand r) P u S ∧
      root ∈ (ctxR s.val).Root ∧ FracPower root u ∧ 53*root.length ≤ u.length ∧
      (readerMark a r i).lo < P.length ∧ P.length < (readerMark a r i).hi ∧
      P.length ≤ (readerMark a r j).lo ∧ (readerMark a r j).hi ≤ P.length+u.length ∧
      L ≤ d.X.length ∧ 31*root.length < L ∧
      P.length+u.length = (a.operand r).length-d.X.length+L

def untouched (a : Layout w) (r : Bool) (i : ℕ) : Prop :=
  ∀ (fixed : Bool) (P u S : Wd m),
    (ctxR s.val).LongOcc 53 (if fixed then a.operand r else a.rawWord r) P u S →
    P.length+u.length ≤ (readerMark a r i).lo ∨ (readerMark a r i).hi ≤ P.length

def UPlacement (a : Layout w) (t : Trims a) : Prop :=
  (∀ r, ¬a.clipped r → net t r = 2 → UDonor a r) ∧
  (∀ r, a.clipped r → net t r = 4 → UDonor a r) ∧
  (∀ r, a.clipped r → net t r = 2 → ∃ i ∈ (a.arm r).marks w,
    (∀ j ∈ (a.arm r).marks w, if r then i ≤ j else j ≤ i) ∧ untouched a r i) ∧
  (∃ r : Bool,
    (¬a.clipped r ∧ net t r = 2 ∧
      ((¬a.clipped (!r) ∧ net t (!r) = 0) ∨ (a.clipped (!r) ∧ net t (!r) = 2))) ∨
    (a.clipped r ∧ net t r = 4 ∧
      ((¬a.clipped (!r) ∧ net t (!r) = 0) ∨ (a.clipped (!r) ∧ net t (!r) = 2))))

structure RealizedRow (w : WindowBranches.Window s) (prep : Bool) where
  a : Layout w
  trims : Trims a
  b : WindowBranches.Budget
  kind : Family
  hypotheses : TightCase w prep
  ten : w.mm = 10
  whole : (grid w).card = 9 + delta w
  reads : ∀ i ∈ grid w, seg (output w) (start w i) (start w i + w.mark.length) = w.mark
  rawFour : ∃ i, i+3 ≤ 8 ∧ a.cuts.raw ≤ start w i ∧
    start w (i+3) + w.mark.length ≤ a.cuts.rawEnd
  actual : ActualArms w a.cuts b (a.bd 1) (a.bd 5)
  counts : Budget.tuple b =
    ((a.flank false).live+(a.flank true).live, bit (a.clipped false)+bit (a.clipped true),
    (a.arm false).live+(a.arm true).live, (a.slot 1).live+(a.slot 3).live,
    (a.slot 2).live+(a.slot 4).live, net trims false+net trims true)
  oneCharge : ∀ r, (terminal trims r).card ≤ 1
  terminalRead : ∀ r i, i ∈ terminal trims r → ∃ root ∈ (ctxR s.val).Root,
    FracPower root (if r then seg (output w) (start w i) (stop w)
      else seg (output w) w.q (start w i + w.mark.length))
  price : (terminal trims false).card + (terminal trims true).card ≤
    min 1 (b.flanks+b.clips) + delta w
  splitBound : a.splits.card + b.clips ≤ b.flanks + 1 + b.arms + b.sides + b.periodic
  housingBound : a.middleHousing ≤ b.periodic
  tally : 9 + delta w = b.marks + (terminal trims false).card + (terminal trims true).card +
    a.middleHousing + a.splits.card
  armCap : ∀ r, net trims r ≤ (if a.clipped r then 4 else 2)
  noInner : ∀ r, a.clipped r → trims.inner r = 0 → net trims r ≤ 2
  cap : Caps prep b
  source : match kind with
    | .U => prep = false ∧ UPlacement a trims ∧ UnpreparedSpelling a.cuts a.ops a.p
    | .F => prep = true ∧ b.arms ≤ 1 ∧ ∃ empty4, PreparedSpelling a.cuts a.ops a.p empty4
    | .P => prep = true ∧ b.arms = 2 ∧ b.marks ≤ 2*b.clips ∧
      PreparedSpelling a.cuts a.ops a.p false
    | .E => prep = true ∧ b.arms = 2 ∧ b.sides ≤ 1 ∧ b.periodic = 0 ∧
      b.marks ≤ 2+2*b.clips ∧ PreparedSpelling a.cuts a.ops a.p true

def Exclude (m n : ℕ) (p : Bool)
    (test : ∀ {k} {s : Final5.Stage3 m n 10 (k+2)} {w : WindowBranches.Window s},
      RealizedRow w p → Prop) : Prop :=
  ∀ k (s : Final5.Stage3 m n 10 (k+2)) (w : WindowBranches.Window s)
    (r : RealizedRow w p), test r → False

inductive UCase | ten | nine | marked | unmarked | twoClips deriving DecidableEq

def anchorMarked (r : RealizedRow w false) : Prop :=
  ∃ side : Bool, ¬r.a.clipped side ∧ ((r.a.arm side).marks w).Nonempty

def USite (c : UCase) (r : RealizedRow w false) : Prop :=
  match c with
  | .ten => r.b.flanks = 2 ∧ r.b.clips = 0 ∧ (grid w).card = 10
  | .nine => r.b.flanks = 2 ∧ r.b.clips = 0 ∧ (grid w).card = 9
  | .marked => r.b.flanks = 1 ∧ r.b.clips = 1 ∧ anchorMarked r
  | .unmarked => r.b.flanks = 1 ∧ r.b.clips = 1 ∧ ¬anchorMarked r
  | .twoClips => r.b.flanks = 0 ∧ r.b.clips = 2

def ULeaf10 (m n : ℕ) (c : UCase) := Exclude m n false (USite c)

inductive Group | p6F | p6P | p7Equality | p7Empty | p8Slack deriving DecidableEq

abbrev Key := Family × Tuple

def ledger : Group → List Key
  | .p6F => [(.F,0,1,1,1,1,4),(.F,1,0,1,1,1,2),(.F,1,1,1,0,1,4),
      (.F,1,1,1,2,0,4),(.F,2,0,1,0,1,2),(.F,2,0,1,2,0,2)]
  | .p6P => [(.P,0,1,2,2,1,2),(.P,1,0,2,2,1,0)]
  | .p7Equality => [(.F,2,0,1,2,1,0),(.F,1,1,1,2,1,2),(.P,2,0,2,1,1,0),
      (.P,1,1,2,1,1,2),(.P,0,2,2,1,1,4),(.P,1,1,2,2,1,1),(.P,0,2,2,2,1,3)]
  | .p7Empty => [(.E,0,2,2,1,0,6),(.E,1,1,2,1,0,4),(.E,2,0,2,1,0,2)]
  | .p8Slack => [(.P,0,2,2,2,1,4),(.P,1,1,2,2,1,2),(.P,2,0,2,2,1,0)]

def PLeaf10 (m n : ℕ) (key : Key) :=
  Exclude m n true (fun r => (r.kind,Budget.tuple r.b) = key)

def PGroup10 (m n : ℕ) (g : Group) := ∀ key ∈ ledger g, PLeaf10 m n key

def groups : List Group := [.p6F,.p6P,.p7Equality,.p7Empty,.p8Slack]

private def admissible (kind : Family) (f e a s j z : ℕ) : Prop :=
  f+e ≤ 2 ∧ e ≤ a ∧ 8+e ≤ z+f+a+s+2*j+min 1 (f+e) ∧
  match kind with
  | .U => False
  | .F => a ≤ 1 ∧ z ≤ 2*a+2*e ∧ (f+e=2 → 0<j → 0<s → z≤2*e) ∧
          (s=2 → j=1 → z≤2*e)
  | .P => a = 2 ∧ z ≤ 2*e
  | .E => a = 2 ∧ s ≤ 1 ∧ j = 0 ∧ z ≤ 2+2*e

private instance (g : Family) (f e a s j z : ℕ) : Decidable (admissible g f e a s j z) := by
  unfold admissible
  cases g <;> infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem ledger_complete (g : Family) :
    ∀ (f e a s : Fin 3) (j : Fin 2) (z : Fin 7),
    admissible g f e a s j z → (g,f.val,e.val,a.val,s.val,j.val,z.val) ∈ groups.flatMap ledger := by
  cases g <;> decide

private theorem prepared_coverage (r : RealizedRow w true) :
    ∃ g, (r.kind,Budget.tuple r.b) ∈ ledger g := by
  let b := r.b
  have ends := b.ends
  have arm := b.armMax
  have side := b.sideMax
  have per := b.perMax
  have adm : admissible r.kind b.flanks b.clips b.arms b.sides b.periodic b.marks := by
    refine ⟨ends,b.clipArms,b.demand,?_⟩
    have src := r.source
    cases h : r.kind <;> rw [h] at src
    · simp at src
    · obtain ⟨_,one,_⟩ := src
      exact ⟨one,by simpa [Caps,one] using r.cap⟩
    · exact ⟨src.2.1,src.2.2.1⟩
    · exact ⟨src.2.1,src.2.2.1,src.2.2.2.1,src.2.2.2.2.1⟩
  have z : b.marks < 7 := by
    obtain ⟨_,_,_,h⟩ := adm
    cases hk : r.kind <;> rw [hk] at h <;> dsimp only at h <;> omega
  have mem := ledger_complete r.kind ⟨b.flanks,by omega⟩ ⟨b.clips,by omega⟩
    ⟨b.arms,by omega⟩ ⟨b.sides,by omega⟩ ⟨b.periodic,by omega⟩ ⟨b.marks,z⟩ adm
  obtain ⟨g,_,inside⟩ := List.mem_flatMap.mp mem
  exact ⟨g,inside⟩

end

end BurnsideOdd.TenRows
