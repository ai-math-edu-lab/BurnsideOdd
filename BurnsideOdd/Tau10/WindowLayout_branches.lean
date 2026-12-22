import BurnsideOdd.Sp12AOData2
import BurnsideOdd.Sp12X
import BurnsideOdd.Sp12DB
import BurnsideOdd.Tau10.LowLayout

namespace BurnsideOdd.WindowBranches

open RankCtx RankR S71 GapMid Sp12C Ind Final S71c

variable {α : Type*}

def Passes (C : RankCtx α) (U : List α) : Prop :=
  (∃ b ∈ C.Root, GapMid.pw b 10 <:+: U) ∧ ∀ c ∈ C.Root, ¬ FracPower c U

theorem passing_of_prefix {C : RankCtx α} (hC : C.Axioms) (hτ : C.τ = 10)
    {Y a : List α} (prim : Primitive Y) (ha : a ∈ C.Root)
    (pref : GapMid.pw a 11 <+: Y) : ∃ i, Passes C (Y.rotate i) := by
  classical
  have ap := (hC.root_primitive a ha).length_pos
  have yp := prim.length_pos
  obtain ⟨tail, ht⟩ := pref
  have len : 11 * a.length < Y.length := by
    have l := congrArg List.length ht
    simp only [List.length_append, length_flatten_replicate] at l
    by_contra! small
    have et : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [et, List.append_nil] at ht
    have := prim a 11 ht.symm
    omega
  have mismatch : ∃ j, BurnsideOdd.pw Y j ≠ BurnsideOdd.pw a j := by
    by_contra! same
    exact prim.minimal_period a.length ap (by omega) fun i => by
      rw [same, same i, pw_add_length]
  let h := Nat.find mismatch
  have bad : BurnsideOdd.pw Y h ≠ BurnsideOdd.pw a h := Nat.find_spec mismatch
  have before (i : ℕ) (hi : i < h) : BurnsideOdd.pw Y i = BurnsideOdd.pw a i :=
    not_not.mp (Nat.find_min mismatch hi)
  have lo : 11 * a.length ≤ h := by
    by_contra! early
    apply bad
    rw [pw_of_lt (by omega : h < Y.length), ← ht,
      List.getElem?_append_left (by simpa only [length_flatten_replicate] using early),
      S71.getElem?_pow early]
  let s := h - 11 * a.length
  let b := a.rotate s
  have endpt : s + 11 * a.length = h := by dsimp [s]; omega
  have bl : b.length = a.length := List.length_rotate _ _
  have hb := hC.root_rotate a ha s
  have get (i : ℕ) (hi : i < Y.length) :
      (Y.rotate s)[i]? = BurnsideOdd.pw Y (s+i) := by
    rw [← pw_of_lt (by simpa using hi : i < (Y.rotate s).length), pw_rotate yp]
  have power : GapMid.pw b 11 <:+: Y.rotate s := by
    apply S71b.infix_of_getElem (o := 0)
    · simp only [Nat.zero_add, length_flatten_replicate, List.length_rotate, bl]; omega
    · intro i hi
      rw [length_flatten_replicate, bl] at hi
      rw [Nat.zero_add, get i (by omega), before _ (by omega),
        S71.getElem?_pow (by rwa [bl]), pw_rotate ap]
  refine ⟨s, ⟨b, hb, ?_⟩, ?_⟩
  · exact (List.prefix_append (GapMid.pw b 10) b).isInfix.trans (by
      rw [← GapMid.pw_succ']; exact power)
  · intro c hc frac
    obtain ⟨j, hj⟩ := LeftEntry.root_of_pow_succ hC (by omega) hb hc frac (by rwa [hτ])
    have cl : c.length = a.length := by
      have eq := congrArg List.length hj
      simp only [List.length_rotate] at eq
      exact eq.symm
    have eq := frac.period (10*a.length) (by rw [List.length_rotate, cl]; omega)
    rw [cl, show 10*a.length + a.length = 11*a.length by omega,
      get _ (by omega), get _ len, endpt, before _ (by omega)] at eq
    apply bad
    rw [← eq, ← endpt, show s + 11*a.length = (s + 10*a.length) + a.length by omega,
      pw_add_length]

theorem thick_passing {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))
    (hn : 377 ≤ n) {V a₀ a₁ G : Wd m} {kr mm : ℕ}
    (nr : NonRoot T V) (mark : R78Data T V a₀ a₁ G kr mm) (thick : 11 ≤ mm) :
    ∃ i, Passes (ctxR T) (V.rotate i) := by
  have hC := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have pref : GapMid.pw (a₀ ++ a₁) 11 <+: V.rotate kr := by
    rw [mark.2.2.2.1, show mm = 11 + (mm-11) by omega, GapMid.pw_add]
    simp only [List.append_assoc]
    exact List.prefix_append _ _
  obtain ⟨j, hj⟩ := passing_of_prefix hC rfl (S71.primitive_rotate nr.1 kr) mark.1 pref
  exact ⟨kr+j, by rwa [List.rotate_rotate] at hj⟩

open RunCls S47h

structure Window {m n k : ℕ} (s : Final5.Stage3 m n 10 (k+1)) where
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
    A B left side right V a₀ a₁ G kr mm 10 L R
  choice : 11 ≤ mm ∨ Tight s.val V

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)}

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

theorem hasCuts (odd : n%2=1) (floor : 377≤n) (w : Window s) (h : ¬w.prefix) :
    Nonempty (ProductCuts w) := by
  have prod := ((act_iff s.val (s.val.dec (k+1)) w.left w.side w.right).1 w.pre.1.2.1).resolve_right h
  obtain ⟨X,l,M,r,b,e,p,q,L,R,win,g⟩ := Sp12AO.prodWinES2_exists s.val
    (by decide) odd (by omega) s.property.1 w.pre prod h
  exact ⟨⟨X,l,M,r,b,e,p,q,L,R,win,g⟩⟩

def PrefixExcluded (m n : ℕ) : Prop :=
  ∀ k (s : Final5.Stage3 m n 10 (k+1)) (w : Window s), w.prefix → ¬w.prepared → False

def TwoExcluded (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 10 1) (w : Window s), ProductCuts w → False

def PassingExcluded (m n : ℕ) : Prop :=
  ∀ k (s : Final5.Stage3 m n 10 (k+2)) (w : Window s), ProductCuts w → w.passing → False

def TightExcluded (m n : ℕ) (prepared : Bool) : Prop :=
  ∀ k (s : Final5.Stage3 m n 10 (k+2)) (w : Window s), ProductCuts w →
    Tight s.val w.V → ¬w.passing → (w.prepared ↔ prepared = true) → False

theorem space10_iff (odd : n%2=1) (floor : 377≤n) : R557.Space718 m n 10 ↔
    PrefixExcluded m n ∧ TwoExcluded m n ∧ PassingExcluded m n ∧
    TightExcluded m n false ∧ TightExcluded m n true := by
  constructor
  · intro space
    have no {k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} (w : Window s) : False :=
      Sp12C.lowFalse_of_space718 (by decide) space k s _ _ _ _ _ _ _ _ _ _ _ _ _ w.pre w.choice
    exact ⟨fun _ _ w _ _ => no w, fun _ w _ => no w, fun _ _ w _ _ => no w,
      fun _ _ w _ _ _ _ => no w, fun _ _ w _ _ _ _ => no w⟩
  · rintro ⟨prefixCase,two,passing,unprep,prep⟩
    apply Sp12C.space718_of_lowFalse
    intro k s A B a E b V a₀ a₁ G L R kr mm pre choice
    let w : Window s := ⟨A,B,a,E,b,V,a₀,a₁,G,L,R,kr,mm,pre,choice⟩
    by_cases pref : w.prefix
    · apply prefixCase k s w pref
      have hr := pref.1
      change ¬ Prep s.val a E b
      change b=[] at hr
      subst b
      exact fun bad => bad (Sp12C.prefix_scan s.val _ (by decide) odd (by omega)
        (by omega) s.property.1 pre.1)
    obtain ⟨cuts⟩ := hasCuts odd floor w pref
    cases k with
    | zero => exact two s w cuts
    | succ k =>
      by_cases pass : w.passing
      · exact passing k s w cuts pass
      have tight := w.choice.resolve_left (fun h => pass
        (thick_passing s.val floor w.pre.2.1 w.pre.2.2.1 h))
      by_cases hp : w.prepared
      · exact prep k s w cuts tight pass (by simp [hp])
      · exact unprep k s w cuts tight pass (by simp [hp])

structure Budget where
  flanks : ℕ
  clips : ℕ
  arms : ℕ
  sides : ℕ
  periodic : ℕ
  marks : ℕ
  ends : flanks + clips ≤ 2
  clipArms : clips ≤ arms
  armMax : arms ≤ 2
  sideMax : sides ≤ 2
  perMax : periodic ≤ 1
  demand : 8 + clips ≤ marks + flanks + arms + sides + 2*periodic + min 1 (flanks+clips)

def ProductCuts.raw {w : Window s} (g : ProductCuts w) := g.s₀ + g.sL.length

def ProductCuts.rawEnd {w : Window s} (g : ProductCuts w) := g.raw + (g.qq - g.pp)

def ActualArms (w : Window s) (g : ProductCuts w) (b : Budget) (l r : ℕ) : Prop :=
  let stop := w.q + 10*w.V.length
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
    ∃ o ≤ b.clips, b.marks + o = (Sp12D.inside z w.mark.length 9 la lb).card +
      (Sp12D.inside z w.mark.length 9 ra rb).card

def TightCase (w : Window s) (p : Bool) : Prop :=
  Tight s.val w.V ∧ ¬w.passing ∧ (w.prepared ↔ p = true)

def Caps (p : Bool) (b : Budget) : Prop :=
  let simple := b.sides ≤ 1 ∧ b.periodic = 0 ∧ b.marks ≤ 2+2*b.clips
  if p then
    if b.arms ≤ 1 then
      b.marks ≤ 2*b.arms+2*b.clips ∧
      (b.flanks+b.clips=2 → 0<b.periodic → 0<b.sides → b.marks≤2*b.clips) ∧
      (b.sides=2 → b.periodic=1 → b.marks≤2*b.clips)
    else b.marks≤2*b.clips ∨ simple
  else simple

end BurnsideOdd.WindowBranches
