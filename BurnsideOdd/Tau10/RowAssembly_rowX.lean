import BurnsideOdd.Tau10.UnpreparedAndEmpty_classifier

namespace BurnsideOdd.TenRows

open Classical WindowBranches RankCtx RankR Ind S71 S71c S71d GapMid Sp12E

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def NextAt {τ i : ℕ} (T : TowerFull m n τ 0 (i : ℕ∞)) (tieW : Wd m → ℕ → Bool)
    (X : Wd m) (label pp qq : ℕ) : Prop :=
  let C := ctxR T
  ∃ P x core y S b, (TState.ofWord C (5*τ+3) X).Occ C label P x core y S b ∧
    Turned T tieW X P (x++core++y) S ∧
    (pp < P.length → qq ≤ P.length ∧ SideBit T (seg X qq P.length)) ∧
    (qq ≤ P.length ∨ (P.length ≤ qq ∧ qq ≤ P.length + (x++core++y).length ∧
      ∃ c ∈ C.Root, FracPower c (seg X P.length qq))) ∧
    (pp < P.length → ∃ (e : ℕ) (A a vv L d₁ d₂ d₃ v' e₁ e₂ e₃ R : Wd m),
      e ≤ pp ∧ a ∈ C.Root ∧ C.IsCompl a (x++core++y) vv ∧
      C.Type2 (A ++ seg X e P.length) S vv L d₁ d₂ d₃ v' e₁ e₂ e₃ R ∧
      (d₁ = seg X qq P.length ∨ qq ≤ pp))

def SelectedNext {g : ProductCuts w} (ed : EditHistory g) : Prop :=
  ed.gap < (labels g).length →
    NextAt s.val (tieCR s.val) g.X ((labels g).getD ed.gap 0) g.pp g.qq

def Empty4Loss (g : ProductCuts w) (o : Operands w) (p : Spelling m) : Prop :=
  ∃ h : PrepInput g o, p = ⟨g.left,[],[],g.middle,[],g.right⟩ ∧
    n*h.a.length < h.u.length + 20*h.a.length ∧
    UnpreparedAndEmpty.ExactPiece4 s.val (k+1) h.a h.u h.P h.S g.left g.middle g.right

structure RealizedRowX (w : WindowBranches.Window s) (prep : Bool) extends RealizedRow w prep where
  selectedNext : SelectedNext a.edits
  empty4Loss : match kind with
    | .E => Empty4Loss a.cuts a.ops a.p
    | .F => PreparedSpelling a.cuts a.ops a.p false ∨ Empty4Loss a.cuts a.ops a.p
    | _ => True

def Realize10X (m n : ℕ) : Prop :=
  ∀ k (s : Final5.Stage3 m n 10 (k+2)) (w : WindowBranches.Window s) (p : Bool),
    ProductCuts w → TightCase w p → Nonempty (RealizedRowX w p)

def ULeaf10X (m n : ℕ) (c : UCase) : Prop :=
  ∀ k (s : Final5.Stage3 m n 10 (k+2)) (w : WindowBranches.Window s)
    (r : RealizedRowX w false), USite c r.toRealizedRow → False

def ELeaf10X (m n : ℕ) (key : Key) : Prop :=
  ∀ k (s : Final5.Stage3 m n 10 (k+2)) (w : WindowBranches.Window s)
    (r : RealizedRowX w true), (r.kind,Budget.tuple r.b) = key → False

private theorem u_elim (leaves : ∀ c, ULeaf10X m n c)
    (k : ℕ) (s : Final5.Stage3 m n 10 (k+2)) (w : WindowBranches.Window s)
    (r : RealizedRowX w false) : False := by
  have cap := r.cap
  simp [Caps] at cap
  obtain ⟨sides,per,marks⟩ := cap
  have ends := r.b.ends
  have arms := r.b.armMax
  have dem := r.b.demand
  have pair : r.b.flanks+r.b.clips = 2 := by omega
  have d : delta w = 0 ∨ delta w = 1 := by unfold delta; split <;> simp
  have card := r.whole
  by_cases f : r.b.flanks = 2
  · have e : r.b.clips = 0 := by omega
    rcases d with h | h
    · exact leaves .nine k s w r ⟨f,e,by omega⟩
    · exact leaves .ten k s w r ⟨f,e,by omega⟩
  by_cases f' : r.b.flanks = 1
  · have e : r.b.clips = 1 := by omega
    by_cases a : anchorMarked r.toRealizedRow
    · exact leaves .marked k s w r ⟨f',e,a⟩
    · exact leaves .unmarked k s w r ⟨f',e,a⟩
  exact leaves .twoClips k s w r ⟨by omega,by omega⟩

open private prepared_coverage from BurnsideOdd.Tau10.RowAssembly_row in
theorem odd377X (hm : 2 ≤ m) (odd : n%2 = 1) (floor : 377 ≤ n)
    (realize : Realize10X m n) (u : ∀ c, ULeaf10X m n c)
    (fp : ∀ g, g ≠ .p7Empty → PGroup10 m n g)
    (e : ∀ key ∈ ledger .p7Empty, ELeaf10X m n key) : Infinite (Burnside m n) := by
  apply LayoutReduction.odd377_of_tight hm odd floor
  · intro k s w g t np hp
    obtain ⟨r⟩ := realize k s w false g ⟨t,np,hp⟩
    exact u_elim u k s w r
  · intro k s w g t np hp
    obtain ⟨r⟩ := realize k s w true g ⟨t,np,hp⟩
    obtain ⟨grp,mem⟩ := prepared_coverage r.toRealizedRow
    by_cases h : grp = .p7Empty
    · subst grp
      exact e _ mem k s w r rfl
    · exact fp grp h _ mem k s w r.toRealizedRow rfl

end

end BurnsideOdd.TenRows
