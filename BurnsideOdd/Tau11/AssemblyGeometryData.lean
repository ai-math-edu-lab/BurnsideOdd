import BurnsideOdd.Tau11.SelectedCells
import BurnsideOdd.Tau11.LayoutRemnant
import BurnsideOdd.R557E
import BurnsideOdd.Sp12AOData2
import BurnsideOdd.Sp12X

namespace BurnsideOdd.AssemblyGeometry
open RankCtx RankR S71 GapMid Sp12C Ind Final S71c
variable {α : Type*}

def Passes (C : RankCtx α) (U : List α) : Prop :=
  (∃ b ∈ C.Root, GapMid.pw b 11 <:+: U) ∧ ∀ c ∈ C.Root, ¬ FracPower c U

theorem passing_of_prefix {C : RankCtx α} (hC : C.Axioms) (hτ : C.τ = 11)
    {Y a : List α} (prim : Primitive Y) (ha : a ∈ C.Root)
    (pref : GapMid.pw a 12 <+: Y) : ∃ i, Passes C (Y.rotate i) := by
  classical
  have ap := (hC.root_primitive a ha).length_pos
  have yp := prim.length_pos
  obtain ⟨tail, ht⟩ := pref
  have len : 12 * a.length < Y.length := by
    have l := congrArg List.length ht
    simp only [List.length_append, length_flatten_replicate] at l
    by_contra! small
    have et : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [et, List.append_nil] at ht
    have := prim a 12 ht.symm
    omega
  have mismatch : ∃ j, BurnsideOdd.pw Y j ≠ BurnsideOdd.pw a j := by
    by_contra! same
    exact prim.minimal_period a.length ap (by omega) fun i => by
      rw [same, same i, pw_add_length]
  let h := Nat.find mismatch
  have bad : BurnsideOdd.pw Y h ≠ BurnsideOdd.pw a h := Nat.find_spec mismatch
  have before (i : ℕ) (hi : i < h) : BurnsideOdd.pw Y i = BurnsideOdd.pw a i :=
    not_not.mp (Nat.find_min mismatch hi)
  have lo : 12 * a.length ≤ h := by
    by_contra! early
    apply bad
    rw [pw_of_lt (by omega : h < Y.length), ← ht,
      List.getElem?_append_left (by simpa only [length_flatten_replicate] using early),
      S71.getElem?_pow early]
  let s := h - 12 * a.length
  let b := a.rotate s
  have endpt : s + 12 * a.length = h := by dsimp [s]; omega
  have bl : b.length = a.length := List.length_rotate _ _
  have hb := hC.root_rotate a ha s
  have get (i : ℕ) (hi : i < Y.length) :
      (Y.rotate s)[i]? = BurnsideOdd.pw Y (s+i) := by
    rw [← pw_of_lt (by simpa using hi : i < (Y.rotate s).length), pw_rotate yp]
  have power : GapMid.pw b 12 <:+: Y.rotate s := by
    apply S71b.infix_of_getElem (o := 0)
    · simp only [Nat.zero_add, length_flatten_replicate, List.length_rotate, bl]; omega
    · intro i hi
      rw [length_flatten_replicate, bl] at hi
      rw [Nat.zero_add, get i (by omega), before _ (by omega),
        S71.getElem?_pow (by rwa [bl]), pw_rotate ap]
  refine ⟨s, ⟨b, hb, ?_⟩, ?_⟩
  · exact (List.prefix_append (GapMid.pw b 11) b).isInfix.trans (by
      rw [← GapMid.pw_succ']; exact power)
  · intro c hc frac
    obtain ⟨j, hj⟩ := LeftEntry.root_of_pow_succ hC (by omega) hb hc frac (by rwa [hτ])
    have cl : c.length = a.length := by
      have eq := congrArg List.length hj
      simp only [List.length_rotate] at eq
      exact eq.symm
    have eq := frac.period (11*a.length) (by rw [List.length_rotate, cl]; omega)
    rw [cl, show 11*a.length + a.length = 12*a.length by omega,
      get _ (by omega), get _ len, endpt, before _ (by omega)] at eq
    apply bad
    rw [← eq, ← endpt, show s + 12*a.length = (s + 11*a.length) + a.length by omega,
      pw_add_length]

theorem thick_passing {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))
    (hn : 413 ≤ n) {V a₀ a₁ G : Wd m} {kr mm : ℕ}
    (nr : NonRoot T V) (mark : R78Data T V a₀ a₁ G kr mm) (thick : 12 ≤ mm) :
    ∃ i, Passes (ctxR T) (V.rotate i) := by
  have hC := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have pref : GapMid.pw (a₀ ++ a₁) 12 <+: V.rotate kr := by
    rw [mark.2.2.2.1, show mm = 12 + (mm-12) by omega, GapMid.pw_add]
    simp only [List.append_assoc]
    exact List.prefix_append _ _
  obtain ⟨j, hj⟩ := passing_of_prefix hC rfl (S71.primitive_rotate nr.1 kr) mark.1 pref
  exact ⟨kr+j, by rwa [List.rotate_rotate] at hj⟩

def changes {α : Type*} [DecidableEq α] (prev : α) : List α → ℕ
  | [] => 0
  | x :: xs => (if prev = x then 0 else 1) + changes x xs

theorem changes_append {α : Type*} [DecidableEq α] (z : α) (u v : List α) :
    changes z (u ++ v) = changes z u + changes (u.getLastD z) v := by
  induction u generalizing z with
  | nil => simp [changes]
  | cons x xs ih =>
    cases xs with
    | nil => simp [changes]
    | cons y ys => simpa [changes, Nat.add_assoc, List.getLastD] using ih x

theorem changes_laps {α : Type*} [DecidableEq α] (z : α) {v : List α}
    (last : v.getLastD z = z) (j : ℕ) :
    changes z (GapMid.pw v j) = j * changes z v := by
  induction j with
  | zero => simp [GapMid.pw, changes]
  | succ j ih =>
    rw [GapMid.pw_succ, changes_append, last, ih, Nat.succ_mul, Nat.add_comm]

theorem changes_cover {α : Type*} [DecidableEq α] (ts : List (List α × Bool))
    (c : ℕ) (cap : ∀ t ∈ ts, ∀ z, changes z t.1 ≤ (if t.2 then 2*c else 0) + 1)
    (z : α) :
    changes z (ts.map Prod.fst).flatten ≤ (ts.filter Prod.snd).length * (2*c) + ts.length := by
  induction ts generalizing z with
  | nil => simp [changes]
  | cons t ts ih =>
    have h := cap t (List.mem_cons_self ..) z
    have tail := ih (fun x hx => cap x (List.mem_cons_of_mem _ hx)) (t.1.getLastD z)
    simp only [List.map_cons, List.flatten_cons, changes_append, List.length_cons]
    cases hb : t.2 <;> simp [hb, Nat.add_mul] at h tail ⊢ <;> omega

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
  demand : 9 + clips ≤ marks + flanks + arms + sides + 2*periodic + min 1 (flanks+clips)

theorem saturated (b : Budget) (two : b.arms = 2)
    (exterior : b.marks ≤ 2*b.clips ∨
      (b.sides ≤ 1 ∧ b.periodic = 0 ∧ b.marks ≤ 2+2*b.clips)) :
    b.flanks + b.clips = 2 ∧ b.sides = 2 ∧ b.periodic = 1 ∧ b.marks = 2*b.clips := by
  have := b.demand
  have := b.ends
  have := b.sideMax
  have := b.perMax
  omega

theorem few_arms (b : Budget) (few : b.arms ≤ 1)
    (cap : b.marks ≤ 2*b.arms + 2*b.clips)
    (protect : b.flanks+b.clips = 2 → 0 < b.periodic → 0 < b.sides →
      b.marks ≤ 2*b.clips)
    (full : b.sides = 2 → b.periodic = 1 → b.marks ≤ 2*b.clips) : False := by
  have := b.demand
  have := b.clipArms
  have := b.ends
  have := b.sideMax
  have := b.perMax
  omega

def AnchoredData {m n k : ℕ} (s : Final5.Stage3 m n 11 (k+1)) (X A : Wd m) : Prop :=
  ∃ (W P u S S' : Wd m) (I U V : List ℕ),
    X ∈ S47.SCan (ctxR s.val) ((n : ℚ)-126) ∧
    W ∈ S47.SCan (ctxR s.val) ((n : ℚ)-116) ∧ A ∈ (DF s.val).Can ∧
    P719a.TurnStep (ctxR s.val) A W ∧ P ++ u <+: A ∧
    Turned s.val (tieCR s.val) X P u S ∧ (ctxR s.val).LongOcc 58 W P u S' ∧
    Sp12U.SharedEnd ((TState.ofWord (ctxR s.val) 58 X).sys (ctxR s.val))
      ((TState.ofWord (ctxR s.val) 58 W).sys (ctxR s.val)) I U V P.length ∧
    (∀ q, succOf P.length (TState.ofWord (ctxR s.val) 58 X).labels = some q →
      ¬ (TState.ofWord (ctxR s.val) 58 X).EssNonIso (ctxR s.val) P.length q) ∧
    (∀ q, succOf P.length (TState.ofWord (ctxR s.val) 58 W).labels = some q →
      ∃ Q l j r T c M : Wd m, (TState.ofWord (ctxR s.val) 58 W).Occ (ctxR s.val) q Q l j r T c ∧
        (ctxR s.val).Sep M ∧ S' = M ++ ((l ++ j ++ r) ++ T) ∧
        (l ++ j ++ r).length < ((n+79)/2)*c.length)

def ClippedData {m n k : ℕ} (s : Final5.Stage3 m n 11 (k+1)) (X A : Wd m) : Prop :=
  ∃ Z U F d R R' P u S : Wd m, X = Z++R ∧
    Z = U++F++GapMid.pw d 11 ∧ (ctxR s.val).Sep F ∧ d ∈ (ctxR s.val).Root ∧
    Z++R ∈ S47.SCan (ctxR s.val) ((n:ℚ)-126) ∧
    Z++R' ∈ S47.SCan (ctxR s.val) ((n:ℚ)-116) ∧ A ∈ (DF s.val).Can ∧
    P719a.TurnStep (ctxR s.val) A (Z++R') ∧ P++u <+: A ∧
    Turned s.val (tieCR s.val) (Z++R) P u S ∧ P.length < Z.length ∧
    (∀ i v, OccAt (ctxR s.val) 58 (Z++R) i v → i<Z.length → i+v.length ≤ U.length) ∧
    (∀ i v, OccAt (ctxR s.val) 58 (Z++R') i v → i<Z.length → i+v.length ≤ U.length)

theorem end_conflict {m n k : ℕ} (s : Final5.Stage3 m n 11 (k+1))
    {X A : Wd m} (odd : n%2=1) (floor : 413≤n) (h : AnchoredData s X A ∨ ClippedData s X A) :
    False := by
  rcases h with ⟨_,_,_,_,_,_,_,_,a,b,c,d,e,f,g,h,i,j⟩ |
    ⟨_,_,_,_,_,_,_,_,_,_,a,b,c,d,e,f,g,h,i,j,k,l⟩
  · exact SelectedNs.anchored_stage_conflict s odd floor a b c d e f g h i j
  · exact SelectedNs.clipped_stage_conflict s odd floor a b c d e f g h i j k l

end BurnsideOdd.AssemblyGeometry

namespace BurnsideOdd.AssemblyGeometry
open RankR GapMid S71

section CyclicChanges
variable {α : Type*} [DecidableEq α]

def cyclicChanges (z : α) (u : List α) := changes (u.getLastD z) u

omit [DecidableEq α] in
private theorem last_append (z : α) (u v : List α) :
    (u++v).getLastD z = v.getLastD (u.getLastD z) := by
  rcases v.eq_nil_or_concat' with rfl | ⟨v,x,rfl⟩ <;> simp [← List.append_assoc]

omit [DecidableEq α] in
theorem last_idem (z : α) (u : List α) : u.getLastD (u.getLastD z) = u.getLastD z := by
  cases u <;> simp [List.getLastD]

private theorem cycle_swap (z : α) (u v : List α) :
    cyclicChanges z (u++v) = cyclicChanges z (v++u) := by
  rcases u.eq_nil_or_concat' with rfl | ⟨u,x,rfl⟩
  · simp
  rcases v.eq_nil_or_concat' with rfl | ⟨v,y,rfl⟩
  · simp
  simp only [cyclicChanges, last_append, changes_append]
  simp [Nat.add_comm]

theorem cycle_rotate (z : α) (u : List α) (j : ℕ) :
    cyclicChanges z (u.rotate j) = cyclicChanges z u := by
  rw [List.rotate_eq_drop_append_take_mod, cycle_swap, List.take_append_drop]

private theorem pred_cost (x y : α) (v : List α) : changes x v ≤ changes y v + 1 := by
  cases v with
  | nil => simp [changes]
  | cons a t => simp only [changes]; split <;> split <;> omega

private theorem prefix_cost (z : α) {u v : List α} (h : u <+: v) : changes z u ≤ changes z v := by
  obtain ⟨t,rfl⟩ := h
  rw [changes_append]
  omega

private theorem infix_cost (z x : α) {u v : List α} (h : u <:+: v) :
    changes x u ≤ changes z v + 1 := by
  obtain ⟨l,r,rfl⟩ := h
  rw [changes_append,changes_append]
  have := pred_cost x (l.getLastD z) u
  omega

private theorem zero_constant (z : α) (u : List α) (h : changes z u = 0) :
    u = List.replicate u.length z := by
  induction u generalizing z with
  | nil => rfl
  | cons a t ih =>
    simp only [changes, Nat.add_eq_zero_iff] at h
    have za : z=a := by by_contra hh; simp [hh] at h
    subst a
    exact congrArg (List.cons z) (ih z h.2)

private theorem last_cost (z : α) (u : List α) (diff : u.getLastD z ≠ z) :
    1 ≤ changes z u := by
  by_contra! h
  have e := zero_constant z u (by omega)
  rcases u.eq_nil_or_concat' with rfl | ⟨v,x,rfl⟩
  · simp at diff
  · have mem : x ∈ v++[x] := by simp
    rw [e] at mem
    exact diff (by simpa using (List.mem_replicate.mp mem).2)

private theorem two_changes (z : α) {u : List α} (prim : Primitive u) (len : 2 ≤ u.length) :
    2 ≤ cyclicChanges z u := by
  let last := u.getLastD z
  have diff : ∃ x ∈ u, x ≠ last := by
    by_contra! same
    have eq : u = List.replicate u.length last := List.eq_replicate_iff.mpr ⟨rfl,same⟩
    have := prim [last] u.length (by simpa only [List.flatten_replicate_singleton] using eq)
    omega
  obtain ⟨x,hx,ne⟩ := diff
  obtain ⟨a,b,eq⟩ := List.mem_iff_append.mp hx
  have eq' : u = (a++[x]) ++ b := by simpa using eq
  have lx : (a++[x]).getLastD last = x := by simp
  have lb : b.getLastD x = last := by dsimp [last]; rw [eq',last_append]; simp
  have first := last_cost last (a++[x]) (by rwa [lx])
  have second := last_cost x b (by rwa [lb,ne_comm])
  change 2 ≤ changes last u
  rw [eq',changes_append,lx]
  omega

theorem mark_changes {V a : List α} {j : ℕ} (z : α) (mark : GapMid.pw a 11 <:+: V.rotate j)
    (prim : Primitive a) (len : 2 ≤ a.length) : 21 ≤ cyclicChanges z V := by
  have count := two_changes z prim len
  have bound := infix_cost ((V.rotate j).getLastD z) (a.getLastD z) mark
  rw [changes_laps _ (last_idem z a)] at bound
  change 11 * cyclicChanges z a ≤ cyclicChanges z (V.rotate j) + 1 at bound
  rw [cycle_rotate] at bound
  omega

theorem short_periodic_changes (z x : α) {V u : List α} (pos : 0<V.length)
    (frac : FracPower V u) (len : u.length ≤ 2*V.length) :
    changes x u ≤ 2*cyclicChanges z V + 1 := by
  obtain ⟨j,pref⟩ := L617.frac_prefix_rot pos frac 2 len
  let Y := V.rotate j
  have bound := prefix_cost (Y.getLastD z) pref
  change _ ≤ changes _ (GapMid.pw Y 2) at bound
  rw [changes_laps _ (last_idem z Y)] at bound
  have start := pred_cost x (Y.getLastD z) u
  change _ ≤ 2*cyclicChanges z (V.rotate j) at bound
  rw [cycle_rotate] at bound
  omega

theorem unary_changes {m : ℕ} (x : Fin m × Bool) {u : Wd m} (unary : P719a.Lr u) :
    changes x u ≤ 1 := by
  rcases P719a.lr_eq_rep unary with rfl | ⟨a,h⟩
  · simp [changes]
  have zero (k : ℕ) : changes a (List.replicate k a) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, changes, ih]
  have z : changes a u = 0 := (congrArg (changes a) h).trans (zero _)
  have := pred_cost x a u
  omega

end CyclicChanges
end BurnsideOdd.AssemblyGeometry
