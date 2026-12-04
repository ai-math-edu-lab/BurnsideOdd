import BurnsideOdd.Section71c

namespace BurnsideOdd

namespace S71c

variable {α : Type*}

open S71 S71b

section Win

theorem take_win (W : List α) (s l : ℕ) : W.take s ++ win W s l = W.take (s + l) := by
  unfold win
  rw [List.take_add]

theorem win_drop {W : List α} {i l : ℕ} (_h : i + l ≤ W.length) :
    win W i l ++ W.drop (i + l) = W.drop i := by
  unfold win
  have e : W.drop (i + l) = (W.drop i).drop l := by rw [List.drop_drop]
  rw [e, List.take_append_drop]

theorem take_win_drop {W : List α} {s e : ℕ} (h1 : s ≤ e) (h2 : e ≤ W.length) :
    W = W.take s ++ win W s (e - s) ++ W.drop e := by
  have h := win_drop (W := W) (i := s) (l := e - s) (by omega)
  rw [Nat.add_sub_cancel' h1] at h
  rw [List.append_assoc, h, List.take_append_drop]

theorem win_congr {W W' : List α} {s s' L j m : ℕ} (hw : win W s L = win W' s' L)
    (hL : s + L ≤ W.length) (hL' : s' + L ≤ W'.length) (hjm : j + m ≤ L) :
    win W (s + j) m = win W' (s' + j) m := by
  apply List.ext_getElem?
  intro t
  rcases Nat.lt_or_ge t m with ht | ht
  · rw [win_get ht, win_get ht]
    have h1 : (win W s L)[j + t]? = W[s + (j + t)]? := win_get (by omega)
    have h2 : (win W' s' L)[j + t]? = W'[s' + (j + t)]? := win_get (by omega)
    rw [hw] at h1
    rw [Nat.add_assoc, Nat.add_assoc, ← h2, ← h1]
  · rw [List.getElem?_eq_none (by rw [win_length (by omega)]; exact ht),
      List.getElem?_eq_none (by rw [win_length (by omega)]; exact ht)]

variable {L X R : List α} {S : ℕ}

theorem pow_take (hW : W = L ++ (List.replicate S X).flatten ++ R) {p : ℕ} (hp : p ≤ S) :
    W.take (L.length + p * X.length) = L ++ (List.replicate p X).flatten := by
  rw [hW, show S = p + (S - p) by omega, flatten_replicate_add]
  rw [show L ++ ((List.replicate p X).flatten ++ (List.replicate (S - p) X).flatten) ++ R
    = (L ++ (List.replicate p X).flatten) ++ ((List.replicate (S - p) X).flatten ++ R)
    by simp only [List.append_assoc]]
  exact List.take_left' (by simp)

theorem pow_drop (hW : W = L ++ (List.replicate S X).flatten ++ R) {p : ℕ} (hp : p ≤ S) :
    W.drop (L.length + p * X.length) = (List.replicate (S - p) X).flatten ++ R := by
  rw [hW, show S = p + (S - p) by omega, flatten_replicate_add]
  rw [show L ++ ((List.replicate p X).flatten ++ (List.replicate (S - p) X).flatten) ++ R
    = (L ++ (List.replicate p X).flatten) ++ ((List.replicate (S - p) X).flatten ++ R)
    by simp only [List.append_assoc]]
  rw [show p + (S - p) - p = S - p by omega]
  exact List.drop_left' (by simp)

theorem pow_win (hW : W = L ++ (List.replicate S X).flatten ++ R) {p w : ℕ} (hpw : p + w ≤ S) :
    win W (L.length + p * X.length) (w * X.length) = (List.replicate w X).flatten := by
  unfold win
  rw [pow_drop hW (by omega), show S - p = w + (S - p - w) by omega, flatten_replicate_add,
    List.append_assoc]
  exact List.take_left' (by simp)

theorem pow_len (hW : W = L ++ (List.replicate S X).flatten ++ R) :
    W.length = L.length + S * X.length + R.length := by
  rw [hW]
  simp only [List.length_append, length_flatten_replicate]

end Win

section Transfer

variable {C : RankCtx α} {θ : ℕ}

theorem getLast?_take' {W : List α} {a : ℕ} (h0 : 0 < a) (ha : a ≤ W.length) :
    (W.take a).getLast? = W[a - 1]? := by
  rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left ha,
    List.getElem?_take_of_lt (by omega)]

theorem head?_drop' (W : List α) (i : ℕ) : (W.drop i).head? = W[i]? := by
  rw [List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero]

theorem OccAt.transfer {W W' : List α} {s e s' a : ℕ} {u : List α}
    (ho : OccAt C θ W a u) (hw : S71b.win W s (e - s) = S71b.win W' s' (e - s))
    (hs : s ≤ a) (hae : a + u.length ≤ e) (he : e ≤ W.length) (he' : s' + (e - s) ≤ W'.length)
    (hL : s < a ∨ (a = 0 ∧ s' = 0)) (hR : a + u.length < e ∨ (e = W.length ∧ s' + (e - s) = W'.length)) :
    OccAt C θ W' (s' + (a - s)) u := by
  obtain ⟨P, S, hl, hP⟩ := ho
  have hPw : P = W.take a := by rw [← hP, hl.prefix_eq]
  have hSw : S = W.drop (a + u.length) := by
    rw [hl.1, ← hP]
    simp [List.append_assoc]
  have hu : S71b.win W a u.length = u := by
    have := win_of_eq hl.1
    rwa [hP] at this
  have hu' : S71b.win W' (s' + (a - s)) u.length = u := by
    have := win_congr (j := a - s) (m := u.length) hw (by omega) he' (by omega)
    rw [show s + (a - s) = a by omega, hu] at this
    exact this.symm
  have hW' : W' = W'.take (s' + (a - s)) ++ u ++ W'.drop (s' + (a - s) + u.length) := by
    have := take_win_drop (W := W') (s := s' + (a - s)) (e := s' + (a - s) + u.length) (by omega)
      (by omega)
    rwa [Nat.add_sub_cancel_left, hu'] at this
  have hmax := hl.2.1
  rw [RankCtx.maxOcc_iff_neighbours] at hmax
  obtain ⟨hf, hlt, hrt⟩ := hmax
  have hget : ∀ t, t < e - s → W'[s' + t]? = W[s + t]? := by
    intro t ht
    have h1 : (S71b.win W s (e - s))[t]? = W[s + t]? := win_get ht
    have h2 : (S71b.win W' s' (e - s))[t]? = W'[s' + t]? := win_get ht
    rw [← h1, ← h2, hw]
  refine ⟨W'.take (s' + (a - s)), W'.drop (s' + (a - s) + u.length),
    ⟨hW', RankCtx.maxOcc_iff_neighbours.mpr ⟨hf, ?_, ?_⟩, hl.2.2⟩,
    by rw [List.length_take]; omega⟩
  · intro c hc
    apply hlt c
    rw [hPw]
    rcases hL with hL | ⟨ha0, hs0⟩
    · rw [getLast?_take' (by omega) (by omega)] at hc
      rw [getLast?_take' (by omega) (by omega), ← hc,
        show s' + (a - s) - 1 = s' + (a - 1 - s) by omega, hget _ (by omega)]
      congr 1
      omega
    · subst ha0
      have : s = 0 := by omega
      subst this hs0
      simp at hc
  · intro d hd
    apply hrt d
    rw [hSw]
    rw [head?_drop'] at hd ⊢
    rcases hR with hR | ⟨heW, heW'⟩
    · rw [← hd, show s' + (a - s) + u.length = s' + (a + u.length - s) by omega,
        hget _ (by omega)]
      congr 1
      omega
    · rcases Nat.lt_or_ge (a + u.length) e with h | h
      · rw [← hd, show s' + (a - s) + u.length = s' + (a + u.length - s) by omega,
          hget _ (by omega)]
        congr 1
        omega
      · rw [List.getElem?_eq_none (by omega)] at hd
        simp at hd

end Transfer

section Ctx

variable {C : RankCtx α}

def LeftContext (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (lo hi : ℕ) (L M u R : List α) :
    Prop :=
  C.LongOcc θ (L ++ M ++ u ++ R) (L ++ M) u R ∧
  (∃ a ∈ C.Root, FracPower a u ∧ lo * a.length < 2 * u.length ∧ 2 * u.length < hi * a.length) ∧
  ∀ (kind : Bool) (seq σ : List ℕ),
    (TState.ofWord C θ (L ++ M ++ u ++ R)).CandLeft C lam m kind seq σ →
    seq[0]? = some (L ++ M).length →
    (∀ i ∈ seq, L.length < i) ∧
    ∀ L' : List α, C.WordHyp θ (L' ++ M ++ u ++ R) →
      (TState.ofWord C θ (L' ++ M ++ u ++ R)).CandLeft C lam m kind
        (seq.map (fun i => i + L'.length - L.length)) (σ.map (fun i => i + L'.length - L.length))

structure Std (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (X : List α) : Prop where
  hm : ∀ p, m p = 1 ∨ m p = 2
  h21 : lam 2 ≤ lam 1
  hlam : C.n + (6 * C.S + 4 * C.τ + 6) ≤ lam 2 + 2
  hgap : lam 2 + 2 * (C.S + C.τ + 1) ≤ lam 1
  hbbb : ∀ i p, 0 < p → ¬ ∀ j, j ≤ p → m (i + j) = m (i + j + p)
  hτ4 : 4 ≤ C.τ
  hθ4 : 4 * C.τ + 1 ≤ θ
  prim : Primitive X
  notRoot : X ∉ C.Root
  r78 : R78 C X

end Ctx

section Decide

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {lo hi : ℕ} {X : List α}
  {tieW : List α → ℕ → Bool}

def LeftEnd (X W : List α) (s a l : ℕ) : Prop :=
  ∃ Suf, (List.replicate 8 X).flatten ++ Suf = win W s (a + l - s)

def RightEnd (X W : List α) (s a e : ℕ) : Prop :=
  ∃ x0, a ≤ x0 ∧ s ≤ x0 ∧ x0 + 8 * X.length = e ∧
    win W x0 (8 * X.length) = (List.replicate 8 X).flatten

theorem win_full {W : List α} {s : ℕ} : win W s (W.length - s) = W.drop s := by
  unfold win
  rw [List.take_of_length_le (by rw [List.length_drop])]

end Decide

section Windows

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {lo hi : ℕ} {X : List α}
  {tieW : List α → ℕ → Bool}

theorem common_lt_two (hC : C.Axioms) (K : Std C θ lam m X) {W Lw Rw : List α} {S a p q : ℕ}
    {u : List α} (hW : W = Lw ++ (List.replicate S X).flatten ++ Rw) (ho : OccAt C θ W a u)
    (hp1 : a ≤ p) (hp2 : Lw.length ≤ p) (hpq : p ≤ q) (hq1 : q ≤ a + u.length)
    (hq2 : q ≤ Lw.length + S * X.length) : q - p < 2 * X.length := by
  obtain ⟨b, hb, hfb, -⟩ := ho.root
  obtain ⟨a₀, a₁, X₁, kr, mm, ha', -, hmm, hrot, -⟩ := K.r78
  have hak : (List.replicate C.τ (a₀ ++ a₁)).flatten <:+: X.rotate kr := by
    rw [hrot]
    exact (pow_infix_block a₀ hmm).trans (List.prefix_append _ _).isInfix
  have hWl := pow_len hW
  have hpX : FracPower X (win W p (q - p)) := by
    refine ⟨S, ?_⟩
    rw [← pow_win hW (p := 0) (w := S) (by omega)]
    simp only [Nat.zero_mul, Nat.add_zero]
    exact win_sub W hp2 (by omega) (by omega)
  have hpc : FracPower b (win W p (q - p)) := by
    apply S71.fracPower_infix hfb
    rw [← ho.win]
    exact win_sub W hp1 (by omega) ho.end_le
  have := frac_window_lt_two hC K.prim K.notRoot ha' hak hb hpX hpc
  rwa [win_length (by omega)] at this

theorem meas_all (hC : C.Axioms) (H : C.WordHyp θ A) {a : ℕ} {u : List α}
    (ho : OccAt C θ A a u) :
    ∃ b ∈ C.Root, FracPower b u ∧ 0 * b.length < 2 * u.length ∧
      2 * u.length < (2 * C.n + 1) * b.length := by
  obtain ⟨P, S, hl, -⟩ := ho
  obtain ⟨b, hb, hfb, hθb⟩ := hl.2.2
  have hsemi := H.semi P u S b hl.1 hl.2.1 hb hfb hθb
  have hbl : 0 < b.length := (hC.root_primitive b hb).length_pos
  have h1 : 1 * b.length ≤ θ * b.length := Nat.mul_le_mul_right _ (by have := H.θ_low; omega)
  refine ⟨b, hb, hfb, by omega, ?_⟩
  have e : (2 * C.n + 1) * b.length = 2 * (C.n * b.length) + b.length := by ring
  omega

end Windows

section C716

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {X : List α} {tieW : List α → ℕ → Bool}

theorem mem_labels_of_canCfg {A : List α} {tie : ℕ → Bool} {a : ℕ}
    (h : a ∈ C.canCfgW θ lam m tie A) : a ∈ (TState.ofWord C θ A).labels :=
  (SideSys.mem_canCfg.mp h).1

theorem canR_of_nil {A : List α} {tie : ℕ → Bool} (h : C.canCfgW θ lam m tie A = []) :
    C.canR θ lam m tie A = A := by
  rw [RankCtx.canR_eq, h]
  exact TState.ofWord_word C θ A

theorem wordHyp_of_scan (hSτ : C.S = C.τ) (hτ : 1 ≤ C.τ) {κ : ℚ}
    (hκ : κ + ((7 * C.τ + 4 : ℕ) : ℚ) ≤ (C.n : ℚ)) {A : List α} (h : A ∈ S47.SCan C κ) :
    C.WordHyp (5 * C.τ + 3) A := by
  refine RankCtx.wordHyp_art hSτ hτ h.1 (fun P u S a hA hM ha hf => ?_)
  have hb := h.2 a ha u (by rw [hA]; exact ⟨P, S, rfl⟩) hf
  have h2 := mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg (α := ℚ) a.length)
  have : ((u.length + (7 * C.τ + 4) * a.length : ℕ) : ℚ) ≤ ((C.n * a.length : ℕ) : ℚ) := by
    push_cast at h2 ⊢
    linarith
  exact_mod_cast this

def NoTurnOfFixed (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (tieW : List α → ℕ → Bool) : Prop :=
  ∀ A : List α, C.WordHyp θ A → C.canR θ lam m (tieW A) A = A → C.canCfgW θ lam m (tieW A) A = []

end C716

section C714

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {X : List α} {tieW : List α → ℕ → Bool}

noncomputable abbrev cfg (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (tieW : List α → ℕ → Bool)
    (A : List α) : List ℕ :=
  C.canCfgW θ lam m (tieW A) A

end C714

end S71c

end BurnsideOdd
