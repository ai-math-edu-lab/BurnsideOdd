import BurnsideOdd.Section71l
import BurnsideOdd.LowRankB

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Rank2

open S71 S71b S71c

variable {α : Type*}

section Letters

theorem exists_shift {L : ℕ} (hL : 0 < L) (r c : ℕ) : ∃ i, i < L ∧ (r + i) % L = c % L := by
  have h1 := Nat.div_add_mod r L
  have h2 : c % L < L := Nat.mod_lt _ hL
  have h3 : r % L < L := Nat.mod_lt _ hL
  by_cases h : r % L ≤ c % L
  · refine ⟨c % L - r % L, by omega, ?_⟩
    have e : r + (c % L - r % L) = c % L + L * (r / L) := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_mod]
  · refine ⟨c % L + L - r % L, by omega, ?_⟩
    have e : r + (c % L + L - r % L) = c % L + L * (r / L + 1) := by
      rw [Nat.mul_add]; omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_mod]

theorem pw_shift {X : List α} {a b : ℕ} (h : a % X.length = b % X.length) (j : ℕ) :
    pw X (a + j) = pw X (b + j) := by
  unfold pw
  rw [Nat.add_mod, h, ← Nat.add_mod]

theorem rep_infix_of_frac {X p : List α} {d : α} {t k : ℕ}
    (hd : List.replicate t d <:+: X.rotate k) (hp : FracPower X p)
    (hlen : X.length + t ≤ p.length + 1) : List.replicate t d <:+: p := by
  rcases Nat.eq_zero_or_pos t with h0 | ht
  · subst h0; exact List.nil_infix
  obtain ⟨r, hr⟩ := hp.letters
  obtain ⟨s, s', hss⟩ := hd
  have hl := congrArg List.length hss
  simp only [List.length_append, List.length_replicate, List.length_rotate] at hl
  have hXl : 0 < X.length := by omega
  have hdj : ∀ j, j < t → pw X (k + s.length + j) = some d := by
    intro j hj
    have e1 : (X.rotate k)[s.length + j]? = some d := by
      rw [← hss, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp; omega)]
      simp [hj]
    rw [← pw_of_lt (by rw [List.length_rotate]; omega), BurnsideOdd.pw_rotate hXl] at e1
    rw [Nat.add_assoc]; exact e1
  obtain ⟨i, hi, hmod⟩ := exists_shift hXl r (k + s.length)
  apply infix_of_getElem (o := i) (by simp; omega)
  intro j hj
  simp only [List.length_replicate] at hj
  rw [hr (i + j) (by omega), ← Nat.add_assoc, pw_shift hmod j, hdj j hj]
  simp [hj]

theorem frac_lt_two_letter {X c p : List α} {d : α} {t k : ℕ}
    (hd : List.replicate t d <:+: X.rotate k)
    (hfree : ∀ w, FracPower c w → ¬ List.replicate t d <:+: w)
    (hpX : FracPower X p) (hpc : FracPower c p) : p.length < 2 * X.length := by
  have hl := hd.length_le
  simp only [List.length_replicate, List.length_rotate] at hl
  by_contra hc
  exact hfree p hpc (rep_infix_of_frac hd hpX (by omega))

end Letters

section Root2

open RankR

variable {m n τ : ℕ}

theorem root_no_letter (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hn : 1 ≤ n) {c w : Wd m}
    (hc : c ∈ (ctxR T).Root) (hw : FracPower c w) (d : Fin m × Bool) :
    ¬ List.replicate τ d <:+: w := by
  intro h
  have hf : FracPower c (List.replicate τ d) := S71.fracPower_infix hw h
  rw [mem_root] at hc
  unfold relDef at hc
  simp only [one_ne_zero, ↓reduceIte] at hc
  obtain ⟨x, e, -, hpx, hx, hfree⟩ := hc
  rw [← TowerGlue.flatten_replicate_inj hn e] at hpx hx hfree
  obtain ⟨r, hr⟩ := hf.letters
  simp only [List.length_replicate] at hr
  have hcl : 0 < c.length := by omega
  have hrd : ∀ i, i < τ → pw c (r + i) = some d := by
    intro i hi
    rw [← hr i hi]
    simp [hi]
  rcases Nat.lt_or_ge c.length τ with hlt | hge
  ·
    have hcd : c = List.replicate c.length d := by
      rw [List.eq_replicate_iff]
      refine ⟨rfl, fun b hb => ?_⟩
      obtain ⟨j, hj, hjb⟩ := List.getElem_of_mem hb
      obtain ⟨i, hi, hmod⟩ := exists_shift hcl r j
      have e1 : pw c (r + i) = c[j]? := by
        unfold pw
        rw [hmod, Nat.mod_eq_of_lt hj]
      rw [hrd i (by omega), List.getElem?_eq_getElem hj, hjb] at e1
      exact (Option.some.inj e1).symm
    have := hpx [d] c.length (by rw [List.flatten_replicate_singleton]; exact hcd)
    omega
  · apply hfree [d] (Low.isReduced_rep 2 d) (by simp) ⟨r, ?_⟩
    rw [List.flatten_replicate_singleton]
    apply infix_of_getElem (o := 0) (by simp; omega)
    intro j hj
    simp only [List.length_replicate] at hj
    have e2 : (c.rotate r)[j]? = some d := by
      rw [← pw_of_lt (by rw [List.length_rotate]; omega), BurnsideOdd.pw_rotate hcl, hrd j hj]
    rw [Nat.zero_add, e2]
    simp [hj]

end Root2

section LetterWords

variable {C : RankCtx α}

def CommonLt2 (C : RankCtx α) (θ : ℕ) (X : List α) : Prop :=
  ∀ (W Lw Rw : List α) (S a p q : ℕ) (u : List α),
    W = Lw ++ (List.replicate S X).flatten ++ Rw → OccAt C θ W a u →
    a ≤ p → Lw.length ≤ p → p ≤ q → q ≤ a + u.length → q ≤ Lw.length + S * X.length →
    q - p < 2 * X.length

theorem commonLt2_of_std (hC : C.Axioms) {θ : ℕ} {lam m : ℕ → ℕ} {X : List α}
    (K : Std C θ lam m X) : CommonLt2 C θ X :=
  fun _ _ _ _ _ _ _ _ hW ho hp1 hp2 hpq hq1 hq2 => common_lt_two hC K hW ho hp1 hp2 hpq hq1 hq2

theorem commonLt2_letter {θ : ℕ} {X : List α} {d : α} {kd : ℕ}
    (hd : List.replicate C.τ d <:+: X.rotate kd)
    (hfree : ∀ c ∈ C.Root, ∀ w, FracPower c w → ¬ List.replicate C.τ d <:+: w) :
    CommonLt2 C θ X := by
  intro W Lw Rw S a p q u hW ho hp1 hp2 hpq hq1 hq2
  obtain ⟨b, hb, hfb, -⟩ := ho.root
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
  have := frac_lt_two_letter hd (hfree b hb) hpX hpc
  rwa [win_length (by omega)] at this

theorem occ_local_letter {X L R x c : List α} {d : α} {kd S : ℕ} (hτ : 1 ≤ C.τ)
    (hd : List.replicate C.τ d <:+: X.rotate kd)
    (hfree : ∀ c ∈ C.Root, ∀ w, FracPower c w → ¬ List.replicate C.τ d <:+: w) (hS : 3 ≤ S)
    (hc : c ∈ C.Root) (hxc : FracPower c x) (hx : x <:+: L ++ (List.replicate S X).flatten ++ R) :
    x <:+: L ++ (List.replicate 2 X).flatten ∨ x <:+: (List.replicate 3 X).flatten ∨
      x <:+: (List.replicate 2 X).flatten ++ R := by
  have hXl : 0 < X.length := by
    have := hd.length_le
    simp only [List.length_replicate, List.length_rotate] at this
    omega
  obtain ⟨S', rfl⟩ : ∃ S', S = S' + 3 := ⟨S - 3, by omega⟩
  obtain ⟨s, t, h⟩ := hx
  have hP := powAt_of_eq (W := L ++ (List.replicate (S' + 3) X).flatten ++ R) rfl
  have hWl : (L ++ (List.replicate (S' + 3) X).flatten ++ R).length =
      L.length + (S' + 3) * X.length + R.length := by
    simp only [List.length_append, length_flatten_replicate]
  have e3 : (S' + 3) * X.length = S' * X.length + 3 * X.length := by ring
  have e1 : (S' + 1) * X.length = S' * X.length + X.length := by ring
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  have hread : ∀ j, j < x.length →
      x[j]? = (L ++ (List.replicate (S' + 3) X).flatten ++ R)[s.length + j]? := by
    intro j hj
    rw [← h, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hj]
  have nowin : ∀ j, L.length ≤ j → j + 2 * X.length ≤ L.length + (S' + 3) * X.length →
      s.length ≤ j → j + 2 * X.length ≤ s.length + x.length → False := by
    intro j h1 h2 h3 h4
    have hwf := win_frac (i := j - L.length) (L := 2 * X.length) hXl hP (by omega)
    have hwin : win (L ++ (List.replicate (S' + 3) X).flatten ++ R) (L.length + (j - L.length))
        (2 * X.length) <:+: x := by
      have hlw := win_length (W := L ++ (List.replicate (S' + 3) X).flatten ++ R)
        (j := L.length + (j - L.length)) (L := 2 * X.length) (by omega)
      apply infix_of_getElem (o := j - s.length) (by rw [hlw]; omega)
      intro t' ht'
      rw [hlw] at ht'
      rw [win_get ht', hread _ (by omega)]
      congr 1
      omega
    have := frac_lt_two_letter hd (hfree c hc) hwf (S71.fracPower_infix hxc hwin)
    rw [win_length (by omega)] at this
    omega
  by_cases c1 : s.length + x.length ≤ L.length + 2 * X.length
  · left
    have e : L ++ (List.replicate (S' + 3) X).flatten ++ R =
        (L ++ (List.replicate 2 X).flatten) ++ ((List.replicate (S' + 1) X).flatten ++ R) := by
      rw [show S' + 3 = 2 + (S' + 1) by omega, flatten_replicate_add]
      simp only [List.append_assoc]
    apply infix_of_getElem (o := s.length)
      (by simp only [List.length_append, length_flatten_replicate]; omega)
    intro j hj
    rw [hread j hj, e, List.getElem?_append_left
      (by simp only [List.length_append, length_flatten_replicate]; omega)]
  by_cases c2 : L.length + (S' + 1) * X.length ≤ s.length
  · right; right
    have e : L ++ (List.replicate (S' + 3) X).flatten ++ R =
        (L ++ (List.replicate (S' + 1) X).flatten) ++ ((List.replicate 2 X).flatten ++ R) := by
      rw [show S' + 3 = (S' + 1) + 2 by omega, flatten_replicate_add]
      simp only [List.append_assoc]
    apply infix_of_getElem (o := s.length - (L.length + (S' + 1) * X.length))
      (by simp only [List.length_append, length_flatten_replicate] at hl ⊢; omega)
    intro j hj
    rw [hread j hj, e, List.getElem?_append_right
      (by simp only [List.length_append, length_flatten_replicate]; omega)]
    congr 1
    simp only [List.length_append, length_flatten_replicate]
    omega
  by_cases c3 : L.length ≤ s.length
  · by_cases c4 : s.length + x.length ≤ L.length + (S' + 3) * X.length
    · right; left
      have hrx : ReadsAt X (s.length - L.length) x := by
        intro j hj
        rw [hread j hj, show s.length + j = L.length + (s.length - L.length + j) by omega,
          hP.2 _ (by omega)]
      have hfx : FracPower X x := fracPower_of_readsAt hXl hrx
      have hx2 := frac_lt_two_letter hd (hfree c hc) hfx hxc
      have hrx' : ReadsAt X ((s.length - L.length) % X.length) x := by
        intro j hj
        rw [hrx j hj]
        apply pw_congr
        rw [Nat.mod_add_mod]
      have hlt := Nat.mod_lt (s.length - L.length) hXl
      obtain ⟨S₁, T₁, hST, -⟩ := split_of_readsAt (K := 3) hrx' (by omega)
      exact ⟨S₁, T₁, hST.symm⟩
    · exact (nowin (L.length + (S' + 1) * X.length) (by omega) (by omega) (by omega)
        (by omega)).elim
  · exact (nowin L.length le_rfl (by omega) (by omega) (by omega)).elim

theorem lemma_7_17_letter {X L₁ R₁ L₂ R₂ : List α} {d : α} {kd N₁ N₂ S : ℕ} {κ : ℚ}
    (hτ : 3 ≤ C.τ) (hd : List.replicate C.τ d <:+: X.rotate kd)
    (hfree : ∀ c ∈ C.Root, ∀ w, FracPower c w → ¬ List.replicate C.τ d <:+: w)
    (ih11 : IH11Prev C X)
    (hA : L₁ ++ (List.replicate N₁ X).flatten ++ R₁ ∈ S47.SCan C κ)
    (hB : L₂ ++ (List.replicate N₂ X).flatten ++ R₂ ∈ S47.SCan C κ)
    (hN₁ : C.τ ≤ N₁) (hN₂ : C.τ ≤ N₂) (hS : C.τ ≤ S) :
    L₁ ++ (List.replicate S X).flatten ++ R₂ ∈ S47.SCan C κ := by
  refine ⟨?_, ?_⟩
  · apply ih11 L₁ ((List.replicate (N₁ - C.τ) X).flatten ++ R₁)
      (L₂ ++ (List.replicate (N₂ - C.τ) X).flatten) R₂ S hS
    · have e : L₁ ++ (List.replicate C.τ X).flatten ++
          ((List.replicate (N₁ - C.τ) X).flatten ++ R₁) =
          L₁ ++ (List.replicate N₁ X).flatten ++ R₁ := by
        conv_rhs => rw [show N₁ = C.τ + (N₁ - C.τ) by omega, flatten_replicate_add]
        simp only [List.append_assoc]
      rw [e]
      exact hA.1
    · have e : L₂ ++ (List.replicate (N₂ - C.τ) X).flatten ++
          (List.replicate C.τ X).flatten ++ R₂ =
          L₂ ++ (List.replicate N₂ X).flatten ++ R₂ := by
        conv_rhs => rw [show N₂ = (N₂ - C.τ) + C.τ by omega, flatten_replicate_add]
        simp only [List.append_assoc]
      rw [e]
      exact hB.1
  · intro c hc x hx hxc
    have hpre : ∀ (L R : List α) (N : ℕ), 2 ≤ N →
        L ++ (List.replicate 2 X).flatten <:+: L ++ (List.replicate N X).flatten ++ R := by
      intro L R N hN
      refine List.IsPrefix.isInfix ⟨(List.replicate (N - 2) X).flatten ++ R, ?_⟩
      rw [show N = 2 + (N - 2) by omega, flatten_replicate_add, Nat.add_sub_cancel_left]
      simp only [List.append_assoc]
    have hsuf : ∀ (L R : List α) (N : ℕ), 2 ≤ N →
        (List.replicate 2 X).flatten ++ R <:+: L ++ (List.replicate N X).flatten ++ R := by
      intro L R N hN
      refine List.IsSuffix.isInfix ⟨L ++ (List.replicate (N - 2) X).flatten, ?_⟩
      rw [show N = (N - 2) + 2 by omega, flatten_replicate_add, Nat.add_sub_cancel]
      simp only [List.append_assoc]
    have hmid : (List.replicate 3 X).flatten <:+: L₁ ++ (List.replicate N₁ X).flatten ++ R₁ := by
      refine List.IsInfix.trans ?_ (List.infix_append L₁ _ R₁)
      refine List.IsPrefix.isInfix ⟨(List.replicate (N₁ - 3) X).flatten, ?_⟩
      rw [← flatten_replicate_add, Nat.add_sub_cancel' (by omega)]
    rcases occ_local_letter (by omega) hd hfree (by omega) hc hxc hx with h | h | h
    · exact hA.2 c hc x (h.trans (hpre L₁ R₁ N₁ (by omega))) hxc
    · exact hA.2 c hc x (h.trans hmid) hxc
    · exact hB.2 c hc x (h.trans (hsuf L₂ R₂ N₂ (by omega))) hxc

end LetterWords

section C716L

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {X : List α} {tieW : List α → ℕ → Bool}

theorem cor_7_16_wordL (hC : C.Axioms) (hX0 : 0 < X.length) (hcom : CommonLt2 C θ X)
    (NB : NamedB C θ lam m 0 (2 * C.n + 1) X tieW) {L₁ R₁ L₂ R₂ : List α} {S : ℕ}
    (hτ : 15 ≤ C.τ) (hS : C.τ ≤ S)
    (H₁ : C.WordHyp θ (L₁ ++ (List.replicate C.τ X).flatten ++ R₁))
    (H₂ : C.WordHyp θ (L₂ ++ (List.replicate C.τ X).flatten ++ R₂))
    (HY : C.WordHyp θ (L₁ ++ (List.replicate S X).flatten ++ R₂))
    (h₁ : C.canCfgW θ lam m (tieW (L₁ ++ (List.replicate C.τ X).flatten ++ R₁))
      (L₁ ++ (List.replicate C.τ X).flatten ++ R₁) = [])
    (h₂ : C.canCfgW θ lam m (tieW (L₂ ++ (List.replicate C.τ X).flatten ++ R₂))
      (L₂ ++ (List.replicate C.τ X).flatten ++ R₂) = []) :
    C.canCfgW θ lam m (tieW (L₁ ++ (List.replicate S X).flatten ++ R₂))
        (L₁ ++ (List.replicate S X).flatten ++ R₂) = [] ∧
      C.canR θ lam m (tieW (L₁ ++ (List.replicate S X).flatten ++ R₂))
        (L₁ ++ (List.replicate S X).flatten ++ R₂) = L₁ ++ (List.replicate S X).flatten ++ R₂ := by
  have DB := fun {W W' : List α} {s e s' a : ℕ} {u : List α} =>
    @decide_eqB α C θ lam m 0 (2 * C.n + 1) X tieW hC NB.std0 NB.can_inv NB.tri_inv NB.right712
      NB.left712 NB.tie NB.thinR NB.thinL W W' s e s' a u
  have hnil : C.canCfgW θ lam m (tieW (L₁ ++ (List.replicate S X).flatten ++ R₂))
      (L₁ ++ (List.replicate S X).flatten ++ R₂) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro a ha
    have hXl := hX0
    obtain ⟨u, ho⟩ := OccAt.of_label hC HY (mem_labels_of_canCfg ha)
    have hmeas := meas_all hC HY ho
    have hYl := pow_len (W := L₁ ++ (List.replicate S X).flatten ++ R₂) rfl
    have h1l := pow_len (W := L₁ ++ (List.replicate C.τ X).flatten ++ R₁) rfl
    have h2l := pow_len (W := L₂ ++ (List.replicate C.τ X).flatten ++ R₂) rfl
    have hend := ho.end_le
    have hτS : C.τ * X.length ≤ S * X.length := Nat.mul_le_mul_right _ hS
    classical
    have hex : ∃ j, a ≤ L₁.length + j * X.length :=
      ⟨a, by have := Nat.le_mul_of_pos_right a hXl; omega⟩
    set j := Nat.find hex with hjdef
    have hj : a ≤ L₁.length + j * X.length := Nat.find_spec hex
    have hjmin : ∀ i, i < j → L₁.length + i * X.length < a := by
      intro i hi
      have := Nat.find_min hex hi
      omega
    by_cases hP : j + 7 ≤ C.τ
    ·
      have e2 : (j + 2) * X.length = j * X.length + 2 * X.length := by ring
      have m2 : (j + 2) * X.length ≤ C.τ * X.length := Nat.mul_le_mul_right _ (by omega)
      have e7 : (C.τ - 7) * X.length + 7 * X.length = C.τ * X.length := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have m7 : j * X.length ≤ (C.τ - 7) * X.length := Nat.mul_le_mul_right _ (by omega)
      have hendu : a + u.length < L₁.length + j * X.length + 2 * X.length := by
        by_contra hc
        have := hcom _ _ _ _ _ (max a L₁.length) (L₁.length + j * X.length + 2 * X.length) _ rfl ho (le_max_left _ _) (le_max_right _ _)
          (by omega) (by omega) (by omega)
        omega
      have hw : win (L₁ ++ (List.replicate S X).flatten ++ R₂) 0
          ((L₁.length + C.τ * X.length) - 0) =
          win (L₁ ++ (List.replicate C.τ X).flatten ++ R₁) 0
            ((L₁.length + C.τ * X.length) - 0) := by
        simp only [Nat.sub_zero]
        unfold win
        simp only [List.drop_zero]
        rw [pow_take rfl hS, pow_take rfl le_rfl]
      have hX7 : win (L₁ ++ (List.replicate S X).flatten ++ R₂)
          (L₁.length + (C.τ - 7) * X.length) (7 * X.length) = (List.replicate 7 X).flatten :=
        pow_win rfl (by omega)
      have key := DB HY H₁ ho hw (Nat.zero_le _) (by omega) (by omega) (by omega)
        (by rcases Nat.eq_zero_or_pos a with h | h
            · exact Or.inr ⟨h, rfl⟩
            · exact Or.inl h) (Or.inl (by omega)) hmeas (Or.inl ⟨rfl, rfl⟩)
        (Or.inr ⟨L₁.length + (C.τ - 7) * X.length, by omega, Nat.zero_le _, by omega, hX7⟩)
        (Or.inr (Or.inr ⟨rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩)
      simp only [Nat.zero_add, Nat.sub_zero] at key
      rw [h₁] at key
      exact List.not_mem_nil (key.mp ha)
    · have hj1 := hjmin (j - 1) (by omega)
      set j' := Nat.findGreatest (fun i => L₁.length + i * X.length ≤ a + u.length) S with hj'def
      have hj'1 : L₁.length + j' * X.length ≤ a + u.length :=
        Nat.findGreatest_spec (P := fun i => L₁.length + i * X.length ≤ a + u.length)
          (Nat.zero_le S) (by omega)
      have hj'S : j' ≤ S := Nat.findGreatest_le S
      have hj'max : j' < S → a + u.length < L₁.length + (j' + 1) * X.length := by
        intro hlt
        have := Nat.findGreatest_is_greatest (P := fun i => L₁.length + i * X.length ≤ a + u.length)
          (n := S) (k := j' + 1) (by omega) (by omega)
        omega
      have hj'ge : min (j - 1) S ≤ j' :=
        Nat.le_findGreatest (min_le_right _ _) (by
          show L₁.length + min (j - 1) S * X.length ≤ a + u.length
          have : min (j - 1) S * X.length ≤ (j - 1) * X.length :=
            Nat.mul_le_mul_right _ (min_le_left _ _)
          omega)
      have hj'7 : 7 ≤ j' := by omega
      have hj'Sx : j' * X.length ≤ S * X.length := Nat.mul_le_mul_right _ hj'S
      by_cases hSc : S - j' + 7 ≤ C.τ
      ·
        have e7 : (S - C.τ) * X.length + 7 * X.length = (S - C.τ + 7) * X.length := by ring
        have m7 : (S - C.τ + 7) * X.length ≤ j' * X.length := Nat.mul_le_mul_right _ (by omega)
        have eS : (S - C.τ) * X.length + C.τ * X.length = S * X.length := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hS]
        have hst : L₁.length + (S - C.τ) * X.length < a := by
          by_contra hc
          have := hcom _ _ _ _ _ (max a L₁.length) (L₁.length + j' * X.length) _ rfl ho
            (le_max_left _ _) (le_max_right _ _) (by omega) hj'1 (by omega)
          omega
        have hd1 : (L₁ ++ (List.replicate S X).flatten ++ R₂).drop
            (L₁.length + (S - C.τ) * X.length) = (List.replicate C.τ X).flatten ++ R₂ := by
          rw [pow_drop rfl (by omega), show S - (S - C.τ) = C.τ by omega]
        have hd2 : (L₂ ++ (List.replicate C.τ X).flatten ++ R₂).drop L₂.length =
            (List.replicate C.τ X).flatten ++ R₂ := by
          rw [List.append_assoc, List.drop_left]
        have hle : L₂.length + ((L₁ ++ (List.replicate S X).flatten ++ R₂).length -
            (L₁.length + (S - C.τ) * X.length)) =
            (L₂ ++ (List.replicate C.τ X).flatten ++ R₂).length := by omega
        have hw : win (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (S - C.τ) * X.length)
            ((L₁ ++ (List.replicate S X).flatten ++ R₂).length -
              (L₁.length + (S - C.τ) * X.length)) =
            win (L₂ ++ (List.replicate C.τ X).flatten ++ R₂) L₂.length
            ((L₁ ++ (List.replicate S X).flatten ++ R₂).length -
              (L₁.length + (S - C.τ) * X.length)) := by
          have hlen : (L₁ ++ (List.replicate S X).flatten ++ R₂).length -
              (L₁.length + (S - C.τ) * X.length) =
              (L₂ ++ (List.replicate C.τ X).flatten ++ R₂).length - L₂.length := by omega
          rw [win_full, hlen, win_full, hd1, hd2]
        have hX7 : win (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (S - C.τ) * X.length) (7 * X.length) = (List.replicate 7 X).flatten :=
          pow_win rfl (by omega)
        have hLE : LeftEnd7 X (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (S - C.τ) * X.length) a u.length := by
          refine ⟨win (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (S - C.τ) * X.length + 7 * X.length)
            (a + u.length - (L₁.length + (S - C.τ) * X.length) - 7 * X.length), ?_⟩
          rw [← hX7, ← win_add]
          congr 1
          omega
        have key := DB HY H₂ ho hw (by omega) (by omega) le_rfl (by omega) (Or.inl hst)
          (by
            rcases Nat.lt_or_ge (a + u.length) (L₁ ++ (List.replicate S X).flatten ++ R₂).length
              with h | h
            · exact Or.inl h
            · exact Or.inr ⟨by omega, hle⟩) hmeas (Or.inr hLE) (Or.inl ⟨rfl, hle⟩)
          (Or.inl ⟨rfl, hle⟩) (Or.inr (Or.inr ⟨rfl, hle⟩))
        rw [h₂] at key
        exact List.not_mem_nil (key.mp ha)
      ·
        have hj'lt : j' < S := by omega
        have hm := hj'max hj'lt
        have hjj : j ≤ j' + 1 := by
          have h3 : (j - 1) * X.length < (j' + 1) * X.length := by omega
          have := Nat.lt_of_mul_lt_mul_right h3
          omega
        have hjS : j + 7 ≤ S := by omega
        have e2 : (j + 2) * X.length = j * X.length + 2 * X.length := by ring
        have m2 : (j + 2) * X.length ≤ S * X.length := Nat.mul_le_mul_right _ (by omega)
        have hendu : a + u.length < L₁.length + j * X.length + 2 * X.length := by
          by_contra hc
          have := hcom _ _ _ _ _ (max a L₁.length) (L₁.length + j * X.length + 2 * X.length) _ rfl ho (le_max_left _ _) (le_max_right _ _)
            (by omega) (by omega) (by omega)
          omega
        have hj'j : j' ≤ j + 1 := by
          have h3 : j' * X.length < (j + 2) * X.length := by omega
          have := Nat.lt_of_mul_lt_mul_right h3
          omega
        obtain ⟨w, hwdef⟩ : ∃ w, w = j + 7 - (j' - 7) := ⟨_, rfl⟩
        obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ = j + 6 - j' := ⟨_, rfl⟩
        have hw15 : w ≤ C.τ := by omega
        have ej1 : (j - 1) * X.length + X.length = j * X.length := by
          rw [← Nat.succ_mul, show (j - 1).succ = j by omega]
        have ej3 : (j - 1 + 3) * X.length = j * X.length + 2 * X.length := by
          rw [show j - 1 + 3 = j + 2 by omega]; ring
        have ej4 : (j + 1) * X.length = j * X.length + X.length := by ring
        have ejp : (j' - 7) * X.length + p₀ * X.length = (j - 1) * X.length := by
          rw [← Nat.add_mul]; congr 1; omega
        have ep1 : (p₀ - 1) * X.length + X.length = p₀ * X.length := by
          rw [← Nat.succ_mul, show (p₀ - 1).succ = p₀ by omega]
        have ep2 : (p₀ - 2) * X.length + X.length = (p₀ - 1) * X.length := by
          rw [← Nat.succ_mul, show (p₀ - 2).succ = p₀ - 1 by omega]
        have ejw : (j' - 7) * X.length + w * X.length = (j + 7) * X.length := by
          rw [← Nat.add_mul]; congr 1; omega
        have ej7 : (j + 7) * X.length = j * X.length + 7 * X.length := by ring
        have ej'7 : (j' - 7) * X.length + 7 * X.length = j' * X.length := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hj'7]
        have m7 : (j + 7) * X.length ≤ S * X.length := Nat.mul_le_mul_right _ hjS
        have mw : w * X.length ≤ C.τ * X.length := Nat.mul_le_mul_right _ hw15
        have sh := fun (p' : ℕ) (hp' : p' + 3 ≤ S) =>
          occ_shift (C := C) (θ := θ) (X := X) (W := L₁ ++ (List.replicate S X).flatten ++ R₂)
            (W' := L₁ ++ (List.replicate S X).flatten ++ R₂) (p := j - 1) (w := 3) (p' := p')
            rfl rfl ho (by omega) hp' (by omega) (by omega)
        have sh₁ := fun (p' : ℕ) (hp' : p' + 3 ≤ C.τ) =>
          occ_shift (C := C) (θ := θ) (X := X) (W := L₁ ++ (List.replicate S X).flatten ++ R₂)
            (W' := L₁ ++ (List.replicate C.τ X).flatten ++ R₁) (p := j - 1) (w := 3) (p' := p')
            rfl rfl ho (by omega) hp' (by omega) (by omega)
        have o1 := sh j (by omega)
        have o2 := sh (j + 1) (by omega)
        have c0 := sh₁ p₀ (by omega)
        have c1 := sh₁ (p₀ - 1) (by omega)
        have c2 := sh₁ (p₀ - 2) (by omega)
        rw [show L₁.length + j * X.length + (a - (L₁.length + (j - 1) * X.length)) =
          a + X.length by omega] at o1
        rw [show L₁.length + (j + 1) * X.length + (a - (L₁.length + (j - 1) * X.length)) =
          a + X.length + X.length by omega] at o2
        have ea : L₁.length + p₀ * X.length + (a - (L₁.length + (j - 1) * X.length)) =
            L₁.length + 0 * X.length + (a - (L₁.length + (j' - 7) * X.length)) := by omega
        rw [ea] at c0
        rw [show L₁.length + (p₀ - 1) * X.length + (a - (L₁.length + (j - 1) * X.length))
          = L₁.length + 0 * X.length + (a - (L₁.length + (j' - 7) * X.length)) - X.length
          by omega] at c1
        rw [show L₁.length + (p₀ - 2) * X.length + (a - (L₁.length + (j - 1) * X.length))
          = L₁.length + 0 * X.length + (a - (L₁.length + (j' - 7) * X.length)) - X.length
            - X.length by omega] at c2
        clear sh sh₁
        have hw : win (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (j' - 7) * X.length)
            ((L₁.length + (j + 7) * X.length) - (L₁.length + (j' - 7) * X.length)) =
            win (L₁ ++ (List.replicate C.τ X).flatten ++ R₁) (L₁.length + 0 * X.length)
            ((L₁.length + (j + 7) * X.length) - (L₁.length + (j' - 7) * X.length)) := by
          rw [show (L₁.length + (j + 7) * X.length) - (L₁.length + (j' - 7) * X.length) =
            w * X.length by omega, pow_win rfl (by omega), pow_win rfl (by omega)]
        have hX7l : win (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (j' - 7) * X.length) (7 * X.length) = (List.replicate 7 X).flatten :=
          pow_win rfl (by omega)
        have hX7r : win (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + j * X.length) (7 * X.length) = (List.replicate 7 X).flatten :=
          pow_win rfl (by omega)
        have hLE : LeftEnd7 X (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (j' - 7) * X.length) a u.length := by
          refine ⟨win (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (j' - 7) * X.length + 7 * X.length)
            (a + u.length - (L₁.length + (j' - 7) * X.length) - 7 * X.length), ?_⟩
          rw [← hX7l, ← win_add]
          congr 1
          omega
        have hp5 : 5 * X.length ≤ p₀ * X.length := Nat.mul_le_mul_right _ (by omega)
        have r1 : L₁.length + (j' - 7) * X.length ≤ L₁.length + j * X.length := by
          clear * - ejp ej1; omega
        have r2 : L₁.length + j * X.length + 7 * X.length = L₁.length + (j + 7) * X.length := by
          clear * - ej7; omega
        have r7 : L₁.length + (j' - 7) * X.length < a := by clear * - ejp hj1; omega
        have r3 : L₁.length + (j' - 7) * X.length ≤ a := le_of_lt r7
        have r8 : a + u.length < L₁.length + (j + 7) * X.length := by
          clear * - hendu ej7 hXl; omega
        have r4 : a + u.length ≤ L₁.length + (j + 7) * X.length := le_of_lt r8
        have r5 : L₁.length + (j + 7) * X.length ≤ (L₁ ++ (List.replicate S X).flatten ++ R₂).length
          := by clear * - m7 hYl; omega
        have r6 : L₁.length + 0 * X.length + ((L₁.length + (j + 7) * X.length) -
            (L₁.length + (j' - 7) * X.length)) ≤ (L₁ ++ (List.replicate C.τ X).flatten ++ R₁).length
          := by clear * - ejw mw h1l; omega
        have rBase : a + X.length + X.length + u.length < L₁.length + (j + 7) * X.length := by
          clear * - hendu ej7 hXl; omega
        have rMid : L₁.length + 0 * X.length + (a - (L₁.length + (j' - 7) * X.length)) - X.length
            - X.length < L₁.length + 0 * X.length + (a - (L₁.length + (j' - 7) * X.length))
              - X.length := by clear * - ejp hj1 hp5 hXl; omega
        have r11 : L₁.length + 0 * X.length + (a - (L₁.length + (j' - 7) * X.length)) - X.length
            < L₁.length + 0 * X.length + (a - (L₁.length + (j' - 7) * X.length)) := by
          clear * - ejp hj1 hp5 hXl; omega
        have r12 : L₁.length + 0 * X.length < L₁.length + 0 * X.length +
            (a - (L₁.length + (j' - 7) * X.length)) - X.length - X.length := by
          clear * - ejp hj1 hp5 hXl; omega
        have rUpper : a < a + X.length := by clear * - hXl; omega
        have rTop : a + X.length < a + X.length + X.length := by clear * - hXl; omega
        have key := DB HY H₁ ho hw r3 r4 r5 r6 (Or.inl r7) (Or.inl r8) hmeas (Or.inr hLE)
          (Or.inr ⟨L₁.length + j * X.length, hj, r1, r2, hX7r⟩)
          (Or.inr (Or.inl (twoAfter_of hC HY (occAt_mem hC HY ho) o1 o2 rUpper rTop rBase)))
          (Or.inr (Or.inl (twoBefore_of hC H₁ (occAt_mem hC H₁ c0) c1 c2 r11 rMid r12)))
        rw [h₁] at key
        exact List.not_mem_nil (key.mp ha)
  exact ⟨hnil, canR_of_nil hnil⟩

end C716L

section Tower

open RankR Ind

variable {m n τ k : ℕ}

theorem ih11_of_parts (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)
    (H : Sec6.Hyp (ctx6 T (tieCR T))) (hT : T.toTower.RelSpecUpTo k)
    (hτ : 15 ≤ τ) (hn : 36 * τ + 16 ≤ n) {A : Wd m} (hA0 : 0 < A.length)
    (hthinR : ThinR (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) A (tieCR T))
    (hthinL : ThinL (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) A (tieCR T))
    (hR7 : Right712At (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) A 7)
    (hL7 : Left712At (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) A 7)
    (hcom : CommonLt2 (ctxR T) (5 * τ + 3) A)
    (h717 : ∀ (L₁ R₁ L₂ R₂ : Wd m) (S : ℕ), τ ≤ S →
      L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈
        S47.SCan (ctxR T) ((n : ℚ) - (8 * (τ : ℚ) + 5) - (2 * (τ : ℚ) + 1)) →
      L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈
        S47.SCan (ctxR T) ((n : ℚ) - (8 * (τ : ℚ) + 5) - (2 * (τ : ℚ) + 1)) →
      L₁ ++ (List.replicate S A).flatten ++ R₂ ∈
        S47.SCan (ctxR T) ((n : ℚ) - (8 * (τ : ℚ) + 5) - (2 * (τ : ℚ) + 1))) :
    ∀ (L₁ R₁ L₂ R₂ : Wd m),
      L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ (rankData T (tieCR T) dec).Can →
      L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ (rankData T (tieCR T) dec).Can →
      ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ (rankData T (tieCR T) dec).Can := by
  intro L₁ R₁ L₂ R₂ h1 h2 N hN
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  rw [memCan_iff_H T (tieCR T) dec H (by omega) (by omega) hT] at h1 h2 ⊢
  obtain ⟨hs1, hf1⟩ := h1
  obtain ⟨hs2, hf2⟩ := h2
  have K₀ := ctxR_std T (by omega) (by omega)
  have NB : NamedB (ctxR T) (5 * (ctxR T).τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) A
      (tieCR T) :=
    ⟨K₀, ctxR_can_winv T, ctxR_tri_winv T, hR7, hL7,
      L510.tieAgree_tieCR T (by omega) (by omega) 0 _, hthinR, hthinL⟩
  have hκ : ((n : ℚ) - (8 * (τ : ℚ) + 5) - (2 * (τ : ℚ) + 1)) +
      ((7 * (ctxR T).τ + 4 : ℕ) : ℚ) ≤ ((ctxR T).n : ℚ) := by
    rw [ctxR_τ, ctxR_n]
    push_cast
    have : (0 : ℚ) ≤ τ := by positivity
    linarith
  have hY := h717 L₁ R₁ L₂ R₂ N hN hs1 hs2
  have hτ1 : 1 ≤ (ctxR T).τ := by rw [ctxR_τ]; omega
  have H₁ := wordHyp_of_scan rfl hτ1 hκ hs1
  have H₂ := wordHyp_of_scan rfl hτ1 hκ hs2
  have HY := wordHyp_of_scan rfl hτ1 hκ hY
  have hfix := L510.noTurnOfFixed (θ := 5 * (ctxR T).τ + 3) (lam := thr n τ) (m := mSeq)
    (tieW := tieCR T) hC (rootNotInv_ctxR T (by omega) hC)
  have r := cor_7_16_wordL hC hA0 hcom NB (S := N) (by rw [ctxR_τ]; omega)
    (by rw [ctxR_τ]; exact hN) H₁ H₂ HY (hfix _ H₁ hf1) (hfix _ H₂ hf2)
  exact ⟨hY, r.2⟩

theorem htop_inv (T : TowerFull m n τ 0 (k : ℕ∞)) (hC : (ctxR T).Axioms) {A : Wd m}
    (htop : (List.replicate n A).flatten ∉ relDef T) :
    (List.replicate n (FreeGroup.invRev A)).flatten ∉ relDef T := by
  intro hm
  have hr : FreeGroup.invRev A ∈ (ctxR T).Root := (mem_root T).2 hm
  have hr' := hC.root_inv _ hr
  rw [ctxR_winv, FreeGroup.invRev_invRev] at hr'
  exact htop ((mem_root T).1 hr')

end Tower

section Rank2Final

open RankR Ind

variable {m n τ : ℕ}

theorem r78_of_cyc {k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (hC : (ctxR T).Axioms) {X c : Wd m}
    (hc : c ∈ (ctxR T).Root) (hτ : 1 ≤ τ) (hcc : CycContains X (List.replicate τ c).flatten) :
    R78 (ctxR T) X := by
  obtain ⟨kk, hkk⟩ := hcc
  obtain ⟨j, k', mm, a₀, a₁, X₁, hrot, ha₁, hmm, hX₁, hmax⟩ :=
    remark_7_8 (hC.root_primitive c hc) hτ hkk
  exact ⟨a₀, a₁, X₁, k', mm, by rw [← hrot]; exact hC.root_rotate c hc j, ha₁, hmm, hX₁, hmax⟩

theorem invRev_replicate (τ : ℕ) (d : Fin m × Bool) :
    FreeGroup.invRev (List.replicate τ d) = List.replicate τ (d.1, !d.2) := by
  simp [FreeGroup.invRev, List.map_replicate, List.reverse_replicate]

end Rank2Final

end Rank2

end BurnsideOdd
