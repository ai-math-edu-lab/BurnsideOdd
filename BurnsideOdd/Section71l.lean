import BurnsideOdd.Section71k
import BurnsideOdd.TieAgree
import BurnsideOdd.BlockB
import BurnsideOdd.Assembly

namespace BurnsideOdd

namespace S71c

set_option linter.unusedSectionVars false

open S71 S71b

variable {α : Type*}

section Sorted

theorem succOf_cons' (a c : ℕ) (t : List ℕ) :
    succOf a (c :: t) = if c = a then t.head? else succOf a t := rfl

theorem sorted_succ_le : ∀ {l : List ℕ}, l.Pairwise (· < ·) → ∀ {a b : ℕ}, a ∈ l → b ∈ l → a < b →
    ∃ q, succOf a l = some q ∧ q ≤ b := by
  intro l
  induction l with
  | nil => intro _ a b ha; simp at ha
  | cons c t ih =>
    intro hs a b ha hb hab
    rw [List.pairwise_cons] at hs
    rw [succOf_cons']
    by_cases hca : c = a
    · subst hca
      rw [if_pos rfl]
      have hbt : b ∈ t := by
        rcases List.mem_cons.mp hb with h | h
        · omega
        · exact h
      cases t with
      | nil => simp at hbt
      | cons d t' =>
        refine ⟨d, rfl, ?_⟩
        rcases List.mem_cons.mp hbt with h | h
        · omega
        · have := (List.pairwise_cons.mp hs.2).1 b h; omega
    · rw [if_neg hca]
      have hat : a ∈ t := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h.symm hca
        · exact h
      have hbt : b ∈ t := by
        rcases List.mem_cons.mp hb with h | h
        · subst h; have := hs.1 a hat; omega
        · exact h
      exact ih hs.2 hat hbt hab

theorem sorted_pred_ge : ∀ {l : List ℕ}, l.Pairwise (· < ·) → ∀ {a b : ℕ}, a ∈ l → b ∈ l →
    b < a → ∃ p, succOf p l = some a ∧ b ≤ p := by
  intro l
  induction l with
  | nil => intro _ a b ha; simp at ha
  | cons c t ih =>
    intro hs a b ha hb hba
    rw [List.pairwise_cons] at hs
    have hca : c ≠ a := by
      intro e; subst e
      rcases List.mem_cons.mp hb with h | h
      · omega
      · have := hs.1 b h; omega
    have hat : a ∈ t := (List.mem_cons.mp ha).resolve_left (fun h => hca h.symm)
    cases t with
    | nil => simp at hat
    | cons d t' =>
      have hs2 := List.pairwise_cons.mp hs.2
      by_cases hda : d = a
      · subst hda
        refine ⟨c, by rw [succOf_cons', if_pos rfl]; rfl, ?_⟩
        rcases List.mem_cons.mp hb with h | h
        · omega
        · rcases List.mem_cons.mp h with h' | h'
          · omega
          · have := hs2.1 b h'; omega
      · have hcd : c < d := hs.1 d (by simp)
        obtain ⟨b₀, hb₀, hb₀a, hbb₀⟩ : ∃ b₀, b₀ ∈ d :: t' ∧ b₀ < a ∧ b ≤ b₀ := by
          rcases List.mem_cons.mp hb with h | h
          · subst h
            have hda' : d < a := by
              rcases List.mem_cons.mp hat with h | h
              · exact absurd h.symm hda
              · exact hs2.1 a h
            exact ⟨d, by simp, hda', le_of_lt hcd⟩
          · exact ⟨b, h, hba, le_rfl⟩
        obtain ⟨p, hp, hbp⟩ := ih hs.2 hat hb₀ hb₀a
        have hpm : p ∈ d :: t' := succOf_mem_self _ hp
        have hcp : c ≠ p := by have := hs.1 p hpm; omega
        exact ⟨p, by rw [succOf_cons', if_neg hcp]; exact hp, by omega⟩

end Sorted

section Shift

variable {C : RankCtx α} {θ : ℕ}

theorem occ_shift {X W W' Lw Rw Lw' Rw' v : List α} {S S' p p' w b : ℕ}
    (hW : W = Lw ++ (List.replicate S X).flatten ++ Rw)
    (hW' : W' = Lw' ++ (List.replicate S' X).flatten ++ Rw')
    (ho : OccAt C θ W b v) (hpS : p + w ≤ S) (hpS' : p' + w ≤ S')
    (h1 : Lw.length + p * X.length < b) (h2 : b + v.length < Lw.length + (p + w) * X.length) :
    OccAt C θ W' (Lw'.length + p' * X.length + (b - (Lw.length + p * X.length))) v := by
  have hWl := pow_len hW
  have hW'l := pow_len hW'
  have e1 : (p + w) * X.length = p * X.length + w * X.length := by ring
  have m1 : (p + w) * X.length ≤ S * X.length := Nat.mul_le_mul_right _ hpS
  have m2 : (p' + w) * X.length ≤ S' * X.length := Nat.mul_le_mul_right _ hpS'
  have e2 : (p' + w) * X.length = p' * X.length + w * X.length := by ring
  have hw : win W (Lw.length + p * X.length)
      ((Lw.length + (p + w) * X.length) - (Lw.length + p * X.length)) =
      win W' (Lw'.length + p' * X.length)
        ((Lw.length + (p + w) * X.length) - (Lw.length + p * X.length)) := by
    rw [show (Lw.length + (p + w) * X.length) - (Lw.length + p * X.length) = w * X.length by
      omega, pow_win hW hpS, pow_win hW' hpS']
  exact ho.transfer hw (by omega) (by omega) (by omega) (by omega) (Or.inl h1) (Or.inl h2)

theorem occAt_mem (hC : C.Axioms) {W : List α} (H : C.WordHyp θ W) {b : ℕ} {v : List α}
    (ho : OccAt C θ W b v) : b ∈ (TState.ofWord C θ W).labels := by
  obtain ⟨P, S, hl, hP⟩ := ho
  rw [← hP]; exact (TState.ofWord_occ_of_long hC H hl).1

theorem end_mono {W P v S P' v' S' : List α} (hl : C.LongOcc θ W P v S)
    (hl' : C.LongOcc θ W P' v' S') (hle : P.length ≤ P'.length) :
    P.length + v.length ≤ P'.length + v'.length := by
  rcases Nat.lt_or_ge P.length P'.length with h | h
  · exact (TC.maxOcc_end_lt_of_start_lt (C := C) (hl.1.symm.trans hl'.1) hl.2.1 hl'.2.1 h).le
  · obtain ⟨-, e, -⟩ := C.maxOcc_eq_of_start hl.1 hl'.1 hl.2.1 hl'.2.1 (by omega)
    rw [e]; omega

def TwoAfterW (C : RankCtx α) (θ : ℕ) (W : List α) (a e : ℕ) : Prop :=
  ∃ q j, succOf a (TState.ofWord C θ W).labels = some q ∧
    succOf q (TState.ofWord C θ W).labels = some j ∧
    ∃ v S', C.LongOcc θ W (W.take j) v S' ∧ j + v.length < e

def TwoBeforeW (C : RankCtx α) (θ : ℕ) (W : List α) (s a : ℕ) : Prop :=
  ∃ p p₂, succOf p (TState.ofWord C θ W).labels = some a ∧
    succOf p₂ (TState.ofWord C θ W).labels = some p ∧ s < p₂

theorem twoAfter_of (hC : C.Axioms) {W : List α} (H : C.WordHyp θ W) {a b₁ b₂ e : ℕ}
    {v₁ v₂ : List α} (ha : a ∈ (TState.ofWord C θ W).labels) (h₁ : OccAt C θ W b₁ v₁)
    (h₂ : OccAt C θ W b₂ v₂) (hab : a < b₁) (hb : b₁ < b₂) (he : b₂ + v₂.length < e) :
    TwoAfterW C θ W a e := by
  have hs := TState.ofWord_sorted hC H
  obtain ⟨q, hq, hqb⟩ := sorted_succ_le hs ha (occAt_mem hC H h₁) hab
  have hqm : q ∈ (TState.ofWord C θ W).labels := succOf_mem _ hq
  obtain ⟨j, hj, hjb⟩ := sorted_succ_le hs hqm (occAt_mem hC H h₂) (by omega)
  have hjm : j ∈ (TState.ofWord C θ W).labels := succOf_mem _ hj
  obtain ⟨P, v, S, hl, hP⟩ := RankR.ofWord_label_occ hC H hjm
  obtain ⟨P₂, S₂, hl₂, hP₂⟩ := h₂
  have hm := end_mono hl hl₂ (by omega)
  refine ⟨q, j, hq, hj, v, S, ?_, by omega⟩
  rw [← hP, hl.prefix_eq]; exact hl

theorem twoBefore_of (hC : C.Axioms) {W : List α} (H : C.WordHyp θ W) {a b₁ b₂ s : ℕ}
    {v₁ v₂ : List α} (ha : a ∈ (TState.ofWord C θ W).labels) (h₁ : OccAt C θ W b₁ v₁)
    (h₂ : OccAt C θ W b₂ v₂) (hab : b₁ < a) (hb : b₂ < b₁) (hs₂ : s < b₂) :
    TwoBeforeW C θ W s a := by
  have hs := TState.ofWord_sorted hC H
  obtain ⟨p, hp, hbp⟩ := sorted_pred_ge hs ha (occAt_mem hC H h₁) hab
  have hpm : p ∈ (TState.ofWord C θ W).labels := succOf_mem_self _ hp
  obtain ⟨p₂, hp₂, hbp₂⟩ := sorted_pred_ge hs hpm (occAt_mem hC H h₂) (by omega)
  exact ⟨p, p₂, hp, hp₂, by omega⟩

end Shift

theorem occ_shift_win {X W v : List α} {x0 K b p p' w : ℕ}
    (hX : win W x0 (K * X.length) = (List.replicate K X).flatten)
    (hK : x0 + K * X.length ≤ W.length) (ho : OccAt C θ W b v) (hp : p + w ≤ K)
    (hp' : p' + w ≤ K) (h1 : x0 + p * X.length < b)
    (h2 : b + v.length < x0 + (p + w) * X.length) :
    OccAt C θ W (x0 + p' * X.length + (b - (x0 + p * X.length))) v := by
  have hW := take_win_drop (W := W) (s := x0) (e := x0 + K * X.length) (by omega) hK
  rw [Nat.add_sub_cancel_left, hX] at hW
  have hl : (W.take x0).length = x0 := by rw [List.length_take]; omega
  have := occ_shift (C := C) (θ := θ) hW hW ho hp hp' (by rw [hl]; exact h1)
    (by rw [hl]; exact h2)
  rwa [hl] at this

theorem sparseR_of (hC : C.Axioms) {X L M u M' R Pre : List α}
    (H : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R)))
    (hl : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hreg : Pre ++ (List.replicate 7 X).flatten = L ++ M ++ u ++ M')
    (hpre : (L ++ M).length ≤ Pre.length) (hnT : ¬ L510.TwoAfter C θ L M u M' R) :
    ∀ b v, OccAt C θ (L ++ M ++ u ++ (M' ++ R)) b v → Pre.length + X.length < b →
      b + v.length < Pre.length + 6 * X.length → False := by
  intro b v hov h1 h2
  have hA : L ++ M ++ u ++ (M' ++ R) = Pre ++ (List.replicate 7 X).flatten ++ R := by
    rw [hreg]; simp [List.append_assoc]
  have hlen7 : ((List.replicate 7 X).flatten).length = 7 * X.length := length_flatten_replicate _ _
  have hX : win (L ++ M ++ u ++ (M' ++ R)) Pre.length (7 * X.length) =
      (List.replicate 7 X).flatten := by
    rw [hA, ← hlen7]; exact win_of_eq rfl
  have hK : Pre.length + 7 * X.length ≤ (L ++ M ++ u ++ (M' ++ R)).length := by
    rw [hA]; simp only [List.length_append, hlen7]; omega
  have hXl : 0 < X.length := by
    rcases Nat.eq_zero_or_pos X.length with h | h
    · rw [h] at h1 h2; omega
    · exact h
  have hsh := occ_shift_win (C := C) (θ := θ) (p := 1) (w := 5) (p' := 0) hX hK hov (by omega)
    (by omega) (by omega) (by omega)
  rw [show Pre.length + 0 * X.length + (b - (Pre.length + 1 * X.length)) = b - X.length by
    omega] at hsh
  have hla : (L ++ M).length ∈ (TState.ofWord C θ (L ++ M ++ u ++ (M' ++ R))).labels :=
    (TState.ofWord_occ_of_long hC H hl).1
  have hlen : (L ++ M ++ u ++ M').length = Pre.length + 7 * X.length := by
    rw [← hreg, List.length_append, hlen7]
  apply hnT
  obtain ⟨q, j, hq, hj, w, S', hw, hlt⟩ := twoAfter_of hC H hla hsh hov (by omega) (by omega)
    (e := (L ++ M ++ u ++ M').length) (by omega)
  exact ⟨q, j, hq, hj, w, S', hw, hlt⟩

theorem sparseL_of (hC : C.Axioms) {X L M u M' R Suf : List α}
    (H : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R)))
    (hl : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hreg : (List.replicate 7 X).flatten ++ Suf = M ++ u)
    (hnT : ¬ L510.TwoBefore C θ L M u (M' ++ R)) :
    ∀ b v, OccAt C θ (L ++ M ++ u ++ (M' ++ R)) b v → L.length + X.length < b →
      b + v.length < L.length + 6 * X.length → False := by
  intro b v hov h1 h2
  have hA : L ++ M ++ u ++ (M' ++ R) = L ++ (List.replicate 7 X).flatten ++ (Suf ++ (M' ++ R)) := by
    rw [List.append_assoc L M u, ← hreg]; simp [List.append_assoc]
  have hlen7 : ((List.replicate 7 X).flatten).length = 7 * X.length := length_flatten_replicate _ _
  have hX : win (L ++ M ++ u ++ (M' ++ R)) L.length (7 * X.length) =
      (List.replicate 7 X).flatten := by
    rw [hA, ← hlen7]; exact win_of_eq rfl
  have hK : L.length + 7 * X.length ≤ (L ++ M ++ u ++ (M' ++ R)).length := by
    rw [hA]; simp only [List.length_append, hlen7]; omega
  have hreg' := congrArg List.length hreg
  simp only [List.length_append, hlen7] at hreg'
  have hXl : 0 < X.length := by
    rcases Nat.eq_zero_or_pos X.length with h | h
    · rw [h] at h1 h2; omega
    · exact h
  have hm := occ_shift_win (C := C) (θ := θ) (p := 1) (w := 5) (p' := 0) hX hK hov (by omega)
    (by omega) (by omega) (by omega)
  rw [show L.length + 0 * X.length + (b - (L.length + 1 * X.length)) = b - X.length by
    omega] at hm
  have hp := occ_shift_win (C := C) (θ := θ) (p := 1) (w := 5) (p' := 2) hX hK hov (by omega)
    (by omega) (by omega) (by omega)
  rw [show L.length + 2 * X.length + (b - (L.length + 1 * X.length)) = b + X.length by
    omega] at hp
  have hbu : b + X.length ≤ (L ++ M).length := by
    by_contra hc
    obtain ⟨P₂, S₂, hl₂, hP₂⟩ := hp
    have := TC.maxOcc_end_lt_of_start_lt (C := C) (hl.1.symm.trans hl₂.1) hl.2.1 hl₂.2.1
      (by omega)
    simp only [List.length_append] at this hc
    omega
  have hla : (L ++ M).length ∈ (TState.ofWord C θ (L ++ M ++ u ++ (M' ++ R))).labels :=
    (TState.ofWord_occ_of_long hC H hl).1
  apply hnT
  obtain ⟨p, p₂, h1', h2', h3'⟩ := twoBefore_of hC H hla hov hm (by omega) (by omega)
    (s := L.length) (by omega)
  exact ⟨p, p₂, h1', h2', h3'⟩

section Thin

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {lo hi : ℕ} {X : List α}
  {tieW : List α → ℕ → Bool}

def ThinR (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (lo hi : ℕ) (X : List α)
    (tieW : List α → ℕ → Bool) : Prop :=
  ∀ (L M u M' R L' R' Pre : List α), L = [] → L' = [] →
    C.WordHyp θ (L ++ M ++ u ++ (M' ++ R)) → C.WordHyp θ (L' ++ M ++ u ++ (M' ++ R')) →
    C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R) →
    C.LongOcc θ (L' ++ M ++ u ++ (M' ++ R')) (L' ++ M) u (M' ++ R') →
    C.RightContext θ lam m lo hi (L ++ M) u M' R →
    C.RightContext θ lam m lo hi (L' ++ M) u M' R' →
    Pre ++ (List.replicate 7 X).flatten = L ++ M ++ u ++ M' → (L ++ M).length ≤ Pre.length →
    ¬ (R = [] ∧ R' = []) → ¬ L510.TwoAfter C θ L M u M' R →
    (∀ b v, OccAt C θ (L ++ M ++ u ++ (M' ++ R)) b v → Pre.length + X.length < b →
      b + v.length < Pre.length + 6 * X.length → False) →
    ((L ++ M).length ∈ C.canCfgW θ lam m (tieW (L ++ M ++ u ++ (M' ++ R)))
        (L ++ M ++ u ++ (M' ++ R)) ↔
      (L' ++ M).length ∈ C.canCfgW θ lam m (tieW (L' ++ M ++ u ++ (M' ++ R')))
        (L' ++ M ++ u ++ (M' ++ R')))

def ThinL (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (lo hi : ℕ) (X : List α)
    (tieW : List α → ℕ → Bool) : Prop :=
  ∀ (L M u M' R L' R' Suf : List α), R = [] → R' = [] →
    C.WordHyp θ (L ++ M ++ u ++ (M' ++ R)) → C.WordHyp θ (L' ++ M ++ u ++ (M' ++ R')) →
    C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R) →
    C.LongOcc θ (L' ++ M ++ u ++ (M' ++ R')) (L' ++ M) u (M' ++ R') →
    LeftContext C θ lam m lo hi L M u (M' ++ R) → LeftContext C θ lam m lo hi L' M u (M' ++ R') →
    (List.replicate 7 X).flatten ++ Suf = M ++ u →
    ¬ (L = [] ∧ L' = []) → ¬ L510.TwoBefore C θ L' M u (M' ++ R') →
    (∀ b v, OccAt C θ (L' ++ M ++ u ++ (M' ++ R')) b v → L'.length + X.length < b →
      b + v.length < L'.length + 6 * X.length → False) →
    ((L ++ M).length ∈ C.canCfgW θ lam m (tieW (L ++ M ++ u ++ (M' ++ R)))
        (L ++ M ++ u ++ (M' ++ R)) ↔
      (L' ++ M).length ∈ C.canCfgW θ lam m (tieW (L' ++ M ++ u ++ (M' ++ R')))
        (L' ++ M ++ u ++ (M' ++ R')))

theorem decide_eqB (hC : C.Axioms) (K₀ : TC.Std C)
    (hcan : ∀ Y, C.can (winv C.inv Y) = winv C.inv (C.can Y))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    (hR7 : Right712At C θ lam m lo hi X 7) (hL7 : Left712At C θ lam m lo hi X 7)
    (htie : L510.TieAgree C θ lam m lo hi tieW) (TR : ThinR C θ lam m lo hi X tieW)
    (TL : ThinL C θ lam m lo hi X tieW)
    {W W' : List α} {s e s' a : ℕ} {u : List α}
    (H : C.WordHyp θ W) (H' : C.WordHyp θ W') (ho : OccAt C θ W a u)
    (hw : win W s (e - s) = win W' s' (e - s)) (hs : s ≤ a) (hae : a + u.length ≤ e)
    (he : e ≤ W.length) (he' : s' + (e - s) ≤ W'.length)
    (hL : s < a ∨ (a = 0 ∧ s' = 0))
    (hR : a + u.length < e ∨ (e = W.length ∧ s' + (e - s) = W'.length))
    (hmeas : ∃ b ∈ C.Root, FracPower b u ∧ lo * b.length < 2 * u.length ∧
      2 * u.length < hi * b.length)
    (hLc : (s = 0 ∧ s' = 0) ∨ LeftEnd7 X W s a u.length)
    (hRc : (e = W.length ∧ s' + (e - s) = W'.length) ∨ RightEnd7 X W s a e)
    (hbR : (e = W.length ∧ s' + (e - s) = W'.length) ∨ TwoAfterW C θ W a e ∨ (s = 0 ∧ s' = 0))
    (hbL : (s = 0 ∧ s' = 0) ∨ TwoBeforeW C θ W' s' (s' + (a - s)) ∨
      (e = W.length ∧ s' + (e - s) = W'.length)) :
    (a ∈ C.canCfgW θ lam m (tieW W) W ↔ s' + (a - s) ∈ C.canCfgW θ lam m (tieW W') W') := by
  revert hbR hbL
  obtain ⟨b0, hb0, hfb0, hlo0, hhi0⟩ := hmeas
  have ho' := ho.transfer hw hs hae he he' hL hR
  have hu : win W a u.length = u := ho.win
  have hu' : win W' (s' + (a - s)) u.length = u := ho'.win
  have hcM := win_congr (j := 0) (m := a - s) hw (by omega) he' (by omega)
  have hcM' := win_congr (j := a + u.length - s) (m := e - (a + u.length)) hw (by omega) he'
    (by omega)
  simp only [Nat.add_zero] at hcM
  rw [show s + (a + u.length - s) = a + u.length by omega,
    show s' + (a + u.length - s) = s' + (a - s) + u.length by omega] at hcM'
  have dec : ∀ (V : List α) (t b : ℕ), win V b u.length = u → t ≤ b → b + u.length ≤ t + (e - s) →
      t + (e - s) ≤ V.length →
      V = V.take t ++ win V t (b - t) ++ u ++ (win V (b + u.length) (t + (e - s) - (b + u.length)) ++
        V.drop (t + (e - s))) := by
    intro V t b hub h1 h2 h3
    have e1 := take_win V t (b - t)
    rw [Nat.add_sub_cancel' h1] at e1
    have e2 := win_drop (W := V) (i := b + u.length) (l := t + (e - s) - (b + u.length)) (by omega)
    rw [Nat.add_sub_cancel' h2] at e2
    rw [e1, e2]
    have e3 := take_win_drop (W := V) (s := b) (e := b + u.length) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left, hub] at e3
    exact e3
  have hWd := dec W s a hu hs (by omega) (by omega)
  have hW'd := dec W' s' (s' + (a - s)) hu' (by omega) (by omega) he'
  rw [show s' + (a - s) - s' = a - s by omega, ← hcM,
    show s' + (e - s) - (s' + (a - s) + u.length) = e - (a + u.length) by omega, ← hcM'] at hW'd
  rw [show s + (e - s) = e by omega] at hWd
  set L := W.take s with hLdef
  set M := win W s (a - s) with hMdef
  set M' := win W (a + u.length) (e - (a + u.length)) with hM'def
  set R := W.drop e with hRdef
  set L' := W'.take s' with hL'def
  set R' := W'.drop (s' + (e - s)) with hR'def
  have hLl : L.length = s := by rw [hLdef, List.length_take]; omega
  have hL'l : L'.length = s' := by rw [hL'def, List.length_take]; omega
  have hMl : M.length = a - s := win_length (by omega)
  have hM'l : M'.length = e - (a + u.length) := win_length (by omega)
  have hLM : (L ++ M).length = a := by rw [List.length_append, hLl, hMl]; omega
  have hL'M : (L' ++ M).length = s' + (a - s) := by rw [List.length_append, hL'l, hMl]
  have hX : (L ++ M ++ u ++ M').length = e := by
    simp only [List.length_append]; rw [hLl, hMl, hM'l]; omega
  have hlong : ∀ (V P Q : List α), V = P ++ u ++ Q → OccAt C θ V P.length u →
      C.LongOcc θ V P u Q := by
    intro V P Q hV hoV
    obtain ⟨P₁, Q₁, hl₁, hP₁⟩ := hoV
    have h1 : P₁ = P := by
      rw [← hl₁.prefix_eq, hP₁, hV, List.append_assoc, List.take_left' rfl]
    have h2 : Q₁ = Q := by
      have := hl₁.1.symm.trans hV
      rw [h1] at this
      simpa [List.append_assoc] using this
    rw [← h1, ← h2]
    exact hl₁
  have hlW := hlong W (L ++ M) (M' ++ R) (by rw [hWd]) (by rw [hLM]; exact ho)
  have hlW' := hlong W' (L' ++ M) (M' ++ R') (by rw [hW'd]) (by rw [hL'M]; exact ho')
  have HW : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R)) := by rw [← hWd]; exact H
  have HW' : C.WordHyp θ (L' ++ M ++ u ++ (M' ++ R')) := by rw [← hW'd]; exact H'
  have hlW2 : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R) := by
    rw [← hWd]; exact hlW
  have hlW2' : C.LongOcc θ (L' ++ M ++ u ++ (M' ++ R')) (L' ++ M) u (M' ++ R') := by
    rw [← hW'd]; exact hlW'
  have hMu : win W s (a + u.length - s) = M ++ u := by
    rw [show a + u.length - s = (a - s) + u.length by omega, win_add,
      show s + (a - s) = a by omega, hu]
  clear_value L M M' R L' R'
  have hLs : (s = 0 ∧ s' = 0) → L = [] ∧ L' = [] := fun ⟨h1, h2⟩ =>
    ⟨by rw [hLdef, h1, List.take_zero], by rw [hL'def, h2, List.take_zero]⟩
  have hRe : (e = W.length ∧ s' + (e - s) = W'.length) → R = [] ∧ R' = [] := fun ⟨h1, h2⟩ =>
    ⟨by rw [hRdef, h1, List.drop_length], by rw [hR'def, h2, List.drop_length]⟩
  have regL : LeftEnd7 X W s a u.length → ∃ Suf, (List.replicate 7 X).flatten ++ Suf = M ++ u := by
    rintro ⟨Suf, hSuf⟩
    rw [hMu] at hSuf
    exact ⟨Suf, hSuf⟩
  have regR : RightEnd7 X W s a e →
      (∃ Pre, Pre ++ (List.replicate 7 X).flatten = L ++ M ++ u ++ M' ∧
        (L ++ M).length ≤ Pre.length) ∧
      (∃ Pre, Pre ++ (List.replicate 7 X).flatten = L' ++ M ++ u ++ M' ∧
        (L' ++ M).length ≤ Pre.length) := by
    rintro ⟨x0, hax, hsx, hxe, hX8⟩
    have hPuM : (L ++ M) ++ u ++ M' = W.take e := by
      rw [hWd]
      rw [show L ++ M ++ u ++ (M' ++ R) = ((L ++ M) ++ u ++ M') ++ R by
        simp only [List.append_assoc]]
      rw [List.take_left' (by rw [hX])]
    have hPuM' : (L' ++ M) ++ u ++ M' = W'.take (s' + (e - s)) := by
      rw [hW'd]
      rw [show L' ++ M ++ u ++ (M' ++ R') = ((L' ++ M) ++ u ++ M') ++ R' by
        simp only [List.append_assoc]]
      rw [List.take_left' (by simp only [List.length_append]; rw [hL'l, hMl, hM'l]; omega)]
    have hX8' : win W' (s' + (x0 - s)) (7 * X.length) = (List.replicate 7 X).flatten := by
      rw [← hX8]
      have := win_congr (j := x0 - s) (m := 7 * X.length) hw (by omega) he' (by omega)
      rw [show s + (x0 - s) = x0 by omega] at this
      exact this.symm
    have hreg : W.take x0 ++ (List.replicate 7 X).flatten = (L ++ M) ++ u ++ M' := by
      rw [hPuM, ← hX8, take_win, hxe]
    have hreg' : W'.take (s' + (x0 - s)) ++ (List.replicate 7 X).flatten =
        (L' ++ M) ++ u ++ M' := by
      have hxe' : s' + (x0 - s) + 7 * X.length = s' + (e - s) := by omega
      have t := take_win W' (s' + (x0 - s)) (7 * X.length)
      rw [hX8', hxe'] at t
      rw [hPuM']; exact t
    have l1 : (W.take x0).length = x0 := by rw [List.length_take]; omega
    have l2 : (W'.take (s' + (x0 - s))).length = s' + (x0 - s) := by
      rw [List.length_take]; omega
    have l3 : (L ++ M).length ≤ (W.take x0).length := by rw [l1, hLM]; exact hax
    have l4 : (L' ++ M).length ≤ (W'.take (s' + (x0 - s))).length := by rw [l2, hL'M]; omega
    exact ⟨⟨W.take x0, hreg, l3⟩, ⟨W'.take (s' + (x0 - s)), hreg', l4⟩⟩
  have hLctx : (L = [] ∧ L' = []) ∨ (LeftContext C θ lam m lo hi L M u (M' ++ R) ∧
      LeftContext C θ lam m lo hi L' M u (M' ++ R')) := by
    rcases hLc with h | h
    · exact Or.inl (hLs h)
    · obtain ⟨Suf, hSuf⟩ := regL h
      exact Or.inr ⟨hL7 L M u (M' ++ R) Suf HW (by simpa only [List.append_assoc] using hlW2)
        ⟨b0, hb0, hfb0, hlo0, hhi0⟩ hSuf,
        hL7 L' M u (M' ++ R') Suf HW' (by simpa only [List.append_assoc] using hlW2')
        ⟨b0, hb0, hfb0, hlo0, hhi0⟩ hSuf⟩
  have hRctx : (R = [] ∧ R' = []) ∨ (C.RightContext θ lam m lo hi (L ++ M) u M' R ∧
      C.RightContext θ lam m lo hi (L' ++ M) u M' R') := by
    rcases hRc with h | h
    · exact Or.inl (hRe h)
    · obtain ⟨⟨Pre, hreg, hpre⟩, ⟨Pre', hreg', hpre'⟩⟩ := regR h
      exact Or.inr ⟨hR7 _ u M' R _ HW hlW2 ⟨b0, hb0, hfb0, hlo0, hhi0⟩ hreg hpre,
        hR7 _ u M' R' _ HW' hlW2' ⟨b0, hb0, hfb0, hlo0, hhi0⟩ hreg' hpre'⟩
  have hTA : TwoAfterW C θ W a e → L510.TwoAfter C θ L M u M' R := by
    rintro ⟨q, j, hq, hj, v, S', hv, hlt⟩
    refine ⟨q, j, ?_, ?_, v, S', ?_, ?_⟩
    · rw [← hWd, hLM]; exact hq
    · rw [← hWd]; exact hj
    · rw [← hWd]; exact hv
    · rw [hX]; exact hlt
  have hTB : TwoBeforeW C θ W' s' (s' + (a - s)) → L510.TwoBefore C θ L' M u (M' ++ R') := by
    rintro ⟨p, p₂, hp, hp₂, hlt⟩
    have e : L' ++ M ++ u ++ (M' ++ R') = W' := hW'd.symm
    refine ⟨p, p₂, ?_, ?_, ?_⟩
    · rw [e, hL'M]; exact hp
    · rw [e]; exact hp₂
    · rw [hL'l]; exact hlt
  intro hbR hbL
  have key : (L ++ M).length ∈ C.canCfgW θ lam m (tieW (L ++ M ++ u ++ (M' ++ R)))
      (L ++ M ++ u ++ (M' ++ R)) ↔ (L' ++ M).length ∈ C.canCfgW θ lam m
        (tieW (L' ++ M ++ u ++ (M' ++ R'))) (L' ++ M ++ u ++ (M' ++ R')) := by
    by_cases hok : ((R = [] ∧ R' = []) ∨ L510.TwoAfter C θ L M u M' R) ∧
        ((L = [] ∧ L' = []) ∨ L510.TwoBefore C θ L' M u (M' ++ R'))
    · have ht := htie L M u M' R L' R' HW HW' hlW2 hlW2' hLctx hRctx hok
      refine L510.decide_local (lo := lo) (hi := hi) K₀ hcan htri HW HW' hlW2 hlW2' ?_ ?_ ht
      · rcases hok.1 with h | h
        · exact Or.inl h
        · rcases hRctx with h' | ⟨h1, -⟩
          · exact Or.inl h'
          · exact Or.inr ⟨h1, h⟩
      · rcases hok.2 with h | h
        · exact Or.inl h
        · rcases hLctx with h' | ⟨-, h2⟩
          · exact Or.inl h'
          · exact Or.inr ⟨h2, h⟩
    · rcases not_and_or.mp hok with hno | hno
      · obtain ⟨hne, hnT⟩ := not_or.mp hno
        have hL0 : L = [] ∧ L' = [] := by
          rcases hbR with h | h | h
          · exact absurd (hRe h) hne
          · exact absurd (hTA h) hnT
          · exact hLs h
        obtain ⟨r1, r2⟩ : C.RightContext θ lam m lo hi (L ++ M) u M' R ∧
            C.RightContext θ lam m lo hi (L' ++ M) u M' R' := by
          rcases hRctx with h | h
          · exact absurd h hne
          · exact h
        have hRE : RightEnd7 X W s a e := by
          rcases hRc with h | h
          · exact absurd (hRe h) hne
          · exact h
        obtain ⟨⟨Pre, hreg, hpre⟩, -⟩ := regR hRE
        exact TR L M u M' R L' R' Pre hL0.1 hL0.2 HW HW' hlW2 hlW2' r1 r2 hreg hpre hne hnT
          (sparseR_of hC HW hlW2 hreg hpre hnT)
      · obtain ⟨hne, hnT⟩ := not_or.mp hno
        have hR0 : R = [] ∧ R' = [] := by
          rcases hbL with h | h | h
          · exact absurd (hLs h) hne
          · exact absurd (hTB h) hnT
          · exact hRe h
        obtain ⟨l1, l2⟩ : LeftContext C θ lam m lo hi L M u (M' ++ R) ∧
            LeftContext C θ lam m lo hi L' M u (M' ++ R') := by
          rcases hLctx with h | h
          · exact absurd h hne
          · exact h
        have hLE : LeftEnd7 X W s a u.length := by
          rcases hLc with h | h
          · exact absurd (hLs h) hne
          · exact h
        obtain ⟨Suf, hSuf⟩ := regL hLE
        exact TL L M u M' R L' R' Suf hR0.1 hR0.2 HW HW' hlW2 hlW2' l1 l2 hSuf hne hnT
          (sparseL_of hC HW' hlW2' hSuf hnT)
  rw [← hWd, ← hW'd, hLM, hL'M] at key
  exact key

end Thin

section C716B

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {lo hi : ℕ} {X : List α}
  {tieW : List α → ℕ → Bool}

structure NamedB (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (lo hi : ℕ) (X : List α)
    (tieW : List α → ℕ → Bool) : Prop where
  std0 : TC.Std C
  can_inv : ∀ Y, C.can (winv C.inv Y) = winv C.inv (C.can Y)
  tri_inv : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃)
  right712 : Right712At C θ lam m lo hi X 7
  left712 : Left712At C θ lam m lo hi X 7
  tie : L510.TieAgree C θ lam m lo hi tieW
  thinR : ThinR C θ lam m lo hi X tieW
  thinL : ThinL C θ lam m lo hi X tieW

end C716B

section Tower

open RankR Ind

variable {m n τ k : ℕ}

theorem r78_of' (T : TowerFull m n τ 0 (k : ℕ∞))
    (hr78 : k < 2 → ∀ X : Wd m, Primitive X → CycRed X →
      (∀ j, 1 ≤ j → j ≤ k → (List.replicate n X).flatten ∉ T.Rel j) →
      (List.replicate n X).flatten ∉ relDef T → R78 (ctxR T) X)
    (hC : (ctxR T).Axioms) (hn : 1 ≤ n) (hτ : 2 ≤ τ) {X : Wd m} (hp : Primitive X)
    (hc : CycRed X) {W : Wd m} (hW : W ∈ T.Can k) (hXW : (List.replicate τ X).flatten <:+: W)
    (hlow : ∀ j, 1 ≤ j → j ≤ k → (List.replicate n X).flatten ∉ T.Rel j)
    (htop : (List.replicate n X).flatten ∉ relDef T) : R78 (ctxR T) X := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · exact hr78 hk X hp hc hlow htop
  · exact r78_ctxR T hk hC hn hτ (cycl_of T (by omega) hn hp hc hW hXW hlow) hp hlow htop

theorem std_inv (T : TowerFull m n τ 0 (k : ℕ∞))
    (hr78 : k < 2 → ∀ X : Wd m, Primitive X → CycRed X →
      (∀ j, 1 ≤ j → j ≤ k → (List.replicate n X).flatten ∉ T.Rel j) →
      (List.replicate n X).flatten ∉ relDef T → R78 (ctxR T) X)
    (hC : (ctxR T).Axioms) (hτ : 4 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m} (hp : Primitive X)
    (hc : CycRed X) {W : Wd m} (hW : W ∈ T.Can k) (hXW : (List.replicate τ X).flatten <:+: W)
    (hlow : ∀ j, 1 ≤ j → j ≤ k → (List.replicate n X).flatten ∉ T.Rel j)
    (htop : (List.replicate n X).flatten ∉ relDef T) :
    Std (ctxR T) (5 * τ + 3) (thr n τ) mSeq (winv (ctxR T).inv X) := by
  rw [ctxR_winv]
  have hp' := S41.primitive_invRev hp
  have hc' := S41.cycRed_invRev hc
  have hW' : FreeGroup.invRev W ∈ T.Can k := by
    have hW0 : W ∈ (ctxR T).Can := by rw [ctxR_Can]; exact hW
    have := hC.can_mem (winv (ctxR T).inv W)
    rw [ctxR_can_winv, hC.can_of_mem W hW0, ctxR_winv, ctxR_Can] at this
    exact this
  have hXW' : (List.replicate τ (FreeGroup.invRev X)).flatten <:+: FreeGroup.invRev W := by
    rw [← S41.invRev_pow]; exact S41.infix_invRev hXW
  have hlow' : ∀ j, 1 ≤ j → j ≤ k →
      (List.replicate n (FreeGroup.invRev X)).flatten ∉ T.Rel j := by
    intro j hj1 hj hm
    rw [← S41.invRev_pow] at hm
    apply hlow j hj1 hj
    have := T.toTower.ih3_inv j (by exact_mod_cast hj) _ hm
    rwa [FreeGroup.invRev_invRev] at this
  have htop' : (List.replicate n (FreeGroup.invRev X)).flatten ∉ relDef T := by
    intro hm
    have hr : FreeGroup.invRev X ∈ (ctxR T).Root := (mem_root T).2 hm
    have hr' := hC.root_inv _ hr
    rw [ctxR_winv, FreeGroup.invRev_invRev] at hr'
    exact htop ((mem_root T).1 hr')
  exact std_of T hτ hn hp' htop'
    (r78_of' T hr78 hC (by omega) (by omega) hp' hc' hW' hXW' hlow' htop')

end Tower

end S71c

end BurnsideOdd
