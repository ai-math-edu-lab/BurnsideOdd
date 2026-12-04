import BurnsideOdd.CanAlt
import BurnsideOdd.CloseTurns

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace TurnProp

open S71 S71b S71c L510

variable {α : Type*}

def RunWordHyp (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (tie : ℕ → Bool) (X : List α) : Prop :=
  ∀ j, j ≤ (C.canCfgW θ lam m tie X).length →
    C.WordHyp θ ((TState.ofWord C θ X).run C ((C.canCfgW θ lam m tie X).take j)).word

def RunWordHypR {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)
    (X : Wd m) : Prop :=
  RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW X) X

theorem pw_add_mul (w : List α) (j q : ℕ) : pw w (j + w.length * q) = pw w j := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, pw_add_length, ih]

theorem period_suffix {b₁ b₂ x Y p : List α} (h1 : FracPower b₁ (x ++ p))
    (h2 : FracPower b₂ (Y ++ p)) (hl : b₁.length = b₂.length) (hb : 0 < b₁.length)
    (hp : b₁.length ≤ p.length) (hxY : x.length ≤ Y.length) : x <:+ Y := by
  obtain ⟨r₁, hr₁⟩ := h1.letters
  obtain ⟨r₂, hr₂⟩ := h2.letters
  have key : ∀ i, i < x.length → x[i]? = Y[Y.length - x.length + i]? := by
    intro i hi
    obtain ⟨q, rr, hrr, hq⟩ : ∃ q rr, rr < b₁.length ∧ x.length - i - 1 = b₁.length * q + rr :=
      ⟨(x.length - i - 1) / b₁.length, (x.length - i - 1) % b₁.length, Nat.mod_lt _ hb,
        (Nat.div_add_mod _ _).symm⟩
    have e : b₁.length * (q + 1) = b₁.length * q + b₁.length := Nat.mul_succ _ _
    have hT1 : x.length ≤ i + b₁.length * (q + 1) := by omega
    have hT2 : i + b₁.length * (q + 1) < x.length + b₁.length := by omega
    have c1 : x[i]? = p[i + b₁.length * (q + 1) - x.length]? := by
      calc x[i]? = (x ++ p)[i]? := (List.getElem?_append_left hi).symm
        _ = pw b₁ (r₁ + i) := hr₁ i (by simp only [List.length_append]; omega)
        _ = pw b₁ (r₁ + (i + b₁.length * (q + 1))) := by rw [← Nat.add_assoc, pw_add_mul]
        _ = (x ++ p)[i + b₁.length * (q + 1)]? :=
          (hr₁ _ (by simp only [List.length_append]; omega)).symm
        _ = p[i + b₁.length * (q + 1) - x.length]? := List.getElem?_append_right hT1
    have hj : Y.length - x.length + i < Y.length := by omega
    have c2 : Y[Y.length - x.length + i]? = p[i + b₁.length * (q + 1) - x.length]? := by
      calc Y[Y.length - x.length + i]? = (Y ++ p)[Y.length - x.length + i]? :=
            (List.getElem?_append_left hj).symm
        _ = pw b₂ (r₂ + (Y.length - x.length + i)) :=
          hr₂ _ (by simp only [List.length_append]; omega)
        _ = pw b₂ (r₂ + (Y.length - x.length + i) + b₂.length * (q + 1)) := by
          rw [pw_add_mul]
        _ = (Y ++ p)[Y.length - x.length + i + b₁.length * (q + 1)]? := by
          rw [hr₂ _ (by simp only [List.length_append]; omega), hl, Nat.add_assoc]
        _ = p[i + b₁.length * (q + 1) - x.length]? := by
          rw [List.getElem?_append_right (by omega)]
          congr 1
          omega
    rw [c1, c2]
  have hx : x = Y.drop (Y.length - x.length) := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_drop]
    rcases Nat.lt_or_ge i x.length with h | h
    · exact key i h
    · rw [List.getElem?_eq_none h, List.getElem?_eq_none (by omega)]
  rw [hx]
  exact List.drop_suffix _ _

theorem period_prefix {b₁ b₂ y Y p : List α} (h1 : FracPower b₁ (p ++ y))
    (h2 : FracPower b₂ (p ++ Y)) (hl : b₁.length = b₂.length) (hb : 0 < b₁.length)
    (hp : b₁.length ≤ p.length) (hyY : y.length ≤ Y.length) : y <+: Y := by
  obtain ⟨r₁, hr₁⟩ := h1.letters
  obtain ⟨r₂, hr₂⟩ := h2.letters
  have key : ∀ i, i < y.length → y[i]? = Y[i]? := by
    intro i hi
    obtain ⟨q, rr, hrr, hq⟩ : ∃ q rr, rr < b₁.length ∧ i = b₁.length * q + rr :=
      ⟨i / b₁.length, i % b₁.length, Nat.mod_lt _ hb, (Nat.div_add_mod _ _).symm⟩
    have e : b₁.length * (q + 1) = b₁.length * q + b₁.length := Nat.mul_succ _ _
    set j := p.length + i - b₁.length * (q + 1) with hjdef
    have hj : j < p.length := by omega
    have hj2 : j + b₁.length * (q + 1) = p.length + i := by omega
    have c1 : y[i]? = p[j]? := by
      calc y[i]? = (p ++ y)[p.length + i]? := by
            rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        _ = pw b₁ (r₁ + (p.length + i)) := hr₁ _ (by simp only [List.length_append]; omega)
        _ = pw b₁ (r₁ + j) := by rw [← hj2, ← Nat.add_assoc, pw_add_mul]
        _ = (p ++ y)[j]? := (hr₁ _ (by simp only [List.length_append]; omega)).symm
        _ = p[j]? := List.getElem?_append_left hj
    have c2 : Y[i]? = p[j]? := by
      calc Y[i]? = (p ++ Y)[p.length + i]? := by
            rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        _ = pw b₂ (r₂ + (p.length + i)) := hr₂ _ (by simp only [List.length_append]; omega)
        _ = pw b₂ (r₂ + j) := by rw [← hj2, hl, ← Nat.add_assoc, pw_add_mul]
        _ = (p ++ Y)[j]? := (hr₂ _ (by simp only [List.length_append]; omega)).symm
        _ = p[j]? := List.getElem?_append_left hj
    rw [c1, c2]
  have hy : y = Y.take y.length := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take]
    rcases Nat.lt_or_ge i y.length with h | h
    · rw [if_pos h]; exact key i h
    · rw [if_neg (by omega), List.getElem?_eq_none h]
  rw [hy]
  exact List.take_prefix _ _

theorem win_mid {B P w Q : List α} (h : B = P ++ w ++ Q) {i L : ℕ} (hi : P.length ≤ i)
    (hL : i + L ≤ P.length + w.length) : win B i L = (w.drop (i - P.length)).take L := by
  subst h
  unfold win
  obtain ⟨k, rfl⟩ : ∃ k, i = P.length + k := ⟨i - P.length, by omega⟩
  rw [List.append_assoc, List.drop_append, Nat.add_sub_cancel_left,
    List.drop_eq_nil_of_le (by omega : P.length ≤ P.length + k), List.nil_append,
    List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

theorem win_in {B P w Q : List α} (h : B = P ++ w ++ Q) {i L : ℕ} (hi : P.length ≤ i)
    (hL : i + L ≤ P.length + w.length) : win B i L <:+: w := by
  rw [win_mid h hi hL]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem win_pre {B P w Q : List α} (h : B = P ++ w ++ Q) {L : ℕ}
    (hL : L ≤ w.length) : win B P.length L <+: w := by
  rw [win_mid h le_rfl (by omega), Nat.sub_self, List.drop_zero]
  exact List.take_prefix _ _

theorem win_suf {B P w Q : List α} (h : B = P ++ w ++ Q) {i : ℕ} (hi : P.length ≤ i)
    (hiw : i ≤ P.length + w.length) : win B i (P.length + w.length - i) <:+ w := by
  rw [win_mid h hi (by omega), List.take_of_length_le (by rw [List.length_drop]; omega)]
  exact List.drop_suffix _ _

theorem win_add (B : List α) (i L₁ L₂ : ℕ) :
    win B i (L₁ + L₂) = win B i L₁ ++ win B (i + L₁) L₂ := by
  unfold win
  rw [List.take_add, List.drop_drop]

section Turn

variable {C : RankCtx α}

def TurnCase (C : RankCtx α) (L' D₃ v' E₃ R' a c z U : List α) : Prop :=
  (U.length + z.length ≤ L'.length ∧ z <:+: L') ∨
  (L'.length + D₃.length + v'.length + E₃.length ≤ U.length ∧ z <:+: R') ∨
  (∃ z₁ e, z = z₁ ++ e ∧ z₁ <:+ L' ∧ e.length < (C.S + C.τ + 1) * c.length ∧
    U.length + z.length < L'.length + D₃.length + (C.τ + 1) * a.length) ∨
  (∃ e z₂, z = e ++ z₂ ∧ z₂ <+: R' ∧ e.length < (C.S + C.τ + 1) * c.length ∧
    ¬ (U.length ≤ L'.length + D₃.length ∧ L'.length + D₃.length + v'.length ≤ U.length + z.length)) ∨
  (c.length = a.length ∧ z.length < v'.length + 2 * (C.S * a.length) ∧
    (U.length < L'.length + D₃.length → L'.length + D₃.length - U.length < C.S * a.length) ∧
    (L'.length + D₃.length + v'.length < U.length + z.length →
      U.length + z.length - (L'.length + D₃.length + v'.length) < C.S * a.length))

theorem turn_frac (hC : C.Axioms) (hS1 : 1 ≤ C.S)
    {L u R vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' a : List α}
    (hA : L ++ u ++ R ∈ C.Can) (hM : C.MaxOcc L u R) (ha : a ∈ C.Root) (hv : C.IsCompl a u vv)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hvlen : (C.τ + 1) * a.length ≤ v'.length)
    {c z U V : List α} (hc : c ∈ C.Root) (hz : FracPower c z)
    (hB : L' ++ D₃ ++ v' ++ E₃ ++ R' = U ++ z ++ V) :
    TurnCase C L' D₃ v' E₃ R' a c z U := by
  have hia := hC.root_inv a ha
  have hal := (hC.root_primitive a ha).length_pos
  have hcl := (hC.root_primitive c hc).length_pos
  have hial : (winv C.inv a).length = a.length := winv_length _ _
  obtain ⟨w, hw, hvw⟩ := id hv
  have hcyc : vv ++ winv C.inv u = (List.replicate C.n (winv C.inv a)).flatten := by
    rw [hvw, ← winv_append, hw, winv_pow]
  have hfvv : FracPower (winv C.inv a) vv := ⟨C.n, ⟨[], winv C.inv u, by rw [List.nil_append, hcyc]⟩⟩
  have sD₂ : C.Side D₂ := ⟨D₁, D₂, D₃, T.triD, Or.inr (Or.inl rfl)⟩
  have sD₃ : C.Side D₃ := ⟨D₁, D₂, D₃, T.triD, Or.inr (Or.inr rfl)⟩
  have sE₁ : C.Side E₁ := ⟨E₁, E₂, E₃, T.triE, Or.inl rfl⟩
  have sE₃ : C.Side E₃ := ⟨E₁, E₂, E₃, T.triE, Or.inr (Or.inr rfl)⟩
  have hD₂ : D₂.length < C.S * a.length := by
    have := CanAlt.frac_in_side hC sD₂ hia (S71.fracPower_infix hfvv
      ⟨[], v' ++ E₁, by rw [T.hv]; simp only [List.nil_append, List.append_assoc]⟩) (List.infix_refl _)
    rwa [hial] at this
  have hE₁ : E₁.length < C.S * a.length := by
    have := CanAlt.frac_in_side hC sE₁ hia (S71.fracPower_infix hfvv
      ⟨D₂ ++ v', [], by rw [T.hv]; simp only [List.append_nil]⟩) (List.infix_refl _)
    rwa [hial] at this
  set B := L' ++ D₃ ++ v' ++ E₃ ++ R' with hBdef
  have eD : B = L' ++ D₃ ++ (v' ++ E₃ ++ R') := by rw [hBdef]; simp only [List.append_assoc]
  have ev : B = (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by rw [hBdef]; simp only [List.append_assoc]
  have eE : B = (L' ++ D₃ ++ v') ++ E₃ ++ R' := by rw [hBdef]
  have eLD : B = [] ++ (L' ++ D₃) ++ (v' ++ E₃ ++ R') := by rw [hBdef]; simp only [List.nil_append, List.append_assoc]
  have eER : B = (L' ++ D₃ ++ v') ++ (E₃ ++ R') ++ [] := by rw [hBdef]; simp only [List.append_nil, List.append_assoc]
  have eL : B = [] ++ L' ++ (D₃ ++ v' ++ E₃ ++ R') := by rw [hBdef]; simp only [List.nil_append, List.append_assoc]
  have eR : B = (L' ++ D₃ ++ v' ++ E₃) ++ R' ++ [] := by rw [hBdef, List.append_nil]
  have ez : B = U ++ z ++ V := hB
  have hBl : B.length = L'.length + D₃.length + v'.length + E₃.length + R'.length := by
    rw [hBdef]; simp only [List.length_append]
  have hzl : U.length + z.length ≤ B.length := by
    rw [ez]; simp only [List.length_append]; omega
  obtain ⟨l, hl⟩ : ∃ l, l = L'.length := ⟨_, rfl⟩
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, m₀ = L'.length + D₃.length := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m₁, m₁ = L'.length + D₃.length + v'.length := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = L'.length + D₃.length + v'.length + E₃.length := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = U.length := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = U.length + z.length := ⟨_, rfl⟩
  have zfrac : ∀ i L, s ≤ i → i + L ≤ t → FracPower c (win B i L) := by
    intro i L h1' h2'
    apply S71.fracPower_infix hz
    exact win_in ez (by omega) (by omega)
  have vfrac : ∀ i L, m₀ ≤ i → i + L ≤ m₁ → FracPower (winv C.inv a) (win B i L) := by
    intro i L h1' h2'
    apply S71.fracPower_infix (S71.fracPower_infix hfvv ⟨D₂, E₁, by rw [T.hv]⟩)
    exact win_in ev (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega)
  have wlen : ∀ i L, i + L ≤ B.length → (win B i L).length = L := fun i L h => win_length h
  have hDpart : min t m₀ - max s l < C.S * c.length := by
    rcases Nat.lt_or_ge (max s l) (min t m₀) with hlt | hge
    · have := CanAlt.frac_in_side hC sD₃ hc (zfrac (max s l) (min t m₀ - max s l)
        (le_max_left _ _) (by omega)) (win_in eD (by omega) (by omega))
      rwa [wlen _ _ (by omega)] at this
    · have : 0 < C.S * c.length := Nat.mul_pos (by omega) hcl
      omega
  have hEpart : min t r - max s m₁ < C.S * c.length := by
    rcases Nat.lt_or_ge (max s m₁) (min t r) with hlt | hge
    · have := CanAlt.frac_in_side hC sE₃ hc (zfrac (max s m₁) (min t r - max s m₁)
        (le_max_left _ _) (by omega)) (win_in eE (by simp only [List.length_append]; omega)
          (by simp only [List.length_append]; omega))
      rwa [wlen _ _ (by omega)] at this
    · have : 0 < C.S * c.length := Nat.mul_pos (by omega) hcl
      omega
  have hcpos : 0 < (C.τ + 1) * c.length := Nat.mul_pos (by omega) hcl
  have hapos : 0 < (C.τ + 1) * a.length := Nat.mul_pos (by omega) hal
  have hzw : win B s z.length = z := by rw [hs]; exact win_of_eq ez
  have eSc : (C.S + C.τ + 1) * c.length = C.S * c.length + (C.τ + 1) * c.length := by ring
  have hsplit : ∀ k, k ≤ z.length → z = win B s k ++ win B (s + k) (z.length - k) := by
    intro k hk
    have h := win_add B s k (z.length - k)
    rw [show k + (z.length - k) = z.length by omega, hzw] at h
    exact h
  rcases Nat.lt_or_ge (min t m₁ - max s m₀) ((C.τ + 1) * a.length) with hsmall | hbig
  ·
    have hpart : min t m₁ - max s m₀ < (C.τ + 1) * c.length := by
      rcases Nat.lt_or_ge c.length a.length with hca | hca
      · by_contra hcon
        push Not at hcon
        have e := hC.root_length_eq hc hia (zfrac (max s m₀) (min t m₁ - max s m₀)
          (le_max_left _ _) (by omega)) (vfrac _ _ (le_max_right _ _) (by omega))
          (by rw [wlen _ _ (by omega)]; exact hcon)
        rw [hial] at e
        omega
      · have : (C.τ + 1) * a.length ≤ (C.τ + 1) * c.length := Nat.mul_le_mul_left _ hca
        omega
    have hcover : ¬ (s ≤ m₀ ∧ m₁ ≤ t) := by
      rintro ⟨h1', h2'⟩
      have : min t m₁ - max s m₀ = v'.length := by omega
      omega
    rcases Nat.lt_or_ge l t with htl | htl
    · rcases Nat.lt_or_ge s r with hsr | hsr
      · rcases Nat.lt_or_ge s m₀ with hsm | hsm
        ·
          right; right; left
          rcases Nat.lt_or_ge l s with hls | hls
          · refine ⟨[], z, by simp, List.nil_suffix, by omega, by omega⟩
          · refine ⟨win B s (l - s), win B (s + (l - s)) (z.length - (l - s)),
              hsplit (l - s) (by omega), ?_, ?_, by omega⟩
            · have := win_suf eL (i := s) (by simp) (by simp; omega)
              simpa [hl] using this
            · rw [wlen _ _ (by omega)]
              omega
        ·
          right; right; right; left
          rcases Nat.lt_or_ge t r with htr | htr
          · exact ⟨z, [], by simp, List.nil_prefix, by omega, by omega⟩
          · refine ⟨win B s (r - s), win B (s + (r - s)) (z.length - (r - s)),
              hsplit (r - s) (by omega), ?_, ?_, by omega⟩
            · have := win_pre eR (L := z.length - (r - s)) (by omega)
              simp only [List.length_append] at this
              rwa [show s + (r - s) = L'.length + D₃.length + v'.length + E₃.length by omega]
            · rw [wlen _ _ (by omega)]
              omega
      ·
        right; left
        refine ⟨by omega, ?_⟩
        rw [← hzw]
        exact win_in eR (by simp only [List.length_append]; omega)
          (by simp only [List.length_append]; omega)
    ·
      left
      refine ⟨by omega, ?_⟩
      rw [← hzw]
      exact win_in eL (by simp) (by simp; omega)
  ·
    have hpl := wlen (max s m₀) (min t m₁ - max s m₀) (by omega)
    have hca : c.length = a.length := by
      have e := hC.root_length_eq hia hc (vfrac _ _ (le_max_right _ _) (by omega))
        (zfrac (max s m₀) (min t m₁ - max s m₀) (le_max_left _ _) (by omega))
        (by rw [hpl, hial]; exact hbig)
      rw [e, hial]
    have hcle : c.length ≤ (C.τ + 1) * a.length := by
      rw [hca]; exact Nat.le_mul_of_pos_left _ (by omega)
    have hleft : s < m₀ → m₀ - s < C.S * a.length := by
      intro hsm
      rcases Nat.lt_or_ge s l with hsl | hsl
      · have hx1 : win B s (m₀ - s) <:+ L' ++ D₃ := by
          have := win_suf eLD (i := s) (by simp) (by simp; omega)
          simpa [hm₀] using this
        have hpp : win B s (m₀ - s) ++ win B m₀ (min t m₁ - m₀) =
            win B s ((m₀ - s) + (min t m₁ - m₀)) := by
          rw [win_add, show s + (m₀ - s) = m₀ by omega]
        have hY : FracPower (winv C.inv a)
            ((List.replicate (m₀ - s) (winv C.inv a)).flatten ++ D₂ ++ win B m₀ (min t m₁ - m₀)) := by
          refine ⟨m₀ - s + C.n, ?_⟩
          rw [flatten_replicate_add, List.append_assoc]
          apply List.IsPrefix.isInfix
          apply (List.prefix_append_right_inj _).mpr
          rw [← hcyc, T.hv]
          have hp' : win B m₀ (min t m₁ - m₀) <+: v' := by
            have := win_pre ev (L := min t m₁ - m₀) (by omega)
            simpa [hm₀] using this
          obtain ⟨q, hq⟩ := hp'
          exact ⟨q ++ E₁ ++ winv C.inv u, by rw [← hq]; simp only [List.append_assoc]⟩
        have hx2 := period_suffix (b₁ := c) (zfrac s _ le_rfl (by omega) |> (hpp ▸ ·)) hY
          (by rw [hca, hial]) hcl (by rw [wlen _ _ (by omega)]; omega)
          (by
            rw [wlen _ _ (by omega)]
            simp only [List.length_append, length_flatten_replicate, hial]
            have : m₀ - s ≤ (m₀ - s) * a.length := Nat.le_mul_of_pos_right _ hal
            omega)
        have h435 := hC.lemma_4_35_left a ha L u R vv hA hM hv h1 h2 L' D₁ D₂ D₃ v' E₁ E₂ E₃
          R' T _ _ hx1 hx2
        rw [wlen _ _ (by omega)] at h435
        omega
      · have := CanAlt.frac_in_side hC sD₃ hc (zfrac s (m₀ - s) le_rfl (by omega))
          (win_in eD (by omega) (by omega))
        rw [wlen _ _ (by omega), hca] at this
        exact this
    have hright : m₁ < t → t - m₁ < C.S * a.length := by
      intro htm
      rcases Nat.lt_or_ge r t with hrt | hrt
      · have hy1 : win B m₁ (t - m₁) <+: E₃ ++ R' := by
          have := win_pre eER (L := t - m₁) (by simp only [List.length_append]; omega)
          rw [show (L' ++ D₃ ++ v').length = m₁ by simp only [List.length_append]; omega] at this
          exact this
        have hpp : win B (max s m₀) (m₁ - max s m₀) ++ win B m₁ (t - m₁) =
            win B (max s m₀) ((m₁ - max s m₀) + (t - m₁)) := by
          rw [win_add, show max s m₀ + (m₁ - max s m₀) = m₁ by omega]
        have hY : FracPower (winv C.inv a) (win B (max s m₀) (m₁ - max s m₀) ++
            (E₁ ++ winv C.inv u ++ (List.replicate (t - m₁) (winv C.inv a)).flatten)) := by
          refine ⟨C.n + (t - m₁), ?_⟩
          have hp'' : win B (max s m₀) (m₁ - max s m₀) <:+ v' := by
            have := win_suf ev (i := max s m₀) (by simp only [List.length_append]; omega)
              (by simp only [List.length_append]; omega)
            simpa [hm₁, hm₀, Nat.add_assoc] using this
          obtain ⟨q, hq⟩ := hp''
          refine ⟨D₂ ++ q, [], ?_⟩
          rw [flatten_replicate_add, ← hcyc, T.hv, ← hq]
          simp only [List.append_assoc, List.append_nil]
        have hy2 := period_prefix (b₁ := c) (zfrac (max s m₀) _ (le_max_left _ _) (by omega)
          |> (hpp ▸ ·)) hY (by rw [hca, hial]) hcl (by rw [wlen _ _ (by omega)]; omega)
          (by
            rw [wlen _ _ (by omega)]
            simp only [List.length_append, length_flatten_replicate, hial]
            have : t - m₁ ≤ (t - m₁) * a.length := Nat.le_mul_of_pos_right _ hal
            omega)
        have h435 := hC.lemma_4_35_right a ha L u R vv hA hM hv h1 h2 L' D₁ D₂ D₃ v' E₁ E₂ E₃
          R' T _ _ hy1 hy2
        rw [wlen _ _ (by omega)] at h435
        omega
      · have := CanAlt.frac_in_side hC sE₃ hc (zfrac m₁ (t - m₁) (by omega) (by omega))
          (win_in eE (by simp only [List.length_append]; omega)
            (by simp only [List.length_append]; omega))
        rw [wlen _ _ (by omega), hca] at this
        exact this
    right; right; right; right
    refine ⟨hca, ?_, fun h => by have := hleft (by omega); omega,
      fun h => by have := hright (by omega); omega⟩
    rcases Nat.lt_or_ge s m₀ with h3 | h3 <;> rcases Nat.lt_or_ge m₁ t with h4 | h4
    · have := hleft h3; have := hright h4; omega
    · have := hleft h3; omega
    · have := hright h4; omega
    · omega

theorem cover_remainder (hC : C.Axioms) (hS1 : 1 ≤ C.S)
    {L u R vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' a : List α}
    (hA : L ++ u ++ R ∈ C.Can) (hM : C.MaxOcc L u R) (ha : a ∈ C.Root) (hv : C.IsCompl a u vv)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hvlen : (C.τ + 1) * a.length ≤ v'.length)
    {c z U V : List α} (hc : c ∈ C.Root) (hz : FracPower c z)
    (hB : L' ++ D₃ ++ v' ++ E₃ ++ R' = U ++ z ++ V)
    (hcov1 : U.length ≤ L'.length + D₃.length)
    (hcov2 : L'.length + D₃.length + v'.length ≤ U.length + z.length) :
    c.length = a.length ∧ L'.length + D₃.length - U.length < C.S * a.length ∧
      U.length + z.length - (L'.length + D₃.length + v'.length) < C.S * a.length := by
  have hal := (hC.root_primitive a ha).length_pos
  have hpos : 0 < C.S * a.length := Nat.mul_pos (by omega) hal
  have hp1 : 0 < (C.τ + 1) * a.length := Nat.mul_pos (by omega) hal
  rcases turn_frac hC hS1 hA hM ha hv h1 h2 T hvlen hc hz hB with
    ⟨h, -⟩ | ⟨h, -⟩ | ⟨z₁, e, -, -, -, h⟩ | ⟨e, z₂, -, -, -, h⟩ | ⟨hca, -, hl, hr⟩
  · omega
  · omega
  · omega
  · exact absurd ⟨hcov1, hcov2⟩ h
  · refine ⟨hca, ?_, ?_⟩
    · rcases Nat.lt_or_ge U.length (L'.length + D₃.length) with h | h
      · exact hl h
      · omega
    · rcases Nat.lt_or_ge (L'.length + D₃.length + v'.length) (U.length + z.length) with h | h
      · exact hr h
      · omega

end Turn

end TurnProp

end BurnsideOdd
