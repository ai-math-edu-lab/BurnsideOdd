import BurnsideOdd.Influence

namespace BurnsideOdd

variable {α : Type*}

theorem winv_winv {inv : α → α} (h : ∀ x, inv (inv x) = x) (w : List α) :
    winv inv (winv inv w) = w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    have e : a :: t = [a] ++ t := rfl
    rw [e, winv_append, winv_append, ih]
    simp [winv, h]

theorem fracPower_winv {a u : List α} (inv : α → α) (h : FracPower a u) :
    FracPower (winv inv a) (winv inv u) := by
  obtain ⟨n, s, t, hst⟩ := h
  refine ⟨n, winv inv t, winv inv s, ?_⟩
  rw [← winv_pow, ← hst, winv_append, winv_append, List.append_assoc]

namespace RankCtx

variable {C : RankCtx α}

theorem Axioms.isFrac_winv (hC : C.Axioms) {u : List α} (h : C.IsFrac u) :
    C.IsFrac (winv C.inv u) := by
  obtain ⟨a, ha, hu⟩ := h
  exact ⟨winv C.inv a, hC.root_inv a ha, fracPower_winv C.inv hu⟩

theorem Axioms.maxOcc_winv (hC : C.Axioms) {L u R : List α} (h : C.MaxOcc L u R) :
    C.MaxOcc (winv C.inv R) (winv C.inv u) (winv C.inv L) := by
  refine ⟨hC.isFrac_winv h.1, ?_⟩
  intro x y L₀ R₀ hL hR hfr
  have hR' : R = winv C.inv x ++ winv C.inv L₀ := by
    rw [← winv_append, ← hL, winv_winv hC.inv_inv]
  have hL' : L = winv C.inv R₀ ++ winv C.inv y := by
    rw [← winv_append, ← hR, winv_winv hC.inv_inv]
  have hfr' : C.IsFrac (winv C.inv y ++ u ++ winv C.inv x) := by
    have h3 := hC.isFrac_winv hfr
    rw [winv_append, winv_append, winv_winv hC.inv_inv, ← List.append_assoc] at h3
    exact h3
  have h2 := h.2 (winv C.inv y) (winv C.inv x) (winv C.inv R₀) (winv C.inv L₀) hL' hR' hfr'
  constructor
  · have hl := winv_length C.inv x
    rw [h2.2] at hl
    exact List.eq_nil_of_length_eq_zero hl.symm
  · have hl := winv_length C.inv y
    rw [h2.1] at hl
    exact List.eq_nil_of_length_eq_zero hl.symm

theorem Axioms.overlap_lt_left (hC : C.Axioms) {Y q c p X a b : List α}
    (hmax : C.MaxOcc (Y ++ q) (c ++ p) X) (hq : q ≠ [])
    (ha : a ∈ C.Root) (hza : FracPower a (c ++ p))
    (hb : b ∈ C.Root) (hub : FracPower b (q ++ c)) :
    c.length < 2 * max a.length b.length ∧
      c.length < (C.τ + 1) * min a.length b.length := by
  have hm := hC.maxOcc_winv hmax
  rw [winv_append, winv_append] at hm
  have hq' : winv C.inv q ≠ [] := by
    intro h
    have hl := winv_length C.inv q
    rw [h] at hl
    exact hq (List.eq_nil_of_length_eq_zero hl.symm)
  have h1 : FracPower (winv C.inv a) (winv C.inv p ++ winv C.inv c) := by
    rw [← winv_append]
    exact fracPower_winv C.inv hza
  have h2 : FracPower (winv C.inv b) (winv C.inv c ++ winv C.inv q) := by
    rw [← winv_append]
    exact fracPower_winv C.inv hub
  have h3 := hC.overlap_lt hm hq' (hC.root_inv a ha) h1 (hC.root_inv b hb) h2
  rw [winv_length, winv_length, winv_length] at h3
  exact h3

theorem Axioms.root_length_eq (hC : C.Axioms) {y b c : List α} (hb : b ∈ C.Root)
    (hc : c ∈ C.Root) (hyb : FracPower b y) (hyc : FracPower c y)
    (hlen : (C.τ + 1) * b.length ≤ y.length) : c.length = b.length := by
  have hbp := hC.root_primitive b hb
  have hcp := hC.root_primitive c hc
  have hbl := hbp.length_pos
  have hcl := hcp.length_pos
  have e : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  rcases Nat.lt_or_ge (C.τ * b.length) c.length with hbig | hsmall
  ·
    exfalso
    obtain ⟨ρ, hρ⟩ := hyb.letters
    obtain ⟨r, hr⟩ := hyc.letters
    have hl : (List.replicate C.τ (b.rotate ρ)).flatten.length = C.τ * b.length := by
      rw [length_flatten_replicate, List.length_rotate]
    have hpre : (List.replicate C.τ (b.rotate ρ)).flatten <+: c.rotate r := by
      refine prefix_of_getElem? ?_ ?_
      · rw [hl, List.length_rotate]
        omega
      · intro i hi
        have hi' : i < C.τ * b.length := by
          rw [hl] at hi
          exact hi
        have hiy : i < y.length := by omega
        have hic : i < (c.rotate r).length := by
          rw [List.length_rotate]
          omega
        rw [List.getElem?_eq_getElem hi, ← pw_of_lt hic, pw_rotate hcl, ← hr i hiy, hρ i hiy,
          ← pw_rotate hbl]
        exact (getElem?_flatten_replicate _ i (List.getElem?_eq_getElem hi)).symm
    exact hC.cor_4_6 (b.rotate ρ) (hC.root_rotate b hb ρ) (c.rotate r) (hC.root_rotate c hc r)
      hpre.isInfix
  · obtain ⟨k, hk⟩ := common_frac_power hbp hcp hyb hyc (by omega)
    rw [hk, List.length_rotate]

end RankCtx

end BurnsideOdd
