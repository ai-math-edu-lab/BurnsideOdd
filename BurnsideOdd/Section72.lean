import BurnsideOdd.Section44
import BurnsideOdd.Section72Words
import BurnsideOdd.Section8b

namespace BurnsideOdd

namespace S72

variable {m n τ δ : ℕ} {R : ℕ∞}

section Words

variable {α : Type*}

theorem infix_append_split {u P Q : List α} (h : u <:+: P ++ Q) :
    ∃ u₁ u₂, u = u₁ ++ u₂ ∧ u₁ <:+: P ∧ u₂ <:+: Q := by
  obtain ⟨s, t, hst⟩ := h
  rw [List.append_assoc] at hst
  rcases List.append_eq_append_iff.mp hst with ⟨a', hA', hvt⟩ | ⟨c', hs', hB'⟩
  · rcases List.append_eq_append_iff.mp hvt with ⟨a'', ha', -⟩ | ⟨c', hv', hB'⟩
    · exact ⟨u, [], by simp, ⟨s, a'', by rw [hA', ha', List.append_assoc]⟩, List.nil_infix⟩
    · exact ⟨a', c', hv', ⟨s, [], by rw [hA', List.append_nil]⟩,
        ⟨[], t, by rw [hB', List.nil_append]⟩⟩
  · exact ⟨[], u, by simp, List.nil_infix, ⟨c', t, by rw [hB', List.append_assoc]⟩⟩

theorem infix_append3_split {u P₁ P₂ P₃ : List α} (h : u <:+: P₁ ++ P₂ ++ P₃) :
    ∃ u₁ u₂ u₃, u = u₁ ++ u₂ ++ u₃ ∧ u₁ <:+: P₁ ∧ u₂ <:+: P₂ ∧ u₃ <:+: P₃ := by
  obtain ⟨v, u₃, e, hv, h₃⟩ := infix_append_split h
  obtain ⟨u₁, u₂, e', h₁, h₂⟩ := infix_append_split hv
  exact ⟨u₁, u₂, u₃, by rw [e, e'], h₁, h₂, h₃⟩

theorem common_infix_left {P x Q P' y Q' : List α} (h : P ++ x ++ Q = P' ++ y ++ Q')
    (hP : P.length ≤ P'.length) :
    ∃ z, z <:+: x ∧ z <:+: y ∧ x.length ≤ z.length + P'.length + Q'.length := by
  have p1 : P <+: P' ++ y ++ Q' := by rw [← h, List.append_assoc]; exact List.prefix_append _ _
  have p2 : P' <+: P' ++ y ++ Q' := by rw [List.append_assoc]; exact List.prefix_append _ _
  obtain ⟨P₂, hP₂⟩ := List.prefix_of_prefix_length_le p1 p2 hP
  rw [← hP₂] at h
  simp only [List.append_assoc] at h
  have h1 := List.append_cancel_left h
  have lP : P'.length = P.length + P₂.length := by rw [← hP₂, List.length_append]
  rcases Nat.le_total x.length P₂.length with hx | hx
  · exact ⟨[], List.nil_infix, List.nil_infix, by simp; omega⟩
  · have q1 : P₂ <+: P₂ ++ (y ++ Q') := List.prefix_append _ _
    have q2 : x <+: P₂ ++ (y ++ Q') := by rw [← h1]; exact List.prefix_append _ _
    obtain ⟨x₂, hx₂⟩ := List.prefix_of_prefix_length_le q1 q2 hx
    rw [← hx₂, List.append_assoc] at h1
    have h2 := List.append_cancel_left h1
    have lx : x.length = P₂.length + x₂.length := by rw [← hx₂, List.length_append]
    rcases Nat.le_total x₂.length y.length with hy | hy
    · have r1 : x₂ <+: y ++ Q' := by rw [← h2]; exact List.prefix_append _ _
      have r2 : y <+: y ++ Q' := List.prefix_append _ _
      have hxy : x₂ <+: y := List.prefix_of_prefix_length_le r1 r2 hy
      exact ⟨x₂, ⟨P₂, [], by rw [List.append_nil, hx₂]⟩, hxy.isInfix, by omega⟩
    · have r1 : x₂ <+: y ++ Q' := by rw [← h2]; exact List.prefix_append _ _
      have r2 : y <+: y ++ Q' := List.prefix_append _ _
      obtain ⟨x₃, hx₃⟩ := List.prefix_of_prefix_length_le r2 r1 hy
      rw [← hx₃, List.append_assoc] at h2
      have h3 := List.append_cancel_left h2
      have l3 := congrArg List.length h3
      simp only [List.length_append] at l3
      have lx₂ : x₂.length = y.length + x₃.length := by rw [← hx₃, List.length_append]
      exact ⟨y, ⟨P₂, x₃, by rw [← hx₂, ← hx₃, List.append_assoc]⟩, List.infix_refl _, by omega⟩

theorem common_infix {P x Q P' y Q' : List α} (h : P ++ x ++ Q = P' ++ y ++ Q') :
    ∃ z, z <:+: x ∧ z <:+: y ∧ x.length ≤ z.length + P'.length + Q'.length := by
  rcases Nat.le_total P.length P'.length with hP | hP
  · exact common_infix_left h hP
  · obtain ⟨z, h1, h2, h3⟩ := common_infix_left h.symm hP
    have l := congrArg List.length h
    simp only [List.length_append] at l
    exact ⟨z, h2, h1, by omega⟩

theorem pow_infix_rotate_pow (Y : List α) (j k : ℕ) :
    (List.replicate k Y).flatten <:+: (List.replicate (k + 1) (Y.rotate j)).flatten := by
  rw [List.rotate_eq_drop_append_take_mod, Sec72.pow_split]
  refine ⟨Y.drop (j % Y.length), Y.take (j % Y.length), ?_⟩
  rw [List.take_append_drop]

theorem pow_infix_of_long {Y z : List α} {L k : ℕ} (hY : Y ≠ [])
    (hz : z <:+: (List.replicate L Y).flatten) (hlen : (k + 1) * Y.length ≤ z.length) :
    (List.replicate k Y).flatten <:+: z := by
  obtain ⟨j, hj⟩ := S44.rot_pow_prefix (List.length_pos_iff.mpr hY) ⟨L, hz⟩ hlen
  exact (pow_infix_rotate_pow Y j k).trans hj.isInfix

theorem fw_power {a Y z : List α} {L : ℕ} (hpa : Primitive a) (hY : Y ≠ [])
    (hz : FracPower a z) (hocc : z <:+: (List.replicate L Y).flatten)
    (hlen : Y.length + a.length ≤ z.length) :
    ∃ c s, Y = (List.replicate s (a.rotate c)).flatten := by
  have hp := hpa.length_pos
  obtain ⟨p, hpdef⟩ : ∃ p, p = a.length := ⟨_, rfl⟩
  rw [← hpdef] at hp hlen
  have hXpos : 0 < Y.length := List.length_pos_iff.mpr hY
  obtain ⟨r, hr⟩ := hz.letters
  obtain ⟨r', hr'⟩ := FracPower.letters (a := Y) (u := z) ⟨L, hocc⟩
  have hg0 : 0 < Nat.gcd p Y.length := Nat.gcd_pos_of_pos_left _ hp
  obtain ⟨hxg, hxy⟩ := lemma_4_9 (x := fun i => pw a (r + i)) (y := fun i => pw Y (r' + i))
    (p := p) (q := Y.length) (N := z.length) hp hXpos
    (fun i => by
      show pw a (r + (i + p)) = pw a (r + i)
      rw [← Nat.add_assoc, hpdef, pw_add_length])
    (fun i => by
      show pw Y (r' + (i + Y.length)) = pw Y (r' + i)
      rw [← Nat.add_assoc, pw_add_length])
    (fun i hi => (hr i hi).symm.trans (hr' i hi)) (by omega)
  have hgp : Nat.gcd p Y.length = p := by
    by_contra hne
    have hle := Nat.le_of_dvd hp (Nat.gcd_dvd_left p Y.length)
    exact hpa.minimal_period_shift r _ hg0 (by omega) hxg
  obtain ⟨s, hs⟩ : p ∣ Y.length := by
    have := Nat.gcd_dvd_right p Y.length
    rw [hgp] at this
    exact this
  have hxy' : ∀ i, pw a (r + i) = pw Y (r' + i) := hxy
  refine ⟨r + r' * (Y.length - 1), s, ?_⟩
  apply Sec72.eq_pow_of_reads (by rw [List.length_rotate, ← hpdef, hs, Nat.mul_comm])
  intro j hj
  have hmul : r' * Y.length = r' * (Y.length - 1) + r' := by
    have h : Y.length = (Y.length - 1) + 1 := by omega
    conv_lhs => rw [h]
    ring
  have e1 := hxy' (j + r' * (Y.length - 1))
  have e2 := periodic_add_mul (x := pw Y) (pw_add_length Y) j r'
  rw [show r' + (j + r' * (Y.length - 1)) = j + r' * Y.length by omega, e2] at e1
  rw [← pw_of_lt hj, ← e1, Sec72.pw_rotate]
  congr 1
  omega

theorem reflect_adjacent {f : ℕ → Option α} (inv : α → α) (hinv : ∀ c, inv c ≠ c) {ℓ : ℕ}
    (hℓ : 0 < ℓ) (hper : ∀ x, f (x + ℓ) = f x) {x₀ y₀ : ℕ} (hxy : x₀ + 2 * ℓ + 1 ≤ y₀)
    (hsome : ∀ j, j ≤ ℓ → f (x₀ + j) ≠ none)
    (hrefl : ∀ j, j ≤ ℓ → f (y₀ - j) = (f (x₀ + j)).map inv) :
    ∃ x c, x₀ ≤ x ∧ x ≤ x₀ + ℓ ∧ f x = some c ∧ f (x + 1) = some (inv c) := by
  obtain ⟨D, hD⟩ : ∃ D, D = y₀ - x₀ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = D % ℓ := ⟨_, rfl⟩
  have hrl : r < ℓ := by rw [hr]; exact Nat.mod_lt _ hℓ
  obtain ⟨q, hq⟩ : ∃ q, q = r / 2 := ⟨_, rfl⟩
  have hqℓ : q ≤ ℓ := by omega
  have hDm : D = ℓ * (D / ℓ) + r := by rw [hr]; exact (Nat.div_add_mod D ℓ).symm
  obtain ⟨c, hc⟩ : ∃ c, f (x₀ + q) = some c := Option.ne_none_iff_exists'.mp (hsome q hqℓ)
  have h1 := hrefl q hqℓ
  rw [hc] at h1
  simp only [Option.map_some] at h1
  have hpos : y₀ - q = (x₀ + q + r % 2) + ℓ * (D / ℓ) := by omega
  have hperm : ∀ k x, f (x + ℓ * k) = f x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]
  rw [hpos, hperm] at h1
  rcases Nat.mod_two_eq_zero_or_one r with h0 | h0
  · rw [h0, Nat.add_zero, hc] at h1
    exact absurd (Option.some.inj h1).symm (hinv c)
  · rw [h0] at h1
    exact ⟨x₀ + q, c, by omega, by omega, hc, h1⟩

end Words

def linv (p : Fin m × Bool) : Fin m × Bool := (p.1, !p.2)

theorem linv_ne (p : Fin m × Bool) : linv p ≠ p := by
  obtain ⟨x, b⟩ := p
  cases b <;> simp [linv]

theorem invRev_singleton (c : Fin m × Bool) : FreeGroup.invRev [c] = [linv c] := by
  simp [FreeGroup.invRev, linv]

theorem linv_linv (c : Fin m × Bool) : linv (linv c) = c := by
  obtain ⟨x, b⟩ := c
  simp [linv]

theorem isCyclicallyReduced_of_cycRed {W : Wd m} (h : CycRed W) :
    FreeGroup.IsCyclicallyReduced W := by
  have hW : FreeGroup.IsReduced W := FreeGroup.IsReduced.infix h ⟨[], W, by simp⟩
  refine ⟨hW, ?_⟩
  intro a ha b hb
  obtain ⟨W₀, hW₀⟩ := List.getLast?_eq_some_iff.mp ha
  obtain ⟨W₁, hW₁⟩ := List.head?_eq_some_iff.mp hb
  have h2 : FreeGroup.IsReduced (a :: b :: []) := by
    apply FreeGroup.IsReduced.infix h
    refine ⟨W₀, W₁, ?_⟩
    have e : W ++ W = (W₀ ++ [a]) ++ (b :: W₁) := by
      rw [← hW₀, ← hW₁]
    rw [e]
    simp
  rw [FreeGroup.isReduced_cons_cons] at h2
  exact h2.1

theorem exists_conj_decomp {A : Wd m} (h : FreeGroup.IsReduced A) :
    ∃ X W : Wd m, A = X ++ W ++ FreeGroup.invRev X ∧ CycRed W :=
  ⟨FreeGroup.reduceCyclically.conjugator A, FreeGroup.reduceCyclically A,
    (FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically A).symm,
    cycRed_of_isCyclicallyReduced (FreeGroup.reduceCyclically.isCyclicallyReduced h)⟩

theorem reduce_sq {X W : Wd m} (hr : FreeGroup.IsReduced (X ++ W ++ FreeGroup.invRev X))
    (hW : CycRed W) :
    FreeGroup.reduce ((X ++ W ++ FreeGroup.invRev X) ++ (X ++ W ++ FreeGroup.invRev X)) =
      X ++ W ++ W ++ FreeGroup.invRev X := by
  have h2 : FreeGroup.IsReduced (X ++ (List.replicate 2 W).flatten ++ FreeGroup.invRev X) :=
    FreeGroup.IsReduced.append_flatten_replicate_append (isCyclicallyReduced_of_cycRed hW) hr
      (by norm_num)
  rw [show (List.replicate 2 W).flatten = W ++ W by simp [List.replicate_succ]] at h2
  have e : FreeGroup.mk ((X ++ W ++ FreeGroup.invRev X) ++ (X ++ W ++ FreeGroup.invRev X)) =
      FreeGroup.mk (X ++ (W ++ W) ++ FreeGroup.invRev X) := by
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  rw [FreeGroup.reduce.sound e, h2.reduce_eq]
  simp only [List.append_assoc]

theorem dec_sq {Rel : ℕ → Set (Wd m)} {c : Wd m → Wd m} {i : ℕ} {d : Dec10 m} {X W : Wd m}
    (hd : d.Holds n τ δ Rel c i (X ++ W ++ FreeGroup.invRev X) (X ++ W ++ FreeGroup.invRev X))
    (hr : FreeGroup.IsReduced (X ++ W ++ FreeGroup.invRev X)) (hW : CycRed W) :
    d.A' ++ d.D₁ = X ++ W ∧ d.D₂ ++ d.B' = W ++ FreeGroup.invRev X := by
  have hl := Dec10.length_X hd
  rw [reduce_sq hr hW] at hl
  simp only [List.length_append, FreeGroup.invRev_length] at hl
  have hXl : d.X.length = X.length := by omega
  obtain ⟨-, eA, eB, -, -⟩ := hd
  have e1 : d.A' ++ d.D₁ ++ d.X = (X ++ W) ++ FreeGroup.invRev X := eA.symm
  obtain ⟨h1, h2⟩ := List.append_inj' e1 (by rw [FreeGroup.invRev_length]; exact hXl)
  refine ⟨h1, ?_⟩
  rw [h2, FreeGroup.invRev_invRev] at eB
  simp only [List.append_assoc] at eB
  exact (List.append_cancel_left eB).symm

theorem not_reduced_adj {w : Wd m} {k : ℕ} {c : Fin m × Bool} (h1 : w[k]? = some c)
    (h2 : w[k + 1]? = some (linv c)) : ¬ FreeGroup.IsReduced w := by
  intro hw
  have hk1 : k + 1 < w.length := by
    rcases Nat.lt_or_ge (k + 1) w.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at h2
      exact absurd h2 (by simp)
  have hk : k < w.length := by omega
  have ek : w[k] = c := by
    rw [List.getElem?_eq_getElem hk] at h1
    exact Option.some.inj h1
  have ek1 : w[k + 1] = linv c := by
    rw [List.getElem?_eq_getElem hk1] at h2
    exact Option.some.inj h2
  have e : w = w.take k ++ ([c] ++ FreeGroup.invRev [c]) ++ w.drop (k + 2) := by
    conv_lhs => rw [← List.take_append_drop k w]
    rw [List.drop_eq_getElem_cons hk, List.drop_eq_getElem_cons hk1, ek, ek1,
      invRev_singleton]
    simp
  rw [e] at hw
  exact Tower.not_isReduced_cancel hw

theorem mid_infix {Y Mid X₁ W₁ : Wd m}
    (h : Y ++ Mid ++ FreeGroup.invRev Y = X₁ ++ W₁ ++ FreeGroup.invRev X₁) (hW₁ : CycRed W₁) :
    W₁ <:+: Mid := by
  have p1 : Y <+: X₁ ++ W₁ ++ FreeGroup.invRev X₁ := by
    rw [← h, List.append_assoc]; exact List.prefix_append _ _
  have p2 : X₁ <+: X₁ ++ W₁ ++ FreeGroup.invRev X₁ := by
    rw [List.append_assoc]; exact List.prefix_append _ _
  rcases Nat.lt_or_ge X₁.length Y.length with hlt | hge
  · exfalso
    obtain ⟨Z, hZ⟩ := List.prefix_of_prefix_length_le p2 p1 (Nat.le_of_lt hlt)
    rw [← hZ, FreeGroup.invRev_append] at h
    simp only [List.append_assoc] at h
    have h1 := List.append_cancel_left h
    have eW : W₁ = Z ++ Mid ++ FreeGroup.invRev Z := by
      apply List.append_cancel_right (bs := FreeGroup.invRev X₁)
      rw [← h1]
      simp only [List.append_assoc]
    have hZl : Y.length = X₁.length + Z.length := by rw [← hZ, List.length_append]
    obtain ⟨c, Z', rfl⟩ : ∃ c Z', Z = c :: Z' := by
      rcases Z with _ | ⟨c, Z'⟩
      · simp at hZl; omega
      · exact ⟨c, Z', rfl⟩
    apply Tower.not_isReduced_cancel (c := linv c)
      (x := (c :: Z') ++ Mid ++ FreeGroup.invRev Z') (y := Z' ++ Mid ++ FreeGroup.invRev (c :: Z'))
    rw [invRev_singleton, linv_linv]
    have hc : FreeGroup.invRev (c :: Z') = FreeGroup.invRev Z' ++ [linv c] := by
      rw [FreeGroup.invRev_cons, invRev_singleton]
    have hW₁' : FreeGroup.IsReduced (W₁ ++ W₁) := hW₁
    rw [eW] at hW₁'
    convert hW₁' using 1
    rw [hc]
    simp
  · obtain ⟨Z, hZ⟩ := List.prefix_of_prefix_length_le p1 p2 hge
    rw [← hZ, FreeGroup.invRev_append] at h
    simp only [List.append_assoc] at h
    have h1 := List.append_cancel_left h
    have h2 : Mid = Z ++ W₁ ++ FreeGroup.invRev Z := by
      apply List.append_cancel_right (bs := FreeGroup.invRev Y)
      rw [h1]
      simp only [List.append_assoc]
    exact ⟨Z, FreeGroup.invRev Z, h2.symm⟩

theorem getElem?_mirror {X V : Wd m} {j : ℕ} (hj : j < X.length) :
    (X ++ V ++ FreeGroup.invRev X)[(X ++ V ++ FreeGroup.invRev X).length - 1 - j]? =
      (X[j]?).map linv := by
  have hl : (X ++ V ++ FreeGroup.invRev X).length = X.length + V.length + X.length := by
    simp only [List.length_append, FreeGroup.invRev_length]
  rw [hl, List.getElem?_append_right (by simp; omega)]
  have e : X.length + V.length + X.length - 1 - j - (X ++ V).length = X.length - 1 - j := by
    simp; omega
  rw [e]
  unfold FreeGroup.invRev
  rw [List.getElem?_reverse (by simp; omega), List.getElem?_map, List.length_map]
  congr 2
  omega

theorem conj_block_bound {X V P Y Q : Wd m} {L : ℕ} (hY : Y ≠ [])
    (hr : FreeGroup.IsReduced (X ++ V ++ FreeGroup.invRev X))
    (h : X ++ V ++ FreeGroup.invRev X = P ++ (List.replicate L Y).flatten ++ Q) :
    X.length ≤ P.length + Y.length ∨ X.length ≤ Q.length + Y.length := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hP, hQ⟩ := hcon
  obtain ⟨w, hw⟩ : ∃ w, w = X ++ V ++ FreeGroup.invRev X := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Y.length := ⟨_, rfl⟩
  have hℓp : 0 < ℓ := by rw [hℓ]; exact List.length_pos_iff.mpr hY
  rw [← hℓ] at hP hQ
  have lw1 : w.length = X.length + V.length + X.length := by
    rw [hw]; simp only [List.length_append, FreeGroup.invRev_length]
  have lw2 : w.length = P.length + L * ℓ + Q.length := by
    rw [hw, h]; simp only [List.length_append, length_flatten_replicate]; rw [hℓ]
  have hblock : ∀ x, x < L * ℓ → w[P.length + x]? = pw Y x := by
    intro x hx
    rw [hw, h, List.getElem?_append_left (by simp; rw [← hℓ]; omega),
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact Sec72.getElem?_pow (by rw [← hℓ]; exact hx)
  have hleft : ∀ j, j < X.length → w[j]? = X[j]? := by
    intro j hj
    rw [hw, List.append_assoc, List.getElem?_append_left hj]
  have hright : ∀ j, j < X.length → w[w.length - 1 - j]? = (X[j]?).map linv := by
    intro j hj
    rw [hw]
    exact getElem?_mirror hj
  obtain ⟨x, c, hx1, hx2, hfx, hfx1⟩ := reflect_adjacent (f := pw Y) linv linv_ne hℓp
    (fun x => by rw [hℓ]; exact pw_add_length Y x)
    (x₀ := X.length - ℓ - 1 - P.length) (y₀ := w.length - X.length + ℓ - P.length)
    (by omega)
    (fun j hj => by
      rw [← hblock _ (by omega), show P.length + (X.length - ℓ - 1 - P.length + j) =
        X.length - ℓ - 1 + j by omega, hleft _ (by omega)]
      intro hn
      rw [List.getElem?_eq_none_iff] at hn
      omega)
    (fun j hj => by
      rw [← hblock _ (by omega), ← hblock _ (by omega),
        show P.length + (w.length - X.length + ℓ - P.length - j) =
          w.length - 1 - (X.length - ℓ - 1 + j) by omega,
        show P.length + (X.length - ℓ - 1 - P.length + j) = X.length - ℓ - 1 + j by omega,
        hright _ (by omega), hleft _ (by omega)])
  exact not_reduced_adj (w := w) (k := P.length + x) (c := c)
    (by rw [hblock _ (by omega)]; exact hfx)
    (by rw [show P.length + x + 1 = P.length + (x + 1) by omega, hblock _ (by omega)]; exact hfx1)
    (by rw [hw]; exact hr)

def Rt (T : Tower m n τ δ R) (r : ℕ) : Set (Wd m) := {b | (List.replicate n b).flatten ∈ T.Rel r}

theorem rt_prim (T : Tower m n τ δ R) {i : ℕ} (h3 : T.IH3At (i + 1)) :
    ∀ b ∈ Rt T (i + 1), Primitive b := fun _ hb => (T.root_facts h3 hb).2.2.1

theorem rt_rot (T : Tower m n τ δ R) {i : ℕ} (h3 : T.IH3At (i + 1)) :
    ∀ b ∈ Rt T (i + 1), ∀ k, b.rotate k ∈ Rt T (i + 1) := fun _ hb k => T.root_rotate' h3 hb k

theorem rt_inv (T : Tower m n τ δ R) {i : ℕ} (h3 : T.IH3At (i + 1)) :
    ∀ b ∈ Rt T (i + 1), FreeGroup.invRev b ∈ Rt T (i + 1) := fun _ hb => T.root_invRev h3 hb

theorem tfree_iff (T : Tower m n τ δ R) (i : ℕ) (D : Wd m) :
    T.Free i D ↔ Sec72.Free (Rt T (i + 1)) τ D := Iff.rfl

theorem free_infix {α : Type*} {Rt : Set (List α)} {k : ℕ} {w w' : List α}
    (h : Sec72.Free Rt k w) (hw : w' <:+: w) : Sec72.Free Rt k w' :=
  fun b hb hin => h b hb (hin.trans hw)

theorem free_mono {α : Type*} {Rt : Set (List α)} {k k' : ℕ} {w : List α}
    (h : Sec72.Free Rt k w) (hk : k ≤ k') : Sec72.Free Rt k' w :=
  fun b hb hin => h b hb ((TowerFull.pow_prefix_le hk).isInfix.trans hin)

theorem free_invRev {Rt : Set (Wd m)} (hinv : ∀ b ∈ Rt, FreeGroup.invRev b ∈ Rt) {k : ℕ}
    {D : Wd m} (h : Sec72.Free Rt k D) : Sec72.Free Rt k (FreeGroup.invRev D) := by
  intro b hb hin
  have h1 := infix_invRev hin
  rw [invRev_flatten_replicate] at h1
  exact h _ (hinv b hb) h1

def Good (W D₁ D₂ D₃ P : Wd m) : Prop :=
  P <:+: W ∨ P <:+: D₃ ∨ P <:+: FreeGroup.invRev D₁ ∨ P <:+: FreeGroup.invRev D₂

theorem good_nil (W D₁ D₂ D₃ : Wd m) : Good W D₁ D₂ D₃ [] := Or.inl List.nil_infix

theorem core_7_21 {X W X₁ W₁ A' D₁ D₂ D₃ B' : Wd m}
    (e1 : A' ++ D₁ = X ++ W) (e2 : D₂ ++ B' = W ++ FreeGroup.invRev X)
    (hQ : A' ++ D₃ ++ B' = X₁ ++ W₁ ++ FreeGroup.invRev X₁) (hW₁ : CycRed W₁) :
    ∃ P₁ P₂ P₃ : Wd m, W₁ <:+: P₁ ++ P₂ ++ P₃ ∧ (P₁ = D₃ ∨ P₂ = D₃ ∨ P₃ = D₃) ∧
      Good W D₁ D₂ D₃ P₁ ∧ Good W D₁ D₂ D₃ P₂ ∧ Good W D₁ D₂ D₃ P₃ := by
  have pA : A' <+: X ++ W := by rw [← e1]; exact List.prefix_append _ _
  have pX : X <+: X ++ W := List.prefix_append _ _
  have sB : B' <:+ W ++ FreeGroup.invRev X := by rw [← e2]; exact List.suffix_append _ _
  have sX : FreeGroup.invRev X <:+ W ++ FreeGroup.invRev X := List.suffix_append _ _
  rcases Nat.le_total X.length A'.length with hA | hA
  · obtain ⟨W', hW'⟩ := List.prefix_of_prefix_length_le pX pA hA
    rw [← hW', List.append_assoc] at e1
    have e1' := List.append_cancel_left e1
    have gW' : W' <:+: W := ⟨[], D₁, by rw [List.nil_append, e1']⟩
    rcases Nat.le_total X.length B'.length with hB | hB
    ·
      obtain ⟨W'', hW''⟩ := List.suffix_of_suffix_length_le sX sB
        (by rw [FreeGroup.invRev_length]; exact hB)
      rw [← hW'', ← List.append_assoc] at e2
      have e2' := List.append_cancel_right e2
      have gW'' : W'' <:+: W := ⟨D₂, [], by rw [List.append_nil, e2']⟩
      refine ⟨W', D₃, W'', mid_infix (Y := X) (X₁ := X₁) ?_ hW₁, Or.inr (Or.inl rfl),
        Or.inl gW', Or.inr (Or.inl (List.infix_refl _)), Or.inl gW''⟩
      rw [← hQ, ← hW', ← hW'']
      simp only [List.append_assoc]
    ·
      obtain ⟨Xd, hXd⟩ := List.suffix_of_suffix_length_le sB sX
        (by rw [FreeGroup.invRev_length]; exact hB)
      rw [← hXd, ← List.append_assoc] at e2
      have e2' := List.append_cancel_right e2
      have hX : X = FreeGroup.invRev B' ++ FreeGroup.invRev Xd := by
        rw [← FreeGroup.invRev_append, hXd, FreeGroup.invRev_invRev]
      have gXd : FreeGroup.invRev Xd <:+: FreeGroup.invRev D₂ := by
        rw [e2', FreeGroup.invRev_append]
        exact (List.prefix_append _ _).isInfix
      refine ⟨FreeGroup.invRev Xd, W', D₃, mid_infix (Y := FreeGroup.invRev B') (X₁ := X₁) ?_ hW₁,
        Or.inr (Or.inr rfl), Or.inr (Or.inr (Or.inr gXd)), Or.inl gW',
        Or.inr (Or.inl (List.infix_refl _))⟩
      rw [← hQ, ← hW', hX, FreeGroup.invRev_invRev]
      simp only [List.append_assoc]
  · obtain ⟨Xb, hXb⟩ := List.prefix_of_prefix_length_le pA pX hA
    rw [← hXb, List.append_assoc] at e1
    have e1' := List.append_cancel_left e1
    have gXb : FreeGroup.invRev Xb <:+: FreeGroup.invRev D₁ := by
      rw [e1', FreeGroup.invRev_append]
      exact (List.suffix_append _ _).isInfix
    rcases Nat.le_total X.length B'.length with hB | hB
    ·
      obtain ⟨W'', hW''⟩ := List.suffix_of_suffix_length_le sX sB
        (by rw [FreeGroup.invRev_length]; exact hB)
      rw [← hW'', ← List.append_assoc] at e2
      have e2' := List.append_cancel_right e2
      have gW'' : W'' <:+: W := ⟨D₂, [], by rw [List.append_nil, e2']⟩
      refine ⟨D₃, W'', FreeGroup.invRev Xb, mid_infix (Y := A') (X₁ := X₁) ?_ hW₁, Or.inl rfl,
        Or.inr (Or.inl (List.infix_refl _)), Or.inl gW'', Or.inr (Or.inr (Or.inl gXb))⟩
      rw [← hQ, ← hW'', ← hXb, FreeGroup.invRev_append]
      simp only [List.append_assoc]
    ·
      obtain ⟨Xd, hXd⟩ := List.suffix_of_suffix_length_le sB sX
        (by rw [FreeGroup.invRev_length]; exact hB)
      rw [← hXd, ← List.append_assoc] at e2
      have e2' := List.append_cancel_right e2
      have hX : X = FreeGroup.invRev B' ++ FreeGroup.invRev Xd := by
        rw [← FreeGroup.invRev_append, hXd, FreeGroup.invRev_invRev]
      have p1 : A' <+: X := ⟨Xb, hXb⟩
      have p2 : FreeGroup.invRev B' <+: X := ⟨FreeGroup.invRev Xd, hX.symm⟩
      rcases Nat.le_total A'.length (FreeGroup.invRev B').length with h4 | h4
      · obtain ⟨Z, hZ⟩ := List.prefix_of_prefix_length_le p1 p2 h4
        have hB' : B' = FreeGroup.invRev Z ++ FreeGroup.invRev A' := by
          rw [← FreeGroup.invRev_append, hZ, FreeGroup.invRev_invRev]
        have hZXb : Z ++ FreeGroup.invRev Xd = Xb := by
          have h5 : A' ++ (Z ++ FreeGroup.invRev Xd) = A' ++ Xb := by
            rw [← List.append_assoc, hZ, ← hX, hXb]
          exact List.append_cancel_left h5
        have gZ : FreeGroup.invRev Z <:+: FreeGroup.invRev D₁ := by
          refine List.IsInfix.trans ?_ gXb
          rw [← hZXb, FreeGroup.invRev_append]
          exact (List.suffix_append _ _).isInfix
        refine ⟨D₃, FreeGroup.invRev Z, [], mid_infix (Y := A') (X₁ := X₁) ?_ hW₁, Or.inl rfl,
          Or.inr (Or.inl (List.infix_refl _)), Or.inr (Or.inr (Or.inl gZ)), good_nil _ _ _ _⟩
        rw [← hQ, hB']
        simp only [List.append_assoc, List.append_nil]
      · obtain ⟨Z, hZ⟩ := List.prefix_of_prefix_length_le p2 p1 h4
        have hZXd : Z ++ Xb = FreeGroup.invRev Xd := by
          have h5 : FreeGroup.invRev B' ++ (Z ++ Xb) =
              FreeGroup.invRev B' ++ FreeGroup.invRev Xd := by
            rw [← List.append_assoc, hZ, hXb, ← hX]
          exact List.append_cancel_left h5
        have gZ : Z <:+: FreeGroup.invRev D₂ := by
          rw [e2', FreeGroup.invRev_append, ← hZXd]
          exact ⟨[], Xb ++ FreeGroup.invRev W, by simp⟩
        refine ⟨Z, D₃, [], mid_infix (Y := FreeGroup.invRev B') (X₁ := X₁) ?_ hW₁,
          Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr gZ)),
          Or.inr (Or.inl (List.infix_refl _)), good_nil _ _ _ _⟩
        rw [← hQ, ← hZ, FreeGroup.invRev_invRev]
        simp only [List.append_assoc, List.append_nil]

theorem good_free (T : Tower m n τ δ R) {i : ℕ} (h3 : T.IH3At (i + 1)) {k : ℕ} (hk : τ ≤ k)
    {W D₁ D₂ D₃ P : Wd m} (hW : Sec72.Free (Rt T (i + 1)) k W)
    (hD₁ : T.Free i D₁) (hD₂ : T.Free i D₂) (hD₃ : T.Free i D₃)
    (hP : Good W D₁ D₂ D₃ P) : Sec72.Free (Rt T (i + 1)) k P := by
  rcases hP with h | h | h | h
  · exact free_infix hW h
  · exact free_mono (free_infix hD₃ h) hk
  · exact free_mono (free_infix (free_invRev (rt_inv T h3) hD₁) h) hk
  · exact free_mono (free_infix (free_invRev (rt_inv T h3) hD₂) h) hk

theorem ih10_sq (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {X W : Wd m}
    (hA : X ++ W ++ FreeGroup.invRev X ∈ T.Can i) (hW : CycRed W) :
    ∃ A' D₁ D₂ D₃ B' : Wd m, T.Tri i D₁ D₂ D₃ ∧ A' ++ D₁ = X ++ W ∧
      D₂ ++ B' = W ++ FreeGroup.invRev X ∧
      T.can i ((X ++ W ++ FreeGroup.invRev X) ++ (X ++ W ++ FreeGroup.invRev X)) =
        A' ++ D₃ ++ B' := by
  have hd := T.ih10 i hi _ _ hA hA
  obtain ⟨e1, e2⟩ := dec_sq hd (T.mem_can_isReduced hi hA) hW
  exact ⟨_, _, _, _, _, hd.1, e1, e2, hd.2.2.2.2⟩

theorem lemma_7_21_pieces (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {X W X₁ W₁ : Wd m}
    (hA : X ++ W ++ FreeGroup.invRev X ∈ T.Can i) (hW : CycRed W)
    (hc : T.can i ((X ++ W ++ FreeGroup.invRev X) ++ (X ++ W ++ FreeGroup.invRev X)) =
      X₁ ++ W₁ ++ FreeGroup.invRev X₁) (hW₁ : CycRed W₁) :
    ∃ D₁ D₂ D₃ P₁ P₂ P₃ : Wd m, T.Tri i D₁ D₂ D₃ ∧ W₁ <:+: P₁ ++ P₂ ++ P₃ ∧
      (P₁ = D₃ ∨ P₂ = D₃ ∨ P₃ = D₃) ∧
      Good W D₁ D₂ D₃ P₁ ∧ Good W D₁ D₂ D₃ P₂ ∧ Good W D₁ D₂ D₃ P₃ := by
  obtain ⟨A', D₁, D₂, D₃, B', tri, e1, e2, e3⟩ := ih10_sq T hi hA hW
  obtain ⟨P₁, P₂, P₃, h1, h2, h3, h4, h5⟩ := core_7_21 e1 e2 (e3.symm.trans hc) hW₁
  exact ⟨D₁, D₂, D₃, P₁, P₂, P₃, tri, h1, h2, h3, h4, h5⟩

theorem lemma_7_23 (T : Tower m n τ δ R) (h11 : T.H11) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i + 1)) (hS : T.SideFree i) {X W u b : Wd m}
    (hA : X ++ W ++ FreeGroup.invRev X ∈ T.Can i) (hW : CycRed W)
    (hb : b ∈ Rt T (i + 1)) (hu : FracPower b u) (hlen : 3 * τ * b.length ≤ u.length)
    (hin : u <:+: W) :
    ∃ D₁ D₂ D₃ M : Wd m, T.Tri i D₁ D₂ D₃ ∧ W = D₂ ++ M ++ D₁ ∧ M ≠ [] ∧
      T.cls i (M ++ D₃) = (T.cls i D₂)⁻¹ * T.cls i W * T.cls i D₂ ∧
      ∀ N, 1 ≤ N → T.can i (List.replicate N (X ++ W ++ FreeGroup.invRev X)).flatten =
        X ++ D₂ ++ (List.replicate (N - 1) (M ++ D₃)).flatten ++ M ++ D₁ ++
          FreeGroup.invRev X := by
  obtain ⟨A', D₁, D₂, D₃, B', tri, e1, e2, e3⟩ := ih10_sq T hi hA hW
  obtain ⟨f1, f2, f3⟩ := hS D₁ D₂ D₃ tri
  have bD₁ := Sec72.Free.bnd (rt_rot T h3) hb ((tfree_iff T i D₁).mp f1)
  have bD₂ := Sec72.Free.bnd (rt_rot T h3) hb ((tfree_iff T i D₂).mp f2)
  obtain ⟨t, ht⟩ : ∃ t, t = τ * b.length := ⟨_, rfl⟩
  rw [← ht] at bD₁ bD₂
  have hlen' : 3 * t ≤ u.length := by rw [ht, ← Nat.mul_assoc]; exact hlen
  have sD₁ : D₁ <:+ X ++ W := by rw [← e1]; exact List.suffix_append _ _
  have sW : W <:+ X ++ W := List.suffix_append _ _
  have hD₁W : D₁.length ≤ W.length := by
    by_contra hc
    have hWD := List.suffix_of_suffix_length_le sW sD₁ (by omega)
    have := bD₁ u (hin.trans hWD.isInfix) hu
    omega
  obtain ⟨W', hW'⟩ := List.suffix_of_suffix_length_le sD₁ sW hD₁W
  have pD₂ : D₂ <+: W ++ FreeGroup.invRev X := by rw [← e2]; exact List.prefix_append _ _
  have pW : W <+: W ++ FreeGroup.invRev X := List.prefix_append _ _
  have hD₂W : D₂.length ≤ W.length := by
    by_contra hc
    have hWD := List.prefix_of_prefix_length_le pW pD₂ (by omega)
    have := bD₂ u (hin.trans hWD.isInfix) hu
    omega
  obtain ⟨W'', hW''⟩ := List.prefix_of_prefix_length_le pD₂ pW hD₂W
  have p1 : D₂ <+: W := ⟨W'', hW''⟩
  have p2 : W' <+: W := ⟨D₁, hW'⟩
  have hD₂W' : D₂.length ≤ W'.length := by
    by_contra hc
    obtain ⟨E, hE⟩ := List.prefix_of_prefix_length_le p2 p1 (by omega)
    have hD₁' : E ++ W'' = D₁ := by
      have h5 : W' ++ (E ++ W'') = W' ++ D₁ := by rw [← List.append_assoc, hE, hW'', hW']
      exact List.append_cancel_left h5
    rw [← hW''] at hin
    obtain ⟨v₁, v₂, hv, hv₁, hv₂⟩ := infix_append_split hin
    have l1 := bD₂ v₁ hv₁ (S44.frac_infix hu ⟨[], v₂, by rw [hv, List.nil_append]⟩)
    have l2 := bD₁ v₂ (hv₂.trans ⟨E, [], by rw [List.append_nil, hD₁']⟩)
      (S44.frac_infix hu ⟨v₁, [], by rw [hv, List.append_nil]⟩)
    have := congrArg List.length hv
    rw [List.length_append] at this
    omega
  obtain ⟨M, hM⟩ := List.prefix_of_prefix_length_le p1 p2 hD₂W'
  have hWdec : W = D₂ ++ M ++ D₁ := by rw [hM, hW']
  have hin' := hin
  rw [hWdec] at hin'
  obtain ⟨v₁, v₂, v₃, hv, hv₁, hv₂, hv₃⟩ := infix_append3_split hin'
  have l1 := bD₂ v₁ hv₁ (S44.frac_infix hu ⟨[], v₂ ++ v₃, by rw [hv]; simp⟩)
  have l3 := bD₁ v₃ hv₃ (S44.frac_infix hu ⟨v₁ ++ v₂, [], by rw [hv]; simp⟩)
  have lu := congrArg List.length hv
  simp only [List.length_append] at lu
  have hb' := T.root_facts h3 hb
  have hv₂len : τ * b.length ≤ v₂.length := by rw [← ht]; omega
  obtain ⟨j, hj⟩ := S44.rot_pow_prefix hb'.1 (S44.frac_infix hu ⟨v₁, v₃, hv.symm⟩) hv₂len
  have hMne : M ≠ [] := by
    intro e
    rw [e] at hv₂
    have := hv₂.length_le
    rw [List.length_nil] at this
    omega
  obtain ⟨M₀, M'', hM₀⟩ : (List.replicate τ (b.rotate j)).flatten <:+: M :=
    hj.isInfix.trans hv₂
  have ha := T.root_facts h3 (rt_rot T h3 b hb j)
  have hA'e : A' = X ++ D₂ ++ M := by
    have h5 : A' ++ D₁ = (X ++ D₂ ++ M) ++ D₁ := by rw [e1, hWdec]; simp only [List.append_assoc]
    exact List.append_cancel_right h5
  have hB'e : B' = M ++ D₁ ++ FreeGroup.invRev X := by
    have h5 : D₂ ++ B' = D₂ ++ (M ++ D₁ ++ FreeGroup.invRev X) := by
      rw [e2, hWdec]; simp only [List.append_assoc]
    exact List.append_cancel_left h5
  refine ⟨D₁, D₂, D₃, M, tri, hWdec, hMne, ?_, ?_⟩
  · have hc := T.triAt_cls tri
    rw [T.cls_append, ← hc, hWdec, T.cls_append, T.cls_append]
    group
  obtain ⟨aτ, haτ⟩ : ∃ aτ, aτ = (List.replicate τ (b.rotate j)).flatten := ⟨_, rfl⟩
  rw [← haτ] at hM₀
  subst hM₀
  have hcan : T.can i (((X ++ D₂ ++ M₀) ++ (List.replicate τ (b.rotate j)).flatten ++ M'' ++ D₁ ++
      FreeGroup.invRev X) ++ (FreeGroup.invRev (FreeGroup.invRev X) ++ D₂ ++
      (M₀ ++ aτ ++ M'' ++ D₁ ++ FreeGroup.invRev X))) =
      (X ++ D₂ ++ M₀) ++ (List.replicate τ (b.rotate j)).flatten ++ M'' ++ D₃ ++
        (M₀ ++ aτ ++ M'' ++ D₁ ++ FreeGroup.invRev X) := by
    rw [← haτ, FreeGroup.invRev_invRev]
    have eA : (X ++ D₂ ++ M₀) ++ aτ ++ M'' ++ D₁ ++ FreeGroup.invRev X ++
        (X ++ D₂ ++ (M₀ ++ aτ ++ M'' ++ D₁ ++ FreeGroup.invRev X)) =
        (X ++ W ++ FreeGroup.invRev X) ++ (X ++ W ++ FreeGroup.invRev X) := by
      rw [hWdec]; simp only [List.append_assoc]
    rw [eA, e3, hA'e, hB'e]
    simp only [List.append_assoc]
  intro N hN
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  induction N' with
  | zero =>
    rw [zero_add, S41.pow_one, T.ih6 i hi _ hA, hWdec]
    simp
  | succ N' ih =>
    rw [Sec72.flatten_replicate_succ, ← T.can_append_left hi, ih (by omega)]
    have hA₂ : (X ++ D₂ ++ (List.replicate N' (M₀ ++ aτ ++ M'' ++ D₃)).flatten ++ M₀) ++
        (List.replicate τ (b.rotate j)).flatten ++ M'' ++ D₁ ++ FreeGroup.invRev X ∈ T.Can i := by
      have := T.can_mem i hi (List.replicate (N' + 1) (X ++ W ++ FreeGroup.invRev X)).flatten
      rw [ih (by omega)] at this
      rw [← haτ]
      simp only [List.append_assoc] at this ⊢
      exact this
    have key := Tower.cor_3_9_left T h11 hi ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2 hcan hA₂
    rw [FreeGroup.invRev_invRev, ← haτ] at key
    have e4 : X ++ D₂ ++ (List.replicate N' (M₀ ++ aτ ++ M'' ++ D₃)).flatten ++
        (M₀ ++ aτ ++ M'') ++ D₁ ++ FreeGroup.invRev X ++ (X ++ W ++ FreeGroup.invRev X) =
        X ++ D₂ ++ (List.replicate N' (M₀ ++ aτ ++ M'' ++ D₃)).flatten ++ M₀ ++ aτ ++ M'' ++
          D₁ ++ FreeGroup.invRev X ++
          (X ++ D₂ ++ (M₀ ++ aτ ++ M'' ++ D₁ ++ FreeGroup.invRev X)) := by
      rw [hWdec]; simp only [List.append_assoc]
    rw [e4, key, Sec72.flatten_replicate_succ]
    simp only [List.append_assoc]

theorem mk_pow_flatten (c : Wd m) (s : ℕ) :
    FreeGroup.mk (List.replicate s c).flatten = FreeGroup.mk c ^ s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [List.replicate_succ, List.flatten_cons, ← FreeGroup.mul_mk, ih, pow_succ']

theorem not_rel_of_conj (T : Tower m n τ δ R) {i : ℕ} {X W A At : Wd m}
    (hAdef : A = X ++ W ++ FreeGroup.invRev X)
    (hconj : ∃ g : FreeGroup (Fin m), g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈
      relN T.Rel i)
    (hWn : FreeGroup.mk W ^ n ∉ relN T.Rel (i + 1)) :
    FreeGroup.mk At ^ n ∉ relN T.Rel (i + 1) := by
  intro hAt
  obtain ⟨g, hg⟩ := hconj
  have hg' : g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈ T.N (i + 1) :=
    T.N_mono (Nat.le_succ i) hg
  have hAt' : FreeGroup.mk At ^ n ∈ T.N (i + 1) := hAt
  apply hWn
  show FreeGroup.mk W ^ n ∈ T.N (i + 1)
  have hmkA : FreeGroup.mk A = FreeGroup.mk X * FreeGroup.mk W * (FreeGroup.mk X)⁻¹ := by
    rw [hAdef, FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk]
  set π := QuotientGroup.mk' (T.N (i + 1)) with hπ
  have h1 : π (g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk At)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hg'
  have h2 : π (FreeGroup.mk At ^ n) = 1 := (QuotientGroup.eq_one_iff _).mpr hAt'
  rw [map_mul, map_inv] at h1
  have h3 : π (FreeGroup.mk At) = π (g * FreeGroup.mk X) * π (FreeGroup.mk W) *
      (π (g * FreeGroup.mk X))⁻¹ := by
    rw [← mul_inv_eq_one.mp h1, hmkA]
    simp only [map_mul, map_inv]
    group
  rw [map_pow, h3, conj_pow, conj_eq_one_iff] at h2
  rw [← map_pow] at h2
  exact (QuotientGroup.eq_one_iff _).mp h2

theorem can_pow_can (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) (B : Wd m) :
    ∀ N, T.can i (List.replicate N B).flatten = T.can i (List.replicate N (T.can i B)).flatten := by
  intro N
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Sec72.flatten_replicate_succ, Sec72.flatten_replicate_succ, ← T.can_append_can hi, ih,
      ← T.can_can hi B, T.can_append_can hi, T.can_can hi B]

theorem lemma_7_24_free (T : Tower m n τ δ R) (h11 : T.H11) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i + 1)) (hS : T.SideFree i) {X W : Wd m}
    (hA : X ++ W ++ FreeGroup.invRev X ∈ T.Can i)
    (hWf : FreeOf n T.Rel (3 * τ) (i + 1) W) (hWn : FreeGroup.mk W ^ n ∉ relN T.Rel (i + 1))
    {γ : ℕ} {Tw S At : Wd m}
    (hcan : ∀ K, γ ≤ K → T.can i (List.replicate K (X ++ W ++ FreeGroup.invRev X)).flatten =
      Tw ++ (List.replicate (K - γ) At).flatten ++ S)
    (hconj : ∃ g : FreeGroup (Fin m), g * FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) * g⁻¹ *
      (FreeGroup.mk At)⁻¹ ∈ relN T.Rel i) :
    ∀ N, 1 ≤ N → FreeOf n T.Rel (11 * τ + 1) (i + 1) (List.replicate N At).flatten := by
  classical
  obtain ⟨A, hAdef⟩ : ∃ A, A = X ++ W ++ FreeGroup.invRev X := ⟨_, rfl⟩
  rw [← hAdef] at hA hcan hconj
  have hAtn := not_rel_of_conj T hAdef hconj hWn
  have hroot : ∀ (c : Wd m) (s : ℕ), c ∈ Rt T (i + 1) → At ≠ (List.replicate s c).flatten := by
    intro c s hc e
    apply hAtn
    rw [e, mk_pow_flatten, ← pow_mul, mul_comm, pow_mul, ← mk_pow_flatten]
    apply Subgroup.pow_mem
    exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨i + 1, le_refl _, hc⟩)
  have hAt_ne : At ≠ [] := by
    intro e
    apply hAtn
    rw [e]
    show (1 : FreeGroup (Fin m)) ^ n ∈ _
    rw [one_pow]
    exact Subgroup.one_mem _
  have hℓ : 0 < At.length := List.length_pos_iff.mpr hAt_ne
  have hprim := rt_prim T h3
  have hrot := rt_rot T h3
  intro N₁ _
  have hred : FreeGroup.IsReduced (List.replicate N₁ At).flatten := by
    have h := T.mem_can_isReduced hi (T.can_mem i hi (List.replicate (γ + N₁) A).flatten)
    rw [hcan _ (by omega), show γ + N₁ - γ = N₁ by omega] at h
    exact h.infix ⟨Tw, S, rfl⟩
  refine ⟨hred, ?_⟩
  obtain ⟨As, hAsdef⟩ : ∃ As : ℕ → Wd m, ∀ s, As s = T.can i (List.replicate (2 ^ s) A).flatten :=
    ⟨_, fun _ => rfl⟩
  have hAs_mem : ∀ s, As s ∈ T.Can i := fun s => by rw [hAsdef]; exact T.can_mem i hi _
  have hAs_succ : ∀ s, T.can i (As s ++ As s) = As (s + 1) := by
    intro s
    rw [hAsdef, hAsdef, T.can_append_can hi, ← flatten_replicate_add, pow_succ, Nat.mul_two]
  have hAs0 : As 0 = A := by rw [hAsdef, pow_zero, S41.pow_one, T.ih6 i hi A hA]
  have hpowt : ∀ t N, T.can i (List.replicate (N * 2 ^ t) A).flatten =
      T.can i (List.replicate N (As t)).flatten := by
    intro t N
    rw [← S41.pow_mul, can_pow_can T hi, hAsdef]
  have hdec : ∀ s, ∃ Xs Ws : Wd m, As s = Xs ++ Ws ++ FreeGroup.invRev Xs ∧ CycRed Ws :=
    fun s => exists_conj_decomp (T.mem_can_isReduced hi (hAs_mem s))
  choose Xs Ws hXW hWs using hdec
  by_cases hall : ∀ s, Sec72.Free (Rt T (i + 1)) (3 * τ) (Ws s)
  ·
    intro b hb hin
    obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ, ℓ = At.length := ⟨_, rfl⟩
    obtain ⟨L, hL⟩ : ∃ L, L = N₁ + 3 + 2 * (Tw.length + S.length) := ⟨_, rfl⟩
    have hK : γ + L < 2 ^ (γ + L) := Nat.lt_two_pow_self
    have e := hcan (2 ^ (γ + L)) (by omega)
    rw [← hAsdef, hXW] at e
    have hr : FreeGroup.IsReduced (Xs (γ + L) ++ Ws (γ + L) ++ FreeGroup.invRev (Xs (γ + L))) := by
      rw [← hXW]; exact T.mem_can_isReduced hi (hAs_mem _)
    have hbd := conj_block_bound hAt_ne hr e
    obtain ⟨z, hz1, hz2, hz3⟩ := common_infix e
    have hl := congrArg List.length e
    simp only [List.length_append, FreeGroup.invRev_length, length_flatten_replicate] at hl
    rw [← hℓdef] at hl hbd
    obtain ⟨K', hK'⟩ : ∃ K', K' = 2 ^ (γ + L) - γ := ⟨_, rfl⟩
    rw [← hK'] at hl hz2
    have m1 : L * ℓ ≤ K' * ℓ := Nat.mul_le_mul_right _ (by omega)
    have m2 : L * ℓ = (N₁ + 1) * ℓ + 2 * ℓ + 2 * (Tw.length + S.length) * ℓ := by rw [hL]; ring
    have m3 : 2 * (Tw.length + S.length) ≤ 2 * (Tw.length + S.length) * ℓ :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hzl : (N₁ + 1) * At.length ≤ z.length := by rw [← hℓdef]; omega
    have h1 := pow_infix_of_long hAt_ne hz2 hzl
    exact hall (γ + L) b hb ((TowerFull.pow_prefix_le (by omega)).isInfix.trans
      ((hin.trans h1).trans hz1))
  ·
    push_neg at hall
    obtain ⟨t, ht⟩ : ∃ t, t = Nat.find hall := ⟨_, rfl⟩
    have htspec : ¬ Sec72.Free (Rt T (i + 1)) (3 * τ) (Ws t) := by rw [ht]; exact Nat.find_spec hall
    have hW0 : Sec72.Free (Rt T (i + 1)) (3 * τ) (Ws 0) := by
      have e : X ++ W ++ FreeGroup.invRev X = Xs 0 ++ Ws 0 ++ FreeGroup.invRev (Xs 0) := by
        rw [← hXW, hAs0, hAdef]
      exact free_infix hWf.2 (mid_infix e (hWs 0))
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := by
      rcases t with _ | t'
      · exact absurd hW0 htspec
      · exact ⟨t', rfl⟩
    have hfree' : Sec72.Free (Rt T (i + 1)) (3 * τ) (Ws t') := by
      by_contra hc
      have := Nat.find_min' hall hc
      omega
    obtain ⟨b, hb, hbin⟩ : ∃ b ∈ Rt T (i + 1), (List.replicate (3 * τ) b).flatten <:+: Ws (t' + 1) := by
      unfold Sec72.Free at htspec
      push_neg at htspec
      exact htspec
    have hAt' : Xs (t' + 1) ++ Ws (t' + 1) ++ FreeGroup.invRev (Xs (t' + 1)) ∈ T.Can i := by
      rw [← hXW]; exact hAs_mem _
    obtain ⟨D₁, D₂, D₃, M, tri, hWdec, hMne, -, hpow⟩ := lemma_7_23 T h11 hi h3 hS hAt'
      (hWs _) hb ⟨3 * τ, List.infix_refl _⟩ (by rw [length_flatten_replicate]) hbin
    have hAt'' : Xs t' ++ Ws t' ++ FreeGroup.invRev (Xs t') ∈ T.Can i := by
      rw [← hXW]; exact hAs_mem _
    have hc : T.can i ((Xs t' ++ Ws t' ++ FreeGroup.invRev (Xs t')) ++
        (Xs t' ++ Ws t' ++ FreeGroup.invRev (Xs t'))) =
        Xs (t' + 1) ++ Ws (t' + 1) ++ FreeGroup.invRev (Xs (t' + 1)) := by
      rw [← hXW, ← hXW, hAs_succ]
    obtain ⟨D₁', D₂', D₃', P₁, P₂, P₃, tri', hWt, hD3, g1, g2, g3⟩ :=
      lemma_7_21_pieces T hi hAt'' (hWs t') hc (hWs _)
    obtain ⟨f1', f2', f3'⟩ := hS D₁' D₂' D₃' tri'
    obtain ⟨-, -, f3⟩ := hS D₁ D₂ D₃ tri
    have hMW : M <:+: P₁ ++ P₂ ++ P₃ := (show M <:+: Ws (t' + 1) from
      ⟨D₂, D₁, by rw [hWdec]⟩).trans hWt
    obtain ⟨M₁, M₂, M₃, hMe, hM₁, hM₂, hM₃⟩ := infix_append3_split hMW
    have fP : ∀ P, Good (Ws t') D₁' D₂' D₃' P → Sec72.Free (Rt T (i + 1)) (3 * τ) P :=
      fun P g => good_free T h3 (by omega) hfree' f1' f2' f3' g
    have fM₁ := free_infix (fP _ g1) hM₁
    have fM₂ := free_infix (fP _ g2) hM₂
    have fM₃ := free_infix (fP _ g3) hM₃
    have fD₃ : Sec72.Free (Rt T (i + 1)) τ D₃ := f3
    have fD₃' : Sec72.Free (Rt T (i + 1)) τ D₃' := f3'
    intro b' hb' hin'
    obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ, ℓ = At.length := ⟨_, rfl⟩
    obtain ⟨N, hN⟩ : ∃ N, N = γ + 2 + (N₁ + 1) * ℓ + Tw.length + S.length := ⟨_, rfl⟩
    have h2t : 1 ≤ 2 ^ (t' + 1) := Nat.one_le_two_pow
    have hNK : N ≤ N * 2 ^ (t' + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have e := hcan (N * 2 ^ (t' + 1)) (by omega)
    rw [hpowt, hXW, hpow N (by omega)] at e
    have e' : (Xs (t' + 1) ++ D₂) ++ (List.replicate (N - 1) (M ++ D₃)).flatten ++
        (M ++ D₁ ++ FreeGroup.invRev (Xs (t' + 1))) =
        Tw ++ (List.replicate (N * 2 ^ (t' + 1) - γ) At).flatten ++ S := by
      rw [← e]; simp only [List.append_assoc]
    obtain ⟨z, hz1, hz2, hz3⟩ := common_infix e'
    have hMl : 1 ≤ (M ++ D₃).length := by
      rw [List.length_append]
      have := List.length_pos_iff.mpr hMne
      omega
    have m1 : (N - 1) * 1 ≤ (N - 1) * (M ++ D₃).length := Nat.mul_le_mul_left _ hMl
    rw [length_flatten_replicate] at hz3
    have hzl : (N₁ + 1) * At.length ≤ z.length := by rw [← hℓdef]; omega
    have h1 := pow_infix_of_long hAt_ne hz2 hzl
    have hu'z : (List.replicate (11 * τ + 1) b').flatten <:+: z := hin'.trans h1
    have hocc : (List.replicate (11 * τ + 1) b').flatten <:+:
        (List.replicate (N - 1) (M₁ ++ M₂ ++ M₃ ++ D₃)).flatten := by
      rw [← hMe]; exact hu'z.trans hz1
    have h722 : ∃ c s, b'.rotate c ∈ Rt T (i + 1) ∧
        M₁ ++ M₂ ++ M₃ ++ D₃ = (List.replicate s (b'.rotate c)).flatten := by
      rcases hD3 with h | h | h
      · rw [h] at hM₁
        exact Sec72.lemma_7_22_gen hprim hrot (free_infix fD₃' hM₁) fM₂ fM₃ fD₃
          (K := 11 * τ) (by omega) (by omega) (by omega) (by omega) hb'
          ⟨_, List.infix_refl _⟩ (by rw [length_flatten_replicate]) hocc
      · rw [h] at hM₂
        exact Sec72.lemma_7_22_gen hprim hrot fM₁ (free_infix fD₃' hM₂) fM₃ fD₃
          (K := 11 * τ) (by omega) (by omega) (by omega) (by omega) hb'
          ⟨_, List.infix_refl _⟩ (by rw [length_flatten_replicate]) hocc
      · rw [h] at hM₃
        exact Sec72.lemma_7_22_gen hprim hrot fM₁ fM₂ (free_infix fD₃' hM₃) fD₃
          (K := 11 * τ) (by omega) (by omega) (by omega) (by omega) hb'
          ⟨_, List.infix_refl _⟩ (by rw [length_flatten_replicate]) hocc
    obtain ⟨c, s, hac, hpw⟩ := h722
    have hza : FracPower (b'.rotate c) z := by
      refine ⟨(N - 1) * s, ?_⟩
      rw [← S41.pow_mul, ← hpw, ← hMe]
      exact hz1
    have hlb : b'.length ≤ (List.replicate N₁ At).flatten.length := by
      have := hin'.length_le
      rw [length_flatten_replicate] at this
      have : 1 * b'.length ≤ (11 * τ + 1) * b'.length := Nat.mul_le_mul_right _ (by omega)
      rw [length_flatten_replicate] at *
      omega
    rw [length_flatten_replicate] at hlb
    have m2 : (N₁ + 1) * At.length = N₁ * At.length + At.length := by ring
    obtain ⟨c', s', hpw'⟩ := fw_power (hprim _ hac) hAt_ne hza hz2
      (by rw [List.length_rotate]; omega)
    exact hroot _ s' (hrot _ hac c') hpw'

theorem infix3_cases {α : Type*} {u A B C : List α} (h : u <:+: A ++ B ++ C) :
    u <:+: A ++ B ∨ u <:+: B ++ C ∨ ∃ u₁ u₃, u = u₁ ++ B ++ u₃ ∧ u₁ <:+ A ∧ u₃ <+: C := by
  obtain ⟨s, t, hst⟩ := h
  have pS : s <+: A ++ B ++ C := by rw [← hst, List.append_assoc]; exact List.prefix_append _ _
  have pA : A <+: A ++ B ++ C := by rw [List.append_assoc]; exact List.prefix_append _ _
  rcases Nat.le_total A.length s.length with h1 | h1
  · obtain ⟨s', hs'⟩ := List.prefix_of_prefix_length_le pA pS h1
    right; left
    refine ⟨s', t, ?_⟩
    rw [← hs'] at hst
    simp only [List.append_assoc] at hst
    have := List.append_cancel_left hst
    rw [← this]; simp only [List.append_assoc]
  · have pSU : s ++ u <+: A ++ B ++ C := by rw [← hst]; exact List.prefix_append _ _
    have pAB : A ++ B <+: A ++ B ++ C := List.prefix_append _ _
    rcases Nat.le_total (s ++ u).length (A ++ B).length with h2 | h2
    · left
      obtain ⟨t', ht'⟩ := List.prefix_of_prefix_length_le pSU pAB h2
      exact ⟨s, t', ht'⟩
    · right; right
      obtain ⟨u₁, hu₁⟩ := List.prefix_of_prefix_length_le pS pA h1
      rw [← hu₁] at hst
      simp only [List.append_assoc] at hst
      have h3 := List.append_cancel_left hst
      have q1 : u₁ ++ B <+: u ++ t := by rw [h3, ← List.append_assoc]; exact List.prefix_append _ _
      have q2 : u <+: u ++ t := List.prefix_append _ _
      have l2 : (u₁ ++ B).length ≤ u.length := by
        have e1 := congrArg List.length hu₁
        simp only [List.length_append] at e1 h2 ⊢
        omega
      obtain ⟨u₃, hu₃⟩ := List.prefix_of_prefix_length_le q1 q2 l2
      refine ⟨u₁, u₃, hu₃.symm, ⟨s, hu₁⟩, ⟨t, ?_⟩⟩
      rw [← hu₃] at h3
      simp only [List.append_assoc] at h3
      have := List.append_cancel_left (List.append_cancel_left h3)
      exact this

theorem prefix_pow_split {α : Type*} {ρ Rr E G : List α} {N t : ℕ} (ht : t ≤ N)
    (e : (List.replicate N ρ).flatten ++ Rr = E ++ G)
    (hfree : ¬ (List.replicate t ρ).flatten <:+: E) :
    ∃ V, E ++ V = (List.replicate t ρ).flatten ∧
      G = V ++ (List.replicate (N - t) ρ).flatten ++ Rr := by
  obtain ⟨q, rfl⟩ : ∃ q, N = t + q := ⟨N - t, by omega⟩
  rw [Nat.add_sub_cancel_left]
  rw [flatten_replicate_add, List.append_assoc] at e
  have p1 : (List.replicate t ρ).flatten <+: E ++ G := by rw [← e]; exact List.prefix_append _ _
  have p2 : E <+: E ++ G := List.prefix_append _ _
  rcases Nat.lt_or_ge E.length (List.replicate t ρ).flatten.length with hlt | hge
  · obtain ⟨V, hV⟩ := List.prefix_of_prefix_length_le p2 p1 (Nat.le_of_lt hlt)
    refine ⟨V, hV, ?_⟩
    rw [← hV, List.append_assoc] at e
    rw [← List.append_cancel_left e, List.append_assoc]
  · exact absurd (List.prefix_of_prefix_length_le p1 p2 hge).isInfix hfree

theorem rp_add {α : Type*} (ρ : List α) (a b : ℕ) :
    (List.replicate (a + b) ρ).flatten =
      (List.replicate a ρ).flatten ++ (List.replicate b ρ).flatten :=
  flatten_replicate_add a b ρ

theorem lemma_7_24_can (T : Tower m n τ 0 R) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    {i : ℕ} (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R) (hτ : 2 ≤ τ) (hn : 34 * τ + 6 ≤ n) {X W : Wd m}
    (hWn : FreeGroup.mk W ^ n ∉ relN T.Rel (i + 1))
    {γ : ℕ} {Tw S At : Wd m}
    (hcan : ∀ K, γ ≤ K → T.can i (List.replicate K (X ++ W ++ FreeGroup.invRev X)).flatten =
      Tw ++ (List.replicate (K - γ) At).flatten ++ S)
    (hconj : ∃ g : FreeGroup (Fin m), g * FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) * g⁻¹ *
      (FreeGroup.mk At)⁻¹ ∈ relN T.Rel i)
    (hfree : ∀ N, 1 ≤ N → FreeOf n T.Rel (11 * τ + 1) (i + 1) (List.replicate N At).flatten) :
    ∃ (γ' : ℕ) (Tw' S' : Wd m), ∀ K, γ' ≤ K →
      T.can (i + 1) (List.replicate K (X ++ W ++ FreeGroup.invRev X)).flatten =
        Tw' ++ (List.replicate (K - γ') At).flatten ++ S' := by
  classical
  have hi : (i : ℕ∞) ≤ R := rk_pred hi1
  have h3 : T.IH3At (i + 1) := T.ih3At (by omega) hi1
  obtain ⟨A, hAdef⟩ : ∃ A, A = X ++ W ++ FreeGroup.invRev X := ⟨_, rfl⟩
  rw [← hAdef] at hcan hconj ⊢
  have hAtn := not_rel_of_conj T hAdef hconj hWn
  have hAt_ne : At ≠ [] := by
    intro e
    apply hAtn
    rw [e]
    show (1 : FreeGroup (Fin m)) ^ n ∈ _
    rw [one_pow]
    exact Subgroup.one_mem _
  obtain ⟨ρ, k, hρ, hk, hAtρ⟩ := S41.exists_primitive_root _ At (le_refl _) hAt_ne
  have hpowk : ∀ L, (List.replicate L At).flatten = (List.replicate (L * k) ρ).flatten := by
    intro L; rw [hAtρ, S41.pow_mul]
  have hρl : 0 < ρ.length := hρ.length_pos
  have hρne : ρ ≠ [] := List.length_pos_iff.mp hρl
  have hroot : ∀ (c : Wd m) (s : ℕ), c ∈ Rt T (i + 1) → At ≠ (List.replicate s c).flatten := by
    intro c s hc e
    apply hAtn
    rw [e, mk_pow_flatten, ← pow_mul, mul_comm, pow_mul, ← mk_pow_flatten]
    apply Subgroup.pow_mem
    exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨i + 1, le_refl _, hc⟩)
  have hρrel : ∀ j, j ≤ i + 1 → (List.replicate n ρ).flatten ∉ T.Rel j := by
    intro j hj hmem
    apply hAtn
    rw [hAtρ, mk_pow_flatten, ← pow_mul, mul_comm, pow_mul, ← mk_pow_flatten]
    apply Subgroup.pow_mem
    exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨j, hj, hmem⟩)
  have hρρ : FreeGroup.IsReduced (ρ ++ ρ) := by
    have h := T.mem_can_isReduced hi (T.can_mem i hi (List.replicate (γ + 2) A).flatten)
    rw [hcan _ (by omega), show γ + 2 - γ = 2 by omega, hpowk] at h
    apply h.infix
    rw [← S41.pow_two]
    exact ((TowerFull.pow_prefix_le (by omega)).isInfix).trans ⟨Tw, S, rfl⟩
  have hρfree : ∀ (D : Wd m) (κ : ℕ), FreeMod n T.Rel τ κ D → κ ≤ i + 1 →
      ¬ (List.replicate τ ρ).flatten <:+: D :=
    fun D κ hD hκ => hD.2 ρ hρ (fun j _ hj => hρrel j (by omega))
  have hS0 : T.SideFree i := T.sideFree_zero i h3
  have hK0 := hcan (γ + 3 * τ) (by omega)
  rw [show γ + 3 * τ - γ = 3 * τ by omega, hpowk] at hK0
  have hmemK0 : Tw ++ (List.replicate (3 * τ * k) ρ).flatten ++ S ∈ T.Can i := by
    rw [← hK0]; exact T.can_mem i hi _
  have hpre : Tw ++ (List.replicate (3 * τ) ρ).flatten <+:
      Tw ++ (List.replicate (3 * τ * k) ρ).flatten ++ S := by
    rw [List.append_assoc, List.prefix_append_right_inj]
    exact (TowerFull.pow_prefix_le (Nat.le_mul_of_pos_right _ hk)).trans (List.prefix_append _ _)
  obtain ⟨A₁', D₁, D₃, tri, e1, e2⟩ := h12 i hi _ _ hmemK0 hpre
  obtain ⟨P, hP, hA₁'⟩ := suffix_pow_split (N := 3 * τ) (t := τ) (by omega) e1
    (hρfree D₁ (i + 0) tri.1 (by omega))
  rw [show 3 * τ - τ = 2 * τ by omega] at hA₁'
  have hG : T.can i (Tw ++ (List.replicate (3 * τ) ρ).flatten) =
      Tw ++ ((List.replicate (2 * τ) ρ).flatten ++ P ++ D₃) := by
    rw [e2, hA₁']; simp only [List.append_assoc]
  have hGmem : Tw ++ ((List.replicate (2 * τ) ρ).flatten ++ P ++ D₃) ∈ T.Can i := by
    rw [← hG]; exact T.can_mem i hi _
  obtain ⟨E₂, E₃, G', tri2, e3, e4⟩ := T.ih12_suffix h7 h12 (i := i) (by rw [Nat.add_zero]; exact hi)
    hGmem (List.suffix_append _ _)
  obtain ⟨V, hV, hG'⟩ := prefix_pow_split (N := 2 * τ) (t := τ) (Rr := P ++ D₃) (by omega)
    (by rw [← List.append_assoc]; exact e3) (hρfree E₂ (i + 0) tri2.2.1 (by omega))
  rw [show 2 * τ - τ = τ by omega] at hG'
  have hcls : T.cls i ((List.replicate (2 * τ) ρ).flatten ++ P ++ D₃) =
      T.cls i (List.replicate (3 * τ) ρ).flatten := by
    have hc := T.triAt_cls tri
    rw [T.cls_nil, mul_one] at hc
    rw [T.cls_append, T.cls_append, ← hc, mul_assoc, ← T.cls_append i P D₁, hP, ← T.cls_append,
      ← rp_add, show 2 * τ + τ = 3 * τ by omega]
  have hZ : T.can i (List.replicate (3 * τ) ρ).flatten =
      (E₃ ++ V) ++ (List.replicate τ ρ).flatten ++ (P ++ D₃) := by
    rw [← (T.cls_eq_iff hi).mp hcls, e4, hG']; simp only [List.append_assoc]
  obtain ⟨-, -, fE₃⟩ := hS0 [] E₂ E₃ tri2
  obtain ⟨-, -, fD₃⟩ := hS0 D₁ [] D₃ tri
  have hPi : V ++ (List.replicate τ ρ).flatten ++ P <:+: (List.replicate (3 * τ) At).flatten := by
    have e5 : (List.replicate (3 * τ) ρ).flatten =
        E₂ ++ (V ++ (List.replicate τ ρ).flatten ++ P) ++ D₁ := by
      rw [show E₂ ++ (V ++ (List.replicate τ ρ).flatten ++ P) ++ D₁ =
          (E₂ ++ V) ++ (List.replicate τ ρ).flatten ++ (P ++ D₁) by simp only [List.append_assoc],
        hV, hP, ← rp_add, ← rp_add, show τ + τ + τ = 3 * τ by omega]
    rw [hpowk]
    refine List.IsInfix.trans ⟨E₂, D₁, e5.symm⟩ ?_
    exact (TowerFull.pow_prefix_le (Nat.le_mul_of_pos_right _ hk)).isInfix
  have fPi : Sec72.Free (Rt T (i + 1)) (11 * τ + 1) (V ++ (List.replicate τ ρ).flatten ++ P) :=
    free_infix (hfree (3 * τ) (by omega)).2 hPi
  have hZmem_i : (E₃ ++ V) ++ (List.replicate τ ρ).flatten ++ (P ++ D₃) ∈ T.Can i := by
    rw [← hZ]; exact T.can_mem i hi _
  have hZmem : (E₃ ++ V) ++ (List.replicate τ ρ).flatten ++ (P ++ D₃) ∈ T.Can (i + 1) := by
    apply T.ih4 i hi1 _ hZmem_i
    intro a u ha hu hin
    have e6 : (E₃ ++ V) ++ (List.replicate τ ρ).flatten ++ (P ++ D₃) =
        E₃ ++ (V ++ (List.replicate τ ρ).flatten ++ P) ++ D₃ := by simp only [List.append_assoc]
    rw [e6] at hin
    have bE := Sec72.Free.bnd (rt_rot T h3) ha ((tfree_iff T i E₃).mp fE₃)
    have bPi := Sec72.Free.bnd (rt_rot T h3) ha fPi
    have bD := Sec72.Free.bnd (rt_rot T h3) ha ((tfree_iff T i D₃).mp fD₃)
    have m1 : (34 * τ + 6) * a.length ≤ n * a.length := Nat.mul_le_mul_right _ hn
    have m2 : (34 * τ + 6) * a.length = 2 * (τ * a.length) + 2 * ((11 * τ + 1) * a.length) +
        (10 * τ + 4) * a.length := by ring
    suffices hu12 : u.length < τ * a.length + (11 * τ + 1) * a.length by omega
    rcases infix3_cases hin with h | h | ⟨u₁, u₃, hu', hu₁, hu₃⟩
    · obtain ⟨u₁, u₂, hu', hu₁, hu₂⟩ := infix_append_split h
      have b1 := bE u₁ hu₁ (S44.frac_infix hu ⟨[], u₂, by rw [hu']; simp⟩)
      have b2 := bPi u₂ hu₂ (S44.frac_infix hu ⟨u₁, [], by rw [hu']; simp⟩)
      rw [hu', List.length_append]
      omega
    · obtain ⟨u₂, u₃, hu', hu₂, hu₃⟩ := infix_append_split h
      have b2 := bPi u₂ hu₂ (S44.frac_infix hu ⟨[], u₃, by rw [hu']; simp⟩)
      have b3 := bD u₃ hu₃ (S44.frac_infix hu ⟨u₂, [], by rw [hu']; simp⟩)
      rw [hu', List.length_append]
      omega
    ·
      have b1 := bE u₁ hu₁.isInfix
        (S44.frac_infix hu ⟨[], V ++ (List.replicate τ ρ).flatten ++ P ++ u₃, by
          rw [hu']; simp only [List.append_assoc, List.nil_append]⟩)
      have b3 := bD u₃ hu₃.isInfix
        (S44.frac_infix hu ⟨u₁ ++ (V ++ (List.replicate τ ρ).flatten ++ P), [], by
          rw [hu']; simp only [List.append_nil]⟩)
      have hρτ : FracPower a (List.replicate τ ρ).flatten := S44.frac_infix hu
        ⟨u₁ ++ V, P ++ u₃, by rw [hu']; simp only [List.append_assoc]⟩
      have hal := (rt_prim T h3 a ha).length_pos
      rcases Nat.lt_or_ge (τ * ρ.length) (ρ.length + a.length) with hsm | hbig
      ·
        have m3 : 2 * ρ.length ≤ τ * ρ.length := Nat.mul_le_mul_right _ hτ
        have hVl : V.length ≤ τ * ρ.length := by
          have := congrArg List.length hV
          rw [List.length_append, length_flatten_replicate] at this
          omega
        have hPl : P.length ≤ τ * ρ.length := by
          have := congrArg List.length hP
          rw [List.length_append, length_flatten_replicate] at this
          omega
        have m4 : τ * ρ.length ≤ τ * a.length := Nat.mul_le_mul_left _ (by omega)
        have m5 : (11 * τ + 1) * a.length = 11 * (τ * a.length) + a.length := by ring
        rw [hu']
        simp only [List.length_append, length_flatten_replicate]
        omega
      · exfalso
        obtain ⟨c, s', hcs⟩ := fw_power (L := τ) (rt_prim T h3 a ha) hρne hρτ (List.infix_refl _)
          (by rw [length_flatten_replicate]; exact hbig)
        apply hroot (a.rotate c) (k * s') (rt_rot T h3 a ha c)
        rw [hAtρ, hcs, S41.pow_mul]
  have hfam : ∀ N, τ ≤ N →
      (E₃ ++ V) ++ (List.replicate N ρ).flatten ++ (P ++ D₃) ∈ T.Can (i + 1) :=
    fun N hN => h11 (i + 1) hi1 ρ (E₃ ++ V) (P ++ D₃) (E₃ ++ V) (P ++ D₃) hρ hρρ hρrel
      hZmem hZmem N hN
  obtain ⟨Xr, Yr, -, -, -, -, hmid⟩ := T.cor_3_7 h7 h11 h12 (i + 1)
    (by rw [Nat.add_zero]; exact hi1) hρ hρρ (fun j hj => hρrel j (by omega))
  have hVN : ∀ N, 4 * τ ≤ N → T.can (i + 1) (List.replicate N ρ).flatten =
      Yr ++ (List.replicate (N - 2 * τ) ρ).flatten ++ Xr := by
    intro N hN
    have hm : (E₃ ++ V) ++ (List.replicate (2 * τ) ρ).flatten ++ [] ++
        (List.replicate (N - 2 * τ) ρ).flatten ++ (P ++ D₃) ∈ T.Can (i + 1) := by
      rw [List.append_nil, List.append_assoc (E₃ ++ V), ← rp_add,
        Nat.add_sub_cancel' (by omega : 2 * τ ≤ N)]
      exact hfam N (by omega)
    have h := hmid (E₃ ++ V) [] (P ++ D₃) (2 * τ) (N - 2 * τ) (le_refl _) (by omega) hm
    rw [List.append_nil, ← rp_add, Nat.add_sub_cancel' (by omega : 2 * τ ≤ N)] at h
    rw [h, List.append_nil, List.append_assoc Yr, ← rp_add,
      show 2 * τ - τ + (N - 2 * τ - τ) = N - 2 * τ by omega]
  obtain ⟨U, hU⟩ : ∃ U, U = T.can (i + 1) Tw := ⟨_, rfl⟩
  have hUmem : U ∈ T.Can (i + 1) := by rw [hU]; exact T.can_mem (i + 1) hi1 _
  obtain ⟨p, hp⟩ : ∃ p, p = U.length := ⟨_, rfl⟩
  have hρp : p ≤ (List.replicate p ρ).flatten.length := by
    rw [length_flatten_replicate]; exact Nat.le_mul_of_pos_right _ hρl
  have hV0 : T.can (i + 1) (List.replicate (p + 5 * τ) ρ).flatten =
      Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr := by
    rw [hVN _ (by omega), show p + 5 * τ - 2 * τ = p + 3 * τ by omega]
  have hV0mem : Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr ∈ T.Can (i + 1) := by
    rw [← hV0]; exact T.can_mem (i + 1) hi1 _
  obtain ⟨tri3, eU, eV, -, ecan⟩ := T.ih10 (i + 1) hi1 U _ hUmem hV0mem
  obtain ⟨d, hd⟩ : ∃ d, d = T.dec (i + 1) U (Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr) :=
    ⟨_, rfl⟩
  rw [← hd] at tri3 eU eV ecan
  have hXl : d.X.length ≤ p := by
    have := congrArg List.length eU
    simp only [List.length_append] at this
    omega
  have eV0 : Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr =
      (Yr ++ (List.replicate p ρ).flatten) ++ (List.replicate τ ρ).flatten ++
        ((List.replicate (2 * τ) ρ).flatten ++ Xr) := by
    rw [show p + 3 * τ = p + τ + 2 * τ by omega, rp_add, rp_add]
    simp only [List.append_assoc]
  have q2 : FreeGroup.invRev d.X ++ d.D₂ <+:
      Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr := by
    rw [eV]; exact List.prefix_append _ _
  have q1 : (Yr ++ (List.replicate p ρ).flatten) ++ (List.replicate τ ρ).flatten <+:
      Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr := by
    rw [eV0]; exact List.prefix_append _ _
  have hshort : (FreeGroup.invRev d.X ++ d.D₂).length <
      ((Yr ++ (List.replicate p ρ).flatten) ++ (List.replicate τ ρ).flatten).length := by
    by_contra hc
    obtain ⟨Q, hQ⟩ := List.prefix_of_prefix_length_le q1 q2 (by omega)
    have q3 : FreeGroup.invRev d.X <+: Yr ++ (List.replicate p ρ).flatten := by
      have r1 : FreeGroup.invRev d.X <+: Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr := by
        rw [eV, List.append_assoc]; exact List.prefix_append _ _
      have r2 : Yr ++ (List.replicate p ρ).flatten <+:
          Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr := by
        rw [eV0]
        exact ⟨(List.replicate τ ρ).flatten ++ ((List.replicate (2 * τ) ρ).flatten ++ Xr),
          by simp only [List.append_assoc]⟩
      apply List.prefix_of_prefix_length_le r1 r2
      rw [FreeGroup.invRev_length, List.length_append]
      omega
    obtain ⟨H₂, hH₂⟩ := q3
    rw [← hH₂, List.append_assoc, List.append_assoc] at hQ
    have hQ' := List.append_cancel_left hQ
    apply hρfree d.D₂ (i + 1 + 0) tri3.2.1 (by omega)
    exact ⟨H₂, Q, by rw [← hQ', List.append_assoc]⟩
  obtain ⟨J, hJ⟩ := List.prefix_of_prefix_length_le q2 q1 (Nat.le_of_lt hshort)
  have hB' : d.B' = J ++ ((List.replicate (2 * τ) ρ).flatten ++ Xr) := by
    have h5 : FreeGroup.invRev d.X ++ d.D₂ ++ d.B' =
        FreeGroup.invRev d.X ++ d.D₂ ++ (J ++ ((List.replicate (2 * τ) ρ).flatten ++ Xr)) := by
      rw [← eV, eV0, ← hJ]; simp only [List.append_assoc]
    exact List.append_cancel_left h5
  obtain ⟨W₀, hW₀⟩ : ∃ W₀, W₀ = d.A' ++ d.D₃ ++ J := ⟨_, rfl⟩
  have hout : T.can (i + 1) ((U ++ Yr ++ (List.replicate p ρ).flatten ++
      (List.replicate τ ρ).flatten) ++ (List.replicate τ ρ).flatten ++
      ((List.replicate τ ρ).flatten ++ Xr)) =
      W₀ ++ (List.replicate τ ρ).flatten ++ ((List.replicate τ ρ).flatten ++ Xr) := by
    have e7 : (U ++ Yr ++ (List.replicate p ρ).flatten ++ (List.replicate τ ρ).flatten) ++
        (List.replicate τ ρ).flatten ++ ((List.replicate τ ρ).flatten ++ Xr) =
        U ++ (Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr) := by
      rw [show p + 3 * τ = p + τ + τ + τ by omega, rp_add, rp_add, rp_add]
      simp only [List.append_assoc]
    rw [e7, ecan, hB', hW₀, show 2 * τ = τ + τ by omega, rp_add]
    simp only [List.append_assoc]
  have hR1 : ∀ e, T.can (i + 1) (Tw ++ (List.replicate (p + 5 * τ + e) ρ).flatten) =
      W₀ ++ (List.replicate (2 * τ + e) ρ).flatten ++ Xr := by
    intro e
    have hmem' : (Yr ++ (List.replicate (p + τ) ρ).flatten) ++ (List.replicate τ ρ).flatten ++
        ((List.replicate (τ + e) ρ).flatten ++ Xr) ∈ T.Can (i + 1) := by
      have := T.can_mem (i + 1) hi1 (List.replicate (p + 5 * τ + e) ρ).flatten
      rw [hVN _ (by omega), show p + 5 * τ + e - 2 * τ = p + τ + τ + (τ + e) by omega,
        rp_add ρ (p + τ + τ), rp_add ρ (p + τ)] at this
      simp only [List.append_assoc] at this ⊢
      exact this
    have hb := Tower.can_block_right T h11 hi1 hρ hρρ hρrel hout hmem'
    rw [← T.can_append_can hi1, ← hU, hVN _ (by omega),
      show p + 5 * τ + e - 2 * τ = p + τ + τ + (τ + e) by omega,
      rp_add ρ (p + τ + τ), rp_add ρ (p + τ), rp_add ρ p]
    have e8 : U ++ (Yr ++ ((List.replicate p ρ).flatten ++ (List.replicate τ ρ).flatten ++
        (List.replicate τ ρ).flatten ++ (List.replicate (τ + e) ρ).flatten) ++ Xr) =
        (U ++ Yr ++ (List.replicate p ρ).flatten ++ (List.replicate τ ρ).flatten) ++
          (List.replicate τ ρ).flatten ++ ((List.replicate (τ + e) ρ).flatten ++ Xr) := by
      simp only [List.append_assoc]
    rw [e8, hb, show 2 * τ + e = τ + (τ + e) by omega, rp_add ρ τ (τ + e)]
    simp only [List.append_assoc]
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = T.can (i + 1) S := ⟨_, rfl⟩
  have hS₂mem : S₂ ∈ T.Can (i + 1) := by rw [hS₂]; exact T.can_mem (i + 1) hi1 _
  obtain ⟨p', hp'⟩ : ∃ p', p' = S₂.length := ⟨_, rfl⟩
  have hρp' : p' ≤ (List.replicate p' ρ).flatten.length := by
    rw [length_flatten_replicate]; exact Nat.le_mul_of_pos_right _ hρl
  have hHmem : W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr ∈ T.Can (i + 1) := by
    rw [← hR1]; exact T.can_mem (i + 1) hi1 _
  obtain ⟨tri4, eH, eS, -, ecan2⟩ := T.ih10 (i + 1) hi1 _ S₂ hHmem hS₂mem
  obtain ⟨d2, hd2⟩ : ∃ d2, d2 = T.dec (i + 1)
      (W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr) S₂ := ⟨_, rfl⟩
  rw [← hd2] at tri4 eH eS ecan2
  have hX2l : d2.X.length ≤ p' := by
    have := congrArg List.length eS
    simp only [List.length_append, FreeGroup.invRev_length] at this
    omega
  have eH0 : W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr =
      (W₀ ++ (List.replicate τ ρ).flatten) ++ ((List.replicate τ ρ).flatten ++
        ((List.replicate p' ρ).flatten ++ Xr)) := by
    rw [show 2 * τ + p' = τ + τ + p' by omega, rp_add, rp_add]
    simp only [List.append_assoc]
  have s1 : (List.replicate τ ρ).flatten ++ ((List.replicate p' ρ).flatten ++ Xr) <:+
      W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr := by
    rw [eH0]; exact List.suffix_append _ _
  have s2 : d2.D₁ ++ d2.X <:+ W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr := by
    rw [eH, List.append_assoc]; exact List.suffix_append _ _
  have hshort2 : (d2.D₁ ++ d2.X).length <
      ((List.replicate τ ρ).flatten ++ ((List.replicate p' ρ).flatten ++ Xr)).length := by
    by_contra hc
    obtain ⟨K₁, hK₁⟩ := List.suffix_of_suffix_length_le s1 s2 (by omega)
    have s3 : d2.X <:+ (List.replicate p' ρ).flatten ++ Xr := by
      have r1 : d2.X <:+ W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr := by
        rw [eH]; exact List.suffix_append _ _
      have r2 : (List.replicate p' ρ).flatten ++ Xr <:+
          W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr := by
        rw [eH0]
        exact ⟨W₀ ++ (List.replicate τ ρ).flatten ++ (List.replicate τ ρ).flatten,
          by simp only [List.append_assoc]⟩
      apply List.suffix_of_suffix_length_le r1 r2
      rw [List.length_append]
      omega
    obtain ⟨G₂, hG₂⟩ := s3
    rw [← hG₂] at hK₁
    have hK₁' : K₁ ++ (List.replicate τ ρ).flatten ++ G₂ = d2.D₁ := by
      apply List.append_cancel_right (bs := d2.X)
      rw [← hK₁]; simp only [List.append_assoc]
    apply hρfree d2.D₁ (i + 1 + 0) tri4.1 (by omega)
    exact ⟨K₁, G₂, hK₁'⟩
  obtain ⟨J', hJ'⟩ := List.suffix_of_suffix_length_le s2 s1 (Nat.le_of_lt hshort2)
  have hA'' : d2.A' = W₀ ++ (List.replicate τ ρ).flatten ++ J' := by
    apply List.append_cancel_right (bs := d2.D₁ ++ d2.X)
    rw [← List.append_assoc, ← eH, eH0, ← hJ']
    simp only [List.append_assoc]
  obtain ⟨W₁, hW₁⟩ : ∃ W₁, W₁ = J' ++ d2.D₃ ++ d2.B' := ⟨_, rfl⟩
  have hout2 : T.can (i + 1) (W₀ ++ (List.replicate τ ρ).flatten ++
      ((List.replicate τ ρ).flatten ++ ((List.replicate p' ρ).flatten ++ Xr) ++ S₂)) =
      W₀ ++ (List.replicate τ ρ).flatten ++ W₁ := by
    have eBase : W₀ ++ (List.replicate τ ρ).flatten ++
        ((List.replicate τ ρ).flatten ++ ((List.replicate p' ρ).flatten ++ Xr) ++ S₂) =
        (W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr) ++ S₂ := by
      rw [eH0]; simp only [List.append_assoc]
    rw [eBase, ecan2, hA'', hW₁]
    simp only [List.append_assoc]
  have hR2 : ∀ e, T.can (i + 1) (Tw ++ (List.replicate (p + 5 * τ + p' + e) ρ).flatten ++ S) =
      W₀ ++ (List.replicate (e + τ) ρ).flatten ++ W₁ := by
    intro e
    have hmem' : (W₀ ++ (List.replicate e ρ).flatten) ++ (List.replicate τ ρ).flatten ++
        ((List.replicate τ ρ).flatten ++ ((List.replicate p' ρ).flatten ++ Xr)) ∈
          T.Can (i + 1) := by
      have := T.can_mem (i + 1) hi1 (Tw ++ (List.replicate (p + 5 * τ + (p' + e)) ρ).flatten)
      rw [hR1, show 2 * τ + (p' + e) = e + τ + τ + p' by omega, rp_add ρ (e + τ + τ),
        rp_add ρ (e + τ), rp_add ρ e] at this
      simp only [List.append_assoc] at this ⊢
      exact this
    have hb := Tower.can_block_left T h11 hi1 hρ hρρ hρrel hout2 hmem'
    rw [← T.can_append_can hi1, ← hS₂, show p + 5 * τ + p' + e = p + 5 * τ + (p' + e) by omega,
      hR1, show 2 * τ + (p' + e) = e + τ + τ + p' by omega, rp_add ρ (e + τ + τ),
      rp_add ρ (e + τ), rp_add ρ e]
    have eMid : W₀ ++ ((List.replicate e ρ).flatten ++ (List.replicate τ ρ).flatten ++
        (List.replicate τ ρ).flatten ++ (List.replicate p' ρ).flatten) ++ Xr ++ S₂ =
        (W₀ ++ (List.replicate e ρ).flatten) ++ (List.replicate τ ρ).flatten ++
          ((List.replicate τ ρ).flatten ++ ((List.replicate p' ρ).flatten ++ Xr) ++ S₂) := by
      simp only [List.append_assoc]
    rw [eMid, hb]
    simp only [List.append_assoc]
  obtain ⟨N₂, hN₂⟩ : ∃ N₂, N₂ = p + 5 * τ + p' := ⟨_, rfl⟩
  rw [← hN₂] at hR2
  refine ⟨γ + N₂, W₀, (List.replicate (N₂ * k - N₂ + τ) ρ).flatten ++ W₁, ?_⟩
  intro K hK
  have hKk : (K - γ) * k = (K - (γ + N₂)) * k + N₂ * k := by
    rw [← Nat.add_mul]; congr 1; omega
  have hN₂k : N₂ ≤ N₂ * k := Nat.le_mul_of_pos_right _ hk
  have hKk' : (K - (γ + N₂)) ≤ (K - (γ + N₂)) * k := Nat.le_mul_of_pos_right _ hk
  rw [T.can_succ i hi1, hcan K (by omega), hpowk,
    show (K - γ) * k = N₂ + ((K - γ) * k - N₂) by omega, hR2, hpowk,
    show (K - γ) * k - N₂ + τ = (K - (γ + N₂)) * k + (N₂ * k - N₂ + τ) by omega, rp_add]
  simp only [List.append_assoc]

section Further

variable {α : Type*}

theorem bnd_append_sharp {a A B : List α} {c d : ℕ} (hA : Sec72.Bnd a c A)
    (hB : Sec72.Bnd a d B) : Sec72.Bnd a (c + d - 1) (A ++ B) := by
  intro v ⟨s, t, hst⟩ hf
  have hc := hA.pos
  have hd := hB.pos
  rw [List.append_assoc] at hst
  rcases List.append_eq_append_iff.mp hst with ⟨a', hA', hvt⟩ | ⟨c', hs', hB'⟩
  · rcases List.append_eq_append_iff.mp hvt with ⟨a'', ha', -⟩ | ⟨c', hv', hB'⟩
    · have := hA v ⟨s, a'', by rw [hA', ha', List.append_assoc]⟩ hf
      omega
    · have l1 := hA a' ⟨s, [], by rw [hA', List.append_nil]⟩
        (Sec72.fracPower_infix hf ⟨[], c', by rw [hv', List.nil_append]⟩)
      have l2 := hB c' ⟨[], t, by rw [hB', List.nil_append]⟩
        (Sec72.fracPower_infix hf ⟨a', [], by rw [hv', List.append_nil]⟩)
      rw [hv', List.length_append]
      omega
  · have := hB v ⟨c', t, by rw [hB', List.append_assoc]⟩ hf
    omega

end Further

def L724At (T : Tower m n τ δ R) (i : ℕ) : Prop :=
  ∀ (X W : Wd m),
    X ++ W ++ FreeGroup.invRev X ∈ T.Can i → CycRed W →
    FreeOf n T.Rel (3 * τ) (i + 1) W → FreeGroup.mk W ^ n ∉ relN T.Rel (i + 1) →
    ∀ (γ : ℕ) (Tw S At : Wd m),
      (∀ K, γ ≤ K → T.can i (List.replicate K (X ++ W ++ FreeGroup.invRev X)).flatten =
        Tw ++ (List.replicate (K - γ) At).flatten ++ S) →
      (∃ g : FreeGroup (Fin m),
        g * FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈
          relN T.Rel i) →
      (∀ N, 1 ≤ N → FreeOf n T.Rel (11 * τ + 1) (i + 1) (List.replicate N At).flatten) ∧
        ∃ (γ' : ℕ) (Tw' S' : Wd m), ∀ K, γ' ≤ K →
          T.can (i + 1) (List.replicate K (X ++ W ++ FreeGroup.invRev X)).flatten =
            Tw' ++ (List.replicate (K - γ') At).flatten ++ S'

theorem lemma_7_24_at (T : Tower m n τ 0 R) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hτ : 2 ≤ τ) (hn : 34 * τ + 6 ≤ n) {i : ℕ} (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R) : L724At T i := by
  intro X W hA hW hWf hWn γ Tw S At hcan hconj
  have hi : (i : ℕ∞) ≤ R := rk_pred hi1
  have h3 : T.IH3At (i + 1) := T.ih3At (by omega) hi1
  have hfree := lemma_7_24_free T h11 hi h3 (T.sideFree_zero i h3) hA hWf hWn hcan hconj
  exact ⟨hfree, lemma_7_24_can T h7 h11 h12 hi1 hτ hn hWn hcan hconj hfree⟩

theorem lemma_7_24_rank (i : ℕ) (T : Tower m n τ 0 ((i + 1 : ℕ) : ℕ∞)) (h7 : T.H7)
    (h11 : T.H11) (h12 : T.H12 0) (hτ : 2 ≤ τ) (hn : 34 * τ + 6 ≤ n) : L724At T i :=
  lemma_7_24_at T h7 h11 h12 hτ hn le_rfl

theorem lemma_7_24 (T : TowerFull m n τ 0 R) (hτ : 2 ≤ τ) (hn : 34 * τ + 6 ≤ n) :
    T.Lemma724 := by
  intro i hi1
  exact lemma_7_24_rank i (T.toTower.restrict hi1)
    (fun j hj => T.ih7 j (hj.trans hi1)) (fun j hj => T.ih11 j (hj.trans hi1))
    (fun j hj => T.ih12 j (hj.trans hi1)) hτ hn

theorem infinite_burnside (T : TowerFull m n τ 0 ⊤) (hm : 2 ≤ m) (hτ : 2 ≤ τ)
    (hn : 34 * τ + 6 ≤ n) (hspec : T.toTower.RelSpec) : Infinite (Burnside m n) :=
  T.infinite_burnside hm (by omega) hτ hspec (lemma_7_24 T hτ hn)

end S72

end BurnsideOdd
