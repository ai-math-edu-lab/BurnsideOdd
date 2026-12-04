import BurnsideOdd.Section47b
import BurnsideOdd.InverseTurn
import BurnsideOdd.Mirror

namespace BurnsideOdd

namespace L617

open FreeGroup

section Words

variable {α : Type*}

theorem frac_prefix_rot {a x : List α} (ha : 0 < a.length) (hx : FracPower a x) (N : ℕ)
    (hN : x.length ≤ N * a.length) : ∃ p, x <+: (List.replicate N (a.rotate p)).flatten := by
  obtain ⟨r, hr⟩ := hx.letters
  refine ⟨r, prefix_of_getElem? ?_ ?_⟩
  · rw [length_flatten_replicate, List.length_rotate]
    exact hN
  · intro i hi
    have hl : i < (List.replicate N (a.rotate r)).flatten.length := by
      rw [length_flatten_replicate, List.length_rotate]
      omega
    rw [hr i hi, List.getElem?_eq_getElem hl, ← pw_rotate ha]
    exact getElem?_flatten_replicate N i (List.getElem?_eq_getElem hl)

theorem periodic_agree {β : Type*} {f g : ℕ → β} {p : ℕ} (hp : 0 < p)
    (hf : ∀ i, f (i + p) = f i) (hg : ∀ i, g (i + p) = g i) (h0 : ∀ i, i < p → f i = g i) :
    ∀ i, f i = g i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases Nat.lt_or_ge i p with hi | hi
    · exact h0 i hi
    · have e : i = (i - p) + p := by omega
      rw [e, hf, hg]
      exact ih _ (by omega)

theorem cont_right {a c U w D : List α} (hal : 0 < a.length) (hcl : c.length = a.length)
    (h1 : FracPower c (U ++ w)) (h2 : FracPower a (U ++ D)) (hU : a.length ≤ U.length)
    (hle : w.length ≤ D.length) : w <+: D := by
  obtain ⟨r₁, hr₁⟩ := h1.letters
  obtain ⟨r₂, hr₂⟩ := h2.letters
  have key : ∀ i, pw c (r₁ + i) = pw a (r₂ + i) := by
    refine periodic_agree (p := a.length) hal (fun i => ?_) (fun i => ?_) (fun i hi => ?_)
    · show pw c (r₁ + (i + a.length)) = pw c (r₁ + i)
      rw [← hcl, ← Nat.add_assoc, pw_add_length]
    · show pw a (r₂ + (i + a.length)) = pw a (r₂ + i)
      rw [← Nat.add_assoc, pw_add_length]
    · have hiU : i < U.length := by omega
      have e1 := hr₁ i (by rw [List.length_append]; omega)
      have e2 := hr₂ i (by rw [List.length_append]; omega)
      rw [List.getElem?_append_left hiU] at e1 e2
      rw [← e1, ← e2]
  refine prefix_of_getElem? hle (fun k hk => ?_)
  have e1 := hr₁ (U.length + k) (by rw [List.length_append]; omega)
  have e2 := hr₂ (U.length + k) (by rw [List.length_append]; omega)
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at e1 e2
  rw [e1, e2, key]

theorem frac_reverse {a u : List α} (h : FracPower a u) : FracPower a.reverse u.reverse := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have e : ((List.replicate k a).flatten).reverse = (List.replicate k a.reverse).flatten := by
    rw [List.reverse_flatten, List.map_replicate, List.reverse_replicate]
  rw [← e]
  exact List.reverse_infix.mpr hk

theorem cont_left {a c x E U : List α} (hal : 0 < a.length) (hcl : c.length = a.length)
    (h1 : FracPower c (x ++ U)) (h2 : FracPower a (E ++ U)) (hU : a.length ≤ U.length)
    (hle : x.length ≤ E.length) : x <:+ E := by
  have r1 := frac_reverse h1
  have r2 := frac_reverse h2
  rw [List.reverse_append] at r1 r2
  have h := cont_right (a := a.reverse) (c := c.reverse) (U := U.reverse)
    (by rw [List.length_reverse]; exact hal) (by rw [List.length_reverse, List.length_reverse, hcl]) r1 r2
    (by rw [List.length_reverse, List.length_reverse]; exact hU)
    (by rw [List.length_reverse, List.length_reverse]; exact hle)
  exact List.reverse_prefix.mp h

def Bnd (c X : List α) (β : ℕ) : Prop :=
  ∀ x, x <:+: X → FracPower c x → x.length ≤ β

theorem Bnd.infix {c X Y : List α} {β : ℕ} (h : Bnd c X β) (hY : Y <:+: X) : Bnd c Y β :=
  fun x hx hf => h x (hx.trans hY) hf

theorem Bnd.mono {c X : List α} {β β' : ℕ} (h : Bnd c X β) (hb : β ≤ β') : Bnd c X β' :=
  fun x hx hf => (h x hx hf).trans hb

theorem Bnd.append {c X Y : List α} {β₁ β₂ : ℕ} (h₁ : Bnd c X β₁) (h₂ : Bnd c Y β₂) :
    Bnd c (X ++ Y) (β₁ + β₂) := by
  intro x hx hf
  obtain ⟨x₁, x₂, rfl, i1, i2⟩ := S44b.infix_append_split hx
  have b1 := h₁ x₁ i1 (S47.frac_sub hf ⟨[], x₂, by simp⟩)
  have b2 := h₂ x₂ i2 (S47.frac_sub hf ⟨x₁, [], by simp⟩)
  rw [List.length_append]
  omega

theorem bnd_len (c X : List α) : Bnd c X X.length := fun _ hx _ => hx.length_le

theorem bnd_nil (c : List α) : Bnd c [] 0 := fun x hx _ => by
  have := hx.length_le
  simpa using this

end Words

variable {m n τ δ : ℕ} {R : ℕ∞}

theorem free_frac_short (T : Tower m n τ δ R) (hn : 1 ≤ n) {k j : ℕ} (h3 : T.IH3At k)
    (hjk : j < k) {X c x : Wd m} (hX : FreeMod n T.Rel τ j X)
    (hc : (List.replicate n c).flatten ∈ T.Rel k) (hx : x <:+: X) (hf : FracPower c x) :
    x.length < τ * c.length := by
  by_contra hcon
  have hcl : 0 < c.length := (T.root_primitive h3 hn hc).length_pos
  obtain ⟨p, hp⟩ := S44.rot_pow_prefix hcl hf (k := τ) (by omega)
  exact T.freeMod_no_root_pow hn h3 hjk hX (T.root_rotate' h3 hc p) (hp.isInfix.trans hx)

theorem free_bnd (T : Tower m n τ δ R) (hn : 1 ≤ n) {k j : ℕ} (h3 : T.IH3At k)
    (hjk : j < k) {X c : Wd m} (hX : FreeMod n T.Rel τ j X)
    (hc : (List.replicate n c).flatten ∈ T.Rel k) : Bnd c X (τ * c.length - 1) := by
  intro x hx hf
  have := free_frac_short T hn h3 hjk hX hc hx hf
  omega

theorem free_suffix (T : Tower m n τ δ R) (hn : 1 ≤ n) {k j : ℕ} (h3 : T.IH3At k)
    (hjk : j < k) {X Y Z a : Wd m} (hX : FreeMod n T.Rel τ j X)
    (ha : (List.replicate n a).flatten ∈ T.Rel k) (hs : X <:+ Y ++ Z) (hZ : FracPower a Z)
    (hl : τ * a.length ≤ Z.length) : X <:+ Z ∧ X.length < τ * a.length := by
  have hZs : Z <:+ Y ++ Z := List.suffix_append _ _
  have hshort : X.length < τ * a.length := by
    by_contra hcon
    obtain ⟨t, ht⟩ : ∃ t, t = X.drop (X.length - τ * a.length) := ⟨_, rfl⟩
    have htX : t <:+ X := by rw [ht]; exact List.drop_suffix _ _
    have htl : t.length = τ * a.length := by rw [ht, List.length_drop]; omega
    have htZ : t <:+ Z := List.suffix_of_suffix_length_le (htX.trans hs) hZs (by omega)
    have := free_frac_short T hn h3 hjk hX ha htX.isInfix (S47.frac_sub hZ htZ.isInfix)
    omega
  exact ⟨List.suffix_of_suffix_length_le hs hZs (by omega), hshort⟩

theorem free_prefix (T : Tower m n τ δ R) (hn : 1 ≤ n) {k j : ℕ} (h3 : T.IH3At k)
    (hjk : j < k) {X Y Z a : Wd m} (hX : FreeMod n T.Rel τ j X)
    (ha : (List.replicate n a).flatten ∈ T.Rel k) (hs : X <+: Z ++ Y) (hZ : FracPower a Z)
    (hl : τ * a.length ≤ Z.length) : X <+: Z ∧ X.length < τ * a.length := by
  have hZs : Z <+: Z ++ Y := List.prefix_append _ _
  have hshort : X.length < τ * a.length := by
    by_contra hcon
    obtain ⟨t, ht⟩ : ∃ t, t = X.take (τ * a.length) := ⟨_, rfl⟩
    have htX : t <+: X := by rw [ht]; exact List.take_prefix _ _
    have htl : t.length = τ * a.length := by rw [ht, List.length_take]; omega
    have htZ : t <+: Z := List.prefix_of_prefix_length_le (htX.trans hs) hZs (by omega)
    have := free_frac_short T hn h3 hjk hX ha htX.isInfix (S47.frac_sub hZ htZ.isInfix)
    omega
  exact ⟨List.prefix_of_prefix_length_le hs hZs (by omega), hshort⟩

theorem rel_cycl (T : Tower m n τ δ R) {j : ℕ} (hspec : T.RelSpecAt (j + 1))
    {a : Wd m} (ha : (List.replicate n a).flatten ∈ T.Rel (j + 1)) :
    (List.replicate n a).flatten ∈ T.Cycl j := by
  rcases Nat.lt_or_ge j 2 with hj | hj
  · rcases Nat.lt_or_ge j 1 with hj1 | hj1
    · have e : j = 0 := by omega
      subst e
      rw [hspec.1 rfl] at ha
      obtain ⟨x, -, hc, -⟩ := ha
      exact hc
    · have e : j = 1 := by omega
      subst e
      rw [hspec.2.1 rfl] at ha
      obtain ⟨x, -, hc, -⟩ := ha
      exact hc
  · rw [hspec.2.2 (by omega)] at ha
    obtain ⟨x, -, hc, -⟩ := ha
    rw [show j + 1 - 1 = j by omega] at hc
    exact hc

theorem ambient (T : TowerFull m n τ δ R) (hn : 1 ≤ n) (hτ : 1 ≤ τ) {j : ℕ}
    (hj : (j : ℕ∞) ≤ R) (hspec : T.toTower.RelSpecAt (j + 1)) {a : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel (j + 1)) :
    ∃ B ∈ T.Can j, (List.replicate (2 * n) a).flatten <:+: B := by
  have h1 := rel_cycl T.toTower hspec ha
  have h2 : (List.replicate (2 * n) a).flatten ∈ T.toTower.Cycl j :=
    T.cycl_pow hj hn (by omega) h1
  cases j with
  | zero =>
    have hr : FreeGroup.IsReduced (List.replicate (2 * n) a).flatten :=
      FreeGroup.IsReduced.infix h2 (List.prefix_append _ _).isInfix
    exact ⟨_, T.toTower.mem_can_zero_of_isReduced hr, List.infix_refl _⟩
  | succ j =>
    obtain ⟨-, ⟨B, hB, hinf⟩, -⟩ := h2
    refine ⟨B, hB, ?_⟩
    obtain ⟨q, hq⟩ : ∃ q, τ = q + 1 := ⟨τ - 1, by omega⟩
    rw [hq, List.replicate_succ, List.flatten_cons] at hinf
    exact (List.prefix_append _ _).isInfix.trans hinf

theorem ih3_le (T : TowerFull m n τ δ R) (hn : 1 ≤ n) {r k : ℕ}
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hspec : T.toTower.RelSpecUpTo r) (hk1 : 1 ≤ k)
    (hkr : k ≤ r) : T.toTower.IH3At k :=
  T.ih3At_of_relSpec (hspec k hkr) (rk_mono (by omega) hR) hn hk1

theorem frac_invRev {a u : Wd m} (h : FracPower a u) :
    FracPower (FreeGroup.invRev a) (FreeGroup.invRev u) := by
  obtain ⟨k, s, t, e⟩ := h
  refine ⟨k, FreeGroup.invRev t, FreeGroup.invRev s, ?_⟩
  rw [← invRev_flatten_replicate, ← e]
  simp [FreeGroup.invRev_append, List.append_assoc]

theorem prefix_of_cancel {α : Type*} {A Y Z₀ A₀ X : List α} (h1 : A = Y ++ Z₀)
    (h2 : A = A₀ ++ X) (hl : Z₀.length ≤ X.length) : A₀ <+: Y := by
  have l1 := congrArg List.length h1
  have l2 := congrArg List.length h2
  simp only [List.length_append] at l1 l2
  exact List.prefix_of_prefix_length_le ⟨X, h2.symm⟩ ⟨Z₀, h1.symm⟩ (by omega)

theorem suffix_of_cancel {α : Type*} {B Y Z₀ B₀ X : List α} (h1 : B = Z₀ ++ Y)
    (h2 : B = X ++ B₀) (hl : Z₀.length ≤ X.length) : B₀ <:+ Y := by
  have l1 := congrArg List.length h1
  have l2 := congrArg List.length h2
  simp only [List.length_append] at l1 l2
  exact List.suffix_of_suffix_length_le ⟨X, h2.symm⟩ ⟨Z₀, h1.symm⟩ (by omega)

theorem cancel_len (Y₁ Z₀ Y₂ : Wd m) :
    (FreeGroup.reduce (Y₁ ++ FreeGroup.invRev Z₀ ++ (Z₀ ++ Y₂))).length ≤
      Y₁.length + Y₂.length := by
  have e : FreeGroup.mk (Y₁ ++ FreeGroup.invRev Z₀ ++ (Z₀ ++ Y₂)) = FreeGroup.mk (Y₁ ++ Y₂) := by
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  rw [FreeGroup.reduce.sound e]
  have := (FreeGroup.reduce.red (L := Y₁ ++ Y₂)).length_le
  rw [List.length_append] at this
  exact this

theorem can_long (T : TowerFull m n τ 0 R) (hn : 1 ≤ n) {j : ℕ} (hj : (j : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (j + 1)) {a W L U M : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel (j + 1))
    (hW : W ∈ T.Can j) (hWe : W = L ++ U ++ M) (hU : FracPower a U)
    (hl : 2 * (τ * a.length) ≤ U.length) :
    ∃ E₂ U' D₁ E₃ D₃ : Wd m, U = E₂ ++ U' ++ D₁ ∧ T.can j U = E₃ ++ U' ++ D₃ ∧
      T.toTower.Tri j D₁ [] D₃ ∧ T.toTower.Tri j [] E₂ E₃ ∧
      E₂.length < τ * a.length ∧ D₁.length < τ * a.length := by
  obtain ⟨P', D₁, D₃, triD, e1, e2⟩ := T.ih12 j hj W (L ++ U) hW ⟨M, by rw [hWe]⟩
  have hjk : j < j + 1 := by omega
  obtain ⟨hD₁U, hD₁l⟩ := free_suffix T.toTower hn h3 hjk (j := j) triD.1 ha
    (⟨P', e1.symm⟩ : D₁ <:+ L ++ U) hU (by omega)
  obtain ⟨U₁, hU₁⟩ := hD₁U
  have hP' : P' = L ++ U₁ := by
    rw [← hU₁, ← List.append_assoc] at e1
    exact (List.append_cancel_right e1).symm
  have hmem : L ++ U₁ ++ D₃ ∈ T.Can j := by
    rw [← hP', ← e2]
    exact T.toTower.can_mem j hj _
  obtain ⟨Z, E₂, E₃, triE, f1, f2⟩ := T.ih12Suffix j (by simpa using hj) _ (U₁ ++ D₃) hmem
    ⟨L, by simp [List.append_assoc]⟩
  have hU₁f : FracPower a U₁ := S47.frac_sub hU ⟨[], D₁, by rw [← hU₁]; simp⟩
  have hU₁l : τ * a.length ≤ U₁.length := by
    have := congrArg List.length hU₁
    rw [List.length_append] at this
    omega
  obtain ⟨hE₂U, hE₂l⟩ := free_prefix T.toTower hn h3 hjk (j := j) triE.2.1 ha
    (⟨Z, f1.symm⟩ : E₂ <+: U₁ ++ D₃) hU₁f hU₁l
  obtain ⟨U', hU'⟩ := hE₂U
  have hZ : Z = U' ++ D₃ := by
    rw [← hU', List.append_assoc] at f1
    exact (List.append_cancel_left f1).symm
  refine ⟨E₂, U', D₁, E₃, D₃, ?_, ?_, triD, triE, hE₂l, hD₁l⟩
  · rw [← hU₁, ← hU']
  · have hc : T.can j U = T.can j (U₁ ++ D₃) := by
      apply (T.toTower.cls_eq_iff hj).mp
      have ht := T.toTower.triAt_cls triD
      rw [T.toTower.cls_nil, mul_one] at ht
      rw [← hU₁, T.toTower.cls_append, T.toTower.cls_append, ht]
    rw [hc, f2, hZ, List.append_assoc]

theorem can_sub (T : TowerFull m n τ 0 R) (hn : 1 ≤ n) {j : ℕ} (hj : (j : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (j + 1)) {a W L₀ Pd U M : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel (j + 1))
    (hW : W ∈ T.Can j) (hWe : W = L₀ ++ Pd ++ U ++ M) (hPU : FracPower a (Pd ++ U))
    (hl : τ * a.length ≤ Pd.length) :
    ∃ Q₁ H Q₂ G Q₃ X₁ X₃ : Wd m, T.can j U = X₁ ++ Q₂ ++ X₃ ∧ X₁ <:+: Q₁ ++ H ∧
      X₃ <:+: G ++ Q₃ ∧
      FreeMod n T.Rel τ j Q₁ ∧ FreeMod n T.Rel τ j Q₂ ∧ FreeMod n T.Rel τ j Q₃ ∧
      FracPower (FreeGroup.invRev a) H ∧ FracPower a G ∧ (H = [] ∨ G = []) ∧
      H.length + G.length < τ * a.length + U.length := by
  obtain ⟨L, hL⟩ : ∃ L, L = L₀ ++ Pd := ⟨_, rfl⟩
  have hWe' : W = L ++ U ++ M := by rw [hWe, hL]
  have hjk : j < j + 1 := by omega
  obtain ⟨L', F₁, F₃, triF, e1, e2⟩ := T.ih12 j hj W L hW
    ⟨U ++ M, by rw [hWe']; simp [List.append_assoc]⟩
  obtain ⟨P', D₁, D₃, triD, g1, g2⟩ := T.ih12 j hj W (L ++ U) hW ⟨M, by rw [hWe']⟩
  have hPd : FracPower a Pd := S47.frac_sub hPU ⟨[], U, by simp⟩
  obtain ⟨hF₁, hF₁l⟩ := free_suffix T.toTower hn h3 hjk (j := j) triF.1 ha
    (⟨L', by rw [← hL, e1]⟩ : F₁ <:+ L₀ ++ Pd) hPd hl
  obtain ⟨hD₁, hD₁l⟩ := free_suffix T.toTower hn h3 hjk (j := j) triD.1 ha
    (⟨P', by rw [← g1, hL, List.append_assoc]⟩ : D₁ <:+ L₀ ++ (Pd ++ U)) hPU
    (by rw [List.length_append]; omega)
  have hAm : FreeGroup.invRev (T.can j L) ∈ T.Can j :=
    T.invRev_mem_can hj (T.toTower.can_mem j hj _)
  have hBm : T.can j (L ++ U) ∈ T.Can j := T.toTower.can_mem j hj _
  have hcan : T.can j U = T.can j (FreeGroup.invRev (T.can j L) ++ T.can j (L ++ U)) := by
    apply (T.toTower.cls_eq_iff hj).mp
    rw [T.toTower.cls_append, T.toTower.cls_invRev, T.toTower.cls_can hj,
      T.toTower.cls_can hj, T.toTower.cls_append]
    group
  obtain ⟨A', E₁, E₂, E₃, B', X, tri, hAe, hBe, hred, hres⟩ := T.toTower.ih10_exists hj hAm hBm
  have hAeq : FreeGroup.invRev (T.can j L) = FreeGroup.invRev F₃ ++ FreeGroup.invRev L' := by
    rw [e2, FreeGroup.invRev_append]
  have hBeq : T.can j (L ++ U) = P' ++ D₃ := g2
  have hlenX : 2 * X.length + (FreeGroup.reduce (FreeGroup.invRev (T.can j L) ++
      T.can j (L ++ U))).length = (FreeGroup.invRev (T.can j L)).length +
      (T.can j (L ++ U)).length := by
    have l1 := congrArg List.length hAe
    have l2 := congrArg List.length hBe
    have l3 := congrArg List.length hred
    simp only [List.length_append, FreeGroup.invRev_length] at l1 l2 l3 ⊢
    omega
  have hL'pre : L' <+: L ++ U := ⟨F₁ ++ U, by rw [e1, List.append_assoc]⟩
  have hP'pre : P' <+: L ++ U := ⟨D₁, g1.symm⟩
  have fQ₁ : FreeMod n T.Rel τ j (FreeGroup.invRev F₃) :=
    T.toTower.freeMod_invRev (k := j) hj triF.2.2.1
  have fQ₂ : FreeMod n T.Rel τ j E₃ := tri.2.2.1
  have fQ₃ : FreeMod n T.Rel τ j D₃ := triD.2.2.1
  have hres' : T.can j U = A' ++ E₃ ++ B' := by rw [hcan, hres]
  rcases Nat.le_total L'.length P'.length with hle | hle
  ·
    obtain ⟨g, hg⟩ := List.prefix_of_prefix_length_le hL'pre hP'pre hle
    have hgD : F₁ ++ U = g ++ D₁ := by
      have h0 : L' ++ (F₁ ++ U) = L' ++ (g ++ D₁) := by
        rw [← List.append_assoc, ← e1, g1, ← hg, List.append_assoc]
      exact List.append_cancel_left h0
    have hcanc : L'.length ≤ X.length := by
      have e : FreeGroup.invRev (T.can j L) ++ T.can j (L ++ U) =
          FreeGroup.invRev F₃ ++ FreeGroup.invRev L' ++ (L' ++ (g ++ D₃)) := by
        rw [hAeq, hBeq, ← hg, List.append_assoc L' g D₃]
      have hr := cancel_len (FreeGroup.invRev F₃) L' (g ++ D₃)
      rw [← e] at hr
      have lA := congrArg List.length hAeq
      have lB := congrArg List.length hBeq
      rw [← hg] at lB
      simp only [List.length_append, FreeGroup.invRev_length] at lA lB hr hlenX
      omega
    have hX₁ : A' <+: FreeGroup.invRev F₃ :=
      (List.prefix_append _ _).trans
        (prefix_of_cancel hAeq (hAe.trans (by rw [List.append_assoc]))
          (by rw [FreeGroup.invRev_length]; exact hcanc))
    have hX₃ : B' <:+ g ++ D₃ :=
      suffix_of_cancel (hBeq.trans (by rw [← hg, List.append_assoc]))
        (hBe.trans (by rw [List.append_assoc]))
        (by rw [List.length_append, FreeGroup.invRev_length]; omega)
    have hgP : g <:+: Pd ++ U := by
      obtain ⟨t, ht⟩ := hF₁
      exact ⟨t, D₁, by rw [List.append_assoc, ← hgD, ← List.append_assoc, ht]⟩
    have hgl := congrArg List.length hgD
    simp only [List.length_append] at hgl
    refine ⟨FreeGroup.invRev F₃, [], E₃, g, D₃, A', B', hres', ?_, hX₃.isInfix, fQ₁, fQ₂, fQ₃,
      ⟨0, List.nil_infix⟩, S47.frac_sub hPU hgP, Or.inl rfl, ?_⟩
    · rw [List.append_nil]
      exact hX₁.isInfix
    · simp only [List.length_nil]
      omega
  ·
    obtain ⟨h, hh⟩ := List.prefix_of_prefix_length_le hP'pre hL'pre hle
    have hhD : h ++ F₁ ++ U = D₁ := by
      have h0 : P' ++ (h ++ F₁ ++ U) = P' ++ D₁ := by
        rw [← g1, e1, ← hh]
        simp only [List.append_assoc]
      exact List.append_cancel_left h0
    have hcanc : P'.length ≤ X.length := by
      have e : FreeGroup.invRev (T.can j L) ++ T.can j (L ++ U) =
          (FreeGroup.invRev F₃ ++ FreeGroup.invRev h) ++ FreeGroup.invRev P' ++ (P' ++ D₃) := by
        rw [hAeq, hBeq, ← hh, FreeGroup.invRev_append]
        simp only [List.append_assoc]
      have hr := cancel_len (FreeGroup.invRev F₃ ++ FreeGroup.invRev h) P' D₃
      rw [← e] at hr
      have lA := congrArg List.length hAeq
      have lB := congrArg List.length hBeq
      rw [← hh] at lA
      simp only [List.length_append, FreeGroup.invRev_length] at lA lB hr hlenX
      omega
    have hX₁ : A' <+: FreeGroup.invRev F₃ ++ FreeGroup.invRev h :=
      (List.prefix_append _ _).trans
        (prefix_of_cancel (hAeq.trans (by rw [← hh, FreeGroup.invRev_append, List.append_assoc]))
          (hAe.trans (by rw [List.append_assoc]))
          (by rw [FreeGroup.invRev_length]; exact hcanc))
    have hX₃ : B' <:+ D₃ :=
      suffix_of_cancel hBeq (hBe.trans (by rw [List.append_assoc]))
        (by rw [List.length_append, FreeGroup.invRev_length]; omega)
    have hhP : h <:+: Pd ++ U := by
      obtain ⟨t, ht⟩ := hD₁
      exact ⟨t, F₁ ++ U, by rw [← ht, ← hhD]; simp only [List.append_assoc]⟩
    have hhl := congrArg List.length hhD
    simp only [List.length_append] at hhl
    refine ⟨FreeGroup.invRev F₃, FreeGroup.invRev h, E₃, [], D₃, A', B', hres', hX₁.isInfix,
      ?_, fQ₁, fQ₂, fQ₃, frac_invRev (S47.frac_sub hPU hhP), ⟨0, List.nil_infix⟩,
      Or.inr rfl, ?_⟩
    · rw [List.nil_append]
      exact hX₃.isInfix
    · simp only [List.length_nil, FreeGroup.invRev_length]
      omega

theorem per_same (T : TowerFull m n τ 0 R) (hn : 1 ≤ n) (hτ : 2 ≤ τ) {k : ℕ} (hk : 1 ≤ k)
    (hR : ((k - 1 : ℕ) : ℕ∞) ≤ R) (hspec : T.toTower.RelSpecAt k) {b c x : Wd m}
    (hb : (List.replicate n b).flatten ∈ T.Rel k) (hc : (List.replicate n c).flatten ∈ T.Rel k)
    (hxb : FracPower b x) (hxc : FracPower c x) :
    x.length < (τ + 1) * c.length ∨ b.length = c.length := by
  have hC := T.ctx_axioms_zero k hk hR hn hτ hspec
  by_cases h : (τ + 1) * c.length ≤ x.length
  · exact Or.inr (hC.root_length_eq (b := c) (c := b) hc hb hxc hxb h)
  · exact Or.inl (by omega)

theorem per_higher (T : TowerFull m n τ δ R) (hn : 2 ≤ n) (hτ : 2 ≤ τ) {i k : ℕ} (hi : 1 ≤ i)
    (hik : i < k) (hR : ((k - 1 : ℕ) : ℕ∞) ≤ R) (hspec : T.toTower.RelSpecUpTo k)
    {b c x : Wd m}
    (hb : (List.replicate n b).flatten ∈ T.Rel i) (hc : (List.replicate n c).flatten ∈ T.Rel k)
    (hxb : FracPower b x) (hxc : FracPower c x) : x.length < 2 * c.length := by
  have h3i := ih3_le T (by omega) hR hspec hi hik.le
  have h3k := ih3_le T (by omega) hR hspec (by omega) le_rfl
  have pb := T.toTower.root_primitive h3i (by omega) hb
  have pc := T.toTower.root_primitive h3k (by omega) hc
  have hbl := pb.length_pos
  have hcl := pc.length_pos
  by_contra hcon
  rcases Nat.lt_or_ge (n * b.length) (2 * c.length) with hsm | hbig
  · have hbc : b.length < c.length := by
      have : 2 * b.length ≤ n * b.length := Nat.mul_le_mul_right _ hn
      omega
    obtain ⟨q, hq⟩ := common_frac_power pb pc hxb hxc (by omega)
    have := congrArg List.length hq
    rw [List.length_rotate] at this
    omega
  · obtain ⟨y, hy⟩ : ∃ y, y = x.take (2 * c.length) := ⟨_, rfl⟩
    have hyx : y <+: x := by rw [hy]; exact List.take_prefix _ _
    have hyl : y.length = 2 * c.length := by rw [hy, List.length_take]; omega
    have hyb : FracPower b y := S47.frac_sub hxb hyx.isInfix
    have hyc : FracPower c y := S47.frac_sub hxc hyx.isInfix
    obtain ⟨p, hp⟩ := frac_prefix_rot hbl hyb n (by omega)
    have hnc : 2 * c.length ≤ n * c.length := Nat.mul_le_mul_right _ hn
    obtain ⟨q, hq⟩ := frac_prefix_rot hcl hyc n (by omega)
    have h := (T.cor_4_12 hspec hR (by omega) hτ hi hik.le (T.toTower.root_rotate' h3i hb p)
      (T.toTower.root_rotate' h3k hc q) hp hq).1 hik
    rw [List.length_rotate] at h
    omega

def SubShape (T : TowerFull m n τ 0 R) (j : ℕ) (a U Y : Wd m) : Prop :=
  ∃ Q₁ H Q₂ G Q₃ X₁ X₃ : Wd m, Y = X₁ ++ Q₂ ++ X₃ ∧ X₁ <:+: Q₁ ++ H ∧
      X₃ <:+: G ++ Q₃ ∧
      FreeMod n T.Rel τ j Q₁ ∧ FreeMod n T.Rel τ j Q₂ ∧ FreeMod n T.Rel τ j Q₃ ∧
      FracPower (FreeGroup.invRev a) H ∧ FracPower a G ∧ (H = [] ∨ G = []) ∧
      H.length + G.length < τ * a.length + U.length

theorem sub_shape (T : TowerFull m n τ 0 R) (hn : 1 ≤ n) (hτ : 1 ≤ τ) (hτn : τ ≤ n) {j : ℕ}
    (hj : (j : ℕ∞) ≤ R) (hspec : T.toTower.RelSpecAt (j + 1)) (h3 : T.toTower.IH3At (j + 1))
    {a X U Y : Wd m} (ha : (List.replicate n a).flatten ∈ T.Rel (j + 1))
    (hsplit : X ++ U ++ Y = (List.replicate n a).flatten) :
    SubShape T j a U (T.can j U) := by
  obtain ⟨B, hB, s, t, hst⟩ := ambient T hn hτ hj hspec ha
  have e2 : (List.replicate (2 * n) a).flatten =
      (List.replicate n a).flatten ++ X ++ U ++ Y := by
    rw [two_mul, flatten_replicate_add, ← hsplit]
    simp only [List.append_assoc]
  have hPU : FracPower a ((List.replicate n a).flatten ++ X ++ U) :=
    ⟨2 * n, [], Y, by rw [e2]; simp⟩
  have hl : τ * a.length ≤ ((List.replicate n a).flatten ++ X).length := by
    rw [List.length_append, length_flatten_replicate]
    have := Nat.mul_le_mul_right a.length hτn
    omega
  exact can_sub T hn hj h3 ha hB (L₀ := s) (M := Y ++ t)
    (by rw [← hst, e2]; simp only [List.append_assoc]) (by simpa [List.append_assoc] using hPU) hl

theorem bnd_pieces {c Q₁ H Q₂ G Q₃ X₁ X₃ : Wd m} {β₁ βH β₂ βG β₃ : ℕ}
    (b₁ : Bnd c Q₁ β₁) (bH : Bnd c H βH) (b₂ : Bnd c Q₂ β₂) (bG : Bnd c G βG) (b₃ : Bnd c Q₃ β₃)
    (h₁ : X₁ <:+: Q₁ ++ H) (h₃ : X₃ <:+: G ++ Q₃) :
    Bnd c (X₁ ++ Q₂ ++ X₃) (β₁ + βH + β₂ + (βG + β₃)) :=
  Bnd.append (Bnd.append ((Bnd.append b₁ bH).infix h₁) b₂) ((Bnd.append bG b₃).infix h₃)

theorem shape_same (T : TowerFull m n τ 0 R) (hn : 1 ≤ n) (hτ : 2 ≤ τ) {j : ℕ}
    (hj : (j : ℕ∞) ≤ R) (hspec : T.toTower.RelSpecAt (j + 1)) (h3 : T.toTower.IH3At (j + 1))
    {a U Y c : Wd m} (ha : (List.replicate n a).flatten ∈ T.Rel (j + 1))
    (hc : (List.replicate n c).flatten ∈ T.Rel (j + 1)) (hS : SubShape T j a U Y) :
    (c.length = a.length → Bnd c Y (4 * (τ * a.length) + U.length)) ∧
      (c.length ≠ a.length → Bnd c Y ((5 * τ + 2) * c.length)) := by
  obtain ⟨Q₁, H, Q₂, G, Q₃, X₁, X₃, hY, h₁, h₃, f₁, f₂, f₃, pH, pG, -, hHG⟩ := hS
  have hjk : j < j + 1 := by omega
  have b₁ := free_bnd T.toTower hn h3 hjk f₁ hc
  have b₂ := free_bnd T.toTower hn h3 hjk f₂ hc
  have b₃ := free_bnd T.toTower hn h3 hjk f₃ hc
  have hai := T.toTower.root_invRev h3 ha
  have hR' : (((j + 1) - 1 : ℕ) : ℕ∞) ≤ R := by simpa using hj
  rw [hY]
  constructor
  · intro hca
    have := bnd_pieces b₁ (bnd_len c H) b₂ (bnd_len c G) b₃ h₁ h₃
    refine this.mono ?_
    rw [hca]
    omega
  · intro hca
    have bH : Bnd c H ((τ + 1) * c.length - 1) := by
      intro x hx hf
      rcases per_same T hn hτ (by omega) hR' hspec hai hc (S47.frac_sub pH hx) hf with h | h
      · omega
      · rw [FreeGroup.invRev_length] at h
        exact absurd h.symm hca
    have bG : Bnd c G ((τ + 1) * c.length - 1) := by
      intro x hx hf
      rcases per_same T hn hτ (by omega) hR' hspec ha hc (S47.frac_sub pG hx) hf with h | h
      · omega
      · exact absurd h.symm hca
    refine (bnd_pieces b₁ bH b₂ bG b₃ h₁ h₃).mono ?_
    have e : (5 * τ + 2) * c.length = 5 * (τ * c.length) + 2 * c.length := by ring
    have e2 : (τ + 1) * c.length = τ * c.length + c.length := by ring
    rw [e, e2]
    omega

theorem shape_higher (T : TowerFull m n τ 0 R) (hn : 2 ≤ n) (hτ : 2 ≤ τ) {j k : ℕ}
    (hjk : j + 1 < k) (hR : ((k - 1 : ℕ) : ℕ∞) ≤ R) (hspec : T.toTower.RelSpecUpTo k)
    {a U Y c : Wd m} (ha : (List.replicate n a).flatten ∈ T.Rel (j + 1))
    (hc : (List.replicate n c).flatten ∈ T.Rel k) (hS : SubShape T j a U Y) :
    Bnd c Y ((3 * τ + 2) * c.length) := by
  obtain ⟨Q₁, H, Q₂, G, Q₃, X₁, X₃, hY, h₁, h₃, f₁, f₂, f₃, pH, pG, hor, -⟩ := hS
  have h3 := ih3_le T (by omega) hR hspec (by omega) le_rfl
  have hj1 : j < k := by omega
  have b₁ := free_bnd T.toTower (by omega) h3 hj1 f₁ hc
  have b₂ := free_bnd T.toTower (by omega) h3 hj1 f₂ hc
  have b₃ := free_bnd T.toTower (by omega) h3 hj1 f₃ hc
  have h3i := ih3_le T (by omega) hR hspec (k := j + 1) (by omega) (by omega)
  have hai := T.toTower.root_invRev h3i ha
  have per : ∀ {b P : Wd m}, (List.replicate n b).flatten ∈ T.Rel (j + 1) → FracPower b P →
      Bnd c P (2 * c.length - 1) := by
    intro b P hb hP x hx hf
    have := per_higher T hn hτ (by omega) hjk hR hspec hb hc (S47.frac_sub hP hx) hf
    omega
  rw [hY]
  have e : (3 * τ + 2) * c.length = 3 * (τ * c.length) + 2 * c.length := by ring
  rcases hor with rfl | rfl
  · refine (bnd_pieces b₁ (bnd_nil c) b₂ (per ha pG) b₃ h₁ h₃).mono ?_
    rw [e]
    omega
  · refine (bnd_pieces b₁ (per hai pH) b₂ (bnd_nil c) b₃ h₁ h₃).mono ?_
    rw [e]
    omega

theorem q_le_of_same {x c s n τ k : ℕ} (hx : x ≤ k * (τ * c) + s) (hs : 2 * s ≤ n * c + 1)
    (hc : 1 ≤ c) : (x : ℚ) ≤ ((n : ℚ) / 2 + k * τ + 1) * c := by
  have q1 : (x : ℚ) ≤ k * ((τ : ℚ) * c) + s := by exact_mod_cast hx
  have q2 : 2 * (s : ℚ) ≤ (n : ℚ) * c + 1 := by exact_mod_cast hs
  have q3 : (1 : ℚ) ≤ c := by exact_mod_cast hc
  have e : ((n : ℚ) / 2 + k * τ + 1) * c = (n : ℚ) * c / 2 + k * ((τ : ℚ) * c) + c := by ring
  rw [e]
  linarith

theorem q_le_of_mul {x c : ℕ} {k κ : ℚ} (hx : x ≤ k * c) (hk : k ≤ κ) :
    (x : ℚ) ≤ κ * c := by
  have h2 : k * (c : ℚ) ≤ κ * c := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)
  exact le_trans (by exact_mod_cast hx) h2

theorem pref_top (T : TowerFull m n τ 0 R) (hn : 8 * τ + 2 ≤ n) (hτ : 2 ≤ τ)
    {r : ℕ} (hr : 1 ≤ r) (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hspec : T.toTower.RelSpecAt r)
    {w : Wd m} (hw : w ∈ T.Rel r) {s : ℕ} (hs : 2 * s ≤ w.length + 1) :
    T.can (r - 1) (w.take s) ∈ S47.SCan (T.toTower.ctxS r τ) ((n : ℚ) / 2 + 2 * τ + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  have hj : (j : ℕ∞) ≤ R := by simpa using hR
  have h3 := T.ih3At_of_relSpec hspec hR (by omega) hr
  obtain ⟨a, -, -, rfl⟩ := T.toTower.lemma_4_5_pow hspec (by omega) hr hw
  obtain ⟨U, hU⟩ : ∃ U, U = ((List.replicate n a).flatten).take s := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ((List.replicate n a).flatten).drop s := ⟨_, rfl⟩
  have hsplit : U ++ Y = (List.replicate n a).flatten := by rw [hU, hY, List.take_append_drop]
  have htl : U.length ≤ s := by rw [hU]; exact List.length_take_le _ _
  rw [length_flatten_replicate] at hs
  have hR' : (((j + 1) - 1 : ℕ) : ℕ∞) ≤ R := hR
  refine ⟨T.toTower.can_mem j hj _, ?_⟩
  rw [← hU]
  intro c hc x hx hf
  change x <:+: T.can j U at hx
  have hc' : (List.replicate n c).flatten ∈ T.Rel (j + 1) := hc
  have hcl : 0 < c.length := (T.toTower.root_primitive h3 (by omega) hc').length_pos
  have hjk : j < j + 1 := by omega
  by_cases hlong : 2 * (τ * a.length) ≤ U.length
  · obtain ⟨B, hB, s₀, t₀, hst⟩ := ambient T (by omega) (by omega) hj hspec hw
    have hWe : B = (s₀ ++ (List.replicate n a).flatten) ++ U ++ (Y ++ t₀) := by
      rw [← hst, two_mul, flatten_replicate_add, ← hsplit]
      simp only [List.append_assoc]
    have hUf : FracPower a U := ⟨n, [], Y, by rw [← hsplit]; simp⟩
    obtain ⟨E₂, U', D₁, E₃, D₃, hUe, hcan, triD, triE, -, -⟩ :=
      can_long T (by omega) hj h3 hw hB hWe hUf hlong
    rw [hcan] at hx
    have b₁ := free_bnd T.toTower (by omega) h3 hjk (j := j) triE.2.2.1 hc'
    have b₃ := free_bnd T.toTower (by omega) h3 hjk (j := j) triD.2.2.1 hc'
    have hU'U : U' <:+: U := ⟨E₂, D₁, hUe.symm⟩
    have hU'l := hU'U.length_le
    by_cases hca : c.length = a.length
    · have hb := (Bnd.append (Bnd.append b₁ (bnd_len c U')) b₃) x hx hf
      rw [hca] at hb
      rw [hca]
      exact q_le_of_same (k := 2) (by omega) hs (by omega)
    · have bU : Bnd c U' ((τ + 1) * c.length - 1) := by
        intro y hy hfy
        rcases per_same T (by omega) hτ (by omega) hR' hspec hw hc'
          (S47.frac_sub hUf (hy.trans hU'U)) hfy with h | h
        · omega
        · exact absurd h.symm hca
      have hb := (Bnd.append (Bnd.append b₁ bU) b₃) x hx hf
      have e : (τ + 1) * c.length = τ * c.length + c.length := by ring
      refine q_le_of_mul (k := ((3 * τ + 1 : ℕ) : ℚ)) ?_ ?_
      · have e2 : (3 * τ + 1) * c.length = 3 * (τ * c.length) + c.length := by ring
        have : x.length ≤ (3 * τ + 1) * c.length := by omega
        exact_mod_cast this
      · have : ((2 * τ : ℕ) : ℚ) ≤ n := by exact_mod_cast (show 2 * τ ≤ n by omega)
        push_cast at this ⊢
        linarith
  · have hS := sub_shape T (by omega) (by omega) (by omega) hj hspec h3 hw (X := []) (U := U)
      (Y := Y) (by simpa using hsplit)
    obtain ⟨b1, b2⟩ := shape_same T (by omega) hτ hj hspec h3 hw hc' hS
    by_cases hca : c.length = a.length
    · have hb := b1 hca x hx hf
      rw [hca]
      refine q_le_of_mul (k := ((6 * τ : ℕ) : ℚ)) ?_ ?_
      · have e2 : 6 * τ * a.length = 6 * (τ * a.length) := by ring
        have : x.length ≤ 6 * τ * a.length := by omega
        exact_mod_cast this
      · have : ((8 * τ : ℕ) : ℚ) ≤ n := by exact_mod_cast (show 8 * τ ≤ n by omega)
        push_cast at this ⊢
        linarith
    · have hb := b2 hca x hx hf
      refine q_le_of_mul (k := ((5 * τ + 2 : ℕ) : ℚ)) (by exact_mod_cast hb) ?_
      have : ((6 * τ + 2 : ℕ) : ℚ) ≤ n := by exact_mod_cast (show 6 * τ + 2 ≤ n by omega)
      push_cast at this ⊢
      linarith

theorem turn_of_long (T : TowerFull m n τ 0 R) (hn : 1 ≤ n) (hτ : 2 ≤ τ)
    {j : ℕ} (hj : (j : ℕ∞) ≤ R) (hspec : T.toTower.RelSpecAt (j + 1)) {a X U Y : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel (j + 1))
    (hsplit : X ++ U ++ Y = (List.replicate n a).flatten)
    (hlong : (3 * τ + 1) * a.length ≤ U.length) :
    ∃ E₂ U' D₁ E₃ D₃ : Wd m, U = E₂ ++ U' ++ D₁ ∧ T.can j U = E₃ ++ U' ++ D₃ ∧
      T.toTower.Tri j D₁ [] D₃ ∧ T.toTower.Tri j [] E₂ E₃ ∧
      E₂.length < τ * a.length ∧ D₁.length < τ * a.length ∧
      ∃ L u M b v x y : Wd m, S47.TurnData (T.toTower.ctxS (j + 1) τ) (T.can j U)
          (T.can j (FreeGroup.invRev (Y ++ X))) L u M b v ∧
        u = x ++ U' ++ y ∧ E₃ = L ++ x ∧ D₃ = y ++ M ∧ u <:+: U ∧ b.length = a.length := by
  have hR' : (((j + 1) - 1 : ℕ) : ℕ∞) ≤ R := by simpa using hj
  have h3 := T.ih3At_of_relSpec hspec hR' hn (by omega)
  have hC := T.ctx_axioms_zero (j + 1) (by omega) hR' hn hτ hspec
  have hal : 0 < a.length := (T.toTower.root_primitive h3 hn ha).length_pos
  obtain ⟨B, hB, s₀, t₀, hst⟩ := ambient T hn (by omega) hj hspec ha
  have hU : FracPower a U := ⟨n, X, Y, hsplit⟩
  have hWe : B = (s₀ ++ ((List.replicate n a).flatten ++ X)) ++ U ++ (Y ++ t₀) := by
    rw [← hst, two_mul, flatten_replicate_add, ← hsplit]
    simp only [List.append_assoc]
  have e3 : (3 * τ + 1) * a.length = 2 * (τ * a.length) + (τ * a.length + a.length) := by ring
  obtain ⟨E₂, U', D₁, E₃, D₃, hUe, hcan, triD, triE, hE₂l, hD₁l⟩ :=
    can_long T hn hj h3 ha hB hWe hU (by omega)
  have hUl := congrArg List.length hUe
  simp only [List.length_append] at hUl
  have hU'l : (τ + 1) * a.length ≤ U'.length := by
    have : (τ + 1) * a.length = τ * a.length + a.length := by ring
    omega
  have hU'a : a.length ≤ U'.length := by
    have : (τ + 1) * a.length = τ * a.length + a.length := by ring
    omega
  have hU'U : U' <:+: U := ⟨E₂, D₁, hUe.symm⟩
  have hU'f : FracPower a U' := S47.frac_sub hU hU'U
  have hfrac : (T.toTower.ctxS (j + 1) τ).IsFrac U' := ⟨a, ha, hU'f⟩
  obtain ⟨L, x, y, M, hE₃, hD₃, hmax⟩ := RankCtx.exists_maxOcc _ hfrac E₃ D₃
  obtain ⟨c, hc, hcf⟩ := hmax.1
  have hcl : c.length = a.length :=
    hC.root_length_eq (b := a) (c := c) ha hc hU'f
      (S47.frac_sub hcf ⟨x, y, rfl⟩) hU'l
  have hcpos : 0 < c.length := by omega
  have fU'y : FracPower c (U' ++ y) := S47.frac_sub hcf ⟨x, [], by simp [List.append_assoc]⟩
  have fxU' : FracPower c (x ++ U') := S47.frac_sub hcf ⟨[], y, by simp [List.append_assoc]⟩
  have fU'D : FracPower a (U' ++ D₁) :=
    S47.frac_sub hU ⟨E₂, [], by rw [hUe]; simp [List.append_assoc]⟩
  have fEU' : FracPower a (E₂ ++ U') :=
    S47.frac_sub hU ⟨[], D₁, by rw [hUe]; simp [List.append_assoc]⟩
  have hcanm : T.can j U ∈ T.Can j := T.toTower.can_mem j hj _
  have clsD : T.toTower.cls j D₁ = T.toTower.cls j D₃ := by
    have := T.toTower.triAt_cls triD
    rwa [T.toTower.cls_nil, mul_one] at this
  have clsE : T.toTower.cls j E₂ = T.toTower.cls j E₃ := by
    have := T.toTower.triAt_cls triE
    rwa [T.toTower.cls_nil, one_mul] at this
  have hyD : y <+: D₁ := by
    by_cases hle : y.length ≤ D₁.length
    · exact cont_right (U := U') (w := y) (D := D₁) hal hcl fU'y fU'D hU'a hle
    · exfalso
      obtain ⟨z, hz⟩ := cont_right (a := c) (c := a) (U := U') (w := D₁) (D := y) hcpos
        hcl.symm fU'D fU'y (by omega) (by omega)
      have hzne : z ++ M ≠ [] := by
        intro h0
        have hz0 := (List.append_eq_nil_iff.mp h0).1
        rw [hz0, List.append_nil] at hz
        rw [← hz] at hle
        exact hle le_rfl
      have e : D₃ = D₁ ++ (z ++ M) := by rw [hD₃, ← hz, List.append_assoc]
      have h1 : T.toTower.cls j (z ++ M) = 1 := by
        rw [e, T.toTower.cls_append] at clsD
        exact mul_left_cancel (clsD.symm.trans (mul_one _).symm)
      exact T.ih9 j hj _ (z ++ M) hcanm
        ⟨E₃ ++ U' ++ D₁, [], by rw [hcan, e]; simp [List.append_assoc]⟩ hzne
        ((T.toTower.cls_eq_one_iff j _).mp h1)
  have hxE : x <:+ E₂ := by
    by_cases hle : x.length ≤ E₂.length
    · exact cont_left (U := U') (x := x) (E := E₂) hal hcl fxU' fEU' hU'a hle
    · exfalso
      obtain ⟨z, hz⟩ := cont_left (a := c) (c := a) (U := U') (x := E₂) (E := x) hcpos
        hcl.symm fEU' fxU' (by omega) (by omega)
      have hzne : L ++ z ≠ [] := by
        intro h0
        have hz0 := (List.append_eq_nil_iff.mp h0).2
        rw [hz0, List.nil_append] at hz
        rw [← hz] at hle
        exact hle le_rfl
      have e : E₃ = (L ++ z) ++ E₂ := by rw [hE₃, ← hz, List.append_assoc]
      have h1 : T.toTower.cls j (L ++ z) = 1 := by
        rw [e, T.toTower.cls_append] at clsE
        exact mul_right_cancel (clsE.symm.trans (one_mul _).symm)
      exact T.ih9 j hj _ (L ++ z) hcanm
        ⟨[], E₂ ++ U' ++ D₃, by rw [hcan, e]; simp [List.append_assoc]⟩ hzne
        ((T.toTower.cls_eq_one_iff j _).mp h1)
  obtain ⟨S, hS⟩ := hyD
  obtain ⟨P, hP⟩ := hxE
  have clsL : T.toTower.cls j L = T.toTower.cls j P := by
    rw [hE₃, ← hP, T.toTower.cls_append, T.toTower.cls_append] at clsE
    exact (mul_right_cancel clsE).symm
  have clsM : T.toTower.cls j M = T.toTower.cls j S := by
    rw [hD₃, ← hS, T.toTower.cls_append, T.toTower.cls_append] at clsD
    exact (mul_left_cancel clsD).symm
  have hsplit2 : (List.replicate n a).flatten = (X ++ P) ++ ((x ++ U' ++ y) ++ S ++ Y) := by
    rw [← hsplit, hUe, ← hP, ← hS]
    simp only [List.append_assoc]
  have hb : (List.replicate n (a.rotate (X ++ P).length)).flatten =
      (x ++ U' ++ y) ++ (S ++ Y ++ X ++ P) := by
    rw [← L515.pow_rotate hal n (X ++ P).length, hsplit2, List.rotate_append_length_eq]
    simp only [List.append_assoc]
  have hturn : S47.TurnData (T.toTower.ctxS (j + 1) τ) (T.can j U)
      (T.can j (FreeGroup.invRev (Y ++ X))) L (x ++ U' ++ y) M (a.rotate (X ++ P).length)
      (FreeGroup.invRev (S ++ Y ++ X ++ P)) := by
    refine ⟨?_, hcanm, hmax, T.toTower.root_rotate' h3 ha _,
      ⟨S ++ Y ++ X ++ P, hb.symm, (TowerGlue.winv_linv _).symm⟩, ?_⟩
    · rw [hcan, hE₃, hD₃]
      simp only [List.append_assoc]
    · show T.can j (FreeGroup.invRev (Y ++ X)) =
        T.can j (L ++ FreeGroup.invRev (S ++ Y ++ X ++ P) ++ M)
      apply (T.toTower.cls_eq_iff hj).mp
      simp only [T.toTower.cls_append, T.toTower.cls_invRev]
      rw [clsL, clsM]
      group
  refine ⟨E₂, U', D₁, E₃, D₃, hUe, hcan, triD, triE, hE₂l, hD₁l, L, x ++ U' ++ y, M,
    a.rotate (X ++ P).length, FreeGroup.invRev (S ++ Y ++ X ++ P), x, y, hturn, rfl, hE₃, hD₃,
    ⟨P, S, ?_⟩, List.length_rotate _ _⟩
  rw [hUe, ← hP, ← hS]
  simp only [List.append_assoc]

theorem lemma_6_17_1 (T : TowerFull m n τ 0 R) (hn : 1 ≤ n) (hτ : 2 ≤ τ) {i : ℕ} (hi : 1 ≤ i)
    (hR : ((i - 1 : ℕ) : ℕ∞) ≤ R) (hspec : T.toTower.RelSpecAt i) {a Rs w : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel i) (hsplit : Rs ++ w = (List.replicate n a).flatten)
    (hlong : (3 * τ + 1) * a.length ≤ Rs.length) :
    ∃ E₂ Rs' D₁ E₃ D₃ : Wd m, Rs = E₂ ++ Rs' ++ D₁ ∧ T.can (i - 1) Rs = E₃ ++ Rs' ++ D₃ ∧
      T.toTower.Tri (i - 1) D₁ [] D₃ ∧ T.toTower.Tri (i - 1) [] E₂ E₃ ∧
      E₂.length < τ * a.length ∧ D₁.length < τ * a.length ∧
      ∃ L u M b v x y : Wd m, S47.TurnData (T.toTower.ctxS i τ) (T.can (i - 1) Rs)
          (T.can (i - 1) (FreeGroup.invRev w)) L u M b v ∧
        u = x ++ Rs' ++ y ∧ E₃ = L ++ x ∧ D₃ = y ++ M ∧ u <:+: Rs ∧ b.length = a.length := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj : (j : ℕ∞) ≤ R := by simpa using hR
  have h := turn_of_long T hn hτ hj hspec ha (X := []) (U := Rs) (Y := w)
    (by simpa using hsplit) hlong
  rw [List.append_nil] at h
  exact h

theorem top_turn (T : TowerFull m n τ 0 R) (hn : 20 * τ + 6 ≤ n) (hτ : 2 ≤ τ) {r : ℕ}
    (hr : 1 ≤ r) (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hspec : T.toTower.RelSpecAt r) {w : Wd m}
    (hw : w ∈ T.Rel r) :
    ∃ L u M b v : Wd m, S47.TurnData (T.toTower.ctxS r τ) (T.can (r - 1) w)
        (T.can (r - 1) []) L u M b v ∧ ((n : ℚ) / 2 + 8 * τ + 3) * b.length < u.length := by
  obtain ⟨a, -, -, rfl⟩ := T.toTower.lemma_4_5_pow hspec (by omega) hr hw
  have hlong : (3 * τ + 1) * a.length ≤ (List.replicate n a).flatten.length := by
    rw [length_flatten_replicate]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨E₂, Rs', D₁, E₃, D₃, hUe, -, -, -, hE₂l, hD₁l, L, u, M, b, v, x, y, ht, hu, -, -, -,
    hbl⟩ := lemma_6_17_1 T (by omega) hτ hr hR hspec hw (Rs := (List.replicate n a).flatten)
      (w := []) (List.append_nil _) hlong
  have e0 : FreeGroup.invRev ([] : Wd m) = [] := rfl
  rw [e0] at ht
  refine ⟨L, u, M, b, v, ht, ?_⟩
  have l1 := congrArg List.length hUe
  have l2 := congrArg List.length hu
  rw [length_flatten_replicate] at l1
  simp only [List.length_append] at l1 l2
  have hnat : n * a.length + 2 ≤ u.length + 2 * (τ * a.length) := by omega
  rw [hbl]
  have q1 : (n : ℚ) * a.length + 2 ≤ u.length + 2 * ((τ : ℚ) * a.length) := by exact_mod_cast hnat
  have q2 : ((20 * τ + 6 : ℕ) : ℚ) ≤ n := by exact_mod_cast hn
  push_cast at q2
  have q3 : ((20 : ℚ) * τ + 6) * a.length ≤ n * a.length :=
    mul_le_mul_of_nonneg_right q2 (Nat.cast_nonneg _)
  have e1 : ((20 : ℚ) * τ + 6) * a.length = 20 * ((τ : ℚ) * a.length) + 6 * a.length := by ring
  have e2 : ((n : ℚ) / 2 + 8 * τ + 3) * a.length =
      (n : ℚ) * a.length / 2 + 8 * ((τ : ℚ) * a.length) + 3 * a.length := by ring
  rw [e1] at q3
  rw [e2]
  have q4 : (0 : ℚ) ≤ a.length := Nat.cast_nonneg _
  linarith

theorem can_can_le (T : Tower m n τ δ R) {i k : ℕ} (hik : i ≤ k) (hk : (k : ℕ∞) ≤ R)
    (A : Wd m) : T.can k (T.can i A) = T.can k A := by
  apply (T.ih8 k hk _ _).mp
  have h := T.N_mono hik (inv_mem (T.can_equiv (rk_mono hik hk) A))
  rw [mul_inv_rev, inv_inv] at h
  exact h

theorem can_up (T : Tower m n τ δ R) {i k : ℕ} (hik : i ≤ k) (hk : (k : ℕ∞) ≤ R) {A : Wd m}
    (h : T.can i A ∈ T.Can k) : T.can k A = T.can i A := by
  rw [← can_can_le T hik hk A, T.ih6 k hk _ h]

theorem cls_can_le (T : Tower m n τ δ R) {i k : ℕ} (hik : i ≤ k) (hk : (k : ℕ∞) ≤ R)
    (A : Wd m) : T.cls k (T.can i A) = T.cls k A :=
  (T.cls_eq_iff hk).mpr (can_can_le T hik hk A)

theorem chain_aux (T : Tower m n τ δ R) {i : ℕ} {X : Wd m} (hX : X ∈ T.Can i) :
    ∀ d, ((i + d : ℕ) : ℕ∞) ≤ R →
      (∀ l, i < l → l ≤ i + d → ∀ c u : Wd m, (List.replicate n c).flatten ∈ T.Rel l →
        FracPower c u → u <:+: X → 2 * u.length + (10 * τ + 4) * c.length ≤ n * c.length) →
      X ∈ T.Can (i + d) := by
  intro d
  induction d with
  | zero => intro _ _; simpa using hX
  | succ d ih =>
    intro hk hb
    have h1 := ih (rk_pred hk) (fun l h1 h2 => hb l h1 (by omega))
    exact T.ih4 (i + d) hk X h1
      (fun c u hc hf hu => hb (i + d + 1) (by omega) (by omega) c u hc hf hu)

theorem chain (T : Tower m n τ δ R) {i k : ℕ} (hik : i ≤ k) (hk : (k : ℕ∞) ≤ R) {X : Wd m}
    (hX : X ∈ T.Can i)
    (hb : ∀ l, i < l → l ≤ k → ∀ c u : Wd m, (List.replicate n c).flatten ∈ T.Rel l →
      FracPower c u → u <:+: X → 2 * u.length + (10 * τ + 4) * c.length ≤ n * c.length) :
    X ∈ T.Can k := by
  obtain ⟨d, rfl⟩ : ∃ d, k = i + d := ⟨k - i, by omega⟩
  exact chain_aux T hX d hk hb

theorem pair_bnd (T : TowerFull m n τ 0 R) (hn : 1 ≤ n) {i k : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At k) (hik : i < k) {A B c : Wd m} (hA : A ∈ T.Can i)
    (hB : B ∈ T.Can i) (hc : (List.replicate n c).flatten ∈ T.Rel k) {β₁ β₂ : ℕ}
    (h1 : Bnd c A β₁) (h2 : Bnd c B β₂) :
    Bnd c (T.can i (A ++ B)) (β₁ + (τ * c.length - 1) + β₂) := by
  obtain ⟨A', D₁, D₂, D₃, B', X, tri, hAe, hBe, -, hres⟩ := T.toTower.ih10_exists hi hA hB
  rw [hres]
  have hfree : FreeMod n T.Rel τ i D₃ := tri.2.2.1
  exact Bnd.append (Bnd.append (h1.infix ⟨[], D₁ ++ X, by rw [hAe]; simp [List.append_assoc]⟩)
    (free_bnd T.toTower hn h3 hik hfree hc))
    (h2.infix ⟨FreeGroup.invRev X ++ D₂, [], by rw [hBe]; simp [List.append_assoc]⟩)

theorem low_bnd (T : TowerFull m n τ 0 R) (hn : 34 * τ + 14 ≤ n) (hτ : 2 ≤ τ) {r i : ℕ}
    (hi : 1 ≤ i) (hir : i < r) (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hspec : T.toTower.RelSpecUpTo r)
    {a U Y : Wd m} (ha : (List.replicate n a).flatten ∈ T.Rel i)
    (hsplit : U ++ Y = (List.replicate n a).flatten) (hs : 2 * U.length ≤ n * a.length + 1) :
    ∀ k, i < k → k ≤ r → ∀ c : Wd m, (List.replicate n c).flatten ∈ T.Rel k →
      Bnd c (T.can i U) ((11 * τ + 6) * c.length) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj : (j : ℕ∞) ≤ R := rk_mono (by omega) hR
  have hi' : ((j + 1 : ℕ) : ℕ∞) ≤ R := rk_mono (by omega) hR
  have hspi := hspec (j + 1) hir.le
  have h3 := ih3_le T (by omega) hR hspec (k := j + 1) (by omega) hir.le
  have hal : 0 < a.length := (T.toTower.root_primitive h3 (by omega) ha).length_pos
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = (n - 18 * τ - 4) / 2 := ⟨_, rfl⟩
  obtain ⟨bl, hbl⟩ : ∃ bl, bl = ℓ * a.length := ⟨_, rfl⟩
  obtain ⟨U₁, hU₁⟩ : ∃ U₁, U₁ = U.take bl := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = U.drop bl := ⟨_, rfl⟩
  obtain ⟨U₂, hU₂⟩ : ∃ U₂, U₂ = V.take bl := ⟨_, rfl⟩
  obtain ⟨U₃, hU₃⟩ : ∃ U₃, U₃ = V.drop bl := ⟨_, rfl⟩
  have eU : U = U₁ ++ U₂ ++ U₃ := by
    rw [hU₁, hU₂, hU₃, List.append_assoc, List.take_append_drop, hV, List.take_append_drop]
  have l₁ : U₁.length ≤ bl := by rw [hU₁]; exact List.length_take_le _ _
  have l₂ : U₂.length ≤ bl := by rw [hU₂]; exact List.length_take_le _ _
  have l₃ : U₃.length ≤ bl := by
    have h6 : n + 1 ≤ 6 * ℓ := by omega
    have hm := Nat.mul_le_mul_right a.length h6
    have e1 : (n + 1) * a.length = n * a.length + a.length := by ring
    have e2 : 6 * ℓ * a.length = 6 * (ℓ * a.length) := by ring
    rw [hU₃, List.length_drop, hV, List.length_drop]
    omega
  have s1 : [] ++ U₁ ++ (U₂ ++ U₃ ++ Y) = (List.replicate n a).flatten := by
    rw [← hsplit, eU]; simp only [List.append_assoc, List.nil_append]
  have s2 : U₁ ++ U₂ ++ (U₃ ++ Y) = (List.replicate n a).flatten := by
    rw [← hsplit, eU]; simp only [List.append_assoc]
  have s3 : (U₁ ++ U₂) ++ U₃ ++ Y = (List.replicate n a).flatten := by
    rw [← hsplit, eU]
  have hτn : τ ≤ n := by omega
  have cert : ∀ {X' U' Y' : Wd m}, X' ++ U' ++ Y' = (List.replicate n a).flatten →
      U'.length ≤ bl → T.can j U' ∈ T.Can (j + 1) := by
    intro X' U' Y' hsp hl
    have hS := sub_shape T (by omega) (by omega) hτn hj hspi h3 ha hsp
    refine T.ih4 j hi' _ (T.toTower.can_mem j hj _) ?_
    intro c u hc hf hu
    obtain ⟨b1, b2⟩ := shape_same T (by omega) hτ hj hspi h3 ha hc hS
    by_cases hca : c.length = a.length
    · have hb := b1 hca u hu hf
      rw [hca]
      have hWider : 18 * τ + 4 + 2 * ℓ ≤ n := by omega
      have hm := Nat.mul_le_mul_right a.length hWider
      have e : (18 * τ + 4 + 2 * ℓ) * a.length =
          18 * (τ * a.length) + 4 * a.length + 2 * (ℓ * a.length) := by ring
      have e2 : (10 * τ + 4) * a.length = 10 * (τ * a.length) + 4 * a.length := by ring
      omega
    · have hb := b2 hca u hu hf
      have hBroader : 20 * τ + 8 ≤ n := by omega
      have hm := Nat.mul_le_mul_right c.length hBroader
      have e : (20 * τ + 8) * c.length = 2 * ((5 * τ + 2) * c.length) + (10 * τ + 4) * c.length := by
        ring
      omega
  have hA₁ := cert s1 l₁
  have hA₂ := cert s2 l₂
  have hA₃ := cert s3 l₃
  have hS₁ := sub_shape T (by omega) (by omega) hτn hj hspi h3 ha s1
  have hS₂ := sub_shape T (by omega) (by omega) hτn hj hspi h3 ha s2
  have hS₃ := sub_shape T (by omega) (by omega) hτn hj hspi h3 ha s3
  have hcanU : T.can (j + 1) U =
      T.can (j + 1) (T.can (j + 1) (T.can j U₁ ++ T.can j U₂) ++ T.can j U₃) := by
    rw [T.toTower.can_append_left hi']
    apply (T.toTower.cls_eq_iff hi').mp
    rw [eU]
    simp only [T.toTower.cls_append, cls_can_le T.toTower (Nat.le_succ j) hi']
  intro k hk1 hkr c hc
  have h3k := ih3_le T (by omega) hR hspec (k := k) (by omega) hkr
  have hRk : ((k - 1 : ℕ) : ℕ∞) ≤ R := rk_mono (by omega) hR
  have hsk := hspec.mono hkr
  have b₁ := shape_higher T (by omega) hτ hk1 hRk hsk ha hc hS₁
  have b₂ := shape_higher T (by omega) hτ hk1 hRk hsk ha hc hS₂
  have b₃ := shape_higher T (by omega) hτ hk1 hRk hsk ha hc hS₃
  have b12 := pair_bnd T (by omega) hi' h3k hk1 hA₁ hA₂ hc b₁ b₂
  have b123 := pair_bnd T (by omega) hi' h3k hk1 (T.toTower.can_mem _ hi' _) hA₃ hc b12 b₃
  rw [hcanU]
  refine b123.mono ?_
  have e1 : (11 * τ + 6) * c.length = 11 * (τ * c.length) + 6 * c.length := by ring
  have e2 : (3 * τ + 2) * c.length = 3 * (τ * c.length) + 2 * c.length := by ring
  rw [e1, e2]
  omega

theorem low_pref (T : TowerFull m n τ 0 R) (hn : 34 * τ + 14 ≤ n) (hτ : 2 ≤ τ) {r i : ℕ}
    (hi : 1 ≤ i) (hir : i < r) (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hspec : T.toTower.RelSpecUpTo r)
    {a U Y : Wd m} (ha : (List.replicate n a).flatten ∈ T.Rel i)
    (hsplit : U ++ Y = (List.replicate n a).flatten) (hs : 2 * U.length ≤ n * a.length + 1) :
    T.can (r - 1) U = T.can i U ∧
      ∀ c : Wd m, (List.replicate n c).flatten ∈ T.Rel r →
        Bnd c (T.can (r - 1) U) ((11 * τ + 6) * c.length) := by
  have hb := low_bnd T hn hτ hi hir hR hspec ha hsplit hs
  have hmem : T.can i U ∈ T.Can (r - 1) := by
    refine chain T.toTower (by omega) hR (T.toTower.can_mem i (rk_mono (by omega) hR) _) ?_
    intro l h1 h2 c u hc hf hu
    have hu' := hb l h1 (by omega) c hc u hu hf
    have h32 : 32 * τ + 16 ≤ n := by omega
    have hm := Nat.mul_le_mul_right c.length h32
    have e1 : (11 * τ + 6) * c.length = 11 * (τ * c.length) + 6 * c.length := by ring
    have e2 : (32 * τ + 16) * c.length = 32 * (τ * c.length) + 16 * c.length := by ring
    have e3 : (10 * τ + 4) * c.length = 10 * (τ * c.length) + 4 * c.length := by ring
    omega
  have hup := can_up T.toTower (by omega) hR hmem
  refine ⟨hup, fun c hc => ?_⟩
  rw [hup]
  exact hb r hir le_rfl c hc

theorem scan_of_bnd (T : TowerFull m n τ 0 R) {r : ℕ} {X : Wd m} (hX : X ∈ T.Can (r - 1))
    {β : ℕ} {κ : ℚ} (hb : ∀ c : Wd m, (List.replicate n c).flatten ∈ T.Rel r →
      Bnd c X (β * c.length)) (hβ : (β : ℚ) ≤ κ) :
    X ∈ S47.SCan (T.toTower.ctxS r τ) κ := by
  refine ⟨hX, fun c hc x hx hf => ?_⟩
  have h := hb c hc x hx hf
  exact q_le_of_mul (k := (β : ℚ)) (by exact_mod_cast h) hβ

theorem pref (T : TowerFull m n τ 0 R) (hn : 34 * τ + 14 ≤ n) (hτ : 2 ≤ τ) {r : ℕ} (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hspec : T.toTower.RelSpecUpTo r) {i : ℕ} (hir : i ≤ r)
    {w : Wd m} (hw : w ∈ T.Rel i) {s : ℕ} (hs : s ≤ (w.length + 1) / 2) :
    T.can (r - 1) (w.take s) ∈ S47.SCan (T.toTower.ctxS r τ) ((n : ℚ) / 2 + 3 * τ + 1 + τ) := by
  have hs2 : 2 * s ≤ w.length + 1 := by omega
  rcases Nat.eq_zero_or_pos i with hi0 | hi0
  · subst hi0
    have hw0 : w = [] := by rw [T.ih3_zero] at hw; exact hw
    subst hw0
    rw [List.take_nil, T.toTower.can_nil (by omega) hR]
    refine ⟨T.toTower.nil_mem_can (by omega) hR, fun c _ x hx _ => ?_⟩
    have h0 : x.length = 0 := by have := hx.length_le; simpa using this
    rw [h0, Nat.cast_zero]
    have hκ : (0 : ℚ) ≤ (n : ℚ) / 2 + 3 * τ + 1 + τ := by
      have h1 : (0 : ℚ) ≤ n := Nat.cast_nonneg _
      have h2 : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
      linarith
    exact mul_nonneg hκ (Nat.cast_nonneg _)
  rcases Nat.lt_or_ge i r with hir' | hir'
  · obtain ⟨a, -, -, rfl⟩ := T.ih3_pow i (rk_mono (by omega) hR) hi0 w hw
    have hl : 2 * (((List.replicate n a).flatten).take s).length ≤ n * a.length + 1 := by
      rw [List.length_take, length_flatten_replicate] at *
      omega
    obtain ⟨-, hb⟩ := low_pref T hn hτ hi0 hir' hR hspec hw (List.take_append_drop _ _) hl
    refine scan_of_bnd T (T.toTower.can_mem _ hR _) hb ?_
    have : ((14 * τ + 10 : ℕ) : ℚ) ≤ n := by exact_mod_cast (show 14 * τ + 10 ≤ n by omega)
    push_cast at this ⊢
    linarith
  · have e : i = r := by omega
    subst e
    have h := pref_top T (by omega) hτ hr hR (hspec i le_rfl) hw hs2
    refine S47.scan_mono ?_ h
    have : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
    linarith

end L617

end BurnsideOdd
