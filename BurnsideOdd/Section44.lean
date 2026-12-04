import BurnsideOdd.Section3Full
import BurnsideOdd.Section41

namespace BurnsideOdd

variable {m n τ δ : ℕ} {R : ℕ∞}

namespace S44

theorem rot_pow_prefix {α : Type*} {a x : List α} (hal : 0 < a.length) (hx : FracPower a x)
    {k : ℕ} (hk : k * a.length ≤ x.length) :
    ∃ j, (List.replicate k (a.rotate j)).flatten <+: x := by
  obtain ⟨r, hr⟩ := hx.letters
  refine ⟨r, ?_⟩
  have hl : (List.replicate k (a.rotate r)).flatten.length = k * a.length := by
    rw [length_flatten_replicate, List.length_rotate]
  refine prefix_of_getElem? ?_ ?_
  · rw [hl]
    exact hk
  · intro i hi
    have hix : i < x.length := by
      rw [hl] at hi
      omega
    rw [List.getElem?_eq_getElem hi, hr i hix, ← pw_rotate hal]
    exact (getElem?_flatten_replicate _ i (List.getElem?_eq_getElem hi)).symm

theorem frac_infix {α : Type*} {a w w' : List α} (h : FracPower a w) (hi : w' <:+: w) :
    FracPower a w' := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hi.trans hk⟩

end S44

theorem TowerFull.pow_prefix_le' {α : Type*} {a : List α} {k l : ℕ} (h : k ≤ l) :
    (List.replicate k a).flatten <+: (List.replicate l a).flatten := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [flatten_replicate_add]
  exact List.prefix_append _ _

namespace Tower

theorem root_facts (T : Tower m n τ δ R) {i : ℕ} (h3 : T.IH3At (i + 1)) {a : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1)) :
    0 < a.length ∧ 1 ≤ n ∧ Primitive a ∧ FreeGroup.IsReduced (a ++ a) ∧
      (∀ j, j ≤ i → (List.replicate n a).flatten ∉ T.Rel j) := by
  have hne : (List.replicate n a).flatten ≠ [] := by
    intro e
    have h0 : (List.replicate n a).flatten ∈ T.Rel 0 := by
      rw [T.ih3_zero, e]
      exact Set.mem_singleton _
    exact Set.disjoint_left.mp (h3.2.2.2 0 (by omega)) h0 ha
  have hlen : 0 < n * a.length := by
    rw [← length_flatten_replicate]
    exact List.length_pos_iff.mpr hne
  have hal : 0 < a.length := by
    rcases Nat.eq_zero_or_pos a.length with h | h
    · rw [h] at hlen
      simp at hlen
    · exact h
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h] at hlen
      simp at hlen
    · exact h
  obtain ⟨b, hb, hbr, e⟩ := h3.1 _ ha
  have hab : a = b := TowerGlue.flatten_replicate_inj hn e
  subst hab
  exact ⟨hal, hn, hb, hbr, fun j hj => T.root_not_mem h3 (by omega) ha⟩

theorem root_rotate' (T : Tower m n τ δ R) {r : ℕ} (h3 : T.IH3At r) {a : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel r) (k : ℕ) :
    (List.replicate n (a.rotate k)).flatten ∈ T.Rel r := by
  obtain ⟨j, hj⟩ := TowerGlue.exists_rotate_pow a n k
  rw [hj]
  exact h3.2.1 _ ha j

theorem root_invRev (T : Tower m n τ δ R) {r : ℕ} (h3 : T.IH3At r) {a : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel r) :
    (List.replicate n (FreeGroup.invRev a)).flatten ∈ T.Rel r := by
  rw [← invRev_flatten_replicate]
  exact h3.2.2.1 _ ha

def Free (T : Tower m n τ δ R) (i : ℕ) (D : Wd m) : Prop :=
  ∀ c : Wd m, (List.replicate n c).flatten ∈ T.Rel (i + 1) →
    ¬ (List.replicate τ c).flatten <:+: D

def SideFree (T : Tower m n τ δ R) (i : ℕ) : Prop :=
  ∀ D₁ D₂ D₃ : Wd m, T.Tri i D₁ D₂ D₃ → T.Free i D₁ ∧ T.Free i D₂ ∧ T.Free i D₃

theorem Free.short (T : Tower m n τ δ R) {i : ℕ} (h3 : T.IH3At (i + 1)) {D x c : Wd m}
    (hD : T.Free i D)
    (hc : (List.replicate n c).flatten ∈ T.Rel (i + 1)) (hx : FracPower c x) (hxD : x <:+: D) :
    x.length < τ * c.length := by
  by_contra hcon
  obtain ⟨hcl, -⟩ := T.root_facts h3 hc
  obtain ⟨j, hj⟩ := S44.rot_pow_prefix hcl hx (k := τ) (by omega)
  exact hD _ (T.root_rotate' h3 hc j) (hj.isInfix.trans hxD)

theorem sideFree_of_hside (T : Tower m n τ δ R) (i : ℕ) {S : ℕ} (hSτ : S ≤ τ)
    (hside : ∀ D, (T.ctxS (i + 1) S).Side D → ∀ a ∈ (T.ctxS (i + 1) S).Root,
      ¬ ((List.replicate (T.ctxS (i + 1) S).S a).flatten <:+: D)) : T.SideFree i := by
  intro D₁ D₂ D₃ h
  have hp : ∀ c : Wd m, (List.replicate S c).flatten <:+: (List.replicate τ c).flatten :=
    fun c => (TowerFull.pow_prefix_le' hSτ).isInfix
  exact ⟨fun c hc hin => hside D₁ ⟨D₁, D₂, D₃, h, Or.inl rfl⟩ c hc ((hp c).trans hin),
    fun c hc hin => hside D₂ ⟨D₁, D₂, D₃, h, Or.inr (Or.inl rfl)⟩ c hc ((hp c).trans hin),
    fun c hc hin => hside D₃ ⟨D₁, D₂, D₃, h, Or.inr (Or.inr rfl)⟩ c hc ((hp c).trans hin)⟩

theorem sideFree_of_reading (T : Tower m n τ δ R) (i : ℕ) (h3 : T.IH3At (i + 1))
    (hread : ∀ D₁ D₂ D₃ : Wd m, T.Tri i D₁ D₂ D₃ →
      FreeMod n T.Rel τ i D₁ ∧ FreeMod n T.Rel τ i D₂ ∧ FreeMod n T.Rel τ i D₃) :
    T.SideFree i := by
  intro D₁ D₂ D₃ h
  obtain ⟨f1, f2, f3⟩ := hread D₁ D₂ D₃ h
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · exact T.freeMod_no_root_pow (T.root_facts h3 hc).2.1 h3 (by omega) f1 hc
  · exact T.freeMod_no_root_pow (T.root_facts h3 hc).2.1 h3 (by omega) f2 hc
  · exact T.freeMod_no_root_pow (T.root_facts h3 hc).2.1 h3 (by omega) f3 hc

theorem sideFree_zero (T : Tower m n τ 0 R) (i : ℕ) (h3 : T.IH3At (i + 1)) : T.SideFree i :=
  T.sideFree_of_reading i h3 (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)

theorem invRev_pow_eq {a u w : Wd m} (hw : u ++ w = (List.replicate n a).flatten) :
    (List.replicate n (FreeGroup.invRev a)).flatten =
      FreeGroup.invRev w ++ FreeGroup.invRev u := by
  have h := congrArg FreeGroup.invRev hw
  rw [FreeGroup.invRev_append, invRev_flatten_replicate] at h
  exact h.symm

end Tower

namespace TowerFull

theorem lemma_4_35_left_tw (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i + 1)) (hS : T.toTower.SideFree i)
    {a L u R w L' D₁ D₂ D₃ x : Wd m} {N : ℕ}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1)) (hA : L ++ u ++ R ∈ T.Can i)
    (hw : u ++ w = (List.replicate n a).flatten) (hu : τ * a.length ≤ u.length)
    (hL : L = L' ++ D₁) (htri : T.toTower.Tri i D₁ D₂ D₃)
    (hx1 : x <:+ L' ++ D₃)
    (hx2 : x <:+ (List.replicate N (FreeGroup.invRev a)).flatten ++ D₂) :
    x.length ≤ max D₂.length D₃.length := by
  by_contra hcon
  have hbn := Tower.invRev_pow_eq hw
  have hxS : x <:+ (List.replicate n (FreeGroup.invRev a)).flatten ++
      ((List.replicate N (FreeGroup.invRev a)).flatten ++ D₂) :=
    hx2.trans (List.suffix_append _ _)
  have hyS : FreeGroup.invRev u ++ D₂ <:+ (List.replicate n (FreeGroup.invRev a)).flatten ++
      ((List.replicate N (FreeGroup.invRev a)).flatten ++ D₂) := by
    have e : (List.replicate n (FreeGroup.invRev a)).flatten ++
        (List.replicate N (FreeGroup.invRev a)).flatten =
        (List.replicate N (FreeGroup.invRev a)).flatten ++
          (List.replicate n (FreeGroup.invRev a)).flatten := by
      rw [← flatten_replicate_add, ← flatten_replicate_add, Nat.add_comm]
    refine ⟨(List.replicate N (FreeGroup.invRev a)).flatten ++ FreeGroup.invRev w, ?_⟩
    rw [← List.append_assoc (List.replicate n (FreeGroup.invRev a)).flatten, e, hbn]
    simp only [List.append_assoc]
  have hlu : (FreeGroup.invRev u).length = u.length := FreeGroup.invRev_length
  have hla : (FreeGroup.invRev a).length = a.length := FreeGroup.invRev_length
  have key : ∃ z, z <:+ FreeGroup.invRev u ∧ z ++ D₂ <:+ L' ++ D₃ ∧
      D₃.length < (z ++ D₂).length := by
    rcases le_or_gt x.length (FreeGroup.invRev u ++ D₂).length with hle | hlt
    · have hxy : x <:+ FreeGroup.invRev u ++ D₂ := List.suffix_of_suffix_length_le hxS hyS hle
      have hD2x : D₂ <:+ x :=
        List.suffix_of_suffix_length_le (List.suffix_append _ _) hxy (by omega)
      obtain ⟨z, hz⟩ := hD2x
      refine ⟨z, ?_, by rw [hz]; exact hx1, by rw [hz]; omega⟩
      obtain ⟨t, ht⟩ := hxy
      rw [← hz, ← List.append_assoc] at ht
      exact ⟨t, List.append_cancel_right ht⟩
    · have hyx : FreeGroup.invRev u ++ D₂ <:+ x :=
        List.suffix_of_suffix_length_le hyS hxS (by omega)
      have hy1 := hyx.trans hx1
      refine ⟨FreeGroup.invRev u, List.suffix_refl _, hy1, ?_⟩
      by_contra hc
      have hyD : FreeGroup.invRev u ++ D₂ <:+ D₃ :=
        List.suffix_of_suffix_length_le hy1 (List.suffix_append _ _) (by omega)
      have hfr : FracPower (FreeGroup.invRev a) (FreeGroup.invRev u) :=
        ⟨n, FreeGroup.invRev w, [], by rw [hbn, List.append_nil]⟩
      have hin : FreeGroup.invRev u <:+: D₃ :=
        (List.prefix_append _ _).isInfix.trans hyD.isInfix
      have h1 := Tower.Free.short T.toTower h3 (hS D₁ D₂ D₃ htri).2.2
        (T.toTower.root_invRev h3 ha) hfr hin
      rw [hla, hlu] at h1
      omega
  obtain ⟨z, hzu, hzL, hzlen⟩ := key
  have hD3 : D₃ <:+ z ++ D₂ :=
    List.suffix_of_suffix_length_le (List.suffix_append _ _) hzL (by omega)
  obtain ⟨z', hz'⟩ := hD3
  have hz'L : z' <:+ L' := by
    obtain ⟨t, ht⟩ := hzL
    rw [← hz', ← List.append_assoc] at ht
    exact ⟨t, List.append_cancel_right ht⟩
  have hz'ne : z' ≠ [] := by
    intro e
    rw [e, List.nil_append] at hz'
    have := congrArg List.length hz'
    rw [List.length_append] at this hzlen
    omega
  obtain ⟨t₁, ht₁⟩ := hz'L
  obtain ⟨t₂, ht₂⟩ := hzu
  have hu' : u = FreeGroup.invRev z ++ FreeGroup.invRev t₂ := by
    have h := congrArg FreeGroup.invRev ht₂
    rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev] at h
    exact h.symm
  have hinf : z' ++ D₁ ++ FreeGroup.invRev z <:+: L ++ u ++ R :=
    ⟨t₁, FreeGroup.invRev t₂ ++ R, by rw [hL, ← ht₁, hu']; simp only [List.append_assoc]⟩
  have hc := T.toTower.triAt_cls htri
  have hzz := congrArg (T.toTower.cls i) hz'
  rw [T.toTower.cls_append, T.toTower.cls_append, ← hc, ← mul_assoc] at hzz
  have h1 : T.toTower.cls i z' * T.toTower.cls i D₁ = T.toTower.cls i z := mul_right_cancel hzz
  have h2 : T.toTower.cls i (z' ++ D₁ ++ FreeGroup.invRev z) = 1 := by
    rw [T.toTower.cls_append, T.toTower.cls_append, T.toTower.cls_invRev, h1, mul_inv_cancel]
  have hne : z' ++ D₁ ++ FreeGroup.invRev z ≠ [] := by
    intro e
    simp only [List.append_eq_nil_iff] at e
    exact hz'ne e.1.1
  exact T.ih9 i hi _ _ hA hinf hne ((T.toTower.cls_eq_one_iff i _).mp h2)

theorem lemma_4_35_right_tw (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i + 1)) (hS : T.toTower.SideFree i)
    {a L u R w E₁ E₂ E₃ R' y : Wd m} {N : ℕ}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1)) (hA : L ++ u ++ R ∈ T.Can i)
    (hw : u ++ w = (List.replicate n a).flatten) (hu : τ * a.length ≤ u.length)
    (hR : R = E₂ ++ R') (htri : T.toTower.Tri i E₁ E₂ E₃)
    (hy1 : y <+: E₃ ++ R')
    (hy2 : y <+: E₁ ++ FreeGroup.invRev u ++ (List.replicate N (FreeGroup.invRev a)).flatten) :
    y.length ≤ max E₁.length E₃.length := by
  by_contra hcon
  have hbn := Tower.invRev_pow_eq hw
  have hYS : E₁ ++ FreeGroup.invRev u <+:
      E₁ ++ FreeGroup.invRev u ++ (List.replicate N (FreeGroup.invRev a)).flatten :=
    List.prefix_append _ _
  have hlu : (FreeGroup.invRev u).length = u.length := FreeGroup.invRev_length
  have hla : (FreeGroup.invRev a).length = a.length := FreeGroup.invRev_length
  have key : ∃ z, z <+: FreeGroup.invRev u ∧ E₁ ++ z <+: E₃ ++ R' ∧
      E₃.length < (E₁ ++ z).length := by
    rcases le_or_gt y.length (E₁ ++ FreeGroup.invRev u).length with hle | hlt
    · have hyY : y <+: E₁ ++ FreeGroup.invRev u := List.prefix_of_prefix_length_le hy2 hYS hle
      have hE1y : E₁ <+: y :=
        List.prefix_of_prefix_length_le (List.prefix_append _ _) hyY (by omega)
      obtain ⟨z, hz⟩ := hE1y
      refine ⟨z, ?_, by rw [hz]; exact hy1, by rw [hz]; omega⟩
      obtain ⟨t, ht⟩ := hyY
      rw [← hz, List.append_assoc] at ht
      exact ⟨t, List.append_cancel_left ht⟩
    · have hYy : E₁ ++ FreeGroup.invRev u <+: y :=
        List.prefix_of_prefix_length_le hYS hy2 (by omega)
      have hY1 := hYy.trans hy1
      refine ⟨FreeGroup.invRev u, List.prefix_refl _, hY1, ?_⟩
      by_contra hc
      have hYE : E₁ ++ FreeGroup.invRev u <+: E₃ :=
        List.prefix_of_prefix_length_le hY1 (List.prefix_append _ _) (by omega)
      have hfr : FracPower (FreeGroup.invRev a) (FreeGroup.invRev u) :=
        ⟨n, FreeGroup.invRev w, [], by rw [hbn, List.append_nil]⟩
      have hin : FreeGroup.invRev u <:+: E₃ :=
        (List.suffix_append _ _).isInfix.trans hYE.isInfix
      have h1 := Tower.Free.short T.toTower h3 (hS E₁ E₂ E₃ htri).2.2
        (T.toTower.root_invRev h3 ha) hfr hin
      rw [hla, hlu] at h1
      omega
  obtain ⟨z, hzu, hzR, hzlen⟩ := key
  have hE3 : E₃ <+: E₁ ++ z :=
    List.prefix_of_prefix_length_le (List.prefix_append _ _) hzR (by omega)
  obtain ⟨z'', hz''⟩ := hE3
  have hz''R : z'' <+: R' := by
    obtain ⟨t, ht⟩ := hzR
    rw [← hz'', List.append_assoc] at ht
    exact ⟨t, List.append_cancel_left ht⟩
  have hz''ne : z'' ≠ [] := by
    intro e
    rw [e, List.append_nil] at hz''
    have := congrArg List.length hz''
    rw [List.length_append] at this hzlen
    omega
  obtain ⟨t₁, ht₁⟩ := hz''R
  obtain ⟨t₂, ht₂⟩ := hzu
  have hu' : u = FreeGroup.invRev t₂ ++ FreeGroup.invRev z := by
    have h := congrArg FreeGroup.invRev ht₂
    rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev] at h
    exact h.symm
  have hinf : FreeGroup.invRev z ++ E₂ ++ z'' <:+: L ++ u ++ R :=
    ⟨L ++ FreeGroup.invRev t₂, t₁, by rw [hR, ← ht₁, hu']; simp only [List.append_assoc]⟩
  have hc := T.toTower.triAt_cls htri
  have hzz := congrArg (T.toTower.cls i) hz''
  rw [T.toTower.cls_append, T.toTower.cls_append, ← hc, mul_assoc] at hzz
  have h1 : T.toTower.cls i z = T.toTower.cls i E₂ * T.toTower.cls i z'' :=
    (mul_left_cancel hzz).symm
  have h2 : T.toTower.cls i (FreeGroup.invRev z ++ E₂ ++ z'') = 1 := by
    rw [T.toTower.cls_append, T.toTower.cls_append, T.toTower.cls_invRev, h1, mul_assoc,
      inv_mul_cancel]
  have hne : FreeGroup.invRev z ++ E₂ ++ z'' ≠ [] := by
    intro e
    simp only [List.append_eq_nil_iff] at e
    exact hz''ne e.2
  exact T.ih9 i hi _ _ hA hinf hne ((T.toTower.cls_eq_one_iff i _).mp h2)

end TowerFull

namespace Tower

theorem not_isReduced_cancel {c : Fin m × Bool} {x y : Wd m} :
    ¬ FreeGroup.IsReduced (x ++ ([c] ++ FreeGroup.invRev [c]) ++ y) := by
  intro h
  have h2 : FreeGroup.IsReduced ([c] ++ FreeGroup.invRev [c]) := h.infix ⟨x, y, rfl⟩
  obtain ⟨g, β⟩ := c
  have e : [(g, β)] ++ FreeGroup.invRev [(g, β)] = [(g, β), (g, !β)] := by
    simp [FreeGroup.invRev]
  rw [e] at h2
  unfold FreeGroup.IsReduced at h2
  rw [List.isChain_pair] at h2
  have := h2 rfl
  cases β <;> simp at this

theorem ih10_step (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {P W Q : Wd m}
    (h1 : P ++ W ∈ T.Can i)
    (h2 : FreeGroup.invRev W ++ Q ∈ T.Can i)
    (hbd : ∀ (c : Fin m × Bool) (P₀ Q₀ : Wd m), P = P₀ ++ [c] →
      Q = FreeGroup.invRev [c] ++ Q₀ → False) :
    ∃ A' D₁ D₂ D₃ B' : Wd m, T.Tri i D₁ D₂ D₃ ∧ P = A' ++ D₁ ∧ Q = D₂ ++ B' ∧
      T.can i ((P ++ W) ++ (FreeGroup.invRev W ++ Q)) = A' ++ D₃ ++ B' := by
  obtain ⟨A', D₁, D₂, D₃, B', X, tri, eA, eB, ered, ecan⟩ := T.ih10_exists hi h1 h2
  have hXW : X = W := by
    rcases List.append_eq_append_iff.mp eA with ⟨a', ha1, ha2⟩ | ⟨c', hc1, hc2⟩
    · rcases List.eq_nil_or_concat a' with h0 | ⟨a'', c, hc⟩
      · rw [h0, List.nil_append] at ha2
        exact ha2.symm
      · exfalso
        rw [ha2, FreeGroup.invRev_append] at eB
        simp only [List.append_assoc] at eB
        have eB' := List.append_cancel_left eB
        have hr : FreeGroup.IsReduced
            (FreeGroup.reduce ((P ++ W) ++ (FreeGroup.invRev W ++ Q))) :=
          FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem
        rw [ered, ha1, ← eB', hc, List.concat_eq_append] at hr
        apply not_isReduced_cancel (c := c) (x := P ++ a'') (y := FreeGroup.invRev a'' ++ Q)
        have e : P ++ (a'' ++ [c]) ++ (FreeGroup.invRev (a'' ++ [c]) ++ Q) =
            P ++ a'' ++ ([c] ++ FreeGroup.invRev [c]) ++ (FreeGroup.invRev a'' ++ Q) := by
          rw [FreeGroup.invRev_append]
          simp only [List.append_assoc]
        rw [← e]
        exact hr
    · rcases List.eq_nil_or_concat c' with h0 | ⟨c'', c, hc⟩
      · rw [h0, List.nil_append] at hc2
        exact hc2
      · exfalso
        rw [hc2, FreeGroup.invRev_append] at eB
        simp only [List.append_assoc] at eB
        have eB' := List.append_cancel_left eB
        rw [hc, List.concat_eq_append, FreeGroup.invRev_append] at eB'
        refine hbd c (A' ++ D₁ ++ c'') (FreeGroup.invRev c'' ++ (D₂ ++ B')) ?_ ?_
        · rw [hc1, hc, List.concat_eq_append]
          simp only [List.append_assoc]
        · rw [eB']
          simp only [List.append_assoc]
  rw [hXW] at eA eB
  refine ⟨A', D₁, D₂, D₃, B', tri, List.append_cancel_right eA, ?_, ecan⟩
  simp only [List.append_assoc] at eB
  exact List.append_cancel_left eB

end Tower

namespace TowerFull

theorem pow_prefix_le {α : Type*} {a : List α} {k l : ℕ} (h : k ≤ l) :
    (List.replicate k a).flatten <+: (List.replicate l a).flatten := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [flatten_replicate_add]
  exact List.prefix_append _ _

theorem cor37_aux (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (_h3 : T.toTower.IH3At (i + 1)) (hS : T.toTower.SideFree i) {a L W : Wd m} {N : ℕ}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1))
    (hN : τ ≤ N) (hpre : L ++ (List.replicate N a).flatten <+: W) (hW : W ∈ T.Can i) :
    ∃ X, T.toTower.cls i X = T.toTower.cls i (List.replicate τ a).flatten ∧
      T.can i (L ++ (List.replicate N a).flatten) =
        L ++ (List.replicate (N - τ) a).flatten ++ X := by
  obtain ⟨A₁', D₁, D₃, tri, e1, e2⟩ := T.ih12 i hi W _ hW hpre
  have hfree : ¬ (List.replicate τ a).flatten <:+: D₁ := by
    intro h
    exact (hS D₁ [] D₃ tri).1 a ha h
  obtain ⟨P, hP, hA⟩ := suffix_pow_split hN e1 hfree
  have ht := T.toTower.triAt_cls tri
  rw [T.toTower.cls_nil, mul_one] at ht
  refine ⟨P ++ D₃, ?_, ?_⟩
  · rw [T.toTower.cls_append, ← ht, ← T.toTower.cls_append, hP]
  · rw [e2, hA]
    simp only [List.append_assoc]

theorem cor37_left (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i + 1)) (hS : T.toTower.SideFree i) {a : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1)) :
    ∃ X, T.toTower.cls i X = T.toTower.cls i (List.replicate τ a).flatten ∧
      ∀ (L W : Wd m) (N : ℕ), 2 * τ ≤ N → L ++ (List.replicate N a).flatten <+: W →
        W ∈ T.Can i →
        T.can i (L ++ (List.replicate N a).flatten) =
          L ++ (List.replicate (N - τ) a).flatten ++ X := by
  obtain ⟨-, -, hpr, hcr, hrel⟩ := T.toTower.root_facts h3 ha
  by_cases hex : ∃ (L₀ W₀ : Wd m) (N₀ : ℕ), 2 * τ ≤ N₀ ∧
      L₀ ++ (List.replicate N₀ a).flatten <+: W₀ ∧ W₀ ∈ T.Can i
  · obtain ⟨L₀, W₀, N₀, hN₀, hpre₀, hW₀⟩ := hex
    obtain ⟨X, hX, e₀⟩ := T.cor37_aux hi h3 hS ha (by omega) hpre₀ hW₀
    refine ⟨X, hX, ?_⟩
    intro L W N hN hpre hW
    have m0 : L₀ ++ (List.replicate (N₀ - τ) a).flatten ++ X ∈ T.Can i := by
      rw [← e₀]
      exact T.toTower.can_mem i hi _
    obtain ⟨q₀, hq₀⟩ : ∃ q₀, N₀ - τ = q₀ + τ := ⟨N₀ - 2 * τ, by omega⟩
    rw [hq₀, flatten_replicate_add, ← List.append_assoc] at m0
    obtain ⟨t, ht⟩ := hpre
    obtain ⟨q, hq⟩ : ∃ q, N = τ + q := ⟨N - τ, by omega⟩
    have hW' : L ++ (List.replicate τ a).flatten ++ ((List.replicate q a).flatten ++ t) ∈
        T.Can i := by
      have e : L ++ (List.replicate τ a).flatten ++ ((List.replicate q a).flatten ++ t) = W := by
        rw [← ht, hq, flatten_replicate_add]
        simp only [List.append_assoc]
      rw [e]
      exact hW
    have hNq : N - τ = q := by omega
    have m1 := T.h11 i hi a L _ _ X hpr hcr hrel hW' m0 q (by omega)
    rw [hNq]
    apply T.toTower.can_eq_of_cls_mem hi m1
    simp only [T.toTower.cls_append, T.toTower.cls_pow, hX]
    have eN : N = q + τ := by omega
    rw [eN, pow_add, mul_assoc]
  · refine ⟨(List.replicate τ a).flatten, rfl, ?_⟩
    intro L W N hN hpre hW
    exact absurd ⟨L, W, N, hN, hpre, hW⟩ hex

theorem cor37_right (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i + 1)) (hS : T.toTower.SideFree i) {a : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1)) :
    ∃ Y, T.toTower.cls i Y = T.toTower.cls i (List.replicate τ a).flatten ∧
      ∀ (R W : Wd m) (N : ℕ), 2 * τ ≤ N → (List.replicate N a).flatten ++ R <:+ W →
        W ∈ T.Can i →
        T.can i ((List.replicate N a).flatten ++ R) =
          Y ++ (List.replicate (N - τ) a).flatten ++ R := by
  obtain ⟨X', hX', hall⟩ := T.cor37_left hi h3 hS (T.toTower.root_invRev h3 ha)
  refine ⟨FreeGroup.invRev X', ?_, ?_⟩
  · rw [T.toTower.cls_invRev, hX', ← invRev_flatten_replicate, T.toTower.cls_invRev, inv_inv]
  · intro R W N hN hsuf hW
    have hW' := T.toTower.invRev_mem_can T.h7 hi hW
    have hpre : FreeGroup.invRev R ++ (List.replicate N (FreeGroup.invRev a)).flatten <+:
        FreeGroup.invRev W := by
      have h1 := prefix_invRev_of_suffix hsuf
      rw [FreeGroup.invRev_append, invRev_flatten_replicate] at h1
      exact h1
    have e := hall (FreeGroup.invRev R) (FreeGroup.invRev W) N hN hpre hW'
    have e2 : FreeGroup.invRev R ++ (List.replicate N (FreeGroup.invRev a)).flatten =
        FreeGroup.invRev ((List.replicate N a).flatten ++ R) := by
      rw [FreeGroup.invRev_append, invRev_flatten_replicate]
    rw [e2, T.ih7 i hi] at e
    have e3 := congrArg FreeGroup.invRev e
    rw [FreeGroup.invRev_invRev] at e3
    rw [e3]
    simp only [FreeGroup.invRev_append, invRev_flatten_replicate, FreeGroup.invRev_invRev,
      List.append_assoc]

theorem cor37 (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i + 1)) (hS : T.toTower.SideFree i) {a : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1)) :
    ∃ X Y, T.toTower.cls i X = T.toTower.cls i (List.replicate τ a).flatten ∧
      T.toTower.cls i Y = T.toTower.cls i (List.replicate τ a).flatten ∧
      (∀ (L W : Wd m) (N : ℕ), 2 * τ ≤ N → L ++ (List.replicate N a).flatten <+: W →
        W ∈ T.Can i →
        T.can i (L ++ (List.replicate N a).flatten) =
          L ++ (List.replicate (N - τ) a).flatten ++ X) ∧
      (∀ (R W : Wd m) (N : ℕ), 2 * τ ≤ N → (List.replicate N a).flatten ++ R <:+ W →
        W ∈ T.Can i →
        T.can i ((List.replicate N a).flatten ++ R) =
          Y ++ (List.replicate (N - τ) a).flatten ++ R) ∧
      ∀ (L A R : Wd m) (N₁ N₂ : ℕ), 2 * τ ≤ N₁ → 2 * τ ≤ N₂ →
        L ++ (List.replicate N₁ a).flatten ++ A ++ (List.replicate N₂ a).flatten ++ R ∈
          T.Can i →
        T.can i ((List.replicate N₁ a).flatten ++ A ++ (List.replicate N₂ a).flatten) =
          Y ++ (List.replicate (N₁ - τ) a).flatten ++ A ++
            (List.replicate (N₂ - τ) a).flatten ++ X := by
  obtain ⟨X, hX, hl⟩ := T.cor37_left hi h3 hS ha
  obtain ⟨Y, hY, hr⟩ := T.cor37_right hi h3 hS ha
  refine ⟨X, Y, hX, hY, hl, hr, ?_⟩
  intro L A R N₁ N₂ h1 h2 hW
  have e1 := hl (L ++ (List.replicate N₁ a).flatten ++ A) _ N₂ h2 ⟨R, rfl⟩ hW
  have m1 : L ++ (List.replicate N₁ a).flatten ++ A ++ (List.replicate (N₂ - τ) a).flatten ++ X ∈
      T.Can i := by
    rw [← e1]
    exact T.toTower.can_mem i hi _
  have hs : (List.replicate N₁ a).flatten ++ (A ++ (List.replicate (N₂ - τ) a).flatten ++ X) <:+
      L ++ (List.replicate N₁ a).flatten ++ A ++ (List.replicate (N₂ - τ) a).flatten ++ X :=
    ⟨L, by simp only [List.append_assoc]⟩
  have e2 := hr (A ++ (List.replicate (N₂ - τ) a).flatten ++ X) _ N₁ h1 hs m1
  have e3 : T.can i ((List.replicate N₁ a).flatten ++ A ++ (List.replicate N₂ a).flatten) =
      T.can i ((List.replicate N₁ a).flatten ++
        (A ++ (List.replicate (N₂ - τ) a).flatten ++ X)) := by
    apply (T.toTower.cls_eq_iff hi).mp
    obtain ⟨q, hq⟩ : ∃ q, N₂ = q + τ := ⟨N₂ - τ, by omega⟩
    have hq' : N₂ - τ = q := by omega
    rw [hq']
    simp only [T.toTower.cls_append, T.toTower.cls_pow, hX, mul_assoc]
    rw [hq, pow_add]
  rw [e3, e2]
  simp only [List.append_assoc]

theorem lemma_4_25_tw (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i + 1)) (hS : T.toTower.SideFree i)
    {a L u R w : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1)) (hA : L ++ u ++ R ∈ T.Can i)
    (hmL : ∀ (L₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → ¬ FracPower a ([c] ++ u))
    (hmR : ∀ (R₀ : Wd m) (c : Fin m × Bool), R = [c] ++ R₀ → ¬ FracPower a (u ++ [c]))
    (hw : u ++ w = (List.replicate n a).flatten) (h1 : τ * a.length ≤ u.length)
    (h2 : u.length + 2 * (τ * a.length) ≤ n * a.length) :
    ∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : Wd m, L = L' ++ D₁ ∧ R = E₂ ++ R' ∧
      FreeGroup.invRev w = D₂ ++ v' ++ E₁ ∧
      T.can i (L ++ FreeGroup.invRev w ++ R) = L' ++ D₃ ++ v' ++ E₃ ++ R' ∧ v' ≠ [] ∧
      T.toTower.Tri i D₁ D₂ D₃ ∧ T.toTower.Tri i E₁ E₂ E₃ := by
  obtain ⟨hal, hn, hpr, hcr, hrel⟩ := T.toTower.root_facts h3 ha
  obtain ⟨b, hb⟩ : ∃ b, FreeGroup.invRev a = b := ⟨_, rfl⟩
  have hinvpow : ∀ k, FreeGroup.invRev (List.replicate k a).flatten =
      (List.replicate k b).flatten := by
    intro k
    rw [invRev_flatten_replicate, hb]
  have hbroot : (List.replicate n b).flatten ∈ T.Rel (i + 1) := by
    rw [← hb]
    exact T.toTower.root_invRev h3 ha
  have hbl : b.length = a.length := by
    rw [← hb]
    exact FreeGroup.invRev_length
  have hbn : (List.replicate n b).flatten = FreeGroup.invRev w ++ FreeGroup.invRev u := by
    rw [← hb]
    exact Tower.invRev_pow_eq hw
  have hlen : u.length + w.length = n * a.length := by
    have := congrArg List.length hw
    rw [List.length_append, length_flatten_replicate] at this
    exact this
  have hvl : (FreeGroup.invRev w).length = w.length := FreeGroup.invRev_length
  have h3τ : 3 * τ ≤ n := by
    have e : 3 * (τ * a.length) = (3 * τ) * a.length := by ring
    exact Nat.le_of_mul_le_mul_right (by omega) hal
  have hpre : (List.replicate τ a).flatten <+: u := by
    have p1 : (List.replicate τ a).flatten <+: (List.replicate n a).flatten :=
      pow_prefix_le (by omega)
    have p2 : u <+: (List.replicate n a).flatten := ⟨w, hw⟩
    exact List.prefix_of_prefix_length_le p1 p2 (by rw [length_flatten_replicate]; exact h1)
  obtain ⟨u₁, hu₁⟩ := hpre
  have hinvu : FreeGroup.invRev u = FreeGroup.invRev u₁ ++ (List.replicate τ b).flatten := by
    rw [← hu₁, FreeGroup.invRev_append, hinvpow]
  have hA' : L ++ (List.replicate τ a).flatten ++ (u₁ ++ R) ∈ T.Can i := by
    have e : L ++ (List.replicate τ a).flatten ++ (u₁ ++ R) = L ++ u ++ R := by
      rw [← hu₁]
      simp only [List.append_assoc]
    rw [e]
    exact hA
  have hK : ∀ K, τ ≤ K → L ++ (List.replicate K a).flatten ++ (u₁ ++ R) ∈ T.Can i :=
    fun K hK => T.h11 i hi a L _ L _ hpr hcr hrel hA' hA' K hK
  obtain ⟨X, Y, -, -, hl, hr, hmid⟩ := T.cor37 hi h3 hS ha
  have hz1 : T.can i (L ++ (List.replicate (2 * τ) a).flatten) =
      L ++ (List.replicate τ a).flatten ++ X := by
    have h := hl L _ (2 * τ) le_rfl ⟨u₁ ++ R, rfl⟩ (hK (2 * τ) (by omega))
    rw [show 2 * τ - τ = τ by omega] at h
    exact h
  have hz3 : T.can i ((List.replicate (2 * τ) a).flatten ++ (u₁ ++ R)) =
      Y ++ (List.replicate τ a).flatten ++ (u₁ ++ R) := by
    have h := hr (u₁ ++ R) _ (2 * τ) le_rfl ⟨L, by simp only [List.append_assoc]⟩
      (hK (2 * τ) (by omega))
    rw [show 2 * τ - τ = τ by omega] at h
    exact h
  have hzm : T.can i ((List.replicate (τ + n) a).flatten ++ (List.replicate (2 * τ) a).flatten) =
      Y ++ (List.replicate n a).flatten ++ (List.replicate τ a).flatten ++ X := by
    have hmem : L ++ (List.replicate (τ + n) a).flatten ++ [] ++
        (List.replicate (2 * τ) a).flatten ++ (u₁ ++ R) ∈ T.Can i := by
      have e : L ++ (List.replicate (τ + n) a).flatten ++ [] ++
          (List.replicate (2 * τ) a).flatten ++ (u₁ ++ R) =
          L ++ (List.replicate (τ + n + 2 * τ) a).flatten ++ (u₁ ++ R) := by
        rw [flatten_replicate_add (τ + n) (2 * τ)]
        simp only [List.append_assoc, List.nil_append]
      rw [e]
      exact hK _ (by omega)
    have h := hmid L [] (u₁ ++ R) (τ + n) (2 * τ) (by omega) le_rfl hmem
    rw [show τ + n - τ = n by omega, show 2 * τ - τ = τ by omega] at h
    simp only [List.append_nil] at h
    exact h
  have hz2 : T.can i (FreeGroup.invRev ((List.replicate (τ + n) a).flatten ++
      (List.replicate (2 * τ) a).flatten)) =
      FreeGroup.invRev ((List.replicate τ a).flatten ++ X) ++
        ((List.replicate n b).flatten ++ FreeGroup.invRev Y) := by
    rw [T.ih7 i hi, hzm]
    simp only [FreeGroup.invRev_append, hinvpow, List.append_assoc]
  have hZ1 : L ++ ((List.replicate τ a).flatten ++ X) ∈ T.Can i := by
    have h := T.toTower.can_mem i hi (L ++ (List.replicate (2 * τ) a).flatten)
    rw [hz1, List.append_assoc] at h
    exact h
  have hZ2 : FreeGroup.invRev ((List.replicate τ a).flatten ++ X) ++
      ((List.replicate n b).flatten ++ FreeGroup.invRev Y) ∈ T.Can i := by
    rw [← hz2]
    exact T.toTower.can_mem i hi _
  have hbd1 : ∀ (c : Fin m × Bool) (P₀ Q₀ : Wd m), L = P₀ ++ [c] →
      (List.replicate n b).flatten ++ FreeGroup.invRev Y = FreeGroup.invRev [c] ++ Q₀ →
      False := by
    intro c P₀ Q₀ hL hQ
    obtain ⟨a₀, ℓ, haℓ⟩ : ∃ a₀ ℓ, a = a₀ ++ [ℓ] := by
      rcases List.eq_nil_or_concat a with h | ⟨a₀, ℓ, h⟩
      · rw [h] at hal
        simp at hal
      · exact ⟨a₀, ℓ, by rw [h, List.concat_eq_append]⟩
    obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hbe : (List.replicate n b).flatten =
        FreeGroup.invRev [ℓ] ++ (FreeGroup.invRev a₀ ++ (List.replicate n' b).flatten) := by
      rw [hn', List.replicate_succ, List.flatten_cons, ← hb, haℓ, FreeGroup.invRev_append,
        List.append_assoc]
    rw [hbe] at hQ
    simp only [List.append_assoc] at hQ
    have hl1 : (FreeGroup.invRev [ℓ]).length = (FreeGroup.invRev [c]).length := by
      rw [FreeGroup.invRev_length, FreeGroup.invRev_length]
      rfl
    have hc := (List.append_inj hQ hl1).1
    have hcℓ : c = ℓ := by
      have h4 := congrArg FreeGroup.invRev hc
      rw [FreeGroup.invRev_invRev, FreeGroup.invRev_invRev] at h4
      simpa using h4.symm
    apply hmL P₀ ℓ (by rw [hL, hcℓ])
    refine ⟨n + 1, a₀, w, ?_⟩
    rw [List.replicate_succ, List.flatten_cons, ← hw, haℓ]
    simp only [List.append_assoc]
  obtain ⟨A1, D₁, D₂, D₃, B1, tri1, hLA, hQ, hcan1⟩ := T.toTower.ih10_step hi hZ1 hZ2 hbd1
  have hvpre : FreeGroup.invRev w <+: (List.replicate n b).flatten := ⟨_, hbn.symm⟩
  have hvfr : FracPower b (FreeGroup.invRev w) := ⟨n, hvpre.isInfix⟩
  have hvQ : FreeGroup.invRev w <+: D₂ ++ B1 := by
    rw [← hQ]
    exact hvpre.trans (List.prefix_append _ _)
  have hD₂v : D₂.length < (FreeGroup.invRev w).length := by
    by_contra hc
    have hsub : FreeGroup.invRev w <+: D₂ :=
      List.prefix_of_prefix_length_le hvQ (List.prefix_append _ _) (by omega)
    have h4 := Tower.Free.short T.toTower h3 (hS _ _ _ tri1).2.1 hbroot hvfr hsub.isInfix
    rw [hbl] at h4
    omega
  have hD₂pre : D₂ <+: FreeGroup.invRev w :=
    List.prefix_of_prefix_length_le (List.prefix_append _ _) hvQ hD₂v.le
  obtain ⟨v0, hv0⟩ := hD₂pre
  have hD₂b : D₂ <+: (List.replicate n b).flatten :=
    (List.prefix_append D₂ v0).trans (by rw [hv0]; exact hvpre)
  have hD₂short : D₂.length < τ * a.length := by
    have h4 := Tower.Free.short T.toTower h3 (hS _ _ _ tri1).2.1 hbroot ⟨n, hD₂b.isInfix⟩
      (List.infix_refl D₂)
    rw [hbl] at h4
    exact h4
  have hv0len : D₂.length + v0.length = w.length := by
    have := congrArg List.length hv0
    rw [List.length_append, hvl] at this
    exact this
  have hB1 : B1 = v0 ++ (FreeGroup.invRev u ++ FreeGroup.invRev Y) := by
    rw [hbn, ← hv0] at hQ
    simp only [List.append_assoc] at hQ
    exact (List.append_cancel_left hQ).symm
  have hv0ne : v0 ≠ [] := by
    intro e
    rw [e] at hv0len
    simp only [List.length_nil, Nat.add_zero] at hv0len
    omega
  have hZ : (A1 ++ D₃ ++ v0) ++ (FreeGroup.invRev u₁ ++
      ((List.replicate τ b).flatten ++ FreeGroup.invRev Y)) ∈ T.Can i := by
    have h := T.toTower.can_mem i hi ((L ++ ((List.replicate τ a).flatten ++ X)) ++
      (FreeGroup.invRev ((List.replicate τ a).flatten ++ X) ++
        ((List.replicate n b).flatten ++ FreeGroup.invRev Y)))
    rw [hcan1, hB1, hinvu] at h
    simp only [List.append_assoc] at h ⊢
    exact h
  have hW'inv : FreeGroup.invRev (FreeGroup.invRev u₁ ++
      ((List.replicate τ b).flatten ++ FreeGroup.invRev Y)) =
      Y ++ (List.replicate τ a).flatten ++ u₁ := by
    rw [FreeGroup.invRev_append, FreeGroup.invRev_append, FreeGroup.invRev_invRev,
      FreeGroup.invRev_invRev, ← hinvpow, FreeGroup.invRev_invRev]
  have hZ3 : FreeGroup.invRev (FreeGroup.invRev u₁ ++
      ((List.replicate τ b).flatten ++ FreeGroup.invRev Y)) ++ R ∈ T.Can i := by
    rw [hW'inv]
    have h := T.toTower.can_mem i hi ((List.replicate (2 * τ) a).flatten ++ (u₁ ++ R))
    rw [hz3] at h
    simp only [List.append_assoc] at h ⊢
    exact h
  have hwne : w ≠ [] := by
    intro e
    rw [e] at hv0len
    simp only [List.length_nil] at hv0len
    exact hv0ne (List.eq_nil_of_length_eq_zero (by omega))
  have hbd2 : ∀ (c : Fin m × Bool) (P₀ Q₀ : Wd m), A1 ++ D₃ ++ v0 = P₀ ++ [c] →
      R = FreeGroup.invRev [c] ++ Q₀ → False := by
    intro c P₀ Q₀ hP hR
    obtain ⟨v1, c', hv1⟩ : ∃ v1 c', v0 = v1 ++ [c'] := by
      rcases List.eq_nil_or_concat v0 with h | ⟨v1, c', h⟩
      · exact absurd h hv0ne
      · exact ⟨v1, c', by rw [h, List.concat_eq_append]⟩
    have hcc : c' = c := by
      rw [hv1, ← List.append_assoc] at hP
      have h4 := (List.append_inj' hP rfl).2
      simpa using h4
    obtain ⟨d, w', hdw⟩ := List.exists_cons_of_ne_nil hwne
    have hvd : FreeGroup.invRev w = FreeGroup.invRev w' ++ FreeGroup.invRev [d] := by
      rw [hdw, show d :: w' = [d] ++ w' from rfl, FreeGroup.invRev_append]
    rw [← hv0, hv1, hcc, ← List.append_assoc] at hvd
    have h5 := (List.append_inj' hvd (by rw [FreeGroup.invRev_length]; rfl)).2
    have h6 : FreeGroup.invRev [c] = [d] := by
      rw [h5, FreeGroup.invRev_invRev]
    apply hmR Q₀ d (by rw [hR, h6])
    refine ⟨n, [], w', ?_⟩
    rw [← hw, hdw]
    simp
  obtain ⟨A2, E₁, E₂, E₃, B2, tri2, hPA, hRE, hcan2⟩ := T.toTower.ih10_step hi hZ hZ3 hbd2
  have hv0b : FracPower b v0 :=
    ⟨n, (List.suffix_append D₂ v0).isInfix.trans (by rw [hv0]; exact hvpre.isInfix)⟩
  have hv0suf : v0 <:+ A2 ++ E₁ := by
    rw [← hPA]
    exact List.suffix_append _ _
  have hE₁ : E₁.length < v0.length := by
    by_contra hc
    have hs : v0 <:+ E₁ := List.suffix_of_suffix_length_le hv0suf (List.suffix_append _ _)
      (by omega)
    have h4 := Tower.Free.short T.toTower h3 (hS _ _ _ tri2).1 hbroot hv0b hs.isInfix
    rw [hbl] at h4
    omega
  have hE₁suf : E₁ <:+ v0 :=
    List.suffix_of_suffix_length_le (by rw [hPA]; exact List.suffix_append _ _)
      (List.suffix_append (A1 ++ D₃) v0) hE₁.le
  obtain ⟨v', hv'⟩ := hE₁suf
  have hA2 : A2 = A1 ++ D₃ ++ v' := by
    rw [← hv', ← List.append_assoc] at hPA
    exact (List.append_cancel_right hPA).symm
  have hv'ne : v' ≠ [] := by
    intro e
    rw [e, List.nil_append] at hv'
    rw [hv'] at hE₁
    exact lt_irrefl _ hE₁
  refine ⟨A1, D₁, D₂, D₃, v', E₁, E₂, E₃, B2, hLA, hRE, ?_, ?_, hv'ne, tri1, tri2⟩
  · rw [← hv0, ← hv']
    simp only [List.append_assoc]
  ·
    have e1 : (A1 ++ D₃ ++ v0) ++ (FreeGroup.invRev u₁ ++
        ((List.replicate τ b).flatten ++ FreeGroup.invRev Y)) =
        T.can i ((L ++ ((List.replicate τ a).flatten ++ X)) ++
          (FreeGroup.invRev ((List.replicate τ a).flatten ++ X) ++
            ((List.replicate n b).flatten ++ FreeGroup.invRev Y))) := by
      rw [hcan1, hB1, hinvu]
      simp only [List.append_assoc]
    have e2 : FreeGroup.invRev (FreeGroup.invRev u₁ ++
        ((List.replicate τ b).flatten ++ FreeGroup.invRev Y)) ++ R =
        T.can i ((List.replicate (2 * τ) a).flatten ++ (u₁ ++ R)) := by
      rw [hW'inv, hz3]
      simp only [List.append_assoc]
    have e3 : L ++ ((List.replicate τ a).flatten ++ X) =
        T.can i (L ++ (List.replicate (2 * τ) a).flatten) := by
      rw [hz1, List.append_assoc]
    have hcw : T.toTower.cls i w = (T.toTower.cls i a ^ τ * T.toTower.cls i u₁)⁻¹ *
        T.toTower.cls i a ^ n := by
      have h := congrArg (T.toTower.cls i) hw
      rw [← hu₁, T.toTower.cls_append, T.toTower.cls_append, T.toTower.cls_pow,
        T.toTower.cls_pow] at h
      rw [← h]
      group
    have hcl : T.toTower.cls i (L ++ FreeGroup.invRev w ++ R) =
        T.toTower.cls i (((A1 ++ D₃ ++ v0) ++ (FreeGroup.invRev u₁ ++
          ((List.replicate τ b).flatten ++ FreeGroup.invRev Y))) ++
          (FreeGroup.invRev (FreeGroup.invRev u₁ ++
            ((List.replicate τ b).flatten ++ FreeGroup.invRev Y)) ++ R)) := by
      rw [T.toTower.cls_append i (A1 ++ D₃ ++ v0 ++ _) _, e1, e2, T.toTower.cls_can hi,
        T.toTower.cls_can hi, e3, ← hz2, T.toTower.cls_append i (T.can i _) _, T.toTower.cls_can hi,
        T.toTower.cls_can hi]
      simp only [T.toTower.cls_append, T.toTower.cls_invRev, T.toTower.cls_pow, hcw]
      group
    rw [(T.toTower.cls_eq_iff hi).mp hcl, hcan2, hA2]

theorem lemma_4_25_type1 (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i + 1)) {a L u' R : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1))
    (hA : L ++ ((List.replicate n a).flatten ++ u') ++ R ∈ T.Can i)
    (hu' : (List.replicate τ a).flatten <+: u') :
    L ++ u' ++ R ∈ T.Can i ∧ T.can i (L ++ u' ++ R) = L ++ u' ++ R := by
  obtain ⟨-, -, hpr, hcr, hrel⟩ := T.toTower.root_facts h3 ha
  obtain ⟨u'', rfl⟩ := hu'
  have e1 : L ++ ((List.replicate n a).flatten ++ ((List.replicate τ a).flatten ++ u'')) ++ R =
      L ++ (List.replicate τ a).flatten ++ ((List.replicate n a).flatten ++ u'' ++ R) := by
    have e : (List.replicate n a).flatten ++ (List.replicate τ a).flatten =
        (List.replicate τ a).flatten ++ (List.replicate n a).flatten := by
      rw [← flatten_replicate_add, ← flatten_replicate_add, Nat.add_comm]
    rw [← List.append_assoc (List.replicate n a).flatten, e]
    simp only [List.append_assoc]
  have e2 : L ++ ((List.replicate n a).flatten ++ ((List.replicate τ a).flatten ++ u'')) ++ R =
      (L ++ (List.replicate n a).flatten) ++ (List.replicate τ a).flatten ++ (u'' ++ R) := by
    simp only [List.append_assoc]
  have m1 := T.ih11 i hi a L _ _ _ hpr hcr hrel (e1 ▸ hA) (e2 ▸ hA) τ le_rfl
  have e3 : L ++ ((List.replicate τ a).flatten ++ u'') ++ R =
      L ++ (List.replicate τ a).flatten ++ (u'' ++ R) := by
    simp only [List.append_assoc]
  rw [e3]
  exact ⟨m1, T.ih6 i hi _ m1⟩

theorem pow_suffix_le {α : Type*} {a : List α} {k l : ℕ} (h : k ≤ l) :
    (List.replicate k a).flatten <:+ (List.replicate l a).flatten := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm, flatten_replicate_add]
  exact List.suffix_append _ _

theorem lemma_4_24 (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i + 1)) (hS : T.toTower.SideFree i)
    {a a₂ a₃ L R Z W₁ : Wd m} {M K : ℕ}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1))
    (ha₂ : a₂ <:+ a) (ha₃ : a₃ <:+ a) (ha₂l : a₂.length < a.length)
    (ha₃l : a₃.length < a.length)
    (hW₁ : L ++ a₂ ++ (List.replicate M a).flatten <+: W₁) (hW₁c : W₁ ∈ T.Can i)
    (hW₂ : FreeGroup.invRev R ++ (a₃ ++ (List.replicate K a).flatten) ++ Z ∈ T.Can i)
    (hmax : (T.toTower.ctx (i + 1)).MaxOcc (FreeGroup.invRev R)
      (a₃ ++ (List.replicate K a).flatten) Z)
    (hM : a₃.length + K * a.length + τ * a.length ≤ a₂.length + M * a.length)
    (hK : 2 * (τ * a.length) ≤ a₃.length + K * a.length) :
    ∃ P₀ L₁ D₁ D₂ D₃ R' w₀ : Wd m, T.toTower.Tri i D₁ D₂ D₃ ∧
      P₀ ++ a₃ ++ (List.replicate K a).flatten = a₂ ++ (List.replicate M a).flatten ∧
      L₁ ++ D₁ = L ++ P₀ ∧ R = D₂ ++ R' ∧
      T.can i (L ++ a₂ ++ (List.replicate M a).flatten ++
        FreeGroup.invRev (a₃ ++ (List.replicate K a).flatten) ++ R) = L₁ ++ D₃ ++ R' ∧
      L₁ = L ++ w₀ ∧ w₀ <+: P₀ ∧ P₀.length < w₀.length + τ * a.length := by
  obtain ⟨hal, -, -, -, -⟩ := T.toTower.root_facts h3 ha
  have hτ : 1 ≤ τ := by
    by_contra hτ
    obtain ⟨A₁', D₁, D₃, tri, -, -⟩ := T.ih12 i hi W₁ [] hW₁c List.nil_prefix
    apply (hS D₁ [] D₃ tri).1 a ha
    rw [show τ = 0 by omega]
    exact ⟨[], D₁, by simp⟩
  have hτa2 : 1 * a.length ≤ τ * a.length := Nat.mul_le_mul_right _ hτ
  have hK2 : 2 * τ ≤ K := by
    by_contra hc
    have h4 : (K + 1) * a.length ≤ (2 * τ) * a.length := Nat.mul_le_mul_right _ (by omega)
    have e4 : (K + 1) * a.length = K * a.length + a.length := by ring
    have e5 : (2 * τ) * a.length = 2 * (τ * a.length) := by ring
    omega
  have hMK : K + τ ≤ M := by
    by_contra hc
    have h4 : (M + 1) * a.length ≤ (K + τ) * a.length := Nat.mul_le_mul_right _ (by omega)
    have e4 : (M + 1) * a.length = M * a.length + a.length := by ring
    have e5 : (K + τ) * a.length = K * a.length + τ * a.length := by ring
    omega
  obtain ⟨K₁, rfl⟩ : ∃ K₁, K = K₁ + τ := ⟨K - τ, by omega⟩
  obtain ⟨M₁, rfl⟩ : ∃ M₁, M = M₁ + τ := ⟨M - τ, by omega⟩
  have eK : (K₁ + τ) * a.length = K₁ * a.length + τ * a.length := by ring
  have eM : (M₁ + τ) * a.length = M₁ * a.length + τ * a.length := by ring
  obtain ⟨X, -, hl⟩ := T.cor37_left hi h3 hS ha
  have hz1 : T.can i (L ++ a₂ ++ (List.replicate (M₁ + τ) a).flatten) =
      L ++ a₂ ++ (List.replicate M₁ a).flatten ++ X := by
    have h := hl (L ++ a₂) W₁ (M₁ + τ) (by omega) hW₁ hW₁c
    rw [show M₁ + τ - τ = M₁ by omega] at h
    exact h
  have hz2' : T.can i (FreeGroup.invRev R ++ a₃ ++ (List.replicate (K₁ + τ) a).flatten) =
      FreeGroup.invRev R ++ a₃ ++ (List.replicate K₁ a).flatten ++ X := by
    have h := hl (FreeGroup.invRev R ++ a₃) _ (K₁ + τ) (by omega)
      ⟨Z, by simp only [List.append_assoc]⟩ hW₂
    rw [show K₁ + τ - τ = K₁ by omega] at h
    exact h
  have hsuf : a₃ ++ (List.replicate K₁ a).flatten <:+ a₂ ++ (List.replicate M₁ a).flatten := by
    have s1 : a₂ ++ (List.replicate M₁ a).flatten <:+ (List.replicate (1 + M₁) a).flatten := by
      obtain ⟨t, ht⟩ := ha₂
      refine ⟨t, ?_⟩
      rw [flatten_replicate_add, ← ht]
      simp
    have s2 : a₃ ++ (List.replicate K₁ a).flatten <:+ (List.replicate (1 + M₁) a).flatten := by
      have s3 : a₃ ++ (List.replicate K₁ a).flatten <:+ (List.replicate (1 + K₁) a).flatten := by
        obtain ⟨t, ht⟩ := ha₃
        refine ⟨t, ?_⟩
        rw [flatten_replicate_add, ← ht]
        simp
      exact s3.trans (pow_suffix_le (by omega))
    refine List.suffix_of_suffix_length_le s2 s1 ?_
    simp only [List.length_append, length_flatten_replicate]
    omega
  obtain ⟨P0, hP0⟩ := hsuf
  have hP0len : P0.length + a₃.length + K₁ * a.length = a₂.length + M₁ * a.length := by
    have := congrArg List.length hP0
    simp only [List.length_append, length_flatten_replicate] at this
    omega
  have hP0fr : FracPower a P0 := by
    refine ⟨1 + M₁, ?_⟩
    have s1 : a₂ ++ (List.replicate M₁ a).flatten <:+ (List.replicate (1 + M₁) a).flatten := by
      obtain ⟨t, ht⟩ := ha₂
      refine ⟨t, ?_⟩
      rw [flatten_replicate_add, ← ht]
      simp
    exact (List.prefix_append P0 _).isInfix.trans ((by rw [hP0]; exact s1.isInfix))
  have hZ1 : (L ++ P0) ++ (a₃ ++ (List.replicate K₁ a).flatten ++ X) ∈ T.Can i := by
    have h := T.toTower.can_mem i hi (L ++ a₂ ++ (List.replicate (M₁ + τ) a).flatten)
    rw [hz1, List.append_assoc L a₂, ← hP0] at h
    simp only [List.append_assoc] at h ⊢
    exact h
  have hinvW : FreeGroup.invRev (a₃ ++ (List.replicate K₁ a).flatten ++ X) ++ R =
      FreeGroup.invRev (T.can i (FreeGroup.invRev R ++ a₃ ++
        (List.replicate (K₁ + τ) a).flatten)) := by
    rw [hz2']
    simp only [FreeGroup.invRev_append, FreeGroup.invRev_invRev, List.append_assoc]
  have hZ2 : FreeGroup.invRev (a₃ ++ (List.replicate K₁ a).flatten ++ X) ++ R ∈ T.Can i := by
    rw [hinvW, ← T.ih7 i hi]
    exact T.toTower.can_mem i hi _
  have hbd : ∀ (c : Fin m × Bool) (P₀ Q₀ : Wd m), L ++ P0 = P₀ ++ [c] →
      R = FreeGroup.invRev [c] ++ Q₀ → False := by
    intro c P₀ Q₀ hP hR
    have hP0ne : P0 ≠ [] := by
      intro e
      rw [e] at hP0len
      simp only [List.length_nil, Nat.zero_add] at hP0len
      omega
    obtain ⟨P1, c', hP1⟩ : ∃ P1 c', P0 = P1 ++ [c'] := by
      rcases List.eq_nil_or_concat P0 with h | ⟨P1, c', h⟩
      · exact absurd h hP0ne
      · exact ⟨P1, c', by rw [h, List.concat_eq_append]⟩
    have hcc : c' = c := by
      rw [hP1, ← List.append_assoc] at hP
      have h4 := (List.append_inj' hP rfl).2
      simpa using h4
    have hRinv : FreeGroup.invRev R = FreeGroup.invRev Q₀ ++ [c] := by
      rw [hR, FreeGroup.invRev_append, FreeGroup.invRev_invRev]
    have hfr : (T.toTower.ctx (i + 1)).IsFrac ([c] ++ (a₃ ++ (List.replicate (K₁ + τ) a).flatten) ++ []) := by
      refine ⟨a, ha, 1 + M₁ + τ, ?_⟩
      have s1 : a₂ ++ (List.replicate M₁ a).flatten <:+ (List.replicate (1 + M₁) a).flatten := by
        obtain ⟨t, ht⟩ := ha₂
        refine ⟨t, ?_⟩
        rw [flatten_replicate_add, ← ht]
        simp
      obtain ⟨t, ht⟩ := s1
      refine ⟨t ++ P1, [], ?_⟩
      rw [flatten_replicate_add (1 + M₁) τ, ← ht, ← hP0, hP1, ← hcc, flatten_replicate_add K₁ τ]
      simp only [List.append_assoc, List.append_nil]
    have h5 := (hmax.2 [c] [] (FreeGroup.invRev Q₀) Z hRinv (by simp) hfr).1
    exact List.cons_ne_nil _ _ h5
  obtain ⟨A', D₁, D₂, D₃, B', tri, hPA, hRD, hcan⟩ := T.toTower.ih10_step hi hZ1 hZ2 hbd
  have hD₁suf : D₁ <:+ L ++ P0 := by
    rw [hPA]
    exact List.suffix_append _ _
  have hD₁ : D₁.length < P0.length := by
    by_contra hc
    have hs : P0 <:+ D₁ := List.suffix_of_suffix_length_le (List.suffix_append L P0) hD₁suf
      (by omega)
    have h4 := Tower.Free.short T.toTower h3 (hS _ _ _ tri).1 ha hP0fr hs.isInfix
    omega
  have hD₁P : D₁ <:+ P0 := List.suffix_of_suffix_length_le hD₁suf (List.suffix_append L P0) hD₁.le
  obtain ⟨w₀, hw₀⟩ := hD₁P
  have hD₁short : D₁.length < τ * a.length :=
    Tower.Free.short T.toTower h3 (hS _ _ _ tri).1 ha
      (S44.frac_infix hP0fr ⟨w₀, [], by rw [List.append_nil, hw₀]⟩) (List.infix_refl _)
  have hA' : A' = L ++ w₀ := by
    rw [← hw₀, ← List.append_assoc] at hPA
    exact (List.append_cancel_right hPA).symm
  refine ⟨P0, A', D₁, D₂, D₃, B', w₀, tri, ?_, hPA.symm, hRD, ?_, hA', ⟨D₁, hw₀⟩, ?_⟩
  · rw [flatten_replicate_add, flatten_replicate_add, ← List.append_assoc a₂, ← hP0]
    simp only [List.append_assoc]
  · rw [← hcan]
    apply (T.toTower.cls_eq_iff hi).mp
    have c1 : T.toTower.cls i ((L ++ P0) ++ (a₃ ++ (List.replicate K₁ a).flatten ++ X)) =
        T.toTower.cls i (L ++ a₂ ++ (List.replicate (M₁ + τ) a).flatten) := by
      rw [← T.toTower.cls_can hi (L ++ a₂ ++ (List.replicate (M₁ + τ) a).flatten), hz1,
        List.append_assoc L a₂, ← hP0]
      simp only [List.append_assoc]
    have c2 : T.toTower.cls i (FreeGroup.invRev (a₃ ++ (List.replicate K₁ a).flatten ++ X) ++ R) =
        (T.toTower.cls i (FreeGroup.invRev R ++ a₃ ++
          (List.replicate (K₁ + τ) a).flatten))⁻¹ := by
      rw [hinvW, T.toTower.cls_invRev, T.toTower.cls_can hi]
    rw [T.toTower.cls_append i (L ++ P0 ++ _) _, c1, c2]
    simp only [T.toTower.cls_append, T.toTower.cls_invRev]
    group
  · have := congrArg List.length hw₀
    rw [List.length_append] at this
    omega

theorem h425 (T : TowerFull m n τ δ R) (r : ℕ) {S : ℕ} (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (h3 : T.toTower.IH3At r)
    (hS : T.toTower.SideFree (r - 1)) :
    ∀ a ∈ (T.toTower.ctxS r S).Root, ∀ L u R v, L ++ u ++ R ∈ (T.toTower.ctxS r S).Can →
      (T.toTower.ctxS r S).MaxOcc L u R → (T.toTower.ctxS r S).IsCompl a u v →
      (T.toTower.ctxS r S).τ * a.length ≤ u.length →
      u.length + 2 * ((T.toTower.ctxS r S).τ * a.length) ≤ (T.toTower.ctxS r S).n * a.length →
      ∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R',
        (T.toTower.ctxS r S).Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  have hi : (i : ℕ∞) ≤ R := rk_mono (by omega) hR
  have hS : T.toTower.SideFree i := hS
  intro a ha L u R v hA hmax hv h1 h2
  obtain ⟨w, hw, hvw⟩ := hv
  have hvw' : v = FreeGroup.invRev w := hvw.trans (TowerGlue.winv_linv w)
  have hmL : ∀ (L₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → ¬ FracPower a ([c] ++ u) := by
    intro L₀ c hL hf
    have h3 := (hmax.2 [c] [] L₀ R hL (by simp) ⟨a, ha, by simpa using hf⟩).1
    exact List.cons_ne_nil _ _ h3
  have hmR : ∀ (R₀ : Wd m) (c : Fin m × Bool), R = [c] ++ R₀ → ¬ FracPower a (u ++ [c]) := by
    intro R₀ c hR hf
    have h3 := (hmax.2 [] [c] L R₀ (by simp) hR ⟨a, ha, by simpa using hf⟩).2
    exact List.cons_ne_nil _ _ h3
  obtain ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', e1, e2, e3, e4, e5, t1, t2⟩ :=
    T.lemma_4_25_tw hi h3 hS ha hA hmL hmR hw h1 h2
  refine ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ⟨e1, e2, ?_, ?_, e5, t1, t2⟩⟩
  · rw [hvw']
    exact e3
  · rw [hvw']
    exact e4

theorem h435l (T : TowerFull m n τ δ R) (r : ℕ) {S : ℕ} (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (h3 : T.toTower.IH3At r)
    (hS : T.toTower.SideFree (r - 1)) :
    ∀ a ∈ (T.toTower.ctxS r S).Root, ∀ L u R v, L ++ u ++ R ∈ (T.toTower.ctxS r S).Can →
      (T.toTower.ctxS r S).MaxOcc L u R → (T.toTower.ctxS r S).IsCompl a u v →
      (T.toTower.ctxS r S).τ * a.length ≤ u.length → u.length < (T.toTower.ctxS r S).n * a.length →
      ∀ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R',
        (T.toTower.ctxS r S).Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' →
      ∀ x N, x <:+ L' ++ D₃ →
        x <:+ (List.replicate N (winv (T.toTower.ctxS r S).inv a)).flatten ++ D₂ →
        x.length ≤ max D₂.length D₃.length := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  have hi : (i : ℕ∞) ≤ R := rk_mono (by omega) hR
  have hS : T.toTower.SideFree i := hS
  intro a ha L u R v hA _ hv h1 _ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' T2 x N hx1 hx2
  obtain ⟨w, hw, -⟩ := hv
  have hinv : winv (T.toTower.ctxS (i + 1) S).inv a = FreeGroup.invRev a := TowerGlue.winv_linv a
  rw [hinv] at hx2
  exact T.lemma_4_35_left_tw hi h3 hS ha hA hw h1 T2.hL T2.triD hx1 hx2

theorem h435r (T : TowerFull m n τ δ R) (r : ℕ) {S : ℕ} (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (h3 : T.toTower.IH3At r)
    (hS : T.toTower.SideFree (r - 1)) :
    ∀ a ∈ (T.toTower.ctxS r S).Root, ∀ L u R v, L ++ u ++ R ∈ (T.toTower.ctxS r S).Can →
      (T.toTower.ctxS r S).MaxOcc L u R → (T.toTower.ctxS r S).IsCompl a u v →
      (T.toTower.ctxS r S).τ * a.length ≤ u.length → u.length < (T.toTower.ctxS r S).n * a.length →
      ∀ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R',
        (T.toTower.ctxS r S).Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' →
      ∀ y N, y <+: E₃ ++ R' →
        y <+: E₁ ++ winv (T.toTower.ctxS r S).inv u ++
          (List.replicate N (winv (T.toTower.ctxS r S).inv a)).flatten →
        y.length ≤ max E₁.length E₃.length := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  have hi : (i : ℕ∞) ≤ R := rk_mono (by omega) hR
  have hS : T.toTower.SideFree i := hS
  intro a ha L u R v hA _ hv h1 _ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' T2 y N hy1 hy2
  obtain ⟨w, hw, -⟩ := hv
  have hinv : winv (T.toTower.ctxS (i + 1) S).inv a = FreeGroup.invRev a := TowerGlue.winv_linv a
  have hinvu : winv (T.toTower.ctxS (i + 1) S).inv u = FreeGroup.invRev u := TowerGlue.winv_linv u
  rw [hinv, hinvu] at hy2
  exact T.lemma_4_35_right_tw hi h3 hS ha hA hw h1 T2.hR T2.triE hy1 hy2

theorem h11ctx (T : TowerFull m n τ δ R) (r : ℕ) {S : ℕ} (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (h3 : T.toTower.IH3At r) :
    ∀ a ∈ (T.toTower.ctxS r S).Root, ∀ L₁ R₁ L₂ R₂ N, (T.toTower.ctxS r S).τ ≤ N →
      L₁ ++ (List.replicate (T.toTower.ctxS r S).τ a).flatten ++ R₁ ∈ (T.toTower.ctxS r S).Can →
      L₂ ++ (List.replicate (T.toTower.ctxS r S).τ a).flatten ++ R₂ ∈ (T.toTower.ctxS r S).Can →
      L₁ ++ (List.replicate N a).flatten ++ R₂ ∈ (T.toTower.ctxS r S).Can := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  have hi : (i : ℕ∞) ≤ R := rk_mono (by omega) hR
  intro a ha L₁ R₁ L₂ R₂ N hN h₁ h₂
  obtain ⟨-, -, hpr, hcr, hrel⟩ := T.toTower.root_facts h3 ha
  exact T.ih11 i hi a L₁ R₁ L₂ R₂ hpr hcr hrel h₁ h₂ N hN

theorem ctx_axioms_of_h46 (T : TowerFull m n τ δ R) (r : ℕ) (S : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (hSτ : S ≤ τ) (h3 : T.toTower.IH3At r)
    (h46 : ∀ x ∈ (T.toTower.ctxS r S).Root, ∀ y ∈ (T.toTower.ctxS r S).Root,
      ¬ ((List.replicate (T.toTower.ctxS r S).τ x).flatten <:+: y))
    (hside : ∀ D, (T.toTower.ctxS r S).Side D → ∀ a ∈ (T.toTower.ctxS r S).Root,
      ¬ ((List.replicate (T.toTower.ctxS r S).S a).flatten <:+: D)) :
    (T.toTower.ctxS r S).Axioms := by
  have hS : T.toTower.SideFree (r - 1) := by
    obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
    exact T.toTower.sideFree_of_hside i hSτ hside
  exact T.toTower.ctx_axioms r S hr hR hn h3 h46 hside (T.h425 r hr hR h3 hS)
    (T.h435l r hr hR h3 hS) (T.h435r r hr hR h3 hS) (T.h11ctx r hr hR h3)

theorem ctx_axioms (T : TowerFull m n τ δ R) (r : ℕ) (S : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (hτ : 2 ≤ τ) (hspec : T.toTower.RelSpecAt r)
    (hSτ : S ≤ τ)
    (hside : ∀ D, (T.toTower.ctxS r S).Side D → ∀ a ∈ (T.toTower.ctxS r S).Root,
      ¬ ((List.replicate (T.toTower.ctxS r S).S a).flatten <:+: D)) :
    (T.toTower.ctxS r S).Axioms :=
  T.ctx_axioms_of_h46 r S hr hR hn hSτ (T.ih3At_of_relSpec hspec hR hn hr)
    (T.toTower.ctx_h46 hspec hR hn hτ hr) hside

theorem ctx_axioms_zero (T : TowerFull m n τ 0 R) (r : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (hτ : 2 ≤ τ)
    (hspec : T.toTower.RelSpecAt r) :
    (T.toTower.ctxS r τ).Axioms :=
  T.ctx_axioms r τ hr hR hn hτ hspec le_rfl
    (T.toTower.side_free_tau_zero hn r hr (T.ih3At_of_relSpec hspec hR hn hr))

end TowerFull

end BurnsideOdd
