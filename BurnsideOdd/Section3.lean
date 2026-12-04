import BurnsideOdd.TowerLimit
import BurnsideOdd.RankOfTower

namespace BurnsideOdd

variable {m n τ δ : ℕ} {R : ℕ∞}

theorem invRev_flatten_replicate (k : ℕ) (a : Wd m) :
    FreeGroup.invRev (List.replicate k a).flatten =
      (List.replicate k (FreeGroup.invRev a)).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, FreeGroup.invRev_append, ih,
      flatten_replicate_succ']

theorem primitive_invRev {a : Wd m} (ha : Primitive a) : Primitive (FreeGroup.invRev a) := by
  intro u k h
  apply ha (FreeGroup.invRev u) k
  have h2 := congrArg FreeGroup.invRev h
  rw [FreeGroup.invRev_invRev, invRev_flatten_replicate] at h2
  exact h2

theorem infix_invRev {X D : Wd m} (h : X <:+: FreeGroup.invRev D) :
    FreeGroup.invRev X <:+: D := by
  obtain ⟨s, t, e⟩ := h
  refine ⟨FreeGroup.invRev t, FreeGroup.invRev s, ?_⟩
  have h2 := congrArg FreeGroup.invRev e
  rw [FreeGroup.invRev_invRev, FreeGroup.invRev_append, FreeGroup.invRev_append] at h2
  rw [List.append_assoc]
  exact h2

theorem isReduced_invRev {D : Wd m} (h : FreeGroup.IsReduced D) :
    FreeGroup.IsReduced (FreeGroup.invRev D) := by
  apply FreeGroup.IsReduced.of_reduce_eq
  rw [FreeGroup.reduce_invRev, h.reduce_eq]

theorem prefix_invRev_of_suffix {A₂ A : Wd m} (h : A₂ <:+ A) :
    FreeGroup.invRev A₂ <+: FreeGroup.invRev A := by
  obtain ⟨s, e⟩ := h
  exact ⟨FreeGroup.invRev s, by rw [← e, FreeGroup.invRev_append]⟩

theorem suffix_pow_split {L A₁' D₁ a : Wd m} {N t : ℕ} (hN : t ≤ N)
    (e : L ++ (List.replicate N a).flatten = A₁' ++ D₁)
    (hfree : ¬ (List.replicate t a).flatten <:+: D₁) :
    ∃ P, P ++ D₁ = (List.replicate t a).flatten ∧
      A₁' = L ++ (List.replicate (N - t) a).flatten ++ P := by
  obtain ⟨q, rfl⟩ : ∃ q, N = q + t := ⟨N - t, by omega⟩
  rw [Nat.add_sub_cancel]
  rw [flatten_replicate_add, ← List.append_assoc] at e
  have s1 : (List.replicate t a).flatten <:+ A₁' ++ D₁ := ⟨_, e⟩
  have s2 : D₁ <:+ A₁' ++ D₁ := List.suffix_append _ _
  rcases Nat.lt_or_ge (List.replicate t a).flatten.length D₁.length with hlt | hge
  · exfalso
    exact hfree (List.suffix_of_suffix_length_le s1 s2 (Nat.le_of_lt hlt)).isInfix
  · obtain ⟨P, hP⟩ := List.suffix_of_suffix_length_le s2 s1 hge
    refine ⟨P, hP, ?_⟩
    rw [← hP, ← List.append_assoc] at e
    exact (List.append_cancel_right e).symm

theorem FreeMod.no_pow {Rel : ℕ → Set (Wd m)} {α k : ℕ} {D a : Wd m}
    (h : FreeMod n Rel α k D) (ha : Primitive a)
    (hrel : ∀ j, 1 ≤ j → j ≤ k → (List.replicate n a).flatten ∉ Rel j) :
    ¬ (List.replicate α a).flatten <:+: D := h.2 a ha hrel

theorem FreeMod.infix {Rel : ℕ → Set (Wd m)} {α k : ℕ} {D D' : Wd m}
    (h : FreeMod n Rel α k D) (hi : D' <:+: D) : FreeMod n Rel α k D' :=
  ⟨h.1.infix hi, fun a ha hrel hin => h.2 a ha hrel (hin.trans hi)⟩

namespace Tower

def cls (T : Tower m n τ δ R) (i : ℕ) (A : Wd m) : FreeGroup (Fin m) ⧸ T.N i :=
  QuotientGroup.mk' (T.N i) (FreeGroup.mk A)

theorem cls_append (T : Tower m n τ δ R) (i : ℕ) (A B : Wd m) :
    T.cls i (A ++ B) = T.cls i A * T.cls i B := by
  unfold cls
  rw [← FreeGroup.mul_mk, map_mul]

theorem cls_nil (T : Tower m n τ δ R) (i : ℕ) : T.cls i [] = 1 := by
  unfold cls
  rw [← FreeGroup.one_eq_mk, map_one]

theorem cls_invRev (T : Tower m n τ δ R) (i : ℕ) (A : Wd m) :
    T.cls i (FreeGroup.invRev A) = (T.cls i A)⁻¹ := by
  unfold cls
  rw [← FreeGroup.inv_mk, map_inv]

theorem cls_pow (T : Tower m n τ δ R) (i k : ℕ) (a : Wd m) :
    T.cls i (List.replicate k a).flatten = T.cls i a ^ k := by
  unfold cls
  rw [mk_flatten_replicate, map_pow]

theorem cls_eq_one_iff (T : Tower m n τ δ R) (i : ℕ) (A : Wd m) :
    T.cls i A = 1 ↔ FreeGroup.mk A ∈ T.N i :=
  QuotientGroup.eq_one_iff _

theorem cls_eq_iff (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {A B : Wd m} :
    T.cls i A = T.cls i B ↔ T.can i A = T.can i B :=
  QuotientGroup.eq.trans (T.ih8 i hi A B)

theorem cls_can (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) (A : Wd m) :
    T.cls i (T.can i A) = T.cls i A :=
  (T.cls_eq_iff hi).mpr (T.can_can hi A)

theorem can_eq_of_cls_mem (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {A B : Wd m}
    (hA : A ∈ T.Can i) (h : T.cls i B = T.cls i A) : T.can i B = A := by
  rw [(T.cls_eq_iff hi).mp h, T.ih6 i hi A hA]

theorem mem_can_isReduced (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {W : Wd m}
    (h : W ∈ T.Can i) : FreeGroup.IsReduced W := by
  have h0 := T.can_mono_mem (Nat.zero_le i) hi h
  rw [T.ih1_zero] at h0
  obtain ⟨B, hB⟩ := h0
  apply FreeGroup.IsReduced.of_reduce_eq
  rw [← hB, T.can_zero, FreeGroup.reduce.idem]

theorem isReduced_append_self_of_pow (T : Tower m n τ δ R) (hτ : 2 ≤ τ) {i : ℕ}
    (hi : (i : ℕ∞) ≤ R) {a W : Wd m}
    (hin : (List.replicate τ a).flatten <:+: W) (hW : W ∈ T.Can i) :
    FreeGroup.IsReduced (a ++ a) := by
  obtain ⟨q, rfl⟩ : ∃ q, τ = 2 + q := ⟨τ - 2, by omega⟩
  rw [flatten_replicate_add] at hin
  have e : (List.replicate 2 a).flatten = a ++ a := by simp [List.replicate_succ]
  rw [e] at hin
  have i1 : a ++ a <:+: a ++ a ++ (List.replicate q a).flatten :=
    ⟨[], (List.replicate q a).flatten, by simp⟩
  exact (T.mem_can_isReduced hi hW).infix (i1.trans hin)

def H7 (T : Tower m n τ δ R) : Prop :=
  ∀ (i : ℕ), (i : ℕ∞) ≤ R → ∀ (A : Wd m),
    T.can i (FreeGroup.invRev A) = FreeGroup.invRev (T.can i A)

def H11 (T : Tower m n τ δ R) : Prop :=
  ∀ (i : ℕ), (i : ℕ∞) ≤ R → ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A →
    FreeGroup.IsReduced (A ++ A) →
    (∀ j, j ≤ i → (List.replicate n A).flatten ∉ T.Rel j) →
    L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ T.Can i →
    L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ T.Can i →
    ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ T.Can i

def H12 (T : Tower m n τ δ R) (ε : ℕ) : Prop :=
  ∀ (i : ℕ), (i : ℕ∞) ≤ R → ∀ (A A₁ : Wd m), A ∈ T.Can i → A₁ <+: A →
    ∃ A₁' D₁ D₃ : Wd m, CanTriAt n τ T.Rel i (i + ε) D₁ [] D₃ ∧ A₁ = A₁' ++ D₁ ∧
      T.can i A₁ = A₁' ++ D₃

theorem nil_mem_can (T : Tower m n τ δ R) (hn : 10 * τ + 10 ≤ n) {i : ℕ} (hi : (i : ℕ∞) ≤ R) :
    ([] : Wd m) ∈ T.Can i :=
  T.mem_can_of_cubeFree hn FreeGroup.IsReduced.nil (cubeFree_of_length_lt (by simp)) i hi

theorem can_nil (T : Tower m n τ δ R) (hn : 10 * τ + 10 ≤ n) {i : ℕ} (hi : (i : ℕ∞) ≤ R) :
    T.can i [] = [] :=
  T.ih6 i hi [] (T.nil_mem_can hn hi)

theorem invRev_mem_can (T : Tower m n τ δ R) (h7 : T.H7) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {A : Wd m}
    (hA : A ∈ T.Can i) : FreeGroup.invRev A ∈ T.Can i := by
  have h := T.can_mem i hi (FreeGroup.invRev A)
  rw [h7 i hi A, T.ih6 i hi A hA] at h
  exact h

theorem can_append_right (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) (A B : Wd m) :
    T.can i (A ++ T.can i B) = T.can i (A ++ B) := by
  apply (T.cls_eq_iff hi).mp
  rw [T.cls_append, T.cls_append, T.cls_can hi]

theorem can_append_can (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) (A B : Wd m) :
    T.can i (T.can i A ++ T.can i B) = T.can i (A ++ B) := by
  rw [T.can_append_left hi, T.can_append_right hi]

theorem triAt_cls (T : Tower m n τ δ R) {i k : ℕ} {D₁ D₂ D₃ : Wd m}
    (h : CanTriAt n τ T.Rel i k D₁ D₂ D₃) : T.cls i D₁ * T.cls i D₂ = T.cls i D₃ := by
  have h4 : FreeGroup.mk D₁ * FreeGroup.mk D₂ * (FreeGroup.mk D₃)⁻¹ ∈ T.N i := h.2.2.2
  have h5 : QuotientGroup.mk' (T.N i)
      (FreeGroup.mk D₁ * FreeGroup.mk D₂ * (FreeGroup.mk D₃)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr h4
  rw [map_mul, map_mul, map_inv] at h5
  exact mul_inv_eq_one.mp h5

theorem freeMod_invRev (T : Tower m n τ δ R) {α k : ℕ} (hk : (k : ℕ∞) ≤ R) {D : Wd m}
    (h : FreeMod n T.Rel α k D) : FreeMod n T.Rel α k (FreeGroup.invRev D) := by
  refine ⟨isReduced_invRev h.1, fun a ha hrel hin => ?_⟩
  have h1 := infix_invRev hin
  rw [invRev_flatten_replicate] at h1
  refine h.2 (FreeGroup.invRev a) (primitive_invRev ha) (fun j hj1 hj2 hmem => ?_) h1
  have h2 := T.ih3_inv j (rk_mono hj2 hk) _ hmem
  rw [invRev_flatten_replicate, FreeGroup.invRev_invRev] at h2
  exact hrel j hj1 hj2 h2

theorem ih12_suffix (T : Tower m n τ δ R) {ε : ℕ} (h7 : T.H7) (h12 : T.H12 ε) {i : ℕ}
    (hk : ((i + ε : ℕ) : ℕ∞) ≤ R)
    {A A₂ : Wd m} (hA : A ∈ T.Can i) (hs : A₂ <:+ A) :
    ∃ E₂ E₃ A₂' : Wd m, CanTriAt n τ T.Rel i (i + ε) [] E₂ E₃ ∧ A₂ = E₂ ++ A₂' ∧
      T.can i A₂ = E₃ ++ A₂' := by
  have hi : (i : ℕ∞) ≤ R := rk_add_left hk
  obtain ⟨A₁', D₁, D₃, tri, e1, e2⟩ :=
    h12 i hi _ _ (T.invRev_mem_can h7 hi hA) (prefix_invRev_of_suffix hs)
  have hc := T.triAt_cls tri
  rw [T.cls_nil, mul_one] at hc
  refine ⟨FreeGroup.invRev D₁, FreeGroup.invRev D₃, FreeGroup.invRev A₁',
    ⟨tri.2.1, T.freeMod_invRev hk tri.1, T.freeMod_invRev hk tri.2.2.1, ?_⟩, ?_, ?_⟩
  · have h5 : QuotientGroup.mk' (T.N i) (FreeGroup.mk [] *
        FreeGroup.mk (FreeGroup.invRev D₁) * (FreeGroup.mk (FreeGroup.invRev D₃))⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv]
      have c1 : QuotientGroup.mk' (T.N i) (FreeGroup.mk ([] : Wd m)) = 1 := T.cls_nil i
      have c2 : QuotientGroup.mk' (T.N i) (FreeGroup.mk (FreeGroup.invRev D₁)) =
          (T.cls i D₁)⁻¹ := T.cls_invRev i D₁
      have c3 : QuotientGroup.mk' (T.N i) (FreeGroup.mk (FreeGroup.invRev D₃)) =
          (T.cls i D₃)⁻¹ := T.cls_invRev i D₃
      rw [c1, c2, c3, hc, one_mul, inv_inv, inv_mul_cancel]
    have h6 : FreeGroup.mk [] * FreeGroup.mk (FreeGroup.invRev D₁) *
        (FreeGroup.mk (FreeGroup.invRev D₃))⁻¹ ∈ T.N i := (QuotientGroup.eq_one_iff _).mp h5
    exact h6
  · have h2 := congrArg FreeGroup.invRev e1
    rw [FreeGroup.invRev_invRev, FreeGroup.invRev_append] at h2
    exact h2
  · rw [h7 i hi] at e2
    have h2 := congrArg FreeGroup.invRev e2
    rw [FreeGroup.invRev_invRev, FreeGroup.invRev_append] at h2
    exact h2

theorem cor_3_7_aux (T : Tower m n τ δ R) {ε : ℕ} (h12 : T.H12 ε) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    {a L W : Wd m} {N : ℕ}
    (ha : Primitive a) (hrel : ∀ j, j ≤ i + ε → (List.replicate n a).flatten ∉ T.Rel j)
    (hN : τ ≤ N) (hpre : L ++ (List.replicate N a).flatten <+: W) (hW : W ∈ T.Can i) :
    ∃ X, T.cls i X = T.cls i (List.replicate τ a).flatten ∧
      T.can i (L ++ (List.replicate N a).flatten) =
        L ++ (List.replicate (N - τ) a).flatten ++ X := by
  obtain ⟨A₁', D₁, D₃, tri, e1, e2⟩ := h12 i hi W _ hW hpre
  obtain ⟨P, hP, hA⟩ := suffix_pow_split hN e1 (tri.1.no_pow ha (fun j _ h2 => hrel j h2))
  have ht := T.triAt_cls tri
  rw [T.cls_nil, mul_one] at ht
  refine ⟨P ++ D₃, ?_, ?_⟩
  · rw [T.cls_append, ← ht, ← T.cls_append, hP]
  · rw [e2, hA]
    simp only [List.append_assoc]

theorem cor_3_7_left (T : Tower m n τ δ R) {ε : ℕ} (h11 : T.H11) (h12 : T.H12 ε) (i : ℕ)
    (hi : (i : ℕ∞) ≤ R) {a : Wd m} (ha : Primitive a) (hcr : FreeGroup.IsReduced (a ++ a))
    (hrel : ∀ j, j ≤ i + ε → (List.replicate n a).flatten ∉ T.Rel j) :
    ∃ X, T.cls i X = T.cls i (List.replicate τ a).flatten ∧
      ∀ (L W : Wd m) (N : ℕ), 2 * τ ≤ N → L ++ (List.replicate N a).flatten <+: W →
        W ∈ T.Can i →
        T.can i (L ++ (List.replicate N a).flatten) =
          L ++ (List.replicate (N - τ) a).flatten ++ X := by
  by_cases hex : ∃ (L₀ W₀ : Wd m) (N₀ : ℕ), 2 * τ ≤ N₀ ∧
      L₀ ++ (List.replicate N₀ a).flatten <+: W₀ ∧ W₀ ∈ T.Can i
  · obtain ⟨L₀, W₀, N₀, hN₀, hpre₀, hW₀⟩ := hex
    obtain ⟨X, hX, e₀⟩ := T.cor_3_7_aux h12 hi ha hrel (by omega) hpre₀ hW₀
    refine ⟨X, hX, ?_⟩
    intro L W N hN hpre hW
    have m0 : L₀ ++ (List.replicate (N₀ - τ) a).flatten ++ X ∈ T.Can i := by
      rw [← e₀]
      exact T.can_mem i hi _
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
    have m1 := h11 i hi a L _ _ X ha hcr (fun j hj => hrel j (by omega)) hW' m0 q (by omega)
    rw [hNq]
    apply T.can_eq_of_cls_mem hi m1
    simp only [T.cls_append, T.cls_pow, hX]
    have eN : N = q + τ := by omega
    rw [eN, pow_add, mul_assoc]
  · refine ⟨(List.replicate τ a).flatten, rfl, ?_⟩
    intro L W N hN hpre hW
    exact absurd ⟨L, W, N, hN, hpre, hW⟩ hex

theorem cor_3_7_right (T : Tower m n τ δ R) {ε : ℕ} (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 ε)
    (i : ℕ) (hk : ((i + ε : ℕ) : ℕ∞) ≤ R) {a : Wd m} (ha : Primitive a)
    (hcr : FreeGroup.IsReduced (a ++ a))
    (hrel : ∀ j, j ≤ i + ε → (List.replicate n a).flatten ∉ T.Rel j) :
    ∃ Y, T.cls i Y = T.cls i (List.replicate τ a).flatten ∧
      ∀ (R W : Wd m) (N : ℕ), 2 * τ ≤ N → (List.replicate N a).flatten ++ R <:+ W →
        W ∈ T.Can i →
        T.can i ((List.replicate N a).flatten ++ R) =
          Y ++ (List.replicate (N - τ) a).flatten ++ R := by
  have hi : (i : ℕ∞) ≤ R := rk_add_left hk
  have ha' := primitive_invRev ha
  have hcr' : FreeGroup.IsReduced (FreeGroup.invRev a ++ FreeGroup.invRev a) := by
    rw [← FreeGroup.invRev_append]
    exact isReduced_invRev hcr
  have hrel' : ∀ j, j ≤ i + ε →
      (List.replicate n (FreeGroup.invRev a)).flatten ∉ T.Rel j := by
    intro j hj hmem
    have h2 := T.ih3_inv j (rk_mono hj hk) _ hmem
    rw [invRev_flatten_replicate, FreeGroup.invRev_invRev] at h2
    exact hrel j hj h2
  obtain ⟨X', hX', hall⟩ := T.cor_3_7_left h11 h12 i hi ha' hcr' hrel'
  refine ⟨FreeGroup.invRev X', ?_, ?_⟩
  · rw [T.cls_invRev, hX', ← invRev_flatten_replicate, T.cls_invRev, inv_inv]
  · intro R W N hN hsuf hW
    have hW' := T.invRev_mem_can h7 hi hW
    have hpre : FreeGroup.invRev R ++ (List.replicate N (FreeGroup.invRev a)).flatten <+:
        FreeGroup.invRev W := by
      have h1 := prefix_invRev_of_suffix hsuf
      rw [FreeGroup.invRev_append, invRev_flatten_replicate] at h1
      exact h1
    have e := hall (FreeGroup.invRev R) (FreeGroup.invRev W) N hN hpre hW'
    have e2 : FreeGroup.invRev R ++ (List.replicate N (FreeGroup.invRev a)).flatten =
        FreeGroup.invRev ((List.replicate N a).flatten ++ R) := by
      rw [FreeGroup.invRev_append, invRev_flatten_replicate]
    rw [e2, h7 i hi] at e
    have e3 := congrArg FreeGroup.invRev e
    rw [FreeGroup.invRev_invRev] at e3
    rw [e3]
    simp only [FreeGroup.invRev_append, invRev_flatten_replicate, FreeGroup.invRev_invRev,
      List.append_assoc]

theorem cor_3_7 (T : Tower m n τ δ R) {ε : ℕ} (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 ε) (i : ℕ)
    (hk : ((i + ε : ℕ) : ℕ∞) ≤ R)
    {a : Wd m} (ha : Primitive a) (hcr : FreeGroup.IsReduced (a ++ a))
    (hrel : ∀ j, j ≤ i + ε → (List.replicate n a).flatten ∉ T.Rel j) :
    ∃ X Y, T.cls i X = T.cls i (List.replicate τ a).flatten ∧
      T.cls i Y = T.cls i (List.replicate τ a).flatten ∧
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
  have hi : (i : ℕ∞) ≤ R := rk_add_left hk
  obtain ⟨X, hX, hl⟩ := T.cor_3_7_left h11 h12 i hi ha hcr hrel
  obtain ⟨Y, hY, hr⟩ := T.cor_3_7_right h7 h11 h12 i hk ha hcr hrel
  refine ⟨X, Y, hX, hY, hl, hr, ?_⟩
  intro L A R N₁ N₂ h1 h2 hW
  have e1 := hl (L ++ (List.replicate N₁ a).flatten ++ A) _ N₂ h2 ⟨R, rfl⟩ hW
  have m1 : L ++ (List.replicate N₁ a).flatten ++ A ++ (List.replicate (N₂ - τ) a).flatten ++ X ∈
      T.Can i := by
    rw [← e1]
    exact T.can_mem i hi _
  have hs : (List.replicate N₁ a).flatten ++ (A ++ (List.replicate (N₂ - τ) a).flatten ++ X) <:+
      L ++ (List.replicate N₁ a).flatten ++ A ++ (List.replicate (N₂ - τ) a).flatten ++ X :=
    ⟨L, by simp only [List.append_assoc]⟩
  have e2 := hr (A ++ (List.replicate (N₂ - τ) a).flatten ++ X) _ N₁ h1 hs m1
  have e3 : T.can i ((List.replicate N₁ a).flatten ++ A ++ (List.replicate N₂ a).flatten) =
      T.can i ((List.replicate N₁ a).flatten ++
        (A ++ (List.replicate (N₂ - τ) a).flatten ++ X)) := by
    apply (T.cls_eq_iff hi).mp
    obtain ⟨q, hq⟩ : ∃ q, N₂ = q + τ := ⟨N₂ - τ, by omega⟩
    have hq' : N₂ - τ = q := by omega
    rw [hq']
    simp only [T.cls_append, T.cls_pow, hX, mul_assoc]
    rw [hq, pow_add]
  rw [e3, e2]
  simp only [List.append_assoc]

theorem can_block_right (T : Tower m n τ δ R) (h11 : T.H11) {i : ℕ}
    (hi : (i : ℕ∞) ≤ R) {a U W V Z Z' : Wd m}
    (ha : Primitive a) (hcr : FreeGroup.IsReduced (a ++ a))
    (hrel : ∀ j, j ≤ i → (List.replicate n a).flatten ∉ T.Rel j)
    (h₁ : T.can i (U ++ (List.replicate τ a).flatten ++ Z) =
      W ++ (List.replicate τ a).flatten ++ Z)
    (h₂ : V ++ (List.replicate τ a).flatten ++ Z' ∈ T.Can i) :
    T.can i (U ++ (List.replicate τ a).flatten ++ Z') =
      W ++ (List.replicate τ a).flatten ++ Z' := by
  have m1 : W ++ (List.replicate τ a).flatten ++ Z ∈ T.Can i := by
    rw [← h₁]
    exact T.can_mem i hi _
  have m3 := h11 i hi a W Z V Z' ha hcr hrel m1 h₂ τ (Nat.le_refl _)
  apply T.can_eq_of_cls_mem hi m3
  have c1 : T.cls i (W ++ (List.replicate τ a).flatten ++ Z) =
      T.cls i (U ++ (List.replicate τ a).flatten ++ Z) := by
    rw [← h₁, T.cls_can hi]
  simp only [T.cls_append] at c1
  have hWU : T.cls i W = T.cls i U := mul_right_cancel (mul_right_cancel c1)
  simp only [T.cls_append, hWU]

theorem can_block_left (T : Tower m n τ δ R) (h11 : T.H11) {i : ℕ}
    (hi : (i : ℕ∞) ≤ R) {a U W V Z Z' : Wd m}
    (ha : Primitive a) (hcr : FreeGroup.IsReduced (a ++ a))
    (hrel : ∀ j, j ≤ i → (List.replicate n a).flatten ∉ T.Rel j)
    (h₁ : T.can i (Z ++ (List.replicate τ a).flatten ++ U) =
      Z ++ (List.replicate τ a).flatten ++ W)
    (h₂ : Z' ++ (List.replicate τ a).flatten ++ V ∈ T.Can i) :
    T.can i (Z' ++ (List.replicate τ a).flatten ++ U) =
      Z' ++ (List.replicate τ a).flatten ++ W := by
  have m1 : Z ++ (List.replicate τ a).flatten ++ W ∈ T.Can i := by
    rw [← h₁]
    exact T.can_mem i hi _
  have m3 := h11 i hi a Z' V Z W ha hcr hrel h₂ m1 τ (Nat.le_refl _)
  apply T.can_eq_of_cls_mem hi m3
  have c1 : T.cls i (Z ++ (List.replicate τ a).flatten ++ W) =
      T.cls i (Z ++ (List.replicate τ a).flatten ++ U) := by
    rw [← h₁, T.cls_can hi]
  simp only [T.cls_append] at c1
  have hWU : T.cls i W = T.cls i U := mul_left_cancel c1
  simp only [T.cls_append, hWU]

theorem cor_3_9_left (T : Tower m n τ δ R) (h11 : T.H11) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    {a B' D₁ D₂ D₃ X M L L₁ : Wd m} (ha : Primitive a) (hcr : FreeGroup.IsReduced (a ++ a))
    (hrel : ∀ j, j ≤ i → (List.replicate n a).flatten ∉ T.Rel j)
    (hcan : T.can i ((L ++ (List.replicate τ a).flatten ++ M ++ D₁ ++ X) ++
        (FreeGroup.invRev X ++ D₂ ++ B')) =
      L ++ (List.replicate τ a).flatten ++ M ++ D₃ ++ B')
    (hA₂ : L₁ ++ (List.replicate τ a).flatten ++ M ++ D₁ ++ X ∈ T.Can i) :
    T.can i ((L₁ ++ (List.replicate τ a).flatten ++ M ++ D₁ ++ X) ++
        (FreeGroup.invRev X ++ D₂ ++ B')) =
      L₁ ++ (List.replicate τ a).flatten ++ M ++ D₃ ++ B' := by
  have e : ∀ Z : Wd m, (Z ++ (List.replicate τ a).flatten ++ M ++ D₁ ++ X) ++
      (FreeGroup.invRev X ++ D₂ ++ B') =
      Z ++ (List.replicate τ a).flatten ++ (M ++ D₁ ++ X ++ (FreeGroup.invRev X ++ D₂ ++ B')) := by
    intro Z
    simp only [List.append_assoc]
  have e2 : ∀ Z : Wd m, Z ++ (List.replicate τ a).flatten ++ M ++ D₃ ++ B' =
      Z ++ (List.replicate τ a).flatten ++ (M ++ D₃ ++ B') := by
    intro Z
    simp only [List.append_assoc]
  have e3 : L₁ ++ (List.replicate τ a).flatten ++ M ++ D₁ ++ X =
      L₁ ++ (List.replicate τ a).flatten ++ (M ++ D₁ ++ X) := by
    simp only [List.append_assoc]
  rw [e L, e2 L] at hcan
  rw [e3] at hA₂
  rw [e L₁, e2 L₁]
  exact T.can_block_left h11 hi ha hcr hrel hcan hA₂

end Tower

end BurnsideOdd
