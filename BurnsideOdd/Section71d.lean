import BurnsideOdd.IH12

namespace BurnsideOdd

namespace S71d

open Ind

variable {m : ℕ}

def seg {α : Type*} (L : List α) (i j : ℕ) : List α := (L.take j).drop i

theorem seg_infix {α : Type*} (L : List α) (i j : ℕ) : seg L i j <:+: L :=
  (List.drop_suffix _ _).isInfix.trans (List.take_prefix _ _).isInfix

theorem seg_sub {α : Type*} (L : List α) {i i' j j' : ℕ} (hi : i ≤ i') (hj : j' ≤ j) :
    seg L i' j' <:+: seg L i j := by
  unfold seg
  have e1 : L.take j' = (L.take j).take j' := by rw [List.take_take, Nat.min_eq_left hj]
  rw [e1]
  have e2 : ((L.take j).take j').drop i' = (((L.take j).take j').drop i).drop (i' - i) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [e2]
  refine (List.drop_suffix _ _).isInfix.trans ?_
  rw [List.drop_take]
  exact (List.take_prefix _ _).isInfix

theorem seg_congr {α : Type*} {L₁ L₂ : List α} {c : ℕ} (h : L₁.take c = L₂.take c) {i j : ℕ}
    (hj : j ≤ c) : seg L₁ i j = seg L₂ i j := by
  unfold seg
  have e1 : L₁.take j = (L₁.take c).take j := by rw [List.take_take, Nat.min_eq_left hj]
  have e2 : L₂.take j = (L₂.take c).take j := by rw [List.take_take, Nat.min_eq_left hj]
  rw [e1, e2, h]

theorem take_congr_le {α : Type*} {L₁ L₂ : List α} {c : ℕ} (h : L₁.take c = L₂.take c) {j : ℕ}
    (hj : j ≤ c) : L₁.take j = L₂.take j := by
  have e1 : L₁.take j = (L₁.take c).take j := by rw [List.take_take, Nat.min_eq_left hj]
  have e2 : L₂.take j = (L₂.take c).take j := by rw [List.take_take, Nat.min_eq_left hj]
  rw [e1, e2, h]

theorem seg_mid {α : Type*} (P M Q : List α) :
    seg (P ++ M ++ Q) P.length ((P ++ M ++ Q).length - Q.length) = M := by
  unfold seg
  have e : (P ++ M ++ Q).length - Q.length = (P ++ M).length := by simp; omega
  rw [e, List.take_left, List.drop_left]

theorem split3 {α : Type*} (L : List α) {t a : ℕ} (h : t ≤ a) :
    L = L.take t ++ seg L t a ++ L.drop a := by
  unfold seg
  have e : L.take t = (L.take a).take t := by rw [List.take_take, Nat.min_eq_left h]
  rw [e, List.take_append_drop, List.take_append_drop]

theorem left_fold {α : Type*} (Fr : List α → Prop) (hFr : ∀ u v, Fr u → v <:+: u → Fr v)
    (A C : List α) (h a p p' q : ℕ) (hha : h ≤ a)
    (hp : p ≤ h) (hpq : p + q ≤ C.length) (hPC : A.take p = C.take p)
    (hM : Fr (seg C p (C.length - q)))
    (hp'q : p' + q ≤ C.length) (hP'A : A.take p' = C.take p')
    (hF : p' < a → Fr (seg A p' a)) (hE : Fr (seg A h a))
    (hx : 1 ≤ h → Fr (seg A (h - 1) a)) :
    ∃ t, p ≤ t ∧ t ≤ h ∧ t + q ≤ C.length ∧ A.take t = C.take t ∧ Fr (seg A t a) ∧
      Fr (seg C t (C.length - q)) ∧ (t = h → p = h) := by
  by_cases h1 : p' ≤ p
  ·
    by_cases h0 : p' < a
    · exact ⟨p, le_rfl, hp, hpq, hPC, hFr _ _ (hF h0) (seg_sub A h1 le_rfl), hM, fun e => e⟩
    · have e : p = h := by omega
      exact ⟨p, le_rfl, hp, hpq, hPC, by rw [e]; exact hE, hM, fun e => e⟩
  by_cases h2 : a ≤ p'
  ·
    refine ⟨p, le_rfl, hp, hpq, hPC, ?_, hM, fun e => e⟩
    rw [seg_congr hP'A h2]
    exact hFr _ _ hM (seg_sub C le_rfl (by omega))
  by_cases h3 : p' < h
  ·
    refine ⟨p', by omega, by omega, hp'q, hP'A, hF (by omega), hFr _ _ hM (seg_sub C (by omega) le_rfl),
      fun e => by omega⟩
  by_cases h4 : p = h
  · exact ⟨p, le_rfl, hp, hpq, hPC, by rw [h4]; exact hE, hM, fun e => e⟩
  ·
    refine ⟨h - 1, by omega, by omega, by omega, take_congr_le hP'A (by omega), hx (by omega),
      hFr _ _ hM (seg_sub C (by omega) le_rfl), fun e => by omega⟩

theorem seg_reverse {α : Type*} (L : List α) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L.length) :
    seg L.reverse i j = (seg L (L.length - j) (L.length - i)).reverse := by
  unfold seg
  rw [List.take_reverse, List.drop_reverse, List.drop_take]
  have e1 : (L.drop (L.length - j)).length - i = j - i := by
    rw [List.length_drop]; omega
  have e2 : L.length - i - (L.length - j) = j - i := by omega
  rw [e1, e2]

theorem take_reverse' {α : Type*} (L : List α) (s : ℕ) :
    L.reverse.take s = (L.drop (L.length - s)).reverse := List.take_reverse

theorem right_fold {α : Type*} (Fr : List α → Prop) (hFr : ∀ u v, Fr u → v <:+: u → Fr v)
    (B C : List α) (h b q q' t : ℕ) (hhb : h ≤ b) (hbB : b ≤ B.length)
    (hp : q ≤ h) (hpq : t + q ≤ C.length)
    (hQC : B.drop (B.length - q) = C.drop (C.length - q))
    (hM : Fr (seg C t (C.length - q)))
    (hq't : t + q' ≤ C.length) (hQ'B : B.drop (B.length - q') = C.drop (C.length - q'))
    (hF : q' < b → Fr (seg B (B.length - b) (B.length - q')))
    (hE : Fr (seg B (B.length - b) (B.length - h)))
    (hx : 1 ≤ h → Fr (seg B (B.length - b) (B.length - (h - 1)))) :
    ∃ s, q ≤ s ∧ s ≤ h ∧ t + s ≤ C.length ∧ B.drop (B.length - s) = C.drop (C.length - s) ∧
      Fr (seg B (B.length - b) (B.length - s)) ∧ Fr (seg C t (C.length - s)) ∧
      (s = h → q = h) := by
  have hFr' : ∀ u v : List α, Fr u.reverse → v <:+: u → Fr v.reverse :=
    fun u v hu hv => hFr _ _ hu (List.reverse_infix.mpr hv)
  have tr : ∀ (L : List α) (i j : ℕ), i ≤ j → j ≤ L.length →
      (Fr (seg L (L.length - j) (L.length - i)) ↔ Fr (seg L.reverse i j).reverse) := by
    intro L i j hij hj
    rw [seg_reverse L hij hj, List.reverse_reverse]
  have tk : ∀ (L₁ L₂ : List α) (s : ℕ), L₁.drop (L₁.length - s) = L₂.drop (L₂.length - s) →
      L₁.reverse.take s = L₂.reverse.take s := by
    intro L₁ L₂ s hs
    rw [take_reverse', take_reverse', hs]
  have tk' : ∀ (L₁ L₂ : List α) (s : ℕ), L₁.reverse.take s = L₂.reverse.take s →
      L₁.drop (L₁.length - s) = L₂.drop (L₂.length - s) := by
    intro L₁ L₂ s hs
    rw [take_reverse', take_reverse'] at hs
    exact List.reverse_injective hs
  have hCq : C.length - (C.length - t) = t := by omega
  obtain ⟨s, h1, h2, h3, h4, h5, h6, h7⟩ := left_fold (fun u => Fr u.reverse) hFr'
    B.reverse C.reverse h b q q' t hhb hp (by rw [List.length_reverse]; omega)
    (tk B C q hQC)
    (by rw [List.length_reverse]
        have := (tr C q (C.length - t) (by omega) (by omega)).mp
        rw [hCq] at this
        exact this hM)
    (by rw [List.length_reverse]; omega) (tk B C q' hQ'B)
    (fun hq => (tr B q' b hq.le hbB).mp (hF hq)) ((tr B h b hhb hbB).mp hE)
    (fun e => (tr B (h - 1) b (by omega) hbB).mp (hx e))
  rw [List.length_reverse] at h3
  refine ⟨s, h1, h2, by omega, tk' B C s h4, (tr B s b (by omega) hbB).mpr h5, ?_, h7⟩
  rw [List.length_reverse] at h6
  have := (tr C s (C.length - t) (by omega) (by omega)).mpr h6
  rw [hCq] at this
  exact this

theorem invRev_singleton (g : Fin m × Bool) : FreeGroup.invRev [g] = [(g.1, !g.2)] := by
  simp [FreeGroup.invRev]

theorem invRev_suffix_of_prefix {L₁ L₂ : Wd m} (h : L₁ <+: L₂) :
    FreeGroup.invRev L₁ <:+ FreeGroup.invRev L₂ := by
  obtain ⟨t, ht⟩ := h
  exact ⟨FreeGroup.invRev t, by rw [← ht, FreeGroup.invRev_append]⟩

theorem cancel_bound {A B U V X G : Wd m} (hA : A = U ++ X)
    (hB : B = FreeGroup.invRev X ++ V) (hr : FreeGroup.IsReduced (U ++ V))
    (hGA : G <:+ A) (hGB : G <:+ FreeGroup.invRev B) : G.length ≤ X.length := by
  by_contra hlt0
  have hlt : X.length < G.length := by omega
  have hBi : FreeGroup.invRev B = FreeGroup.invRev V ++ X := by
    rw [hB, FreeGroup.invRev_append, FreeGroup.invRev_invRev]
  rw [hA] at hGA
  rw [hBi] at hGB
  have hXG : X <:+ G := List.suffix_of_suffix_length_le (List.suffix_append _ _) hGA hlt.le
  obtain ⟨W, hW⟩ := hXG
  obtain ⟨s, hs⟩ := hGA
  obtain ⟨s', hs'⟩ := hGB
  rw [← hW, ← List.append_assoc] at hs hs'
  have hU : s ++ W = U := List.append_cancel_right hs
  have hV : s' ++ W = FreeGroup.invRev V := List.append_cancel_right hs'
  have hWl : W.length = G.length - X.length := by
    have := congrArg List.length hW
    simp only [List.length_append] at this
    omega
  rcases List.eq_nil_or_concat W with hW0 | ⟨W', g, hWg⟩
  · rw [hW0] at hWl
    simp only [List.length_nil] at hWl
    omega
  · rw [List.concat_eq_append] at hWg
    have hV' : V = (g.1, !g.2) :: FreeGroup.invRev (s' ++ W') := by
      have e := congrArg FreeGroup.invRev hV
      rw [FreeGroup.invRev_invRev, hWg, ← List.append_assoc, FreeGroup.invRev_append,
        invRev_singleton] at e
      rw [← e]
      rfl
    rw [← hU, hWg, hV'] at hr
    have hinf : [g, (g.1, !g.2)] <:+: s ++ (W' ++ [g]) ++
        (g.1, !g.2) :: FreeGroup.invRev (s' ++ W') :=
      ⟨s ++ W', FreeGroup.invRev (s' ++ W'), by simp⟩
    have h2 := FreeGroup.IsReduced.infix hr hinf
    rw [FreeGroup.isReduced_cons_cons] at h2
    have h3 := h2.1 rfl
    cases hg : g.2 <;> simp [hg] at h3

theorem tri_rel {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (a d1 x d2 b d3 : G)
    (h : (a * d1 * x * (x⁻¹ * d2 * b))⁻¹ * (a * d3 * b) ∈ N) : d1 * d2 * d3⁻¹ ∈ N := by
  have e : d1 * d2 * d3⁻¹ =
      (d3 * b) * ((a * d1 * x * (x⁻¹ * d2 * b))⁻¹ * (a * d3 * b))⁻¹ * (d3 * b)⁻¹ := by
    group
  rw [e]
  exact Subgroup.Normal.conj_mem inferInstance _ (inv_mem h) _

theorem grp_right {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (a b c : G)
    (h : (a * b)⁻¹ * c ∈ N) : (c * b⁻¹)⁻¹ * a ∈ N := by
  have e : (c * b⁻¹)⁻¹ * a = b * ((a * b)⁻¹ * c)⁻¹ * b⁻¹ := by group
  rw [e]
  exact Subgroup.Normal.conj_mem inferInstance _ (inv_mem h) _

theorem grp_left {G : Type*} [Group G] (N : Subgroup G) (a b c : G)
    (h : (a * b)⁻¹ * c ∈ N) : (a⁻¹ * c)⁻¹ * b ∈ N := by
  have e : (a⁻¹ * c)⁻¹ * b = ((a * b)⁻¹ * c)⁻¹ := by group
  rw [e]
  exact inv_mem h

instance relN_normal (R : ℕ → Set (Wd m)) (i : ℕ) : (relN R i).Normal := by
  unfold relN
  infer_instance

theorem seg_eq {α : Type*} {L P M Q : List α} (h : L = P ++ M ++ Q) {i j : ℕ}
    (hi : i = P.length) (hj : j = P.length + M.length) : seg L i j = M := by
  have e : j = (P ++ M ++ Q).length - Q.length := by simp; omega
  rw [h, hi, e, seg_mid]

theorem length_seg {α : Type*} (L : List α) {i j : ℕ} (hj : j ≤ L.length) :
    (seg L i j).length = j - i := by
  simp [seg]
  omega

theorem take_seg {α : Type*} (L : List α) {t a : ℕ} (h : t ≤ a) :
    L.take t ++ seg L t a = L.take a := by
  unfold seg
  have e : L.take t = (L.take a).take t := by rw [List.take_take, Nat.min_eq_left h]
  rw [e, List.take_append_drop]

theorem seg_drop {α : Type*} (L : List α) {i j : ℕ} (h : i ≤ j) :
    seg L i j ++ L.drop j = L.drop i := by
  unfold seg
  rw [List.drop_take]
  have e : L.drop j = (L.drop i).drop (j - i) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [e, List.take_append_drop]

theorem pre_take {α : Type*} {L₁ L₂ : List α} (h : L₁ <+: L₂) : L₂.take L₁.length = L₁ :=
  (List.prefix_iff_eq_take.mp h).symm

theorem suf_drop {α : Type*} {L₁ L₂ : List α} (h : L₁ <:+ L₂) :
    L₂.drop (L₂.length - L₁.length) = L₁ :=
  (List.suffix_iff_eq_drop.mp h).symm

theorem pow_succ_eq {α : Type*} (V : List α) (k : ℕ) :
    (List.replicate (k + 1) V).flatten = V ++ (List.replicate k V).flatten := by
  simp [List.replicate_succ]

theorem pow_succ_eq' {α : Type*} (V : List α) (k : ℕ) :
    (List.replicate (k + 1) V).flatten = (List.replicate k V).flatten ++ V := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ_eq, ih, ← List.append_assoc, ← pow_succ_eq, ih]

theorem infix_cons_pow {α : Type*} {x : α} {E V : List α} {k : ℕ} (hV : V ≠ [])
    (h : (List.replicate (k + 1) V).flatten <:+: x :: E) :
    (List.replicate k V).flatten <:+: E := by
  rcases List.infix_cons_iff.mp h with h1 | h1
  · obtain ⟨t, ht⟩ := h1
    obtain ⟨c, v, rfl⟩ := List.exists_cons_of_ne_nil hV
    rw [pow_succ_eq] at ht
    simp only [List.cons_append, List.cons.injEq] at ht
    exact ⟨v, t, by rw [← ht.2, List.append_assoc]⟩
  · exact (List.suffix_append _ _).isInfix.trans (by rw [← pow_succ_eq]; exact h1)

theorem reverse_pow {α : Type*} (V : List α) (k : ℕ) :
    ((List.replicate k V).flatten).reverse = (List.replicate k V.reverse).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ_eq, List.reverse_append, ih, pow_succ_eq']

theorem infix_snoc_pow {α : Type*} {x : α} {E V : List α} {k : ℕ} (hV : V ≠ [])
    (h : (List.replicate (k + 1) V).flatten <:+: E ++ [x]) :
    (List.replicate k V).flatten <:+: E := by
  have h1 : (List.replicate (k + 1) V.reverse).flatten <:+: x :: E.reverse := by
    rw [← reverse_pow]
    have := List.reverse_infix.mpr h
    simpa using this
  have h2 := infix_cons_pow (by simpa using hV) h1
  rw [← reverse_pow] at h2
  exact List.reverse_infix.mp h2

theorem pow_inj {α : Type*} {a b : List α} {n : ℕ} (hn : 1 ≤ n)
    (h : (List.replicate n a).flatten = (List.replicate n b).flatten) : a = b := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have la := congrArg List.length h
  simp only [length_flatten_replicate] at la
  have hl : a.length = b.length := Nat.eq_of_mul_eq_mul_left (by omega) la
  rw [pow_succ_eq, pow_succ_eq] at h
  exact List.append_inj_left h hl

section Tower

variable {n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m)

abbrev Fr : Wd m → Prop := FreeMod n (setData T D).Rel τ (k + 1)

theorem fr_infix {u v : Wd m} (hu : Fr T D u) (h : v <:+: u) : Fr T D v :=
  ⟨FreeGroup.IsReduced.infix hu.1 h, fun a ha hn hs => hu.2 a ha hn (hs.trans h)⟩

theorem fr_of_lower {E : Wd m} (h : FreeMod n T.Rel τ k E) : Fr T D E :=
  ⟨h.1, fun a ha hn => h.2 a ha (fun j h1 h2 => by
    have := hn j h1 (by omega)
    rwa [setData_rel_of_le T D h2] at this)⟩

def Prop719With (Qm : Wd m → Prop) : Prop :=
  ∀ (A B A'' E B'' : Wd m), A ∈ D.Can → B ∈ D.Can → A'' <+: A → B'' <:+ B →
    FreeMod n T.Rel τ k E → A'' ++ E ++ B'' ∈ T.Can k →
    ∃ P M Q : Wd m, P <+: A'' ∧ Q <:+ B'' ∧ D.can (A'' ++ E ++ B'') = P ++ M ++ Q ∧
      Qm M ∧ (P = A'' → Q = B'' → D.can (A'' ++ E ++ B'') = A'' ++ E ++ B'')

def Prop719 : Prop := Prop719With T D (Fr T D)

def ExtraLetter : Prop :=
  ∀ A B : Wd m, A ∈ D.Can → B ∈ D.Can →
    (∀ (y : Wd m) (x : Fin m × Bool), (T.dec k A B).A' = y ++ [x] →
      Fr T D (x :: (T.dec k A B).D₁)) ∧
    (∀ (x : Fin m × Bool) (y : Wd m), (T.dec k A B).B' = x :: y →
      Fr T D ((T.dec k A B).D₂ ++ [x]))

theorem can_mem_D (hext : ∀ A, D.can A = D.can (T.can k A)) (h1 : D.Can = D.can '' T.Can k)
    (W : Wd m) : D.can W ∈ D.Can := by
  rw [hext, h1]
  exact ⟨_, T.toTower.can_mem k le_rfl W, rfl⟩

def CyclFree (M : Wd m) : Prop :=
  ∀ V : Wd m, Primitive V → V ∈ T.toTower.Cycl k →
    (∀ j, 1 ≤ j → j ≤ k + 1 → (List.replicate n V).flatten ∉ (setData T D).Rel j) →
    ¬ (List.replicate τ V).flatten <:+: M

theorem sq_infix_pow {α : Type*} (V : List α) {τ : ℕ} (hτ : 2 ≤ τ) :
    V ++ V <:+: (List.replicate τ V).flatten := by
  obtain ⟨j, rfl⟩ : ∃ j, τ = j + 2 := ⟨τ - 2, by omega⟩
  rw [pow_succ_eq', pow_succ_eq', List.append_assoc]
  exact (List.suffix_append _ _).isInfix

theorem mem_cycl_of_pow (hτ : 2 ≤ τ) (hn : 1 ≤ n) {W V : Wd m} (hW : W ∈ T.Can k)
    (hVp : Primitive V)
    (hVrel : ∀ j, 1 ≤ j → j ≤ k → (List.replicate n V).flatten ∉ T.Rel j)
    (hVW : (List.replicate τ V).flatten <:+: W) : V ∈ T.toTower.Cycl k := by
  have hWr := T.toTower.mem_can_isReduced le_rfl hW
  have hcyc : CycRed V := FreeGroup.IsReduced.infix hWr ((sq_infix_pow V hτ).trans hVW)
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0
    exact hcyc
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    refine ⟨hcyc, ⟨W, hW, hVW⟩, V, 1, le_rfl, hVp, by simp, fun j hj => ?_⟩
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · rw [hj0, T.ih3_zero]
      intro hmem
      have hl := congrArg List.length (Set.mem_singleton_iff.mp hmem)
      simp only [length_flatten_replicate, List.length_nil] at hl
      have := hVp.length_pos
      have : 1 * V.length ≤ n * V.length := Nat.mul_le_mul_right _ hn
      omega
    · exact hVrel j hj0 hj

theorem fr_of_cyclFree (hτ : 2 ≤ τ) (hn : 1 ≤ n) {W M : Wd m} (hW : W ∈ T.Can k)
    (hMW : M <:+: W) (hM : CyclFree T D M) : Fr T D M :=
  ⟨(T.toTower.mem_can_isReduced le_rfl hW).infix hMW, fun V hVp hVrel hV =>
    hM V hVp (mem_cycl_of_pow T hτ hn hW hVp (fun j h1 h2 => by
      have := hVrel j h1 (by omega)
      rwa [setData_rel_of_le T D h2] at this) (hV.trans hMW)) hVrel hV⟩

def Good (A B : Wd m) (d : Dec10 m) : Prop :=
  d.Holds n τ 0 (setData T D).Rel D.can (k + 1) A B ∧ d.Refines (T.dec k A B)

end Tower

section Extra

variable {n τ i : ℕ} (T : TowerFull m n τ 0 ((i + 2 : ℕ) : ℕ∞)) (D : RankData m)

theorem extra_core (hn : 1 ≤ n) (hτ : 3 ≤ τ) (hspec : (setData T D).toTower.RelSpecAt (i + 3))
    {E W V : Wd m} (hW : W ∈ T.Can (i + 2)) (hE : FreeMod n T.Rel τ (i + 2) E)
    (hVp : Primitive V)
    (hVrel : ∀ j, 1 ≤ j → j ≤ i + 3 → (List.replicate n V).flatten ∉ (setData T D).Rel j)
    (hVW : (List.replicate τ V).flatten <:+: W)
    (hVE : (List.replicate (τ - 1) V).flatten <:+: E) : False := by
  have hV0 := hVp.length_pos
  have hVV : V ++ V <:+: (List.replicate (τ - 1) V).flatten := by
    obtain ⟨j, hj⟩ : ∃ j, τ - 1 = j + 2 := ⟨τ - 3, by omega⟩
    rw [hj, pow_succ_eq', pow_succ_eq', List.append_assoc]
    exact (List.suffix_append _ _).isInfix
  have hcyc : CycRed V := FreeGroup.IsReduced.infix hE.1 (hVV.trans hVE)
  have hmem : V ∈ (setData T D).toTower.Cycl (i + 2) := by
    refine ⟨hcyc, ⟨W, ?_, hVW⟩, V, 1, le_rfl, hVp, by simp, fun j hj => ?_⟩
    · show W ∈ (setData T D).Can (i + 2)
      rw [setData_Can_of_le T D le_rfl]
      exact hW
    · rcases Nat.eq_zero_or_pos j with h0 | h0
      · rw [h0, setData_rel_of_le T D (Nat.zero_le _), T.ih3_zero]
        intro hmem
        have hl := congrArg List.length (Set.mem_singleton_iff.mp hmem)
        simp only [length_flatten_replicate, List.length_nil] at hl
        have : 1 * V.length ≤ n * V.length := Nat.mul_le_mul_right _ hn
        omega
      · exact hVrel j h0 (by omega)
  rcases (setData T D).lemma_4_7 i hspec le_rfl hn (by omega) hmem hVp with
    ⟨j, hj1, hj2, hj⟩ | ⟨a, ha, ⟨j', hj'⟩⟩
  · exact hVrel j hj1 hj2 hj
  · have h3 := (setData T D).ih3At_of_relSpec hspec
      (by rw [show i + 3 - 1 = i + 2 by omega]) hn (by omega)
    obtain ⟨a₀, ha₀p, -, ha₀⟩ := h3.1 _ ha
    have hae : a = a₀ := pow_inj hn ha₀
    refine hE.2 a (hae ▸ ha₀p) (fun j h1 h2 hj => ?_)
      (hj'.trans ((S41.rotate_infix_double V j').trans (hVV.trans hVE)))
    have hd := h3.2.2.2 j (by omega)
    rw [setData_rel_of_le T D h2] at hd
    exact Set.disjoint_left.mp hd hj ha

theorem extraLetter_of_relSpec (hn : 1 ≤ n) (hτ : 3 ≤ τ)
    (hspec : (setData T D).toTower.RelSpecAt (i + 3)) (h2 : D.Can ⊆ T.Can (i + 2)) :
    ExtraLetter T D := by
  intro A B hA hB
  obtain ⟨⟨f1, f2, -, -⟩, eA, eB, -, -⟩ := T.ih10 (i + 2) le_rfl A B (h2 hA) (h2 hB)
  have hAr := T.toTower.mem_can_isReduced le_rfl (h2 hA)
  have hBr := T.toTower.mem_can_isReduced le_rfl (h2 hB)
  generalize T.dec (i + 2) A B = e at *
  constructor
  · intro y x hyx
    have hsub : x :: e.D₁ <:+: A := ⟨y, e.X, by rw [eA, hyx]; simp⟩
    refine ⟨FreeGroup.IsReduced.infix hAr hsub, fun V hVp hVrel hV => ?_⟩
    have hV0 : V ≠ [] := fun h => by have := hVp.length_pos; simp [h] at this
    obtain ⟨j, hj⟩ : ∃ j, τ = j + 1 := ⟨τ - 1, by omega⟩
    have hVE : (List.replicate (τ - 1) V).flatten <:+: e.D₁ := by
      rw [hj] at hV
      rw [show τ - 1 = j by omega]
      exact infix_cons_pow hV0 hV
    exact extra_core T D hn hτ hspec (h2 hA) f1 hVp hVrel (hV.trans hsub) hVE
  · intro x y hxy
    have hsub : e.D₂ ++ [x] <:+: B :=
      ⟨FreeGroup.invRev e.X, y, by rw [eB, hxy]; simp⟩
    refine ⟨FreeGroup.IsReduced.infix hBr hsub, fun V hVp hVrel hV => ?_⟩
    have hV0 : V ≠ [] := fun h => by have := hVp.length_pos; simp [h] at this
    obtain ⟨j, hj⟩ : ∃ j, τ = j + 1 := ⟨τ - 1, by omega⟩
    have hVE : (List.replicate (τ - 1) V).flatten <:+: e.D₂ := by
      rw [hj] at hV
      rw [show τ - 1 = j by omega]
      exact infix_snoc_pow hV0 hV
    exact extra_core T D hn hτ hspec (h2 hB) f2 hVp hVrel (hV.trans hsub) hVE

end Extra

end S71d

end BurnsideOdd
