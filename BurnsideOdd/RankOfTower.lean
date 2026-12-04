import BurnsideOdd.Tower
import BurnsideOdd.InverseTurn

namespace BurnsideOdd

namespace TowerGlue

variable {α : Type*}

theorem flatten_replicate_inj {a b : List α} {n : ℕ} (hn : 1 ≤ n)
    (h : (List.replicate n a).flatten = (List.replicate n b).flatten) : a = b := by
  have hl := congrArg List.length h
  rw [length_flatten_replicate, length_flatten_replicate] at hl
  have hab : a.length = b.length := Nat.eq_of_mul_eq_mul_left (by omega) hl
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [hk, List.replicate_succ, List.flatten_cons, List.replicate_succ, List.flatten_cons] at h
  exact (List.append_inj h hab).1

theorem flatten_replicate_nil (n : ℕ) : (List.replicate n ([] : List α)).flatten = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, ih, List.nil_append]

theorem exists_rotate_pow (a : List α) (n k : ℕ) :
    ∃ j, (List.replicate n (a.rotate k)).flatten = ((List.replicate n a).flatten).rotate j := by
  rcases Nat.eq_zero_or_pos a.length with h0 | hpos
  · have ha : a = [] := List.eq_nil_of_length_eq_zero h0
    refine ⟨0, ?_⟩
    rw [ha, List.rotate_nil, flatten_replicate_nil, List.rotate_nil]
  · rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · refine ⟨0, ?_⟩
      rw [hn0]
      simp
    · obtain ⟨t, ht⟩ : ∃ t, t = a.take (k % a.length) := ⟨_, rfl⟩
      have hmod : k % a.length < a.length := Nat.mod_lt _ hpos
      have htl : t.length = k % a.length := by
        rw [ht, List.length_take]
        omega
      have hta : t <+: a := by
        rw [ht]
        exact List.take_prefix _ _
      obtain ⟨q, hq⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
      have hpa : a <+: (List.replicate n a).flatten := by
        rw [hq, List.replicate_succ, List.flatten_cons]
        exact List.prefix_append _ _
      have hpre : t <+: (List.replicate n a).flatten := hta.trans hpa
      have h := append_rotate_pow hpos hpre n
      obtain ⟨R, hR⟩ := hpre
      refine ⟨t.length, ?_⟩
      have e1 : a.rotate k = a.rotate t.length := by
        rw [htl, List.rotate_mod]
      rw [← hR, List.append_assoc] at h
      have h2 := List.append_cancel_left h
      rw [e1, h2, ← hR, List.rotate_append_length_eq]

def linv {m : ℕ} (p : Fin m × Bool) : Fin m × Bool := (p.1, !p.2)

theorem linv_linv {m : ℕ} (p : Fin m × Bool) : linv (linv p) = p := by
  obtain ⟨x, b⟩ := p
  simp [linv]

theorem linv_ne {m : ℕ} (p : Fin m × Bool) : linv p ≠ p := by
  obtain ⟨x, b⟩ := p
  intro h
  cases b <;> simp [linv] at h

theorem winv_linv {m : ℕ} (w : Wd m) : winv linv w = FreeGroup.invRev w := by
  have e : (linv : Fin m × Bool → Fin m × Bool) = fun g => (g.1, !g.2) := rfl
  unfold winv FreeGroup.invRev
  rw [e, List.map_reverse]

end TowerGlue

namespace Tower

variable {m n τ δ : ℕ} {R : ℕ∞}

noncomputable def ctxWith (T : Tower m n τ δ R) (r : ℕ) (S : ℕ)
    (Tri : Wd m → Wd m → Wd m → Prop) : RankCtx (Fin m × Bool) where
  inv := TowerGlue.linv
  n := n
  τ := τ
  S := S
  Root := {a | (List.replicate n a).flatten ∈ T.Rel r}
  Can := T.Can (r - 1)
  can := T.can (r - 1)
  Tri := Tri
  G := FreeGroup (Fin m) ⧸ T.N (r - 1)
  grp := inferInstance
  cls := fun w => QuotientGroup.mk (FreeGroup.mk w)

noncomputable def ctxS (T : Tower m n τ δ R) (r S : ℕ) : RankCtx (Fin m × Bool) :=
  T.ctxWith r S (T.Tri (r - 1))

noncomputable def ctx (T : Tower m n τ δ R) (r : ℕ) : RankCtx (Fin m × Bool) :=
  T.ctxS r (τ - 1)

theorem root_primitive (T : Tower m n τ δ R) {r : ℕ} (h3 : T.IH3At r) (hn : 1 ≤ n) {a : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel r) : Primitive a := by
  obtain ⟨b, hb, -, e⟩ := h3.1 _ ha
  rw [TowerGlue.flatten_replicate_inj hn e]
  exact hb

theorem root_not_mem (T : Tower m n τ δ R) {r j : ℕ} (h3 : T.IH3At r) (hj : j < r) {a : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel r) : (List.replicate n a).flatten ∉ T.Rel j :=
  fun hmem => Set.disjoint_left.mp (h3.2.2.2 j hj) hmem ha

theorem freeMod_no_root_pow (T : Tower m n τ δ R) (hn : 1 ≤ n) {r j : ℕ} (h3 : T.IH3At r)
    (hj : j < r) {D a : Wd m} (hD : FreeMod n T.Rel τ j D)
    (ha : (List.replicate n a).flatten ∈ T.Rel r) :
    ¬ (List.replicate τ a).flatten <:+: D := by
  apply hD.2 a (T.root_primitive h3 hn ha)
  intro i _ hij
  exact T.root_not_mem h3 (by omega) ha

theorem side_free_tau (T : Tower m n τ δ R) (hn : 1 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (h3 : T.IH3At r) {S : ℕ} (Tri : Wd m → Wd m → Wd m → Prop)
    (hfree : ∀ D₁ D₂ D₃, Tri D₁ D₂ D₃ → FreeMod n T.Rel τ (r - 1) D₁ ∧
      FreeMod n T.Rel τ (r - 1) D₂ ∧ FreeMod n T.Rel τ (r - 1) D₃) :
    ∀ D, (T.ctxWith r S Tri).Side D → ∀ a ∈ (T.ctxWith r S Tri).Root,
      ¬ ((List.replicate τ a).flatten <:+: D) := by
  rintro D ⟨D₁, D₂, D₃, h, hD⟩ a ha
  obtain ⟨f1, f2, f3⟩ := hfree D₁ D₂ D₃ h
  have hj : r - 1 < r := by omega
  rcases hD with e | e | e
  · rw [e]
    exact T.freeMod_no_root_pow hn h3 hj f1 ha
  · rw [e]
    exact T.freeMod_no_root_pow hn h3 hj f2 ha
  · rw [e]
    exact T.freeMod_no_root_pow hn h3 hj f3 ha

theorem side_free_tau_zero (T : Tower m n τ 0 R) (hn : 1 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (h3 : T.IH3At r) {S : ℕ} :
    ∀ D, (T.ctxS r S).Side D → ∀ a ∈ (T.ctxS r S).Root,
      ¬ ((List.replicate τ a).flatten <:+: D) :=
  T.side_free_tau hn r hr h3 _ (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)

theorem ctxWith_axioms (T : Tower m n τ δ R) (r : ℕ) (_hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (h3 : T.IH3At r)
    (S : ℕ) (Tri : Wd m → Wd m → Wd m → Prop)
    (htri : ∀ D₁ D₂ D₃, Tri D₁ D₂ D₃ →
      FreeGroup.mk D₁ * FreeGroup.mk D₂ * (FreeGroup.mk D₃)⁻¹ ∈ T.N (r - 1))
    (h46 : ∀ x ∈ (T.ctxWith r S Tri).Root, ∀ y ∈ (T.ctxWith r S Tri).Root,
      ¬ ((List.replicate (T.ctxWith r S Tri).τ x).flatten <:+: y))
    (hside : ∀ D, (T.ctxWith r S Tri).Side D → ∀ a ∈ (T.ctxWith r S Tri).Root,
      ¬ ((List.replicate (T.ctxWith r S Tri).S a).flatten <:+: D))
    (h425 : ∀ a ∈ (T.ctxWith r S Tri).Root, ∀ L u R v, L ++ u ++ R ∈ (T.ctxWith r S Tri).Can →
      (T.ctxWith r S Tri).MaxOcc L u R → (T.ctxWith r S Tri).IsCompl a u v →
      (T.ctxWith r S Tri).τ * a.length ≤ u.length →
      u.length + 2 * ((T.ctxWith r S Tri).τ * a.length) ≤ (T.ctxWith r S Tri).n * a.length →
      ∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', (T.ctxWith r S Tri).Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (h435l : ∀ a ∈ (T.ctxWith r S Tri).Root, ∀ L u R v, L ++ u ++ R ∈ (T.ctxWith r S Tri).Can →
      (T.ctxWith r S Tri).MaxOcc L u R → (T.ctxWith r S Tri).IsCompl a u v →
      (T.ctxWith r S Tri).τ * a.length ≤ u.length →
      u.length < (T.ctxWith r S Tri).n * a.length →
      ∀ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R',
        (T.ctxWith r S Tri).Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' →
      ∀ x N, x <:+ L' ++ D₃ →
        x <:+ (List.replicate N (winv (T.ctxWith r S Tri).inv a)).flatten ++ D₂ →
        x.length ≤ max D₂.length D₃.length)
    (h435r : ∀ a ∈ (T.ctxWith r S Tri).Root, ∀ L u R v, L ++ u ++ R ∈ (T.ctxWith r S Tri).Can →
      (T.ctxWith r S Tri).MaxOcc L u R → (T.ctxWith r S Tri).IsCompl a u v →
      (T.ctxWith r S Tri).τ * a.length ≤ u.length →
      u.length < (T.ctxWith r S Tri).n * a.length →
      ∀ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R',
        (T.ctxWith r S Tri).Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' →
      ∀ y N, y <+: E₃ ++ R' →
        y <+: E₁ ++ winv (T.ctxWith r S Tri).inv u ++
          (List.replicate N (winv (T.ctxWith r S Tri).inv a)).flatten →
        y.length ≤ max E₁.length E₃.length)
    (h11 : ∀ a ∈ (T.ctxWith r S Tri).Root, ∀ L₁ R₁ L₂ R₂ N, (T.ctxWith r S Tri).τ ≤ N →
      L₁ ++ (List.replicate (T.ctxWith r S Tri).τ a).flatten ++ R₁ ∈ (T.ctxWith r S Tri).Can →
      L₂ ++ (List.replicate (T.ctxWith r S Tri).τ a).flatten ++ R₂ ∈ (T.ctxWith r S Tri).Can →
      L₁ ++ (List.replicate N a).flatten ++ R₂ ∈ (T.ctxWith r S Tri).Can) :
    (T.ctxWith r S Tri).Axioms where
  inv_inv := fun x => TowerGlue.linv_linv x
  inv_ne := fun x => TowerGlue.linv_ne x
  root_primitive := by
    intro a ha
    exact T.root_primitive h3 hn ha
  root_rotate := by
    intro a ha k
    obtain ⟨j, hj⟩ := TowerGlue.exists_rotate_pow a n k
    show (List.replicate n (a.rotate k)).flatten ∈ T.Rel r
    rw [hj]
    exact h3.2.1 _ ha j
  root_inv := by
    intro a ha
    show (List.replicate n (winv TowerGlue.linv a)).flatten ∈ T.Rel r
    rw [← winv_pow, TowerGlue.winv_linv]
    exact h3.2.2.1 _ ha
  cor_4_6 := h46
  side_runs := hside
  lemma_4_25 := h425
  lemma_4_35_left := h435l
  lemma_4_35_right := h435r
  cls_nil := by
    show (QuotientGroup.mk (FreeGroup.mk []) : FreeGroup (Fin m) ⧸ T.N (r - 1)) = 1
    rw [← FreeGroup.one_eq_mk]
    rfl
  cls_append := by
    intro x y
    show (QuotientGroup.mk (FreeGroup.mk (x ++ y)) : FreeGroup (Fin m) ⧸ T.N (r - 1)) =
      QuotientGroup.mk (FreeGroup.mk x) * QuotientGroup.mk (FreeGroup.mk y)
    rw [← FreeGroup.mul_mk]
    rfl
  cls_inv := by
    intro x
    show (QuotientGroup.mk (FreeGroup.mk [TowerGlue.linv x]) :
        FreeGroup (Fin m) ⧸ T.N (r - 1)) = (QuotientGroup.mk (FreeGroup.mk [x]))⁻¹
    have e : FreeGroup.mk [TowerGlue.linv x] = (FreeGroup.mk [x])⁻¹ := by
      rw [FreeGroup.inv_mk]
      rfl
    rw [e]
    rfl
  can_cls := by
    intro A
    show (QuotientGroup.mk (FreeGroup.mk (T.can (r - 1) A)) :
        FreeGroup (Fin m) ⧸ T.N (r - 1)) = QuotientGroup.mk (FreeGroup.mk A)
    exact (QuotientGroup.eq.mpr (T.can_equiv hR A)).symm
  can_eq_of_cls := by
    intro A B h
    have h' : (QuotientGroup.mk (FreeGroup.mk A) : FreeGroup (Fin m) ⧸ T.N (r - 1)) =
        QuotientGroup.mk (FreeGroup.mk B) := h
    exact (T.ih8 (r - 1) hR A B).mp (QuotientGroup.eq.mp h')
  can_of_mem := fun A hA => T.ih6 (r - 1) hR A hA
  tri_cls := by
    intro D₁ D₂ D₃ h
    have h1 := (QuotientGroup.eq_one_iff (N := T.N (r - 1)) _).mpr (htri D₁ D₂ D₃ h)
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
    show (QuotientGroup.mk (FreeGroup.mk D₁) : FreeGroup (Fin m) ⧸ T.N (r - 1)) *
      QuotientGroup.mk (FreeGroup.mk D₂) = QuotientGroup.mk (FreeGroup.mk D₃)
    exact mul_inv_eq_one.mp h1
  can_mem := fun A => T.can_mem (r - 1) hR A
  ih_11 := h11

theorem ctx_axioms (T : Tower m n τ δ R) (r : ℕ) (S : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (h3 : T.IH3At r)
    (h46 : ∀ x ∈ (T.ctxS r S).Root, ∀ y ∈ (T.ctxS r S).Root,
      ¬ ((List.replicate (T.ctxS r S).τ x).flatten <:+: y))
    (hside : ∀ D, (T.ctxS r S).Side D → ∀ a ∈ (T.ctxS r S).Root,
      ¬ ((List.replicate (T.ctxS r S).S a).flatten <:+: D))
    (h425 : ∀ a ∈ (T.ctxS r S).Root, ∀ L u R v, L ++ u ++ R ∈ (T.ctxS r S).Can →
      (T.ctxS r S).MaxOcc L u R → (T.ctxS r S).IsCompl a u v →
      (T.ctxS r S).τ * a.length ≤ u.length →
      u.length + 2 * ((T.ctxS r S).τ * a.length) ≤ (T.ctxS r S).n * a.length →
      ∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', (T.ctxS r S).Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (h435l : ∀ a ∈ (T.ctxS r S).Root, ∀ L u R v, L ++ u ++ R ∈ (T.ctxS r S).Can →
      (T.ctxS r S).MaxOcc L u R → (T.ctxS r S).IsCompl a u v →
      (T.ctxS r S).τ * a.length ≤ u.length → u.length < (T.ctxS r S).n * a.length →
      ∀ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', (T.ctxS r S).Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' →
      ∀ x N, x <:+ L' ++ D₃ →
        x <:+ (List.replicate N (winv (T.ctxS r S).inv a)).flatten ++ D₂ →
        x.length ≤ max D₂.length D₃.length)
    (h435r : ∀ a ∈ (T.ctxS r S).Root, ∀ L u R v, L ++ u ++ R ∈ (T.ctxS r S).Can →
      (T.ctxS r S).MaxOcc L u R → (T.ctxS r S).IsCompl a u v →
      (T.ctxS r S).τ * a.length ≤ u.length → u.length < (T.ctxS r S).n * a.length →
      ∀ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', (T.ctxS r S).Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' →
      ∀ y N, y <+: E₃ ++ R' →
        y <+: E₁ ++ winv (T.ctxS r S).inv u ++
          (List.replicate N (winv (T.ctxS r S).inv a)).flatten →
        y.length ≤ max E₁.length E₃.length)
    (h11 : ∀ a ∈ (T.ctxS r S).Root, ∀ L₁ R₁ L₂ R₂ N, (T.ctxS r S).τ ≤ N →
      L₁ ++ (List.replicate (T.ctxS r S).τ a).flatten ++ R₁ ∈ (T.ctxS r S).Can →
      L₂ ++ (List.replicate (T.ctxS r S).τ a).flatten ++ R₂ ∈ (T.ctxS r S).Can →
      L₁ ++ (List.replicate N a).flatten ++ R₂ ∈ (T.ctxS r S).Can) :
    (T.ctxS r S).Axioms :=
  T.ctxWith_axioms r hr hR hn h3 S (T.Tri (r - 1)) (fun _ _ _ h => h.2.2.2)
    h46 hside h425 h435l h435r h11

end Tower

end BurnsideOdd
