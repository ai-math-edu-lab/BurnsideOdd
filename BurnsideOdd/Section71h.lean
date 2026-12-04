import BurnsideOdd.Section71g
import BurnsideOdd.RankR
import BurnsideOdd.StableD

namespace BurnsideOdd

namespace S71c

open S71 S71b

section R78Tower

open RankR Ind

variable {m n τ k : ℕ}

theorem r78_ctxR (T : TowerFull m n τ 0 (k : ℕ∞)) (hk : 2 ≤ k) (hC : (ctxR T).Axioms)
    (hn : 1 ≤ n) (hτ : 2 ≤ τ) {X : Wd m} (hX : X ∈ T.toTower.Cycl k) (hp : Primitive X)
    (hlow : ∀ j, 1 ≤ j → j ≤ k → (List.replicate n X).flatten ∉ T.Rel j)
    (htop : (List.replicate n X).flatten ∉ relDef T) : R78 (ctxR T) X := by
  set T' := setData T (D0 T) with hT'
  have hspec : T'.toTower.RelSpecAt (k - 2 + 3) := by
    rw [show k - 2 + 3 = k + 1 by omega]
    exact relSpec_of T (D0 T) rfl
  have hR : (((k - 2 + 2 : ℕ)) : ℕ∞) ≤ (k : ℕ∞) := by
    rw [show k - 2 + 2 = k by omega]
  have hcyc : T'.toTower.Cycl (k - 2 + 2) = T.toTower.Cycl k := by
    rw [show k - 2 + 2 = k by omega]
    exact (setData_extends T (D0 T)).cycl_eq (Nat.lt_succ_self k)
  have hX' : X ∈ T'.toTower.Cycl (k - 2 + 2) := by rw [hcyc]; exact hX
  rcases T'.lemma_4_7 (k - 2) hspec hR hn hτ hX' hp with ⟨j, hj1, hj2, hj⟩ | ⟨a, ha, hcc⟩
  · exfalso
    rcases Nat.lt_or_ge j (k + 1) with hlt | hge
    · rw [setData_rel_of_le T (D0 T) (by omega)] at hj
      exact hlow j hj1 (by omega) hj
    · rw [show j = k + 1 by omega, setData_rel_succ] at hj
      exact htop hj
  · rw [show k - 2 + 3 = k + 1 by omega] at ha
    have haR : a ∈ (ctxR T).Root := ha
    obtain ⟨kk, hkk⟩ := hcc
    obtain ⟨j, k', mm, a₀, a₁, X₁, hrot, ha₁, hmm, hX₁, hmax⟩ :=
      remark_7_8 (hC.root_primitive a haR) (by omega) hkk
    exact ⟨a₀, a₁, X₁, k', mm, by rw [← hrot]; exact hC.root_rotate a haR j, ha₁, hmm, hX₁, hmax⟩

end R78Tower

section NoIsoH

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {A : List α}

theorem h71_succ_pt (hC : C.Axioms) (H : C.WordHyp θ A) {seq : List ℕ}
    (hsub : seq <:+: (TState.ofWord C θ A).labels) {j : ℕ} (hj : j + 1 < seq.length) :
    succOf (pt seq j) (TState.ofWord C θ A).labels = some (pt seq (j + 1)) := by
  obtain ⟨d, hd⟩ := getElem?_of_infix hsub
  have h1 := hd j (pt seq j) (get_pt (by omega))
  have h2 := hd (j + 1) (pt seq (j + 1)) (get_pt hj)
  rw [← Nat.add_assoc] at h2
  exact succOf_of_getElem? _ (d + j) (TState.ofWord_nodup hC H) h1 h2

theorem h71_strongIso_ne_nil (hC : C.Axioms) (hτ : 1 ≤ C.τ) : ¬ C.StrongIsoIn [] := by
  rintro ⟨a, ha, b, -, d, -, M₁, M₂, h⟩
  have h1 := h.length_le
  simp only [List.length_append, length_flatten_replicate, List.length_nil] at h1
  have := (hC.root_primitive a ha).length_pos
  have : 1 * a.length ≤ C.τ * a.length := Nat.mul_le_mul_right _ hτ
  omega

theorem h71_sep_of_strongIso (hSτ : C.S ≤ C.τ) {G : List α} (h : C.StrongIsoIn G) : C.Sep G := by
  obtain ⟨a, ha, b, -, d, -, M₁, M₂, h⟩ := h
  refine ⟨(List.replicate C.τ a).flatten, a, ha, ⟨C.τ, List.infix_refl _⟩, ?_, ?_⟩
  · refine List.IsInfix.trans ?_ h
    exact ⟨[], M₁ ++ (List.replicate C.τ b).flatten ++ M₂ ++ (List.replicate C.τ d).flatten,
      by simp [List.append_assoc]⟩
  · rw [length_flatten_replicate]
    exact Nat.mul_le_mul_right _ hSτ

theorem h71_gap_split (hC : C.Axioms) (H : C.WordHyp θ A) {a f : ℕ}
    {Pa xa ka ya Sa ba Pf xf kf yf Sf bf : List α}
    (hoa : (TState.ofWord C θ A).Occ C a Pa xa ka ya Sa ba)
    (hof : (TState.ofWord C θ A).Occ C f Pf xf kf yf Sf bf)
    (hle : a + (xa ++ ka ++ ya).length ≤ f) :
    Sa = win A (a + (xa ++ ka ++ ya).length) (f - (a + (xa ++ ka ++ ya).length)) ++
      ((xf ++ kf ++ yf) ++ Sf) := by
  obtain ⟨hPa, hla⟩ := TState.ofWord_occ hC H hoa
  obtain ⟨hPf, hlf⟩ := TState.ofWord_occ hC H hof
  have hA := hla.1
  have hAf := hlf.1
  have hd1 : A.drop (Pa ++ (xa ++ ka ++ ya)).length = Sa := by
    rw [hA]
    exact List.drop_left
  have hd2 : A.drop Pf.length = (xf ++ kf ++ yf) ++ Sf := by
    rw [hAf, List.append_assoc]
    exact List.drop_left
  rw [List.length_append, hPa] at hd1
  rw [hPf] at hd2
  have h3 : ∀ e : ℕ, e ≤ f → win A e (f - e) ++ A.drop f = A.drop e := by
    intro e hef
    unfold win
    conv_rhs => rw [← List.take_append_drop (f - e) (A.drop e)]
    congr 1
    rw [List.drop_drop]
    congr 1
    omega
  rw [← hd1, ← hd2, h3 _ hle]

theorem h71_inert_kept (hC : C.Axioms) (H : C.WordHyp θ A) (hSτ : C.S ≤ C.τ) {a f : ℕ}
    (haf : succOf a (TState.ofWord C θ A).labels = some f) {u : List α} (ho : OccAt C θ A a u)
    (hiso : C.StrongIsoIn (win A (a + u.length) (f - (a + u.length)))) :
    (∀ (γ : List ℕ) (z z' : List α) (B B' : ℕ), γ.Nodup → a ∉ γ →
      (TState.ofWord C θ A).Side C γ a z B →
      (TState.ofWord C θ A).Side C (toggle f γ) a z' B' → z.length = z'.length) ∧
    (∀ (γ : List ℕ) (z z' : List α) (B B' : ℕ), γ.Nodup → f ∉ γ →
      (TState.ofWord C θ A).Side C γ f z B →
      (TState.ofWord C θ A).Side C (toggle a γ) f z' B' → z.length = z'.length) := by
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  obtain ⟨P, x, k, y, S, b, hu, hoa, -⟩ := ho.state hC H
  obtain ⟨Pf, xf, kf, yf, Sf, bf, hof⟩ := TState.occ_exists hs (succOf_mem _ haf)
  have hle : a + u.length ≤ f := by
    by_contra hc
    rw [show f - (a + u.length) = 0 by omega] at hiso
    unfold win at hiso
    rw [List.take_zero] at hiso
    exact h71_strongIso_ne_nil hC (le_trans H.S_pos hSτ) hiso
  rw [hu] at hle hiso
  have hS := h71_gap_split hC H hoa hof hle
  exact TState.sep_inert_kept hC H.S_pos H.S_le H.τ_le hs hnd haf hoa hof
    (h71_sep_of_strongIso hSτ hiso) hS

def HatIsoInert (C : RankCtx α) (θ : ℕ) (A : List α) : Prop :=
  ∀ (a f : ℕ) (u : List α), succOf a (TState.ofWord C θ A).labels = some f → OccAt C θ A a u →
    C.StrongIsoIn (win A (a + u.length) (f - (a + u.length))) →
    ∀ γ : List ℕ, γ.Nodup → (∀ c ∈ γ, c ∈ (TState.ofWord C θ A).labels) →
      (a ∈ γ → ∀ (z z' : List α) (B B' : ℕ), (TState.ofWord C θ A).Side C γ a z B →
        (TState.ofWord C θ A).Side C (toggle f γ) a z' B' → z.length = z'.length) ∧
      (f ∈ γ → ∀ (z z' : List α) (B B' : ℕ), (TState.ofWord C θ A).Side C γ f z B →
        (TState.ofWord C θ A).Side C (toggle a γ) f z' B' → z.length = z'.length)

theorem h71_inert (hC : C.Axioms) (H : C.WordHyp θ A) (hSτ : C.S ≤ C.τ)
    (hhat : HatIsoInert C θ A) {a f : ℕ}
    (haf : succOf a (TState.ofWord C θ A).labels = some f) {u : List α} (ho : OccAt C θ A a u)
    (hiso : C.StrongIsoIn (win A (a + u.length) (f - (a + u.length))))
    {γ : List ℕ} (hγ : γ.Nodup) (hγl : ∀ c ∈ γ, c ∈ (TState.ofWord C θ A).labels) :
    (∀ (z z' : List α) (B B' : ℕ), (TState.ofWord C θ A).Side C γ a z B →
      (TState.ofWord C θ A).Side C (toggle f γ) a z' B' → z.length = z'.length) ∧
    (∀ (z z' : List α) (B B' : ℕ), (TState.ofWord C θ A).Side C γ f z B →
      (TState.ofWord C θ A).Side C (toggle a γ) f z' B' → z.length = z'.length) := by
  obtain ⟨k1, k2⟩ := h71_inert_kept hC H hSτ haf ho hiso
  obtain ⟨t1, t2⟩ := hhat a f u haf ho hiso γ hγ hγl
  refine ⟨fun z z' B B' h h' => ?_, fun z z' B B' h h' => ?_⟩
  · by_cases haγ : a ∈ γ
    · exact t1 haγ z z' B B' h h'
    · exact k1 γ z z' B B' hγ haγ h h'
  · by_cases hfγ : f ∈ γ
    · exact t2 hfγ z z' B B' h h'
    · exact k2 γ z z' B B' hγ hfγ h h'

theorem h71_side_eq (hC : C.Axioms) (H : C.WordHyp θ A) {t u : ℕ}
    (ht : t ∈ (TState.ofWord C θ A).labels) (hu : u ∈ (TState.ofWord C θ A).labels)
    (hut : u ≠ t) {ρ : List ℕ} (hρ : ρ.Nodup) (hρl : ∀ c ∈ ρ, c ∈ (TState.ofWord C θ A).labels)
    {z z' : List α} {B B' : ℕ} (h : (TState.ofWord C θ A).Side C ρ t z B)
    (h' : (TState.ofWord C θ A).Side C (toggle u ρ) t z' B') (hl : z.length = z'.length) :
    z = z' := by
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hBd := TState.ofWord_bounded hC H
  have hρ' := toggle_nodup (j := u) hρ
  have hρl' : ∀ c ∈ toggle u ρ, c ∈ (TState.ofWord C θ A).labels := by
    intro c hc
    rcases mem_of_mem_toggle hc with e | e
    · rw [e]; exact hu
    · exact hρl c e
  by_cases huρ : u ∈ ρ
  · have hu' : u ∉ toggle u ρ := fun hm => (mem_toggle_self hρ).mp hm huρ
    exact (TState.side_eq_of_len hC H.S_pos H.S_le H.τ_le hs hnd hBd ht hut hρ' hρ hρl' hρl
      (fun c hc => mem_toggle_of_ne hc) hu' huρ h' h hl.symm).symm
  · have hu' : u ∈ toggle u ρ := (mem_toggle_self hρ).mpr huρ
    exact TState.side_eq_of_len hC H.S_pos H.S_le H.τ_le hs hnd hBd ht hut hρ hρ' hρl hρl'
      (fun c hc => (mem_toggle_of_ne hc).symm) huρ hu' h h' hl

theorem noIso_of_cand (hC : C.Axioms) (H : C.WordHyp θ A) (hSτ : C.S ≤ C.τ)
    (hhat : HatIsoInert C θ A) {lam m : ℕ → ℕ} {kind : Bool} {seq σ : List ℕ}
    (hc : (TState.ofWord C θ A).Cand C lam m kind seq σ) : NoIso C θ A seq := by
  intro q hq u ho hiso
  have hcc := hc.common
  have hsub := hcc.consecutive
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hBd := TState.ofWord_bounded hC H
  have haf := h71_succ_pt hC H hsub hq
  have hal : pt seq q ∈ (TState.ofWord C θ A).labels := succOf_mem_self _ haf
  have hfl : pt seq (q + 1) ∈ (TState.ofWord C θ A).labels := succOf_mem _ haf
  have hne : pt seq q ≠ pt seq (q + 1) := succOf_ne _ hnd haf
  rcases Nat.eq_zero_or_pos q with hq0 | hq1
  · subst hq0
    obtain ⟨ρ, hρ, hρs, hcase⟩ := hcc.c1 (pt seq 0) (pt seq 1) (get_pt (by omega))
      (get_pt (by omega))
    have hρl : ∀ c ∈ ρ, c ∈ (TState.ofWord C θ A).labels := by
      intro c hcρ
      rcases hρs c hcρ with e | e
      · rw [e]; exact hal
      · rw [e]; exact hfl
    obtain ⟨i1, i2⟩ := h71_inert hC H hSτ hhat haf ho hiso hρ hρl
    rcases hcase with ⟨z, z', B, B', hz, hz', hzz⟩ | ⟨z, z', B, B', hz, hz', hzz⟩
    · exact hzz (h71_side_eq hC H hfl hal hne hρ hρl hz hz' (i2 z z' B B' hz hz'))
    · exact hzz (h71_side_eq hC H hal hfl (Ne.symm hne) hρ hρl hz hz' (i1 z z' B B' hz hz'))
  · have hσl : ∀ c ∈ σ, c ∈ (TState.ofWord C θ A).labels :=
      fun c hcσ => hsub.subset (hcc.sub c hcσ)
    obtain ⟨z, B, hz, hgt⟩ := hcc.c4 (q + 1) (pt seq (q + 1)) (pt seq q) (by omega)
      (get_pt hq) (by rw [Nat.add_sub_cancel]; exact get_pt (by omega))
    rw [Nat.add_sub_cancel] at hgt
    obtain ⟨z₀, B₀, hz₀, hle⟩ := hc.c2 q (pt seq q) hq1 hq (get_pt (by omega))
    obtain ⟨i1, -⟩ := h71_inert hC H hSτ hhat haf ho hiso hcc.nodup hσl
    have hl := i1 z₀ z B₀ B hz₀ hz
    obtain ⟨P, x, k, y, S, b, hoc⟩ := TState.occ_exists hs hal
    obtain ⟨hB₀, hB, -, -⟩ := TState.side_toggle_succ hC H.S_pos H.S_le H.τ_le _ hs hnd haf
      hcc.nodup hoc (hBd _ hal _ _ _ _ _ _ hoc) hz₀ hz
    rw [hB₀] at hle
    rw [hB] at hgt
    omega

end NoIsoH

section LXq

variable {α : Type*} {C : RankCtx α} {θ : ℕ}

def relNr (C : RankCtx α) : Subgroup C.G :=
  Subgroup.normalClosure {x | ∃ a ∈ C.Root, x = C.cls (List.replicate C.n a).flatten}

instance relNr_normal (C : RankCtx α) : (relNr C).Normal := Subgroup.normalClosure_normal

def CjR (C : RankCtx α) (X Y : List α) : Prop :=
  ∃ g : C.G, (QuotientGroup.mk (C.cls Y) : C.G ⧸ relNr C) = QuotientGroup.mk (g * C.cls X * g⁻¹)

theorem h71_turnStep_cls (hC : C.Axioms) {X Y : List α} (h : C.TurnStep X Y) :
    (QuotientGroup.mk (C.cls Y) : C.G ⧸ relNr C) = QuotientGroup.mk (C.cls X) := by
  obtain ⟨P, u, S, a, v, rfl, -, ha, hv, -, rfl⟩ := h
  rw [hC.cls_turn hv P S]
  have hmem : C.cls (List.replicate C.n a).flatten ∈ relNr C :=
    Subgroup.subset_normalClosure ⟨a, ha, rfl⟩
  have h1 : (QuotientGroup.mk (C.cls (List.replicate C.n a).flatten) : C.G ⧸ relNr C) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hmem
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h1, inv_one, mul_one, hC.cls_append]

theorem h71_canR_cls (hC : C.Axioms) {A : List α} (H : C.WordHyp θ A) (lam m : ℕ → ℕ)
    (tie : ℕ → Bool) :
    (QuotientGroup.mk (C.cls (C.canR θ lam m tie A)) : C.G ⧸ relNr C) =
      QuotientGroup.mk (C.cls A) := by
  have key : ∀ B, Relation.ReflTransGen C.TurnStep A B →
      (QuotientGroup.mk (C.cls B) : C.G ⧸ relNr C) = QuotientGroup.mk (C.cls A) := by
    intro B hB
    induction hB with
    | refl => rfl
    | tail _ hst ih => exact (h71_turnStep_cls hC hst).trans ih
  exact key _ (C.canR_turns hC H lam m tie)

theorem h71_conj_alg {G : Type*} [Group G] {lt yn rt l xn r y x : G}
    (h1 : lt * yn * rt = l * xn * r) (h2 : lt * (yn * y) * rt = l * (xn * x) * r) :
    y = ((lt * yn)⁻¹ * (l * xn)) * x * ((lt * yn)⁻¹ * (l * xn))⁻¹ := by
  have e : rt = (lt * yn)⁻¹ * (l * xn * r) := by rw [← h1]; group
  rw [e] at h2
  calc y = (lt * yn)⁻¹ * (lt * (yn * y) * ((lt * yn)⁻¹ * (l * xn * r))) * (l * xn * r)⁻¹ *
        (lt * yn) := by group
    _ = (lt * yn)⁻¹ * (l * (xn * x) * r) * (l * xn * r)⁻¹ * (lt * yn) := by rw [h2]
    _ = _ := by group

end LXq

section Shift

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {A : List α}

theorem h71_drop_split (W : List α) (s l : ℕ) : win W s l ++ W.drop (s + l) = W.drop s := by
  unfold win
  rw [← List.drop_drop]
  exact List.take_append_drop _ _

theorem h71_win_win (W : List α) {s i l L : ℕ} (h : i + l ≤ L) :
    win (win W s L) i l = win W (s + i) l := by
  unfold win
  rw [List.drop_take, List.take_take, List.drop_drop]
  congr 1
  omega

theorem h71_pow_get {X : List α} {N t : ℕ} (h : t + X.length < N * X.length) :
    (List.replicate N X).flatten[t]? = (List.replicate N X).flatten[t + X.length]? := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; simp at h
    · omega⟩
  have e1 : (List.replicate (M + 1) X).flatten = X ++ (List.replicate M X).flatten := by
    rw [List.replicate_succ, List.flatten_cons]
  have e2 := flatten_replicate_succ' M X
  have hl : t < (List.replicate M X).flatten.length := by
    rw [length_flatten_replicate]
    have : (M + 1) * X.length = M * X.length + X.length := by ring
    omega
  conv_lhs => rw [e2]
  conv_rhs => rw [e1]
  rw [List.getElem?_append_left hl, List.getElem?_append_right (by omega)]
  congr 1
  omega

theorem h71_per_get {Pre X Post : List α} {N j : ℕ}
    (hA : A = Pre ++ (List.replicate N X).flatten ++ Post) (h1 : Pre.length ≤ j)
    (h2 : j + X.length < Pre.length + N * X.length) : A[j]? = A[j + X.length]? := by
  have hWl := length_flatten_replicate N X
  subst hA
  have g : ∀ t, Pre.length ≤ t → t < Pre.length + N * X.length →
      (Pre ++ (List.replicate N X).flatten ++ Post)[t]? =
        (List.replicate N X).flatten[t - Pre.length]? := by
    intro t ht1 ht2
    rw [List.append_assoc, List.getElem?_append_right ht1, List.getElem?_append_left (by omega)]
  rw [g j h1 (by omega), g (j + X.length) (by omega) h2,
    show j + X.length - Pre.length = (j - Pre.length) + X.length by omega]
  exact h71_pow_get (by omega)

theorem h71_per_win {Pre X Post : List α} {N i l : ℕ}
    (hA : A = Pre ++ (List.replicate N X).flatten ++ Post) (h1 : Pre.length ≤ i)
    (h2 : i + X.length + l ≤ Pre.length + N * X.length) :
    win A i l = win A (i + X.length) l := by
  apply List.ext_getElem?
  intro t
  by_cases ht : t < l
  · rw [win_get ht, win_get ht, show i + X.length + t = (i + t) + X.length by omega]
    exact h71_per_get hA (by omega) (by omega)
  · have l1 : (win A i l).length ≤ t := by
      unfold win; exact le_trans (List.length_take_le _ _) (by omega)
    have l2 : (win A (i + X.length) l).length ≤ t := by
      unfold win; exact le_trans (List.length_take_le _ _) (by omega)
    rw [List.getElem?_eq_none l1, List.getElem?_eq_none l2]

theorem h71_occ_norm (H : C.WordHyp θ A) {c : ℕ} {u : List α} (h : OccAt C θ A c u) :
    A = A.take c ++ u ++ A.drop (c + u.length) ∧
    C.MaxOcc (A.take c) u (A.drop (c + u.length)) ∧
    ∃ b ∈ C.Root, FracPower b u ∧ θ * b.length ≤ u.length ∧
      u.length + (4 * C.S + 3 * C.τ + 4) * b.length ≤ C.n * b.length := by
  obtain ⟨P, S, hl, rfl⟩ := h
  have e1 : A.take P.length = P := hl.prefix_eq
  have e2 : A.drop (P.length + u.length) = S := by
    rw [hl.1, List.append_assoc]
    simp
  obtain ⟨b, hb, hfb, hθb⟩ := hl.2.2
  rw [e1, e2]
  refine ⟨hl.1, hl.2.1, b, hb, hfb, hθb, le_trans ?_ (H.semi P u S b hl.1 hl.2.1 hb hfb hθb)⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (C.semiDepth_ge θ)) _

theorem h71_block_head (hC : C.Axioms) {b u : List α} (hb : b ∈ C.Root) (hf : FracPower b u)
    (hl : (C.τ + 1) * b.length ≤ u.length) :
    ∃ d ∈ C.Root, d.length = b.length ∧
      u.take ((C.τ + 1) * b.length) = (List.replicate C.τ d).flatten ++ d := by
  obtain ⟨d, hd, hdl, hw⟩ := hC.frac_block hb (k₁ := []) (w := u.take ((C.τ + 1) * b.length))
    (k₃ := u.drop ((C.τ + 1) * b.length)) (by simpa using hf) (by rw [List.length_take]; omega)
  exact ⟨d, hd, hdl, by rw [hw, flatten_replicate_succ']⟩

theorem h71_block_tail (hC : C.Axioms) {b u : List α} (hb : b ∈ C.Root) (hf : FracPower b u)
    (hl : (C.τ + 1) * b.length ≤ u.length) :
    ∃ d ∈ C.Root, d.length = b.length ∧
      u.drop (u.length - (C.τ + 1) * b.length) = d ++ (List.replicate C.τ d).flatten := by
  obtain ⟨d, hd, hdl, hw⟩ := hC.frac_block hb (k₁ := u.take (u.length - (C.τ + 1) * b.length))
    (w := u.drop (u.length - (C.τ + 1) * b.length)) (k₃ := [])
    (by rw [List.append_nil, List.take_append_drop]; exact hf)
    (by rw [List.length_drop]; omega)
  exact ⟨d, hd, hdl, by rw [hw, List.replicate_succ, List.flatten_cons]⟩

theorem h71_sep_piece {b u w G : List α} (hb : b ∈ C.Root) (hf : FracPower b u)
    (hw : w <:+: u) (hwG : w <:+: G) (hl : C.S * b.length ≤ w.length) : C.Sep G :=
  ⟨w, b, hb, S71.fracPower_infix hf hw, hwG, hl⟩

theorem h71_win_infix (W : List α) (s l : ℕ) : win W s l <:+: W :=
  ((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix

theorem h71_hat_shift0 (hC : C.Axioms) (H : C.WordHyp θ A) {Pre X Post : List α} {N : ℕ}
    (hA : A = Pre ++ (List.replicate N X).flatten ++ Post) {p a q : ℕ} {up ua uq : List α}
    (o1 : OccAt C θ A p up) (o2 : OccAt C θ A a ua) (o3 : OccAt C θ A q uq)
    (o1' : OccAt C θ A (p + X.length) up) (o2' : OccAt C θ A (a + X.length) ua)
    (o3' : OccAt C θ A (q + X.length) uq) (hpa : p < a) (haq : a < q)
    (hlo : Pre.length ≤ p) (hhi : q + X.length + uq.length ≤ Pre.length + N * X.length)
    {P₁ w₁ S₁ P₂ w₂ S₂ : List α}
    (h₁ : C.HatOcc (A.take a) ua (A.drop (a + ua.length)) P₁ w₁ S₁)
    (h₂ : C.HatOcc (A.take (a + X.length)) ua (A.drop (a + X.length + ua.length)) P₂ w₂ S₂) :
    w₂ = w₁ := by
  have hθ := H.θ_low
  obtain ⟨eA, hMa, ba, hba, hfa, hθa, hμa⟩ := h71_occ_norm H o2
  obtain ⟨-, -, bp, hbp, hfp, hθp, -⟩ := h71_occ_norm H o1
  obtain ⟨-, -, bq, hbq, hfq, hθq, -⟩ := h71_occ_norm H o3
  obtain ⟨eA', hMa', -⟩ := h71_occ_norm H o2'
  have hBp := (hC.root_primitive bp hbp).length_pos
  have hBq := (hC.root_primitive bq hbq).length_pos
  have hBa := (hC.root_primitive ba hba).length_pos
  have ov1 := o1.overlap hC o2 hpa hbp hfp hba hfa
  have ov2 := o2.overlap hC o3 haq hba hfa hbq hfq
  have m1 : (C.τ + 1) * min bp.length ba.length ≤ (C.τ + 1) * bp.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  have m2 : (C.τ + 1) * min ba.length bq.length ≤ (C.τ + 1) * bq.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  have tp : (2 * C.S + 3 * C.τ + 3) * bp.length ≤ up.length :=
    le_trans (Nat.mul_le_mul_right _ hθ) hθp
  have tq : (2 * C.S + 3 * C.τ + 3) * bq.length ≤ uq.length :=
    le_trans (Nat.mul_le_mul_right _ hθ) hθq
  have ta : (2 * C.S + 3 * C.τ + 3) * ba.length ≤ ua.length :=
    le_trans (Nat.mul_le_mul_right _ hθ) hθa
  have e1 : ∀ B : ℕ, (C.τ + 1) * B = C.τ * B + B := fun B => by ring
  have e2 : ∀ B : ℕ, (2 * C.S + 3 * C.τ + 3) * B = 2 * (C.S * B) + 3 * (C.τ * B) + 3 * B :=
    fun B => by ring
  have e3 : ∀ B : ℕ, (2 * C.S + C.τ + 1) * B = 2 * (C.S * B) + C.τ * B + B :=
    fun B => by ring
  have e4 : ∀ B : ℕ, (4 * C.S + 3 * C.τ + 4) * B = 4 * (C.S * B) + 3 * (C.τ * B) + 4 * B :=
    fun B => by ring
  have hτB := e1 bp.length
  have hτBq := e1 bq.length
  have hτBa := e1 ba.length
  rw [e2] at tp tq ta
  rw [e4] at hμa
  have hAl := o3'.end_le
  set L₁ := (C.τ + 1) * bp.length with hL₁
  obtain ⟨d, hd, -, hdw⟩ := h71_block_head hC hbp hfp (by omega)
  have hwL : ∀ c, OccAt C θ A c up → win A c L₁ = (List.replicate C.τ d).flatten ++ d := by
    intro c oc
    have h := h71_win_win A (s := c) (i := 0) (l := L₁) (L := up.length) (by omega)
    rw [oc.win, Nat.add_zero] at h
    rw [← h, ← hdw]
    simp only [win, List.drop_zero, hL₁]
  set N₀ := win A (p + L₁) (a - (p + L₁)) with hN₀
  have hN₀' : win A (p + X.length + L₁) (a + X.length - (p + X.length + L₁)) = N₀ := by
    rw [show p + X.length + L₁ = (p + L₁) + X.length by omega,
      show a + X.length - (p + L₁ + X.length) = a - (p + L₁) by omega]
    exact (h71_per_win hA (by omega) (by omega)).symm
  have hsepN : C.Sep N₀ := by
    refine h71_sep_piece hbp hfp (w := win A (p + L₁) (C.S * bp.length)) ?_ ?_ ?_
    · rw [← h71_win_win A (s := p) (i := L₁) (l := C.S * bp.length) (L := up.length) (by omega),
        o1.win]
      exact h71_win_infix _ _ _
    · exact win_sub A le_rfl (by omega) (by omega)
    · rw [win_length (by omega)]
  have hTa : ∀ c c', OccAt C θ A c up → c' = c + L₁ + (a - (p + L₁)) → c' ≤ A.length →
      win A (c + L₁) (c' - (c + L₁)) = N₀ →
      A.take c' = A.take c ++ (List.replicate C.τ d).flatten ++ (d ++ [] ++ N₀) := by
    intro c c' oc hc' hcA hN
    have t1 := take_win A c L₁
    have t2 := take_win A (c + L₁) (c' - (c + L₁))
    rw [show c + L₁ + (c' - (c + L₁)) = c' by omega, hN] at t2
    rw [hwL c oc] at t1
    rw [← t2, ← t1]
    simp [List.append_assoc]
  have hT1 := hTa p a o1 (by omega) (by omega) rfl
  have hT2 := hTa (p + X.length) (a + X.length) o1' (by omega) (by omega) hN₀'
  set L₂ := (C.τ + 1) * bq.length with hL₂
  obtain ⟨e, he, -, hew⟩ := h71_block_tail hC hbq hfq (by omega)
  have hwR : ∀ c, OccAt C θ A c uq →
      win A (c + (uq.length - L₂)) L₂ = e ++ (List.replicate C.τ e).flatten := by
    intro c oc
    have h := h71_win_win A (s := c) (i := uq.length - L₂) (l := L₂) (L := uq.length) (by omega)
    rw [oc.win] at h
    rw [← h, ← hew]
    unfold win
    exact List.take_of_length_le (by rw [List.length_drop]; omega)
  set NR := win A (a + ua.length) (q + (uq.length - L₂) - (a + ua.length)) with hNR
  have hNR' : win A (a + X.length + ua.length)
      (q + X.length + (uq.length - L₂) - (a + X.length + ua.length)) = NR := by
    rw [show a + X.length + ua.length = (a + ua.length) + X.length by omega,
      show q + X.length + (uq.length - L₂) - (a + ua.length + X.length) =
        q + (uq.length - L₂) - (a + ua.length) by omega]
    exact (h71_per_win hA (by omega) (by omega)).symm
  have hsepR : C.Sep NR := by
    refine h71_sep_piece hbq hfq
      (w := win A (q + (uq.length - L₂ - C.S * bq.length)) (C.S * bq.length)) ?_ ?_ ?_
    · rw [← h71_win_win A (s := q) (i := uq.length - L₂ - C.S * bq.length)
        (l := C.S * bq.length) (L := uq.length) (by omega), o3.win]
      exact h71_win_infix _ _ _
    · exact win_sub A (by omega) (by omega) (by omega)
    · rw [win_length (by omega)]
  have hDa : ∀ c c', OccAt C θ A c' uq → c' + (uq.length - L₂) = c + (c' + (uq.length - L₂) - c) →
      c' + uq.length ≤ A.length → win A c (c' + (uq.length - L₂) - c) = NR →
      A.drop c = (NR ++ [] ++ e) ++ (List.replicate C.τ e).flatten ++ A.drop (c' + uq.length) := by
    intro c c' oc hcc hcA hN
    have d1 := h71_drop_split A c (c' + (uq.length - L₂) - c)
    have d2 := h71_drop_split A (c' + (uq.length - L₂)) L₂
    rw [hwR c' oc, show c' + (uq.length - L₂) + L₂ = c' + uq.length by omega] at d2
    rw [← hcc, hN, ← d2] at d1
    rw [← d1]
    simp [List.append_assoc]
  have hD1 := hDa (a + ua.length) q o3 (by omega) (by omega) rfl
  have hD2 := hDa (a + X.length + ua.length) (q + X.length) o3' (by omega) (by omega) hNR'
  have hAc : A ∈ C.Can := H.can
  have hWm : A.take (a + X.length) ++ ua ++ A.drop (a + ua.length) ∈ C.Can := by
    have g1 : A.take (p + X.length) ++ (List.replicate C.τ d).flatten ++
        ((d ++ [] ++ N₀) ++ ua ++ A.drop (a + X.length + ua.length)) ∈ C.Can := by
      have : A = A.take (p + X.length) ++ (List.replicate C.τ d).flatten ++
          ((d ++ [] ++ N₀) ++ ua ++ A.drop (a + X.length + ua.length)) := by
        conv_lhs => rw [eA', hT2]
        simp [List.append_assoc]
      rw [← this]; exact hAc
    have g2 : A.take p ++ (List.replicate C.τ d).flatten ++
        ((d ++ [] ++ N₀) ++ ua ++ A.drop (a + ua.length)) ∈ C.Can := by
      have : A = A.take p ++ (List.replicate C.τ d).flatten ++
          ((d ++ [] ++ N₀) ++ ua ++ A.drop (a + ua.length)) := by
        conv_lhs => rw [eA, hT1]
        simp [List.append_assoc]
      rw [← this]; exact hAc
    have g3 := hC.ih_11 d hd _ _ _ _ C.τ le_rfl g1 g2
    rw [hT2]
    simpa [List.append_assoc] using g3
  have heq : e ≠ [] := (hC.root_primitive e he).length_pos.ne' ∘ (fun h => by rw [h]; rfl)
  have hMm : C.MaxOcc (A.take (a + X.length)) ua (A.drop (a + ua.length)) := by
    rw [hD2] at hMa'
    rw [hD1]
    have h0 : C.MaxOcc (A.take (a + X.length)) ua ((NR ++ [] ++ e) ++
        ((List.replicate C.τ e).flatten ++ A.drop (q + X.length + uq.length))) := by
      simpa [List.append_assoc] using hMa'
    have h1 := h0.change_right (Q := (List.replicate C.τ e).flatten ++ A.drop (q + uq.length))
      (by simp [heq])
    simpa [List.append_assoc] using h1
  obtain ⟨Pm, wm, Sm, hm⟩ := hC.hatOcc_exists hWm hMm hba hfa (by omega)
    (by rw [show (2 : ℕ) * (C.τ * ba.length) = 2 * (C.τ * ba.length) from rfl]; omega)
  have hl := hC.hat_local_left H.S_le hd hsepN (Z₁ := A.take p) (Z₂ := A.take (p + X.length))
    (M₀ := []) (u := ua) (R := A.drop (a + ua.length)) (b := ba)
    (by rw [← hT1, ← eA]; exact hAc) (by rw [← hT1]; exact hMa) hba hfa (by omega)
    (by rw [e3]; omega) (by rw [← hT1]; exact h₁) (by rw [← hT2]; exact hm)
  have hr := hC.hat_local_right H.S_le he hsepR (L := A.take (a + X.length)) (M₀ := [])
    (u := ua) (Z₁ := A.drop (q + uq.length)) (Z₂ := A.drop (q + X.length + uq.length)) (b := ba)
    (by rw [← hD1]; exact hWm) (by rw [← hD1]; exact hMm) hba hfa (by omega)
    (by rw [e3]; omega) (by rw [← hD1]; exact hm) (by rw [← hD2]; exact h₂)
  rw [hr, hl]

theorem h71_left_one (hC : C.Axioms) (H : C.WordHyp θ A) (hSτ : C.S ≤ C.τ) {p a : ℕ}
    {up ua b : List α} (o1 : OccAt C θ A p up) (o2 : OccAt C θ A a ua) (hpa : p < a)
    (hb : b ∈ C.Root) (hfb : FracPower b ua) (hθb : θ * b.length ≤ ua.length) {G₀ : List α}
    (hG₀ : G₀ = win A (p + up.length) (a + (ua.length - (C.τ + 1) * b.length) - (p + up.length))) :
    ∃ d : Stb.TurnData C [] (A.take p) up G₀
        (ua.drop (ua.length - (C.τ + 1) * b.length) ++ A.drop (a + ua.length)),
      (3 * C.S + 2 * C.τ + 3) * d.c.length ≤ d.v.length ∧
      [] ++ d.H ++ (ua.drop (ua.length - (C.τ + 1) * b.length) ++ A.drop (a + ua.length)) ∈
        C.Can ∧
      d.x = [] ∧ d.y = [] ∧ d.P₁ = A.take p ∧ d.S₁ = A.drop (p + up.length) ∧
      ∃ P' x', C.MaxOcc P' (x' ++ ua.drop (ua.length - (C.τ + 1) * b.length) ++ [])
          (A.drop (a + ua.length)) ∧ P' ++ x' = [] ++ d.H ∧
        x'.length + (C.τ + 1) * b.length < ua.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
        ∃ ov, ov < (C.τ + 1) * d.c.length ∧ (d.L' ++ d.D₃ ++ d.v').length ≤ P'.length + ov := by
  subst hG₀
  have hθ := H.θ_low
  obtain ⟨eA, hMa, -⟩ := h71_occ_norm H o2
  obtain ⟨eP, hMp, bp, hbp, hfp, hθp, hμp⟩ := h71_occ_norm H o1
  have hBp := (hC.root_primitive bp hbp).length_pos
  have hBb := (hC.root_primitive b hb).length_pos
  have ov1 := o1.overlap hC o2 hpa hbp hfp hb hfb
  have m1 : (C.τ + 1) * min bp.length b.length ≤ (C.τ + 1) * b.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  have tb : (2 * C.S + 3 * C.τ + 3) * b.length ≤ ua.length :=
    le_trans (Nat.mul_le_mul_right _ hθ) hθb
  have e1 : ∀ B : ℕ, (C.τ + 1) * B = C.τ * B + B := fun B => by ring
  have e2 : ∀ B : ℕ, (2 * C.S + 3 * C.τ + 3) * B = 2 * (C.S * B) + 3 * (C.τ * B) + 3 * B :=
    fun B => by ring
  have hτb := e1 b.length
  rw [e2] at tb
  have hAl := o2.end_le
  set L₂ := (C.τ + 1) * b.length with hL₂
  set kw := ua.drop (ua.length - L₂) with hkw
  set G := win A (p + up.length) (a + (ua.length - L₂) - (p + up.length)) with hG
  have hkwA : win A (a + (ua.length - L₂)) L₂ = kw := by
    have h := h71_win_win A (s := a) (i := ua.length - L₂) (l := L₂) (L := ua.length) (by omega)
    rw [o2.win] at h
    rw [← h]
    unfold win
    exact List.take_of_length_le (by rw [List.length_drop]; omega)
  have hSp : A.drop (p + up.length) = G ++ (kw ++ A.drop (a + ua.length)) := by
    have d1 := h71_drop_split A (p + up.length) (a + (ua.length - L₂) - (p + up.length))
    have d2 := h71_drop_split A (a + (ua.length - L₂)) L₂
    rw [hkwA, show a + (ua.length - L₂) + L₂ = a + ua.length by omega] at d2
    rw [show p + up.length + (a + (ua.length - L₂) - (p + up.length)) = a + (ua.length - L₂)
      by omega, ← d2] at d1
    exact d1.symm
  obtain ⟨c, hc, hcl, v, hv⟩ := hC.exists_compl hbp hfp (by omega)
  have hAc : A.take p ++ up ++ A.drop (p + up.length) ∈ C.Can := by rw [← eP]; exact H.can
  have e4 : (4 * C.S + 3 * C.τ + 4) * bp.length = 4 * (C.S * bp.length) + 3 * (C.τ * bp.length)
      + 4 * bp.length := by ring
  have tp : (2 * C.S + 3 * C.τ + 3) * bp.length ≤ up.length :=
    le_trans (Nat.mul_le_mul_right _ hθ) hθp
  rw [e2] at tp
  rw [e4] at hμp
  have hτbp := e1 bp.length
  have hSτbp : C.S * bp.length ≤ C.τ * bp.length := Nat.mul_le_mul_right _ hSτ
  have hτS2 : C.τ * bp.length ≤ 2 * (C.S * bp.length) + 2 * bp.length := by
    have := Nat.mul_le_mul_right bp.length H.τ_le
    have e : (2 * C.S + 2) * bp.length = 2 * (C.S * bp.length) + 2 * bp.length := by ring
    omega
  obtain ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T⟩ :=
    hC.lemma_4_25 c hc (A.take p) up (A.drop (p + up.length)) v hAc hMp hv
      (by rw [hcl]; omega) (by rw [hcl]; omega)
  have T' : C.Type2 (A.take p) (G ++ (kw ++ A.drop (a + ua.length))) v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' :=
    by rw [← hSp]; exact T
  obtain ⟨M', -, hGE, hR'⟩ := hC.isolated_right T' hb
    (w := win A (a + (ua.length - L₂ - C.S * b.length)) (C.S * b.length))
    (S71.fracPower_infix hfb (by
      rw [← h71_win_win A (s := a) (i := ua.length - L₂ - C.S * b.length) (l := C.S * b.length)
        (L := ua.length) (by omega), o2.win]
      exact h71_win_infix _ _ _))
    (win_sub A (by omega) (by omega) (by omega)) (by rw [win_length (by omega)])
  let d : Stb.TurnData C [] (A.take p) up G (kw ++ A.drop (a + ua.length)) :=
    { P₁ := A.take p, x := [], y := [], S₁ := A.drop (p + up.length), c := c, v := v, L' := L',
      D₁ := D₁, D₂ := D₂, D₃ := D₃, v' := v', E₁ := E₁, E₂ := E₂, E₃ := E₃, R' := R', H₁ := L',
      H₂ := M', hP := by simp, hS := by rw [hSp]; simp, hM := by simpa using hMp, hc := hc,
      hv := by simpa using hv, hk := by rw [hcl]; omega, T := T, hL' := by simp,
      hR' := hR' }
  have hrem := d.remainder hC hSτ (K := 0) (by
    show ([] ++ up ++ []).length + _ ≤ _
    simp only [List.nil_append, List.append_nil, Nat.zero_mul, Nat.add_zero]
    rw [hcl]
    have e5 : (4 * C.τ + 1) * bp.length = 4 * (C.τ * bp.length) + bp.length := by ring
    omega)
  refine ⟨d, ?_, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · show _ ≤ v.length
    have hvl := hv.length
    rw [hcl] at hvl ⊢
    have e6 : (3 * C.S + 2 * C.τ + 3) * bp.length = 3 * (C.S * bp.length) +
        2 * (C.τ * bp.length) + 3 * bp.length := by ring
    have e7 : C.n * bp.length = up.length + v.length := hvl.symm
    omega
  · rw [d.word_new, ← T.hres]
    exact hC.can_mem _
  ·
    have hold : C.MaxOcc (A.take a) (ua.take (ua.length - L₂) ++ kw ++ []) (A.drop (a + ua.length)) := by
      rw [List.append_nil, hkw, List.take_append_drop]
      exact hMa
    have hPx : A.take a ++ ua.take (ua.length - L₂) = ((A.take p ++ up) ++ E₂) ++ M' := by
      have t1 : A.take a ++ ua.take (ua.length - L₂) = A.take (a + (ua.length - L₂)) := by
        rw [← take_win A a (ua.length - L₂)]
        congr 1
        have h := h71_win_win A (s := a) (i := 0) (l := ua.length - L₂) (L := ua.length)
          (by omega)
        rw [o2.win, Nat.add_zero] at h
        rw [← h]
        simp [win]
      have t2 : A.take p ++ up = A.take (p + up.length) := by
        rw [← take_win A p up.length, o1.win]
      rw [t1, t2, List.append_assoc, ← hGE, hG, take_win]
      congr 1
      omega
    have hkb : FracPower b (ua.take (ua.length - L₂) ++ kw ++ []) := by
      rw [List.append_nil, hkw, List.take_append_drop]; exact hfb
    have hkl : (C.τ + 1) * b.length ≤ kw.length := by rw [hkw, List.length_drop]; omega
    have hkne : kw ≠ [] := by
      intro h
      rw [h, List.length_nil] at hkl
      have : 0 < (C.τ + 1) * b.length := Nat.mul_pos (by omega) hBb
      omega
    obtain ⟨P', x', hPx', hM', hxl, -, ov, hov, hle⟩ := Stb.upd_right hC hc hAc hMp hv
      (by rw [hcl]; omega) (by rw [hcl]; omega) T (by rw [hcl] at hrem ⊢; exact hrem.2.1)
      (by rw [hR']; simp) hkne hold hPx hb hkb hkl H.S_le
    rw [List.length_take] at hxl
    refine ⟨P', x', hM', ?_, by omega, ov, hov, hle⟩
    rw [← hPx']
    simp [Stb.TurnData.H, d, List.append_assoc]

theorem h71_lt_of_before {i j : ℕ} : ∀ l : List ℕ, l.Pairwise (· < ·) → Before i j l → i < j := by
  intro l
  induction l with
  | nil => intro _ h; simp [Before] at h
  | cons c l ih =>
    intro hs h
    simp only [Before] at h
    split_ifs at h with hc
    · subst hc
      exact List.rel_of_pairwise_cons hs h
    · exact ih hs.of_cons h

theorem h71_lt_of_succ (hC : C.Axioms) (H : C.WordHyp θ A) {i j : ℕ}
    (h : succOf i (TState.ofWord C θ A).labels = some j) : i < j :=
  h71_lt_of_before _ (TState.ofWord_sorted hC H) (before_of_succOf _ h)

theorem h71_occ_p_form (hC : C.Axioms) (H : C.WordHyp θ A) {p a : ℕ} {up ua b G₀ : List α}
    (hpa : succOf p (TState.ofWord C θ A).labels = some a)
    (o1 : OccAt C θ A p up) (o2 : OccAt C θ A a ua) (hb : b ∈ C.Root) (hfb : FracPower b ua)
    (hθb : θ * b.length ≤ ua.length)
    (d : Stb.TurnData C [] (A.take p) up G₀
        (ua.drop (ua.length - (C.τ + 1) * b.length) ++ A.drop (a + ua.length)))
    (hdx : d.x = []) (hdy : d.y = []) (hdP : d.P₁ = A.take p)
    (hdS : d.S₁ = A.drop (p + up.length))
    (hd : ∃ P' x', C.MaxOcc P' (x' ++ ua.drop (ua.length - (C.τ + 1) * b.length) ++ [])
          (A.drop (a + ua.length)) ∧ P' ++ x' = [] ++ d.H ∧
        x'.length + (C.τ + 1) * b.length < ua.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
        ∃ ov, ov < (C.τ + 1) * d.c.length ∧ (d.L' ++ d.D₃ ++ d.v').length ≤ P'.length + ov)
    {P x k y S b' : List α} (ho : ((TState.ofWord C θ A).step C p).Occ C a P x k y S b') :
    ∃ x₁, C.MaxOcc P (x₁ ++ ua.drop (ua.length - (C.τ + 1) * b.length) ++ [])
        (A.drop (a + ua.length)) ∧ P ++ x₁ = [] ++ d.H ∧
      (∃ ov, ov < (C.τ + 1) * d.c.length ∧ (d.L' ++ d.D₃ ++ d.v').length ≤ P.length + ov) ∧
      x ++ k ++ y = x₁ ++ ua.drop (ua.length - (C.τ + 1) * b.length) ∧
      S = A.drop (a + ua.length) := by
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hθ := H.θ_low
  have hlt := h71_lt_of_succ hC H hpa
  have hap : a ≠ p := by omega
  have hBb := (hC.root_primitive b hb).length_pos
  obtain ⟨L₂, hL₂⟩ : ∃ L₂, L₂ = (C.τ + 1) * b.length := ⟨_, rfl⟩
  obtain ⟨kw, hkw⟩ : ∃ kw, kw = ua.drop (ua.length - L₂) := ⟨_, rfl⟩
  obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀, hu₀, ho₀, -⟩ := o2.state hC H
  obtain ⟨Pp, xp, kp, yp, Sp, bp₀, hup, hop, -⟩ := o1.state hC H
  obtain ⟨hP₀l, hl₀⟩ := TState.ofWord_occ hC H ho₀
  obtain ⟨hPpl, hlp⟩ := TState.ofWord_occ hC H hop
  have hS₀ : S₀ = A.drop (a + ua.length) := by
    rw [hl₀.1, ← hP₀l, ← hu₀, List.append_assoc]; simp
  have hPp : Pp = A.take p := by rw [← hPpl]; exact hlp.prefix_eq.symm
  have hSp : Sp = A.drop (p + up.length) := by
    rw [hlp.1, ← hPpl, ← hup, List.append_assoc]; simp
  obtain ⟨-, hb₀, hfb₀, hkb₀⟩ := occAux_data _ _ _ ho₀
  have hfua : FracPower b₀ ua := by rw [hu₀]; exact hfb₀
  have tb : (2 * C.S + 3 * C.τ + 3) * b.length ≤ ua.length :=
    le_trans (Nat.mul_le_mul_right _ hθ) hθb
  have e1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  have e2 : (2 * C.S + 3 * C.τ + 3) * b.length = 2 * (C.S * b.length) + 3 * (C.τ * b.length)
      + 3 * b.length := by ring
  have hbl : b₀.length = b.length := hC.root_length_eq hb hb₀ hfb hfua (by omega)
  obtain ⟨P', x', y', S', b'', ho', -, -, -, -, hy'⟩ :=
    TState.occ_step hC H.S_pos H.S_le H.τ_le hap _ hs ho₀
  obtain ⟨-, -, ek, ey, -, -⟩ := TState.occ_unique hC ho ho'
  have hyl : y.length = y₀.length := by rw [ey]; exact hy' (succOf_asymm _ hnd hpa)
  obtain ⟨-, hyS⟩ := occAux_step_after (TState.ofWord C θ A).tail [] (TState.ofWord C θ A).head
    hnd (before_of_succOf _ hpa) ho₀ ho
  obtain ⟨ey₀, eS₀⟩ := List.append_inj hyS hyl
  rw [ek, ey₀, eS₀] at ho
  rw [ek, ey₀, eS₀]
  have hw1 := TState.occ_word ho
  have hw2 := TState.step_word_of_occ hC H.S_pos H.S_le H.τ_le _ hs hop d.hc
    (by have h := d.hv; rw [hdx, hdy, List.nil_append, List.append_nil] at h; rw [← hup]; exact h)
  have hw3 : C.can (Pp ++ d.v ++ Sp) = [] ++ d.H ++ (kw ++ A.drop (a + ua.length)) := by
    have hres := d.T.hres
    rw [hdP, hdS] at hres
    rw [hPp, hSp, hres, hkw, hL₂, d.word_new]
  rw [hw1, hw3, hS₀] at hw2
  have hcan : P ++ (x ++ k₀ ++ y₀) = [] ++ d.H ++ kw := by
    have h := hw2
    rw [show [] ++ d.H ++ (kw ++ A.drop (a + ua.length)) = ([] ++ d.H ++ kw) ++
      A.drop (a + ua.length) by simp [List.append_assoc]] at h
    exact List.append_cancel_right h
  have hL₂k : L₂ ≤ k₀.length := by rw [hL₂, ← hbl]; exact hkb₀
  have hky : kw = (k₀ ++ y₀).drop ((k₀ ++ y₀).length - L₂) := by
    have hn : (x₀ ++ (k₀ ++ y₀)).length - L₂ = x₀.length + ((k₀ ++ y₀).length - L₂) := by
      simp only [List.length_append]; omega
    rw [hkw, hu₀, List.append_assoc, hn, List.drop_append, List.drop_eq_nil_of_le (by omega),
      List.nil_append, Nat.add_sub_cancel_left]
  set x₁ := x ++ (k₀ ++ y₀).take ((k₀ ++ y₀).length - L₂) with hx₁
  have hxk : x ++ k₀ ++ y₀ = x₁ ++ kw := by
    rw [hx₁, hky, List.append_assoc, List.append_assoc, List.take_append_drop]
  rw [hxk] at hcan
  have hPx : P ++ x₁ = [] ++ d.H := by
    have h : (P ++ x₁) ++ kw = ([] ++ d.H) ++ kw := by simpa [List.append_assoc] using hcan
    exact List.append_cancel_right h
  obtain ⟨hMo, -⟩ := occAux_data _ _ _ ho
  rw [hxk, hS₀] at hMo
  have hM : C.MaxOcc P (x₁ ++ kw ++ []) (A.drop (a + ua.length)) := by simpa using hMo
  have hfkw : FracPower b kw :=
    S71.fracPower_infix hfb (by rw [hkw]; exact (List.drop_suffix _ _).isInfix)
  have hkwl : (C.τ + 1) * b.length ≤ kw.length := by rw [hkw, List.length_drop]; omega
  subst hkw hL₂
  obtain ⟨P', x', hM', hPx', -, ov, hov, hle⟩ := hd
  have exx := hC.maxOcc_left_unique hM hM' (hPx.trans hPx'.symm) hb hfkw hkwl
  have ePP : P = P' := by
    rw [exx] at hPx
    exact List.append_cancel_right (hPx.trans hPx'.symm)
  exact ⟨x₁, hM, hPx, ⟨ov, hov, by rw [ePP]; exact hle⟩, hxk, hS₀⟩

theorem h71_side_p_form (hC : C.Axioms) (H : C.WordHyp θ A) {p a : ℕ} {up ua b G₀ : List α}
    (hpa : succOf p (TState.ofWord C θ A).labels = some a)
    (o1 : OccAt C θ A p up) (o2 : OccAt C θ A a ua) (hb : b ∈ C.Root) (hfb : FracPower b ua)
    (hθb : θ * b.length ≤ ua.length)
    (d : Stb.TurnData C [] (A.take p) up G₀
        (ua.drop (ua.length - (C.τ + 1) * b.length) ++ A.drop (a + ua.length)))
    (hdx : d.x = []) (hdy : d.y = []) (hdP : d.P₁ = A.take p)
    (hdS : d.S₁ = A.drop (p + up.length))
    (hd : ∃ P' x', C.MaxOcc P' (x' ++ ua.drop (ua.length - (C.τ + 1) * b.length) ++ [])
          (A.drop (a + ua.length)) ∧ P' ++ x' = [] ++ d.H ∧
        x'.length + (C.τ + 1) * b.length < ua.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
        ∃ ov, ov < (C.τ + 1) * d.c.length ∧ (d.L' ++ d.D₃ ++ d.v').length ≤ P'.length + ov)
    {z : List α} {B : ℕ} (hz : (TState.ofWord C θ A).Side C [p] a z B) :
    ∃ P x₁, C.MaxOcc P (x₁ ++ ua.drop (ua.length - (C.τ + 1) * b.length) ++ [])
        (A.drop (a + ua.length)) ∧ P ++ x₁ = [] ++ d.H ∧
      (∃ ov, ov < (C.τ + 1) * d.c.length ∧ (d.L' ++ d.D₃ ++ d.v').length ≤ P.length + ov) ∧
      z = x₁ ++ ua.drop (ua.length - (C.τ + 1) * b.length) := by
  have hap : a ≠ p := by have := h71_lt_of_succ hC H hpa; omega
  rw [TState.side_of_not_mem (by simp [hap])] at hz
  obtain ⟨P, x, k, y, S, b', ho, rfl, -⟩ := hz
  obtain ⟨x₁, hM, hPx, hov, hxk, -⟩ :=
    h71_occ_p_form hC H hpa o1 o2 hb hfb hθb d hdx hdy hdP hdS hd ho
  exact ⟨P, x₁, hM, hPx, hov, hxk⟩

theorem h71_side_p_shift (hC : C.Axioms) (H : C.WordHyp θ A) (hSτ : C.S ≤ C.τ)
    {Pre X Post : List α} {N : ℕ} (hA : A = Pre ++ (List.replicate N X).flatten ++ Post)
    {p a : ℕ} {up ua : List α}
    (hpa : succOf p (TState.ofWord C θ A).labels = some a)
    (hpa' : succOf (p + X.length) (TState.ofWord C θ A).labels = some (a + X.length))
    (o1 : OccAt C θ A p up) (o2 : OccAt C θ A a ua)
    (o1' : OccAt C θ A (p + X.length) up) (o2' : OccAt C θ A (a + X.length) ua)
    (hlo : Pre.length ≤ p) (hhi : a + X.length + ua.length ≤ Pre.length + N * X.length)
    {z z' : List α} {B B' : ℕ} (hz : (TState.ofWord C θ A).Side C [p] a z B)
    (hz' : (TState.ofWord C θ A).Side C [p + X.length] (a + X.length) z' B') : z = z' := by
  obtain ⟨-, -, b, hb, hfb, hθb, -⟩ := h71_occ_norm H o2
  have hθ := H.θ_low
  have hBb := (hC.root_primitive b hb).length_pos
  have hlt := h71_lt_of_succ hC H hpa
  obtain ⟨d₁, hv₁, hcan₁, hx₁, hy₁, hP₁, hS₁, hd₁⟩ :=
    h71_left_one hC H hSτ o1 o2 hlt hb hfb hθb rfl
  have hend := o1.lt_end hC (by have := θ_ge H; omega) o2 hlt
  have hG : win A (p + up.length) (a + (ua.length - (C.τ + 1) * b.length) - (p + up.length)) =
      win A (p + X.length + up.length)
        (a + X.length + (ua.length - (C.τ + 1) * b.length) - (p + X.length + up.length)) := by
    rw [show p + X.length + up.length = (p + up.length) + X.length by omega,
      show a + X.length + (ua.length - (C.τ + 1) * b.length) - (p + up.length + X.length) =
        a + (ua.length - (C.τ + 1) * b.length) - (p + up.length) by omega]
    exact h71_per_win hA (by omega) (by omega)
  obtain ⟨d₂, hv₂, hcan₂, hx₂, hy₂, hP₂, hS₂, hd₂⟩ :=
    h71_left_one hC H hSτ o1' o2' (by omega) hb hfb hθb hG
  obtain ⟨P₁, x₁, hM₁, hPx₁, ho₁, rfl⟩ :=
    h71_side_p_form hC H hpa o1 o2 hb hfb hθb d₁ hx₁ hy₁ hP₁ hS₁ hd₁ hz
  obtain ⟨P₂, x₂, hM₂, hPx₂, ho₂, rfl⟩ :=
    h71_side_p_form hC H hpa' o1' o2' hb hfb hθb d₂ hx₂ hy₂ hP₂ hS₂ hd₂ hz'
  have tb : (2 * C.S + 3 * C.τ + 3) * b.length ≤ ua.length :=
    le_trans (Nat.mul_le_mul_right _ hθ) hθb
  have e2 : (2 * C.S + 3 * C.τ + 3) * b.length = 2 * (C.S * b.length) + 3 * (C.τ * b.length)
      + 3 * b.length := by ring
  have e1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  have hfkw : FracPower b (ua.drop (ua.length - (C.τ + 1) * b.length)) :=
    S71.fracPower_infix hfb (List.drop_suffix _ _).isInfix
  have hkwl : (C.τ + 1) * b.length ≤ (ua.drop (ua.length - (C.τ + 1) * b.length)).length := by
    rw [List.length_drop]; omega
  have w1 : ∀ B : ℕ, (2 * C.S + 2 * C.τ + 1) * B ≤ (3 * C.S + 2 * C.τ + 3) * B :=
    fun B => Nat.mul_le_mul_right _ (by omega)
  have e := Stb.left_end_local hC d₁ d₂ (R₁ := A.drop (a + ua.length))
    (R₂ := A.drop (a + X.length + ua.length)) rfl rfl (by rw [hy₁, hy₂])
    (le_trans (w1 _) hv₁) (le_trans (w1 _) hv₂) hcan₁ hcan₂
    hb hfkw hkwl hM₁ hM₂ hPx₁ hPx₂ ho₁ ho₂
  rw [e]

theorem h71_right_one (hC : C.Axioms) (H : C.WordHyp θ A) (hSτ : C.S ≤ C.τ) {a q : ℕ}
    {ua uq b : List α} (o2 : OccAt C θ A a ua) (o3 : OccAt C θ A q uq) (haq : a < q)
    (hb : b ∈ C.Root) (hfb : FracPower b ua) (hθb : θ * b.length ≤ ua.length) :
    ∃ d : Stb.TurnData C (A.take a ++ ua.take ((C.τ + 1) * b.length))
        (win A (a + (C.τ + 1) * b.length) (q - (a + (C.τ + 1) * b.length))) uq
        (A.drop (q + uq.length)) [],
      (3 * C.S + 2 * C.τ + 3) * d.c.length ≤ d.v.length ∧
      (A.take a ++ ua.take ((C.τ + 1) * b.length)) ++ d.H ++ [] ∈ C.Can ∧
      d.x = [] ∧ d.y = [] ∧ d.P₁ = A.take q ∧ d.S₁ = A.drop (q + uq.length) ∧
      ∃ y' S', C.MaxOcc (A.take a) ([] ++ ua.take ((C.τ + 1) * b.length) ++ y') S' ∧
        y' ++ S' = d.H ++ [] ∧
        y'.length + (C.τ + 1) * b.length < ua.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
        ∃ ov, ov < (C.τ + 1) * d.c.length ∧
          (A.take a ++ [] ++ ua.take ((C.τ + 1) * b.length) ++ y').length ≤
            (d.L' ++ d.D₃).length + ov := by
  have hθ := H.θ_low
  obtain ⟨eA, hMa, -⟩ := h71_occ_norm H o2
  obtain ⟨eQ, hMq, bq, hbq, hfq, hθq, hμq⟩ := h71_occ_norm H o3
  have hBq := (hC.root_primitive bq hbq).length_pos
  have hBb := (hC.root_primitive b hb).length_pos
  have ov2 := o2.overlap hC o3 haq hb hfb hbq hfq
  have m2 : (C.τ + 1) * min b.length bq.length ≤ (C.τ + 1) * b.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  have tb : (2 * C.S + 3 * C.τ + 3) * b.length ≤ ua.length :=
    le_trans (Nat.mul_le_mul_right _ hθ) hθb
  have e1 : ∀ B : ℕ, (C.τ + 1) * B = C.τ * B + B := fun B => by ring
  have e2 : ∀ B : ℕ, (2 * C.S + 3 * C.τ + 3) * B = 2 * (C.S * B) + 3 * (C.τ * B) + 3 * B :=
    fun B => by ring
  have hτb := e1 b.length
  rw [e2] at tb
  have hAl := o3.end_le
  obtain ⟨L₂, hL₂⟩ : ∃ L₂, L₂ = (C.τ + 1) * b.length := ⟨_, rfl⟩
  rw [← hL₂]
  rw [← hL₂] at hτb
  have hkwA : win A a L₂ = ua.take L₂ := by
    have h := h71_win_win A (s := a) (i := 0) (l := L₂) (L := ua.length) (by omega)
    rw [o2.win, Nat.add_zero] at h
    rw [← h]
    simp [win]
  have hTq : A.take q = (A.take a ++ ua.take L₂) ++ win A (a + L₂) (q - (a + L₂)) := by
    rw [← hkwA, take_win, take_win]
    congr 1
    omega
  have hDa : A.drop (a + L₂) = win A (a + L₂) (q - (a + L₂)) ++ (uq ++ A.drop (q + uq.length)) := by
    have d1 := h71_drop_split A (a + L₂) (q - (a + L₂))
    rw [show a + L₂ + (q - (a + L₂)) = q by omega] at d1
    have d2 : A.drop q = uq ++ A.drop (q + uq.length) := by
      have := h71_drop_split A q uq.length
      rw [o3.win] at this
      exact this.symm
    rw [← d1, d2]
  obtain ⟨c, hc, hcl, v, hv⟩ := hC.exists_compl hbq hfq (by
    have e4 : (4 * C.S + 3 * C.τ + 4) * bq.length = 4 * (C.S * bq.length) +
        3 * (C.τ * bq.length) + 4 * bq.length := by ring
    omega)
  have hAc : A.take q ++ uq ++ A.drop (q + uq.length) ∈ C.Can := by rw [← eQ]; exact H.can
  have e4 : (4 * C.S + 3 * C.τ + 4) * bq.length = 4 * (C.S * bq.length) + 3 * (C.τ * bq.length)
      + 4 * bq.length := by ring
  rw [e4] at hμq
  have hτbq := e1 bq.length
  have hτS2 : C.τ * bq.length ≤ 2 * (C.S * bq.length) + 2 * bq.length := by
    have := Nat.mul_le_mul_right bq.length H.τ_le
    have e : (2 * C.S + 2) * bq.length = 2 * (C.S * bq.length) + 2 * bq.length := by ring
    omega
  have tq : (2 * C.S + 3 * C.τ + 3) * bq.length ≤ uq.length :=
    le_trans (Nat.mul_le_mul_right _ hθ) hθq
  rw [e2] at tq
  obtain ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T⟩ :=
    hC.lemma_4_25 c hc (A.take q) uq (A.drop (q + uq.length)) v hAc hMq hv
      (by rw [hcl]; omega) (by rw [hcl]; omega)
  have T' : C.Type2 ((A.take a ++ ua.take L₂) ++ win A (a + L₂) (q - (a + L₂)))
      (A.drop (q + uq.length)) v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' := by rw [← hTq]; exact T
  obtain ⟨M', -, hGD, hL'⟩ := hC.isolated_left T' hb (w := win A (a + L₂) (C.S * b.length))
    (S71.fracPower_infix hfb (by
      rw [← h71_win_win A (s := a) (i := L₂) (l := C.S * b.length) (L := ua.length) (by omega),
        o2.win]
      exact h71_win_infix _ _ _))
    (win_sub A le_rfl (by omega) (by omega)) (by rw [win_length (by omega)])
  let d : Stb.TurnData C (A.take a ++ ua.take L₂) (win A (a + L₂) (q - (a + L₂))) uq
      (A.drop (q + uq.length)) [] :=
    { P₁ := A.take q, x := [], y := [], S₁ := A.drop (q + uq.length), c := c, v := v, L' := L',
      D₁ := D₁, D₂ := D₂, D₃ := D₃, v' := v', E₁ := E₁, E₂ := E₂, E₃ := E₃, R' := R', H₁ := M',
      H₂ := R', hP := by rw [hTq]; simp, hS := by simp, hM := by simpa using hMq, hc := hc,
      hv := by simpa using hv, hk := by rw [hcl]; omega, T := T, hL' := hL',
      hR' := by simp }
  have hrem := d.remainder hC hSτ (K := 0) (by
    show ([] ++ uq ++ []).length + _ ≤ _
    simp only [List.nil_append, List.append_nil, Nat.zero_mul, Nat.add_zero]
    rw [hcl]
    have e5 : (4 * C.τ + 1) * bq.length = 4 * (C.τ * bq.length) + bq.length := by ring
    have hSτb : C.S * bq.length ≤ C.τ * bq.length := Nat.mul_le_mul_right _ hSτ
    omega)
  refine ⟨d, ?_, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · show _ ≤ v.length
    have hvl := hv.length
    rw [hcl] at hvl ⊢
    have e6 : (3 * C.S + 2 * C.τ + 3) * bq.length = 3 * (C.S * bq.length) +
        2 * (C.τ * bq.length) + 3 * bq.length := by ring
    have hSτb : C.S * bq.length ≤ C.τ * bq.length := Nat.mul_le_mul_right _ hSτ
    omega
  · rw [d.word_new, ← T.hres]
    exact hC.can_mem _
  ·
    have hold : C.MaxOcc (A.take a) ([] ++ ua.take L₂ ++ ua.drop L₂) (A.drop (a + ua.length)) := by
      rw [List.nil_append, List.take_append_drop]
      exact hMa
    have hyS : ua.drop L₂ ++ A.drop (a + ua.length) =
        M' ++ (D₁ ++ (uq ++ A.drop (q + uq.length))) := by
      have h1 : ua.drop L₂ ++ A.drop (a + ua.length) = A.drop (a + L₂) := by
        have h := h71_drop_split A a L₂
        have h2 := h71_drop_split A a ua.length
        rw [o2.win] at h2
        rw [hkwA] at h
        have h3 : ua.take L₂ ++ (ua.drop L₂ ++ A.drop (a + ua.length)) =
            ua.take L₂ ++ A.drop (a + L₂) := by
          rw [← List.append_assoc, List.take_append_drop, h2, h]
        exact List.append_cancel_left h3
      rw [h1, hDa, hGD]
      simp [List.append_assoc]
    have hkb : FracPower b ([] ++ ua.take L₂ ++ ua.drop L₂) := by
      rw [List.nil_append, List.take_append_drop]; exact hfb
    have hkl : (C.τ + 1) * b.length ≤ (ua.take L₂).length := by rw [List.length_take]; omega
    have hkne : ua.take L₂ ≠ [] := by
      intro h
      rw [h, List.length_nil] at hkl
      have : 0 < (C.τ + 1) * b.length := Nat.mul_pos (by omega) hBb
      omega
    obtain ⟨y', S', hMl, hM', hyl', -, ov, hov, hle⟩ := Stb.upd_left hC hc hAc hMq hv
      (by rw [hcl]; omega) (by rw [hcl]; omega) T (by rw [hcl] at hrem ⊢; exact hrem.2.1)
      (by rw [hL']; simp [List.append_assoc]) hkne hold hyS hb hkb hkl H.S_le
    rw [List.length_drop] at hyl'
    refine ⟨y', S', hM', ?_, by omega, ov, hov, by simpa [List.append_assoc] using hle⟩
    rw [← hMl]
    simp [Stb.TurnData.H, d, List.append_assoc]

theorem h71_occ_q_form (hC : C.Axioms) (H : C.WordHyp θ A) {a q : ℕ} {ua uq b G₀ : List α}
    (haq : succOf a (TState.ofWord C θ A).labels = some q)
    (o2 : OccAt C θ A a ua) (o3 : OccAt C θ A q uq) (hb : b ∈ C.Root) (hfb : FracPower b ua)
    (hθb : θ * b.length ≤ ua.length)
    (d : Stb.TurnData C (A.take a ++ ua.take ((C.τ + 1) * b.length)) G₀ uq G₁ [])
    (hdx : d.x = []) (hdy : d.y = []) (hdP : d.P₁ = A.take q)
    (hdS : d.S₁ = A.drop (q + uq.length))
    (hd : ∃ y' S', C.MaxOcc (A.take a) ([] ++ ua.take ((C.τ + 1) * b.length) ++ y') S' ∧
        y' ++ S' = d.H ++ [] ∧
        y'.length + (C.τ + 1) * b.length < ua.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
        ∃ ov, ov < (C.τ + 1) * d.c.length ∧
          (A.take a ++ [] ++ ua.take ((C.τ + 1) * b.length) ++ y').length ≤
            (d.L' ++ d.D₃).length + ov)
    {P x k y S b' : List α} (ho : ((TState.ofWord C θ A).step C q).Occ C a P x k y S b') :
    ∃ y₁, P = A.take a ∧ C.MaxOcc (A.take a) ([] ++ ua.take ((C.τ + 1) * b.length) ++ y₁) S ∧
      y₁ ++ S = d.H ++ [] ∧
      (∃ ov, ov < (C.τ + 1) * d.c.length ∧
          (A.take a ++ [] ++ ua.take ((C.τ + 1) * b.length) ++ y₁).length ≤
            (d.L' ++ d.D₃).length + ov) ∧
      x ++ k ++ y = ua.take ((C.τ + 1) * b.length) ++ y₁ := by
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hθ := H.θ_low
  have hlt := h71_lt_of_succ hC H haq
  have hqa : a ≠ q := by omega
  obtain ⟨L₂, hL₂⟩ : ∃ L₂, L₂ = (C.τ + 1) * b.length := ⟨_, rfl⟩
  obtain ⟨kw, hkw⟩ : ∃ kw, kw = ua.take L₂ := ⟨_, rfl⟩
  obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀, hu₀, ho₀, -⟩ := o2.state hC H
  obtain ⟨Pq, xq, kq, yq, Sq, bq₀, huq, hoq, -⟩ := o3.state hC H
  obtain ⟨hP₀l, hl₀⟩ := TState.ofWord_occ hC H ho₀
  obtain ⟨hPql, hlq⟩ := TState.ofWord_occ hC H hoq
  have hP₀ : P₀ = A.take a := by rw [← hP₀l]; exact hl₀.prefix_eq.symm
  have hPq : Pq = A.take q := by rw [← hPql]; exact hlq.prefix_eq.symm
  have hSq : Sq = A.drop (q + uq.length) := by
    rw [hlq.1, ← hPql, ← huq, List.append_assoc]; simp
  obtain ⟨-, hb₀, hfb₀, hkb₀⟩ := occAux_data _ _ _ ho₀
  have hfua : FracPower b₀ ua := by rw [hu₀]; exact hfb₀
  have tb : (2 * C.S + 3 * C.τ + 3) * b.length ≤ ua.length :=
    le_trans (Nat.mul_le_mul_right _ hθ) hθb
  have e1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  have e2 : (2 * C.S + 3 * C.τ + 3) * b.length = 2 * (C.S * b.length) + 3 * (C.τ * b.length)
      + 3 * b.length := by ring
  have hbl : b₀.length = b.length := hC.root_length_eq hb hb₀ hfb hfua (by omega)
  have hL₂k : L₂ ≤ k₀.length := by rw [hL₂, ← hbl]; exact hkb₀
  obtain ⟨P', x', y', S', b'', ho', -, -, -, hx', -⟩ :=
    TState.occ_step hC H.S_pos H.S_le H.τ_le hqa _ hs ho₀
  obtain ⟨-, ex, ek, -, -, -⟩ := TState.occ_unique hC ho ho'
  have hxl : x.length = x₀.length := by
    rw [ex]
    exact hx' (fun hp => succOf_asymm _ hnd haq (succOf_of_predOf hnd hp))
  obtain ⟨-, hPx⟩ := occAux_step_before (TState.ofWord C θ A).tail [] (TState.ofWord C θ A).head
    hnd (before_of_succOf _ haq) ho₀ ho
  obtain ⟨eP, ex₀⟩ := List.append_inj' hPx hxl
  rw [ek, ex₀] at ho
  rw [ek, ex₀]
  have hw1 := TState.occ_word ho
  have hw2 := TState.step_word_of_occ hC H.S_pos H.S_le H.τ_le _ hs hoq d.hc
    (by have h := d.hv; rw [hdx, hdy, List.nil_append, List.append_nil] at h; rw [← huq]; exact h)
  have hw3 : C.can (Pq ++ d.v ++ Sq) = A.take a ++ kw ++ d.H := by
    have hres := d.T.hres
    rw [hdP, hdS] at hres
    rw [hPq, hSq, hres, ← d.word_new, hkw, hL₂, List.append_nil]
  rw [hw1, hw3, eP, hP₀] at hw2
  have hkx : kw = (x₀ ++ k₀).take L₂ := by
    rw [hkw, hu₀, List.take_append_of_le_length (by simp only [List.length_append]; omega)]
  set y₁ := (x₀ ++ k₀).drop L₂ ++ y with hy₁
  have hxk : x₀ ++ k₀ ++ y = kw ++ y₁ := by
    rw [hy₁, hkx, ← List.append_assoc, List.take_append_drop]
  rw [hxk] at hw2
  have hyS : y₁ ++ S = d.H ++ [] := by
    have h : A.take a ++ (kw ++ (y₁ ++ S)) = A.take a ++ (kw ++ d.H) := by
      simpa [List.append_assoc] using hw2
    rw [List.append_nil]
    exact List.append_cancel_left (List.append_cancel_left h)
  obtain ⟨hMo, -⟩ := occAux_data _ _ _ ho
  rw [hxk, eP, hP₀] at hMo
  have hM : C.MaxOcc (A.take a) ([] ++ kw ++ y₁) S := by simpa using hMo
  have hfkw : FracPower b kw :=
    S71.fracPower_infix hfb (by rw [hkw]; exact (List.take_prefix _ _).isInfix)
  have hkwl : (C.τ + 1) * b.length ≤ kw.length := by rw [hkw, List.length_take]; omega
  subst hkw hL₂
  obtain ⟨y', S', hM', hyS', -, ov, hov, hle⟩ := hd
  have eyy := hC.maxOcc_right_unique hM hM' (hyS.trans hyS'.symm) hb hfkw hkwl
  exact ⟨y₁, eP.trans hP₀, hM, hyS, ⟨ov, hov, by rw [eyy]; exact hle⟩, hxk⟩

theorem h71_side_q_form (hC : C.Axioms) (H : C.WordHyp θ A) {a q : ℕ} {ua uq b G₀ : List α}
    (haq : succOf a (TState.ofWord C θ A).labels = some q)
    (o2 : OccAt C θ A a ua) (o3 : OccAt C θ A q uq) (hb : b ∈ C.Root) (hfb : FracPower b ua)
    (hθb : θ * b.length ≤ ua.length)
    (d : Stb.TurnData C (A.take a ++ ua.take ((C.τ + 1) * b.length)) G₀ uq G₁ [])
    (hdx : d.x = []) (hdy : d.y = []) (hdP : d.P₁ = A.take q)
    (hdS : d.S₁ = A.drop (q + uq.length))
    (hd : ∃ y' S', C.MaxOcc (A.take a) ([] ++ ua.take ((C.τ + 1) * b.length) ++ y') S' ∧
        y' ++ S' = d.H ++ [] ∧
        y'.length + (C.τ + 1) * b.length < ua.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
        ∃ ov, ov < (C.τ + 1) * d.c.length ∧
          (A.take a ++ [] ++ ua.take ((C.τ + 1) * b.length) ++ y').length ≤
            (d.L' ++ d.D₃).length + ov)
    {z : List α} {B : ℕ} (hz : (TState.ofWord C θ A).Side C [q] a z B) :
    ∃ y₁ S₁, C.MaxOcc (A.take a) ([] ++ ua.take ((C.τ + 1) * b.length) ++ y₁) S₁ ∧
      y₁ ++ S₁ = d.H ++ [] ∧
      (∃ ov, ov < (C.τ + 1) * d.c.length ∧
          (A.take a ++ [] ++ ua.take ((C.τ + 1) * b.length) ++ y₁).length ≤
            (d.L' ++ d.D₃).length + ov) ∧
      z = ua.take ((C.τ + 1) * b.length) ++ y₁ := by
  have hqa : a ≠ q := by have := h71_lt_of_succ hC H haq; omega
  rw [TState.side_of_not_mem (by simp [hqa])] at hz
  obtain ⟨P, x, k, y, S, b', ho, rfl, -⟩ := hz
  obtain ⟨y₁, -, hM, hyS, hov, hxk⟩ :=
    h71_occ_q_form hC H haq o2 o3 hb hfb hθb d hdx hdy hdP hdS hd ho
  exact ⟨y₁, S, hM, hyS, hov, hxk⟩

theorem h71_side_q_shift (hC : C.Axioms) (H : C.WordHyp θ A) (hSτ : C.S ≤ C.τ)
    {Pre X Post : List α} {N : ℕ} (hA : A = Pre ++ (List.replicate N X).flatten ++ Post)
    {a q : ℕ} {ua uq : List α}
    (haq : succOf a (TState.ofWord C θ A).labels = some q)
    (haq' : succOf (a + X.length) (TState.ofWord C θ A).labels = some (q + X.length))
    (o2 : OccAt C θ A a ua) (o3 : OccAt C θ A q uq)
    (o2' : OccAt C θ A (a + X.length) ua) (o3' : OccAt C θ A (q + X.length) uq)
    (hlo : Pre.length ≤ a) (hhi : q + X.length ≤ Pre.length + N * X.length)
    {z z' : List α} {B B' : ℕ} (hz : (TState.ofWord C θ A).Side C [q] a z B)
    (hz' : (TState.ofWord C θ A).Side C [q + X.length] (a + X.length) z' B') : z = z' := by
  obtain ⟨-, -, b, hb, hfb, hθb, -⟩ := h71_occ_norm H o2
  have hθ := H.θ_low
  have hBb := (hC.root_primitive b hb).length_pos
  have hlt := h71_lt_of_succ hC H haq
  obtain ⟨d₁, hv₁, hcan₁, hx₁, hy₁, hP₁, hS₁, hd₁⟩ := h71_right_one hC H hSτ o2 o3 hlt hb hfb hθb
  obtain ⟨d₂, hv₂, hcan₂, hx₂, hy₂, hP₂, hS₂, hd₂⟩ :=
    h71_right_one hC H hSτ o2' o3' (by omega) hb hfb hθb
  obtain ⟨y₁, S₁, hM₁, hyS₁, ho₁, rfl⟩ :=
    h71_side_q_form hC H haq o2 o3 hb hfb hθb d₁ hx₁ hy₁ hP₁ hS₁ hd₁ hz
  obtain ⟨y₂, S₂, hM₂, hyS₂, ho₂, rfl⟩ :=
    h71_side_q_form hC H haq' o2' o3' hb hfb hθb d₂ hx₂ hy₂ hP₂ hS₂ hd₂ hz'
  have tb : (2 * C.S + 3 * C.τ + 3) * b.length ≤ ua.length :=
    le_trans (Nat.mul_le_mul_right _ hθ) hθb
  have e2 : (2 * C.S + 3 * C.τ + 3) * b.length = 2 * (C.S * b.length) + 3 * (C.τ * b.length)
      + 3 * b.length := by ring
  have e1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  obtain ⟨-, -, bq, hbq, hfq, -, -⟩ := h71_occ_norm H o3
  have ov2 := o2.overlap hC o3 hlt hb hfb hbq hfq
  have m2 : (C.τ + 1) * min b.length bq.length ≤ (C.τ + 1) * b.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  have hG : win A (a + X.length + (C.τ + 1) * b.length)
      (q + X.length - (a + X.length + (C.τ + 1) * b.length)) =
      win A (a + (C.τ + 1) * b.length) (q - (a + (C.τ + 1) * b.length)) := by
    rw [show a + X.length + (C.τ + 1) * b.length = (a + (C.τ + 1) * b.length) + X.length by omega,
      show q + X.length - (a + (C.τ + 1) * b.length + X.length) =
        q - (a + (C.τ + 1) * b.length) by omega]
    exact (h71_per_win hA (by omega) (by omega)).symm
  have hfkw : FracPower b (ua.take ((C.τ + 1) * b.length)) :=
    S71.fracPower_infix hfb (List.take_prefix _ _).isInfix
  have hkwl : (C.τ + 1) * b.length ≤ (ua.take ((C.τ + 1) * b.length)).length := by
    rw [List.length_take]; omega
  have w1 : ∀ B : ℕ, (2 * C.S + 2 * C.τ + 1) * B ≤ (3 * C.S + 2 * C.τ + 3) * B :=
    fun B => Nat.mul_le_mul_right _ (by omega)
  have e := Stb.right_end_local hC d₁ d₂ (PW₁ := A.take a) (PW₂ := A.take (a + X.length))
    (Gw := win A (a + (C.τ + 1) * b.length) (q - (a + (C.τ + 1) * b.length))) rfl rfl rfl hG
    (by rw [hx₁, hx₂]) (le_trans (w1 _) hv₁) (le_trans (w1 _) hv₂) hcan₁ hcan₂ hb hfkw hkwl hM₁ hM₂ (by simp) (by simp) hyS₁ hyS₂
    (by simpa [List.append_assoc] using ho₁) (by simpa [List.append_assoc] using ho₂)
  rw [e]

end Shift

section Shift2H

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {A : List α}

theorem h71_side_nil (hC : C.Axioms) (H : C.WordHyp θ A) {a : ℕ} {ua z : List α} {B : ℕ}
    (o : OccAt C θ A a ua) (hz : (TState.ofWord C θ A).Side C [] a z B) : z = ua := by
  rw [TState.side_of_not_mem (by simp)] at hz
  obtain ⟨P, x, k, y, S, b, ho, rfl, -⟩ := hz
  obtain ⟨hPl, hl⟩ := TState.ofWord_occ hC H ho
  exact (o.unique ⟨P, S, hl, hPl⟩).symm

theorem h71_side_self (hC : C.Axioms) (H : C.WordHyp θ A) {a : ℕ} {ua z : List α} {B : ℕ}
    (o : OccAt C θ A a ua) (hz : (TState.ofWord C θ A).Side C [a] a z B) :
    ∃ P' S', C.HatOcc (A.take a) ua (A.drop (a + ua.length)) P' z S' := by
  rw [TState.side_of_mem (by simp)] at hz
  obtain ⟨P, x, k, y, S, b, P', S', ho, hh, -⟩ := hz
  have hrun : (TState.ofWord C θ A).run C ([a].erase a) = TState.ofWord C θ A := by simp [TState.run]
  rw [hrun] at ho
  obtain ⟨hPl, hl⟩ := TState.ofWord_occ hC H ho
  have hu := (o.unique ⟨P, S, hl, hPl⟩).symm
  have hP : P = A.take a := by rw [← hPl]; exact hl.prefix_eq.symm
  have hS : S = A.drop (a + ua.length) := by rw [hl.1, ← hPl, hu, List.append_assoc]; simp
  rw [hu, hP, hS] at hh
  exact ⟨P', S', hh⟩

theorem h71_succ_iff {l γ : List ℕ} {a q : ℕ} (haq : succOf a l = some q) :
    (∃ m ∈ γ, succOf a l = some m) ↔ q ∈ γ := by
  constructor
  · rintro ⟨m, hm, e⟩
    rw [haq] at e
    cases e
    exact hm
  · exact fun h => ⟨q, h, haq⟩

theorem h71_reduce (hC : C.Axioms) (H : C.WordHyp θ A) {p a q : ℕ}
    (hpa : succOf p (TState.ofWord C θ A).labels = some a)
    (haq : succOf a (TState.ofWord C θ A).labels = some q)
    {σ ρ : List ℕ} (hσ : σ.Nodup) (hρ : ρ.Nodup)
    (hσl : ∀ c ∈ σ, c ∈ (TState.ofWord C θ A).labels)
    (hρl : ∀ c ∈ ρ, c ∈ (TState.ofWord C θ A).labels)
    (cp : p ∈ σ ↔ p ∈ ρ) (ca : a ∈ σ ↔ a ∈ ρ) (cq : q ∈ σ ↔ q ∈ ρ)
    {z zρ : List α} {B Bρ : ℕ} (hz : (TState.ofWord C θ A).Side C σ a z B)
    (hzρ : (TState.ofWord C θ A).Side C ρ a zρ Bρ) : z.length = zρ.length :=
  (TState.side_congr' hC H.S_pos H.S_le H.τ_le (TState.ofWord_invG hC H) (TState.ofWord_nodup hC H)
    (TState.ofWord_bounded hC H) hpa hσ hρ hσl hρl cp ca
    ((h71_succ_iff haq).trans (cq.trans (h71_succ_iff haq).symm)) hz hzρ).2

def HatNbShift (C : RankCtx α) (θ : ℕ) (A Pre X : List α) (N : ℕ) : Prop :=
  (∃ Post, A = Pre ++ (List.replicate N X).flatten ++ Post) →
  ∀ (p a q : ℕ) (up ua uq : List α),
    succOf p (TState.ofWord C θ A).labels = some a →
    succOf a (TState.ofWord C θ A).labels = some q →
    succOf (p + X.length) (TState.ofWord C θ A).labels = some (a + X.length) →
    succOf (a + X.length) (TState.ofWord C θ A).labels = some (q + X.length) →
    OccAt C θ A p up → OccAt C θ A a ua → OccAt C θ A q uq →
    OccAt C θ A (p + X.length) up → OccAt C θ A (a + X.length) ua →
    OccAt C θ A (q + X.length) uq →
    Pre.length < p → q + X.length + uq.length < Pre.length + N * X.length →
    (∀ (z z' : List α) (B B' : ℕ), (TState.ofWord C θ A).Side C [p, a] a z B →
      (TState.ofWord C θ A).Side C [p + X.length, a + X.length] (a + X.length) z' B' →
        z.length = z'.length) ∧
    (∀ (z z' : List α) (B B' : ℕ), (TState.ofWord C θ A).Side C [a, q] a z B →
      (TState.ofWord C θ A).Side C [a + X.length, q + X.length] (a + X.length) z' B' →
        z.length = z'.length)

theorem sideShift2_of_hatNb (hC : C.Axioms) (H : C.WordHyp θ A) (hSτ : C.S ≤ C.τ)
    {Pre X : List α} {N : ℕ} (hh : HatNbShift C θ A Pre X N) : SideShift2 C θ A Pre X N := by
  intro hAex σ σ' hσ hσ' hσl hσl' p a q up ua uq h1 h2 h3 h4 o1 o2 o3 o4 o5 o6 hlo hhi cp ca cq
    z z' B B' hz hz'
  obtain ⟨Post, hA⟩ := hAex
  obtain ⟨hpa2, haq2⟩ := hh ⟨Post, hA⟩ p a q up ua uq h1 h2 h3 h4 o1 o2 o3 o4 o5 o6 hlo hhi
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hBd := TState.ofWord_bounded hC H
  have lpa := h71_lt_of_succ hC H h1
  have laq := h71_lt_of_succ hC H h2
  have mp : p ∈ (TState.ofWord C θ A).labels := succOf_mem_self _ h1
  have ma : a ∈ (TState.ofWord C θ A).labels := succOf_mem _ h1
  have mq : q ∈ (TState.ofWord C θ A).labels := succOf_mem _ h2
  have mp' : p + X.length ∈ (TState.ofWord C θ A).labels := succOf_mem_self _ h3
  have ma' : a + X.length ∈ (TState.ofWord C θ A).labels := succOf_mem _ h3
  have mq' : q + X.length ∈ (TState.ofWord C θ A).labels := succOf_mem _ h4
  have ex : ∀ (c : ℕ) (γ : List ℕ), c ∈ (TState.ofWord C θ A).labels → γ.Nodup →
      ∃ z B, (TState.ofWord C θ A).Side C γ c z B :=
    fun c γ hc hγ => TState.side_exists hC H.S_pos H.S_le H.τ_le hs hnd hBd hc hγ
  have c0 : ∀ z z' B B', (TState.ofWord C θ A).Side C [] a z B →
      (TState.ofWord C θ A).Side C [] (a + X.length) z' B' → z.length = z'.length := by
    intro z z' B B' hz hz'
    rw [h71_side_nil hC H o2 hz, h71_side_nil hC H o5 hz']
  have cA : ∀ z z' B B', (TState.ofWord C θ A).Side C [a] a z B →
      (TState.ofWord C θ A).Side C [a + X.length] (a + X.length) z' B' → z.length = z'.length := by
    intro z z' B B' hz hz'
    obtain ⟨P₁, S₁, hh₁⟩ := h71_side_self hC H o2 hz
    obtain ⟨P₂, S₂, hh₂⟩ := h71_side_self hC H o5 hz'
    rw [h71_hat_shift0 hC H hA o1 o2 o3 o4 o5 o6 lpa laq (by omega) (by omega) hh₁ hh₂]
  have cP : ∀ z z' B B', (TState.ofWord C θ A).Side C [p] a z B →
      (TState.ofWord C θ A).Side C [p + X.length] (a + X.length) z' B' → z.length = z'.length := by
    intro z z' B B' hz hz'
    rw [h71_side_p_shift hC H hSτ hA h1 h3 o1 o2 o4 o5 (by omega)
      (by have := o2.lt_end hC (by have := θ_ge H; omega) o3 laq; omega) hz hz']
  have cQ : ∀ z z' B B', (TState.ofWord C θ A).Side C [q] a z B →
      (TState.ofWord C θ A).Side C [q + X.length] (a + X.length) z' B' → z.length = z'.length := by
    intro z z' B B' hz hz'
    rw [h71_side_q_shift hC H hSτ hA h2 h4 o2 o3 o5 o6 (by omega) (by omega) hz hz']
  have add : ∀ (pp aa qq : ℕ), succOf pp (TState.ofWord C θ A).labels = some aa →
      succOf aa (TState.ofWord C θ A).labels = some qq →
      ∀ (c₁ c₂ c₃ c₄ : List ℕ), c₁.Nodup → c₂.Nodup → c₃.Nodup → c₄.Nodup →
      (∀ m ∈ c₁, m ∈ (TState.ofWord C θ A).labels) → (∀ m ∈ c₂, m ∈ (TState.ofWord C θ A).labels) →
      (∀ m ∈ c₃, m ∈ (TState.ofWord C θ A).labels) → (∀ m ∈ c₄, m ∈ (TState.ofWord C θ A).labels) →
      (aa ∈ c₁ ↔ aa ∈ c₂) → (aa ∈ c₁ ↔ aa ∈ c₃) → (aa ∈ c₁ ↔ aa ∈ c₄) →
      (pp ∈ c₁ ↔ pp ∈ c₃) → (pp ∈ c₂ ↔ pp ∈ c₄) →
      (qq ∈ c₁ ↔ qq ∈ c₂) → (qq ∈ c₃ ↔ qq ∈ c₄) →
      ∀ z₁ z₂ z₃ z₄ B₁ B₂ B₃ B₄, (TState.ofWord C θ A).Side C c₁ aa z₁ B₁ →
        (TState.ofWord C θ A).Side C c₂ aa z₂ B₂ →
        (TState.ofWord C θ A).Side C c₃ aa z₃ B₃ →
        (TState.ofWord C θ A).Side C c₄ aa z₄ B₄ →
        z₁.length + z₄.length = z₂.length + z₃.length :=
    fun pp aa qq hpb hbq c₁ c₂ c₃ c₄ n₁ n₂ n₃ n₄ l₁ l₂ l₃ l₄ a12 aUpper aTop pUpper p24 q12 q34 z₁ z₂ z₃
      z₄ B₁ B₂ B₃ B₄ s₁ s₂ s₃ s₄ =>
      TState.side_additive hC H.S_pos H.S_le H.τ_le hs hnd hBd hpb hbq n₁ n₂ n₃ n₄ l₁ l₂ l₃ l₄
        a12 aUpper aTop pUpper p24 q12 q34 s₁ s₂ s₃ s₄
  have iT : ∀ {x : ℕ} {l σ₀ : List ℕ}, x ∈ σ₀ → x ∈ l → (x ∈ σ₀ ↔ x ∈ l) :=
    fun h h' => ⟨fun _ => h', fun _ => h⟩
  have iF : ∀ {x : ℕ} {l σ₀ : List ℕ}, x ∉ σ₀ → x ∉ l → (x ∈ σ₀ ↔ x ∈ l) :=
    fun h h' => ⟨fun h2 => absurd h2 h, fun h2 => absurd h2 h'⟩
  have fin : ∀ ρ ρ' : List ℕ, ρ.Nodup → ρ'.Nodup → (∀ c ∈ ρ, c ∈ (TState.ofWord C θ A).labels) →
      (∀ c ∈ ρ', c ∈ (TState.ofWord C θ A).labels) →
      (p ∈ σ ↔ p ∈ ρ) → (a ∈ σ ↔ a ∈ ρ) → (q ∈ σ ↔ q ∈ ρ) →
      (p + X.length ∈ σ' ↔ p + X.length ∈ ρ') → (a + X.length ∈ σ' ↔ a + X.length ∈ ρ') →
      (q + X.length ∈ σ' ↔ q + X.length ∈ ρ') →
      (∀ z z' B B', (TState.ofWord C θ A).Side C ρ a z B →
        (TState.ofWord C θ A).Side C ρ' (a + X.length) z' B' → z.length = z'.length) →
      z.length = z'.length := by
    intro ρ ρ' n n' l l' c1 c2 c3 c1' c2' c3' hcore
    obtain ⟨zr, Br, hzr⟩ := ex a ρ ma n
    obtain ⟨zr', Br', hzr'⟩ := ex (a + X.length) ρ' ma' n'
    rw [h71_reduce hC H h1 h2 hσ n hσl l c1 c2 c3 hz hzr,
      h71_reduce hC H h3 h4 hσ' n' hσl' l' c1' c2' c3' hz' hzr']
    exact hcore _ _ _ _ hzr hzr'
  have sub : ∀ (l : List ℕ), (∀ c ∈ l, c = p ∨ c = a ∨ c = q) →
      ∀ c ∈ l, c ∈ (TState.ofWord C θ A).labels := by
    intro l hl c hc
    rcases hl c hc with e | e | e <;> rw [e] <;> assumption
  have sub' : ∀ (l : List ℕ), (∀ c ∈ l, c = p + X.length ∨ c = a + X.length ∨ c = q + X.length) →
      ∀ c ∈ l, c ∈ (TState.ofWord C θ A).labels := by
    intro l hl c hc
    rcases hl c hc with e | e | e <;> rw [e] <;> assumption
  by_cases hp : p ∈ σ <;> by_cases ha : a ∈ σ <;> by_cases hq : q ∈ σ
  ·
    have hp' := cp.mp hp
    have ha' := ca.mp ha
    have hq' := cq.mp hq
    apply fin [p, a, q] [p + X.length, a + X.length, q + X.length] (by simp; omega) (by simp; omega)
      (sub _ (by simp)) (sub' _ (by simp)) (iT hp (by simp)) (iT ha (by simp)) (iT hq (by simp))
      (iT hp' (by simp)) (iT ha' (by simp)) (iT hq' (by simp))
    intro z₄ z₄' B₄ B₄' s₄ s₄'
    obtain ⟨z₁, B₁, s₁⟩ := ex a [a] ma (by simp)
    obtain ⟨z₂, B₂, s₂⟩ := ex a [p, a] ma (by simp; omega)
    obtain ⟨z₃, B₃, s₃⟩ := ex a [a, q] ma (by simp; omega)
    obtain ⟨z₁', B₁', s₁'⟩ := ex (a + X.length) [a + X.length] ma' (by simp)
    obtain ⟨z₂', B₂', s₂'⟩ := ex (a + X.length) [p + X.length, a + X.length] ma' (by simp; omega)
    obtain ⟨z₃', B₃', s₃'⟩ := ex (a + X.length) [a + X.length, q + X.length] ma' (by simp; omega)
    have A1 := add p a q h1 h2 [a] [p, a] [a, q] [p, a, q] (by simp) (by simp; omega)
      (by simp; omega) (by simp; omega) (sub _ (by simp)) (sub _ (by simp)) (sub _ (by simp))
      (sub _ (by simp)) (by simp) (by simp) (by simp) (by simp; omega) (by simp)
      (by simp; omega) (by simp) _ _ _ _ _ _ _ _ s₁ s₂ s₃ s₄
    have A2 := add (p + X.length) (a + X.length) (q + X.length) h3 h4 [a + X.length]
      [p + X.length, a + X.length] [a + X.length, q + X.length]
      [p + X.length, a + X.length, q + X.length] (by simp) (by simp; omega)
      (by simp; omega) (by simp; omega) (sub' _ (by simp)) (sub' _ (by simp)) (sub' _ (by simp))
      (sub' _ (by simp)) (by simp) (by simp) (by simp) (by simp; omega) (by simp)
      (by simp; omega) (by simp) _ _ _ _ _ _ _ _ s₁' s₂' s₃' s₄'
    have e1 := cA _ _ _ _ s₁ s₁'
    have e2 := hpa2 _ _ _ _ s₂ s₂'
    have e3 := haq2 _ _ _ _ s₃ s₃'
    omega
  ·
    have hp' := cp.mp hp
    have ha' := ca.mp ha
    have hq' : q + X.length ∉ σ' := fun h => hq (cq.mpr h)
    exact fin [p, a] [p + X.length, a + X.length] (by simp; omega) (by simp; omega)
      (sub _ (by simp)) (sub' _ (by simp)) (iT hp (by simp)) (iT ha (by simp))
      (iF hq (by simp; omega)) (iT hp' (by simp)) (iT ha' (by simp)) (iF hq' (by simp; omega))
      hpa2
  ·
    have hp' := cp.mp hp
    have ha' : a + X.length ∉ σ' := fun h => ha (ca.mpr h)
    have hq' := cq.mp hq
    apply fin [p, q] [p + X.length, q + X.length] (by simp; omega) (by simp; omega)
      (sub _ (by simp)) (sub' _ (by simp)) (iT hp (by simp)) (iF ha (by simp; omega))
      (iT hq (by simp)) (iT hp' (by simp)) (iF ha' (by simp; omega)) (iT hq' (by simp))
    intro z₄ z₄' B₄ B₄' s₄ s₄'
    obtain ⟨z₁, B₁, s₁⟩ := ex a [] ma (by simp)
    obtain ⟨z₂, B₂, s₂⟩ := ex a [p] ma (by simp)
    obtain ⟨z₃, B₃, s₃⟩ := ex a [q] ma (by simp)
    obtain ⟨z₁', B₁', s₁'⟩ := ex (a + X.length) [] ma' (by simp)
    obtain ⟨z₂', B₂', s₂'⟩ := ex (a + X.length) [p + X.length] ma' (by simp)
    obtain ⟨z₃', B₃', s₃'⟩ := ex (a + X.length) [q + X.length] ma' (by simp)
    have A1 := add p a q h1 h2 [] [p] [q] [p, q] (by simp) (by simp) (by simp) (by simp; omega)
      (sub _ (by simp)) (sub _ (by simp)) (sub _ (by simp)) (sub _ (by simp))
      (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) (by simp)
      (by simp; omega) (by simp) _ _ _ _ _ _ _ _ s₁ s₂ s₃ s₄
    have A2 := add (p + X.length) (a + X.length) (q + X.length) h3 h4 [] [p + X.length]
      [q + X.length] [p + X.length, q + X.length] (by simp) (by simp) (by simp) (by simp; omega)
      (sub' _ (by simp)) (sub' _ (by simp)) (sub' _ (by simp)) (sub' _ (by simp))
      (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) (by simp)
      (by simp; omega) (by simp) _ _ _ _ _ _ _ _ s₁' s₂' s₃' s₄'
    have e1 := c0 _ _ _ _ s₁ s₁'
    have e2 := cP _ _ _ _ s₂ s₂'
    have e3 := cQ _ _ _ _ s₃ s₃'
    omega
  ·
    have hp' := cp.mp hp
    have ha' : a + X.length ∉ σ' := fun h => ha (ca.mpr h)
    have hq' : q + X.length ∉ σ' := fun h => hq (cq.mpr h)
    exact fin [p] [p + X.length] (by simp) (by simp) (sub _ (by simp)) (sub' _ (by simp))
      (iT hp (by simp)) (iF ha (by simp; omega)) (iF hq (by simp; omega)) (iT hp' (by simp))
      (iF ha' (by simp; omega)) (iF hq' (by simp; omega)) cP
  ·
    have hp' : p + X.length ∉ σ' := fun h => hp (cp.mpr h)
    have ha' := ca.mp ha
    have hq' := cq.mp hq
    exact fin [a, q] [a + X.length, q + X.length] (by simp; omega) (by simp; omega)
      (sub _ (by simp)) (sub' _ (by simp)) (iF hp (by simp; omega)) (iT ha (by simp))
      (iT hq (by simp)) (iF hp' (by simp; omega)) (iT ha' (by simp)) (iT hq' (by simp)) haq2
  ·
    have hp' : p + X.length ∉ σ' := fun h => hp (cp.mpr h)
    have ha' := ca.mp ha
    have hq' : q + X.length ∉ σ' := fun h => hq (cq.mpr h)
    exact fin [a] [a + X.length] (by simp) (by simp) (sub _ (by simp)) (sub' _ (by simp))
      (iF hp (by simp; omega)) (iT ha (by simp)) (iF hq (by simp; omega))
      (iF hp' (by simp; omega)) (iT ha' (by simp)) (iF hq' (by simp; omega)) cA
  ·
    have hp' : p + X.length ∉ σ' := fun h => hp (cp.mpr h)
    have ha' : a + X.length ∉ σ' := fun h => ha (ca.mpr h)
    have hq' := cq.mp hq
    exact fin [q] [q + X.length] (by simp) (by simp) (sub _ (by simp)) (sub' _ (by simp))
      (iF hp (by simp; omega)) (iF ha (by simp; omega)) (iT hq (by simp))
      (iF hp' (by simp; omega)) (iF ha' (by simp; omega)) (iT hq' (by simp)) cQ
  ·
    have hp' : p + X.length ∉ σ' := fun h => hp (cp.mpr h)
    have ha' : a + X.length ∉ σ' := fun h => ha (ca.mpr h)
    have hq' : q + X.length ∉ σ' := fun h => hq (cq.mpr h)
    exact fin [] [] (by simp) (by simp) (sub _ (by simp)) (sub' _ (by simp))
      (iF hp (by simp)) (iF ha (by simp)) (iF hq (by simp)) (iF hp' (by simp))
      (iF ha' (by simp)) (iF hq' (by simp)) c0

end Shift2H

end S71c

end BurnsideOdd
