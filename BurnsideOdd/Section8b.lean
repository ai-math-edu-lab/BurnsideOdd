import BurnsideOdd.Section41
import BurnsideOdd.Section3
import Mathlib.Data.Set.Finite.List

namespace BurnsideOdd

namespace S8b

theorem exists_bound {β : Type*} {S : Set β} (hS : S.Finite) (P : β → ℕ → Prop)
    (h : ∀ b ∈ S, ∃ j, P b j) : ∃ r, ∀ b ∈ S, ∃ j, j ≤ r ∧ P b j := by
  classical
  obtain ⟨r, hr⟩ :=
    (hS.image (fun b => if hb : ∃ j, P b j then Classical.choose hb else 0)).bddAbove
  refine ⟨r, fun b hb => ?_⟩
  have hex := h b hb
  refine ⟨_, hr (Set.mem_image_of_mem _ hb), ?_⟩
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem conj_pow_mem_iff {G : Type*} [Group G] {N : Subgroup G} [hN : N.Normal] (g x : G)
    (k : ℕ) : (g * x * g⁻¹) ^ k ∈ N ↔ x ^ k ∈ N := by
  rw [conj_pow]
  constructor
  · intro h
    have h2 := hN.conj_mem _ h g⁻¹
    have e : g⁻¹ * (g * x ^ k * g⁻¹) * g⁻¹⁻¹ = x ^ k := by group
    rwa [e] at h2
  · intro h
    exact hN.conj_mem _ h g

theorem pow_mem_of_equiv {G : Type*} [Group G] {N : Subgroup G} [N.Normal] {y z : G} {k : ℕ}
    (h : y⁻¹ * z ∈ N) (hz : z ^ k ∈ N) : y ^ k ∈ N := by
  have h1 : (y : G ⧸ N) = (z : G ⧸ N) := QuotientGroup.eq.mpr h
  rw [← QuotientGroup.eq_one_iff] at hz ⊢
  rw [QuotientGroup.mk_pow] at hz ⊢
  rw [h1]
  exact hz

theorem mk_conj {m : ℕ} (X W : Wd m) :
    FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) =
      FreeGroup.mk X * FreeGroup.mk W * (FreeGroup.mk X)⁻¹ := by
  rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk]

end S8b

variable {m n τ δ : ℕ} {R : ℕ∞}

namespace TowerFull

def Lemma724Pow (T : TowerFull m n τ δ R) : Prop :=
  ∀ (i : ℕ), ((i + 1 : ℕ) : ℕ∞) ≤ R → ∀ (X W : Wd m),
    X ++ W ++ FreeGroup.invRev X ∈ T.Can i → CycRed W →
    FreeOf n T.Rel (3 * τ) (i + 1) W → FreeGroup.mk W ^ n ∉ relN T.Rel (i + 1) →
    ∀ (γ : ℕ) (Tw S At : Wd m),
      (∀ K, γ ≤ K → T.can i (List.replicate K (X ++ W ++ FreeGroup.invRev X)).flatten =
        Tw ++ (List.replicate (K - γ) At).flatten ++ S) →
      (∃ g : FreeGroup (Fin m),
        g * FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈
          relN T.Rel i) →
      ∃ (γ' : ℕ) (Tw' S' : Wd m), ∀ K, γ' ≤ K →
        T.can (i + 1) (List.replicate K (X ++ W ++ FreeGroup.invRev X)).flatten =
          Tw' ++ (List.replicate (K - γ') At).flatten ++ S'

theorem lemma724Pow_of (T : TowerFull m n τ δ R) (h : T.Lemma724) : T.Lemma724Pow :=
  fun i hi X W hA hW hf hWn γ Tw S At hd hc => (h i hi X W hA hW hf hWn γ Tw S At hd hc).2

theorem pow_occ_big (T : TowerFull m n τ δ ⊤) {a : Wd m} (hp : Primitive a) (hcr : CycRed a)
    (hno : ∀ j, (List.replicate n a).flatten ∉ T.Rel j) {i : ℕ}
    (hocc : ∃ A ∈ T.Can i, (List.replicate τ a).flatten <:+: A) {N : ℕ} (hN : τ ≤ N) :
    ∃ B ∈ T.Can i, (List.replicate N a).flatten <:+: B := by
  obtain ⟨A, hA, s, t, hst⟩ := hocc
  rw [← hst] at hA
  exact ⟨_, T.pow_mem_can (rk_top i) hp hcr (fun j _ => hno j) hA hN, s, t, rfl⟩

theorem lemma_8_5_aux (T : TowerFull m n τ δ ⊤) (hspec : T.toTower.RelSpec) (hτ : 2 ≤ τ)
    (hn : 1 ≤ n) : ∀ (L : ℕ) (a : Wd m), a.length ≤ L → Primitive a →
      (∀ i, ∃ A ∈ T.Can i, (List.replicate τ a).flatten <:+: A) →
      ∃ r, (List.replicate n a).flatten ∈ T.Rel r := by
  intro L
  induction L with
  | zero =>
    intro a hL hp _
    have := hp.length_pos
    omega
  | succ L ih =>
    intro a hL hp hocc
    by_contra hno'
    have hno : ∀ j, (List.replicate n a).flatten ∉ T.Rel j := fun j hj => hno' ⟨j, hj⟩
    obtain ⟨A0, hA0, hin0⟩ := hocc 0
    have hcr : CycRed a := T.toTower.isReduced_append_self_of_pow hτ (rk_top 0) hin0 hA0
    have hpos := hp.length_pos
    rcases Nat.lt_or_ge a.length 2 with h1 | h2
    ·
      have hl : a.length = 1 := by omega
      apply hno 1
      rw [(hspec 1).1 rfl]
      exact ⟨a, rfl, S41.cycRed_pow hcr n, hl⟩
    ·
      obtain ⟨r₀, hr₀⟩ := S8b.exists_bound (List.finite_length_le (Fin m × Bool) a.length)
        (fun b j => CycRed b → Primitive b → CycContains a (List.replicate τ b).flatten →
          1 ≤ j ∧ (List.replicate n b).flatten ∈ T.Rel j)
        (by
          intro b _
          by_cases hc : CycRed b ∧ Primitive b ∧ CycContains a (List.replicate τ b).flatten
          · obtain ⟨-, hpb, hcc⟩ := hc
            have hbl := hcc.length_le
            rw [length_flatten_replicate] at hbl
            have hbpos := hpb.length_pos
            have m1 : 2 * b.length ≤ τ * b.length := Nat.mul_le_mul_right _ hτ
            have hbL : b.length ≤ L := by omega
            have hoccb : ∀ i, ∃ B ∈ T.Can i, (List.replicate τ b).flatten <:+: B := by
              intro i
              obtain ⟨A, hA, hin⟩ := hocc i
              have p : (List.replicate 2 a).flatten <+: (List.replicate τ a).flatten :=
                S41.pow_prefix_pow a hτ
              rw [S41.pow_two] at p
              exact ⟨A, hA, (hcc.infix_double.trans p.isInfix).trans hin⟩
            obtain ⟨j, hj⟩ := ih b hbL hpb hoccb
            refine ⟨j, fun _ _ _ => ⟨?_, hj⟩⟩
            rcases Nat.eq_zero_or_pos j with h0 | h0
            · exfalso
              rw [h0, T.ih3_zero] at hj
              exact S41.pow_ne_nil (List.length_pos_iff.mp hbpos) hn
                (Set.mem_singleton_iff.mp hj)
            · exact h0
          · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc⟩)
      apply hno (r₀ + 3)
      rw [T.toTower.relSpec_ge3 r₀ (hspec (r₀ + 3))]
      refine ⟨a, rfl, ?_, hp, ?_⟩
      · refine (T.toTower.mem_cycl_succ (r₀ + 1) _).mpr
          ⟨S41.cycRed_pow hcr n, ?_, a, n, hn, hp, rfl, fun j _ => hno j⟩
        rw [S41.pow_mul]
        exact T.pow_occ_big hp hcr hno (hocc (r₀ + 1 + 1)) (Nat.le_mul_of_pos_right τ hn)
      · intro b hcb hpb hcc
        have hbl := hcc.length_le
        rw [length_flatten_replicate] at hbl
        have m1 : 1 * b.length ≤ τ * b.length := Nat.mul_le_mul_right _ (by omega)
        obtain ⟨j, hj, hP⟩ := hr₀ b (show b.length ≤ a.length by omega)
        obtain ⟨hj1, hjr⟩ := hP hcb hpb hcc
        exact ⟨j, hj1, by omega, hjr⟩

theorem lemma_8_5 (T : TowerFull m n τ δ ⊤) (hspec : T.toTower.RelSpec) (hτ : 2 ≤ τ)
    (hn : 1 ≤ n) : T.toTower.Lemma85 :=
  fun a hp hocc => T.lemma_8_5_aux hspec hτ hn a.length a le_rfl hp hocc

theorem exists_free_rank (T : TowerFull m n τ δ ⊤) (hτ : 1 ≤ τ) {W : Wd m}
    (hW : FreeGroup.IsReduced W) :
    ∃ i₀, ∀ j, i₀ ≤ j → FreeOf n T.Rel (3 * τ) (j + 1) W := by
  obtain ⟨r, hr⟩ := S8b.exists_bound (List.finite_length_le (Fin m × Bool) W.length)
    (fun b k => ∀ j, (List.replicate n b).flatten ∈ T.Rel j → j ≤ k)
    (by
      intro b _
      by_cases h : ∃ j₀, (List.replicate n b).flatten ∈ T.Rel j₀
      · obtain ⟨j₀, hj₀⟩ := h
        refine ⟨j₀, fun j hj => ?_⟩
        by_contra hlt
        exact Set.disjoint_left.mp (T.ih3_disj j j₀ le_top le_top (by omega)) hj hj₀
      · exact ⟨0, fun j hj => absurd ⟨j, hj⟩ h⟩)
  refine ⟨r, fun j hj => ⟨hW, fun b hb hin => ?_⟩⟩
  have hl := hin.length_le
  rw [length_flatten_replicate] at hl
  have m1 : 1 * b.length ≤ (3 * τ) * b.length := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨k, hk, hP⟩ := hr b (show b.length ≤ W.length by omega)
  have := hP (j + 1) hb
  omega

theorem prop_8_6_core (T : TowerFull m n τ δ ⊤) (hspec : T.toTower.RelSpec) (hτ : 2 ≤ τ)
    (hn : 1 ≤ n) (h724 : T.Lemma724Pow) {X W : Wd m}
    (hA : ∀ i, X ++ W ++ FreeGroup.invRev X ∈ T.Can i) (hW : CycRed W) :
    ∃ r, FreeGroup.mk W ^ n ∈ T.toTower.N r := by
  by_contra hno'
  have hno : ∀ r, FreeGroup.mk W ^ n ∉ T.toTower.N r := fun r hr => hno' ⟨r, hr⟩
  have hAno : ∀ r, FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) ^ n ∉ T.toTower.N r := by
    intro r h
    rw [S8b.mk_conj] at h
    exact hno r ((S8b.conj_pow_mem_iff _ _ n).mp h)
  have hWred : FreeGroup.IsReduced W := FreeGroup.IsReduced.infix hW ⟨[], W, by simp⟩
  obtain ⟨i₀, hfree⟩ := T.exists_free_rank (by omega) hWred
  obtain ⟨K, M₀, W', Z, At, hKM, hdisp, g, hg⟩ := T.ih13 i₀ le_top _ (hAno i₀)
  have hg0 : g * FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈
      T.toTower.N i₀ := hg
  have shape : ∀ k, ∃ (γ : ℕ) (Tw S : Wd m), ∀ K', γ ≤ K' →
      T.can (i₀ + k) (List.replicate K' (X ++ W ++ FreeGroup.invRev X)).flatten =
        Tw ++ (List.replicate (K' - γ) At).flatten ++ S := by
    intro k
    induction k with
    | zero =>
      refine ⟨M₀, W' ++ (List.replicate (M₀ - K) At).flatten, Z, fun K' hK' => ?_⟩
      rw [Nat.add_zero, hdisp K' hK']
      have e : K' - K = (M₀ - K) + (K' - M₀) := by omega
      rw [e, flatten_replicate_add]
      simp only [List.append_assoc]
    | succ k ih =>
      obtain ⟨γ, Tw, S, hs⟩ := ih
      exact h724 (i₀ + k) le_top X W (hA _) hW (hfree _ (by omega))
        (hno (i₀ + k + 1)) γ Tw S At hs
        ⟨g, T.toTower.N_mono (Nat.le_add_right i₀ k) hg0⟩
  have occAt : ∀ i, ∃ B ∈ T.Can i, (List.replicate τ At).flatten <:+: B := by
    intro i
    obtain ⟨γ, Tw, S, hs⟩ := shape i
    have hmem := T.toTower.can_mem (i₀ + i) le_top
      (List.replicate (γ + τ) (X ++ W ++ FreeGroup.invRev X)).flatten
    rw [hs (γ + τ) (by omega), Nat.add_sub_cancel_left] at hmem
    exact ⟨_, T.toTower.can_mono_mem (by omega : i ≤ i₀ + i) le_top hmem, Tw, S, rfl⟩
  by_cases hAt : At = []
  ·
    apply hAno i₀
    rw [hAt, ← FreeGroup.one_eq_mk, inv_one, mul_one] at hg0
    have h3 := Subgroup.pow_mem _ hg0 n
    exact (S8b.conj_pow_mem_iff g _ n).mp h3
  obtain ⟨c, k, hpc, hk, hAtc⟩ := S41.exists_primitive_root _ At (Nat.le_refl _) hAt
  have occc : ∀ i, ∃ B ∈ T.Can i, (List.replicate τ c).flatten <:+: B := by
    intro i
    obtain ⟨B, hB, hin⟩ := occAt i
    refine ⟨B, hB, ?_⟩
    have p : (List.replicate τ c).flatten <+: (List.replicate τ At).flatten := by
      rw [hAtc, S41.pow_mul]
      exact S41.pow_prefix_pow c (Nat.le_mul_of_pos_right τ hk)
    exact p.isInfix.trans hin
  obtain ⟨r', hr'⟩ := T.lemma_8_5 hspec hτ hn c hpc occc
  have hc : FreeGroup.mk c ^ n ∈ T.toTower.N r' := by
    rw [← Tower.mk_flatten_replicate]
    unfold Tower.N relN
    apply Subgroup.subset_normalClosure
    exact ⟨_, ⟨r', le_rfl, hr'⟩, rfl⟩
  have hAt_pow : FreeGroup.mk At ^ n ∈ T.toTower.N r' := by
    rw [hAtc, Tower.mk_flatten_replicate, ← pow_mul, Nat.mul_comm k n, pow_mul]
    exact Subgroup.pow_mem _ hc k
  have hgM : g * FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈
      T.toTower.N (max r' i₀) := T.toTower.N_mono (Nat.le_max_right _ _) hg0
  have hAtM : FreeGroup.mk At ^ n ∈ T.toTower.N (max r' i₀) :=
    T.toTower.N_mono (Nat.le_max_left _ _) hAt_pow
  have hequiv : (g * FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) * g⁻¹)⁻¹ * FreeGroup.mk At ∈
      T.toTower.N (max r' i₀) := by
    have e : (g * FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) * g⁻¹)⁻¹ * FreeGroup.mk At =
        (g * FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) * g⁻¹)⁻¹ *
          (g * FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) * g⁻¹ * (FreeGroup.mk At)⁻¹)⁻¹ *
            (g * FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) * g⁻¹)⁻¹⁻¹ := by
      group
    rw [e]
    exact Subgroup.Normal.conj_mem inferInstance _ (inv_mem hgM) _
  have key : (g * FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) * g⁻¹) ^ n ∈
      T.toTower.N (max r' i₀) := S8b.pow_mem_of_equiv hequiv hAtM
  exact hAno (max r' i₀) ((S8b.conj_pow_mem_iff g _ n).mp key)

theorem prop_8_6_lit (T : TowerFull m n τ δ ⊤) (hspec : T.toTower.RelSpec) (hτ : 2 ≤ τ)
    (hn : 10 * τ + 10 ≤ n) (h724 : T.Lemma724Pow) : T.toTower.Prop86Lit := by
  intro X W _ _
  have hn1 : 1 ≤ n := by omega
  obtain ⟨r₀, hr₀⟩ := T.toTower.prop_8_2 hn (X ++ W ++ FreeGroup.invRev X)
  have hall := T.toTower.stable_mem hr₀
  have hred : FreeGroup.IsReduced (T.can r₀ (X ++ W ++ FreeGroup.invRev X)) :=
    T.toTower.mem_can_isReduced (rk_top 0) (hall 0)
  obtain ⟨X', hX'⟩ : ∃ X' : Wd m,
      X' = FreeGroup.reduceCyclically.conjugator (T.can r₀ (X ++ W ++ FreeGroup.invRev X)) :=
    ⟨_, rfl⟩
  obtain ⟨W', hW'⟩ : ∃ W' : Wd m,
      W' = FreeGroup.reduceCyclically (T.can r₀ (X ++ W ++ FreeGroup.invRev X)) := ⟨_, rfl⟩
  have eq : X' ++ W' ++ FreeGroup.invRev X' = T.can r₀ (X ++ W ++ FreeGroup.invRev X) := by
    rw [hX', hW']
    exact FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically _
  have hcyc : CycRed W' := by
    rw [hW']
    exact cycRed_of_isCyclicallyReduced (FreeGroup.reduceCyclically.isCyclicallyReduced hred)
  obtain ⟨r, hr⟩ := T.prop_8_6_core hspec hτ hn1 h724 (X := X') (W := W')
    (fun i => by rw [eq]; exact hall i) hcyc
  have h1 : FreeGroup.mk (T.can r₀ (X ++ W ++ FreeGroup.invRev X)) ^ n ∈ T.toTower.N r := by
    rw [← eq, S8b.mk_conj]
    exact (S8b.conj_pow_mem_iff _ _ n).mpr hr
  have hequiv := T.toTower.can_equiv (rk_top r₀) (X ++ W ++ FreeGroup.invRev X)
  have h2 : FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) ^ n ∈ T.toTower.N (max r r₀) :=
    S8b.pow_mem_of_equiv (T.toTower.N_mono (Nat.le_max_right _ _) hequiv)
      (T.toTower.N_mono (Nat.le_max_left _ _) h1)
  refine ⟨max r r₀, ?_⟩
  rw [S8b.mk_conj] at h2
  exact (S8b.conj_pow_mem_iff _ _ n).mp h2

theorem prop_8_6 (T : TowerFull m n τ δ ⊤) (hspec : T.toTower.RelSpec) (hτ : 2 ≤ τ)
    (hn : 10 * τ + 10 ≤ n) (h724 : T.Lemma724Pow) : T.toTower.Prop86 :=
  T.toTower.prop86_of_lit (T.prop_8_6_lit hspec hτ hn h724)

theorem infinite_burnside_of_pow (T : TowerFull m n τ δ ⊤) (hm : 2 ≤ m)
    (hn : 10 * τ + 10 ≤ n) (hτ : 2 ≤ τ) (hspec : T.toTower.RelSpec)
    (h724 : T.Lemma724Pow) : Infinite (Burnside m n) :=
  T.toTower.infinite_burnside hm hn (T.prop_8_6 hspec hτ hn h724)

theorem infinite_burnside (T : TowerFull m n τ δ ⊤) (hm : 2 ≤ m) (hn : 10 * τ + 10 ≤ n)
    (hτ : 2 ≤ τ) (hspec : T.toTower.RelSpec) (h724 : T.Lemma724) : Infinite (Burnside m n) :=
  T.infinite_burnside_of_pow hm hn hτ hspec (T.lemma724Pow_of h724)

end TowerFull

end BurnsideOdd
