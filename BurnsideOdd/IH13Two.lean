import BurnsideOdd.IH13C
import BurnsideOdd.Rank2
import BurnsideOdd.Prop719Act

namespace BurnsideOdd

namespace Final

open S72 S72c S72e

set_option linter.unusedSectionVars false

section TowerLevel

variable {m n τ δ : ℕ} {R : ℕ∞}

def Cor714For (T : Tower m n τ δ R) (i κ : ℕ) (C : Wd m) : Prop :=
  Primitive C → FreeGroup.IsReduced (C ++ C) →
    (∀ j, 1 ≤ j → j ≤ i + 1 → (List.replicate n C).flatten ∉ T.Rel j) →
    ∀ (L Rw : Wd m) (N₀ : ℕ),
    (∀ N, N₀ ≤ N → L ++ (List.replicate N C).flatten ++ Rw ∈ SCanAt T κ i) →
    ∃ (γ N₁ : ℕ) (Lt Rt' Y : Wd m),
      (∀ N, N₁ ≤ N → T.can (i + 1) (L ++ (List.replicate N C).flatten ++ Rw) =
        Lt ++ (List.replicate (N - γ) Y).flatten ++ Rt') ∧
      Conj (relN T.Rel (i + 1)) C Y

theorem cor714For_of {T : Tower m n τ δ R} {i κ : ℕ} (h : S71c.Cor714AtK T i κ) (C : Wd m) :
    Cor714For T i κ C :=
  fun hp hcr hrel L Rw N₀ hs => h L Rw C N₀ hp hcr hrel hs

theorem case_twoW (T : Tower m n τ 0 R) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    {th : ℕ} (hth : 3 * τ + 2 ≤ th) {i : ℕ} (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R)
    {Bt : Wd m} (hBc : Bt ∈ T.Cycl i)
    (hBn : FreeGroup.mk Bt ^ n ∉ relN T.Rel (i + 1))
    (hbd : ∀ K, 1 ≤ K → Bounded T (i + 1) th (List.replicate K Bt).flatten)
    (h714 : ∀ ρ : Wd m, Primitive ρ → FreeGroup.IsReduced (ρ ++ ρ) →
      (∃ Lw Rw : Wd m, Lw ++ (List.replicate τ ρ).flatten ++ Rw ∈ T.Can i) →
      (∃ j, 1 ≤ j ∧ Bt = (List.replicate j ρ).flatten) → Cor714For T i (th + τ) ρ) :
    ∃ (γ : ℕ) (Lw Rw Xt : Wd m),
      (∀ K, γ ≤ K → T.can (i + 1) (List.replicate K Bt).flatten =
        Lw ++ (List.replicate (K - γ) Xt).flatten ++ Rw) ∧
      Conj (relN T.Rel (i + 1)) Bt Xt := by
  classical
  have hi : (i : ℕ∞) ≤ R := rk_pred hi1
  have h3 : T.IH3At (i + 1) := T.ih3At (by omega) hi1
  have hBne : Bt ≠ [] := ne_nil_of_pow_not_mem hBn
  obtain ⟨ρ, k, hρ, hk, hBρ⟩ := S41.exists_primitive_root _ Bt (le_refl _) hBne
  have hpowk : ∀ L, (List.replicate L Bt).flatten = (List.replicate (L * k) ρ).flatten := by
    intro L; rw [hBρ, S41.pow_mul]
  have hρne : ρ ≠ [] := List.length_pos_iff.mp hρ.length_pos
  have hρN : FreeGroup.mk ρ ^ n ∉ relN T.Rel (i + 1) := by
    intro h
    apply hBn
    rw [hBρ, mk_pow_flatten, ← pow_mul, mul_comm, pow_mul]
    exact Subgroup.pow_mem _ h _
  have hρrel : ∀ l, l ≤ i + 1 → (List.replicate n ρ).flatten ∉ T.Rel l := by
    intro l hl hmem
    apply hρN
    rw [← mk_pow_flatten]
    exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨l, hl, hmem⟩)
  have hρρ : FreeGroup.IsReduced (ρ ++ ρ) := by
    have h : FreeGroup.IsReduced (Bt ++ Bt) := cycRed_of_cycl T hBc
    apply h.infix
    rw [← S41.pow_two, ← S41.pow_two, hpowk]
    exact (TowerFull.pow_prefix_le (by omega)).isInfix
  obtain ⟨Lw, Rw, hw⟩ := cycl_witness T hBc
  have hτk : τ ≤ τ * k := Nat.le_mul_of_pos_right τ hk
  have hw' : Lw ++ (List.replicate τ ρ).flatten ++
      ((List.replicate (τ * k - τ) ρ).flatten ++ Rw) ∈ T.Can i := by
    rw [hpowk, show τ * k = τ + (τ * k - τ) by omega, rp_add] at hw
    simpa only [List.append_assoc] using hw
  obtain ⟨E₃, V, P, D₃, fE, fD, hVl, hPl, hmid, hform⟩ :=
    pow_form T h7 h11 h12 hi1 hρ hρρ hρrel hw'
  have hscan : ∀ N, τ + 2 ≤ N →
      (E₃ ++ V) ++ (List.replicate N ρ).flatten ++ (P ++ D₃) ∈ SCanAt T (th + τ) i := by
    intro N hN
    refine ⟨(hform N (by omega)).2, ?_⟩
    have hbdN : Bounded T (i + 1) th (List.replicate (N + 2 * τ) ρ).flatten := by
      apply bounded_infix (hbd (N + 2 * τ) (by omega))
      rw [hpowk]
      exact (TowerFull.pow_prefix_le (Nat.le_mul_of_pos_right _ hk)).isInfix
    have hb := bounded_mid T h3 hρne hρN fE fD hVl hPl (hmid N) hbdN (by omega) (by omega)
    have e : (E₃ ++ V) ++ (List.replicate N ρ).flatten ++ (P ++ D₃) =
        E₃ ++ (V ++ (List.replicate N ρ).flatten ++ P) ++ D₃ := by
      simp only [List.append_assoc]
    rw [e]
    exact hb
  obtain ⟨γ, N₁, Lt, Rt', Y, hY, hconjY⟩ :=
    h714 ρ hρ hρρ ⟨Lw, _, hw'⟩ ⟨k, hk, hBρ⟩ hρ hρρ (fun j _ hj => hρrel j hj) (E₃ ++ V) (P ++ D₃)
      (τ + 2) hscan
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = N₁ + γ + 3 * τ + 2 := ⟨_, rfl⟩
  have hK₀k : K₀ ≤ K₀ * k := Nat.le_mul_of_pos_right _ hk
  refine ⟨K₀, Lt, (List.replicate (K₀ * k - 2 * τ - γ) Y).flatten ++ Rt',
    (List.replicate k Y).flatten, ?_, ?_⟩
  · intro K hK
    have hKk : K * k = (K - K₀) * k + K₀ * k := by
      rw [← Nat.add_mul]; congr 1; omega
    have hKk' : K₀ * k ≤ K * k := Nat.mul_le_mul_right _ hK
    rw [T.can_succ i hi1, hpowk, show K * k = (K * k - 2 * τ) + 2 * τ by omega,
      (hform _ (by omega)).1, hY _ (by omega), S41.pow_mul,
      show K * k - 2 * τ - γ = (K - K₀) * k + (K₀ * k - 2 * τ - γ) by omega, rp_add]
    simp only [List.append_assoc]
  · rw [hBρ]
    exact conj_pow' hconjY k

theorem prop_7_26W (T : Tower m n τ 0 R) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hτ : 2 ≤ τ) (hn : 34 * τ + 6 ≤ n) {i : ℕ} (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R) {t : ℕ}
    (ht : 3 * τ + 2 ≤ t) (hUpper : IH13At T i) (h725 : L725P T i t) {A : Wd m}
    (hAn : FreeGroup.mk A ^ n ∉ relN T.Rel (i + 1))
    (h714 : ∀ ρ : Wd m, Primitive ρ → FreeGroup.IsReduced (ρ ++ ρ) →
      (∃ Lw Rw : Wd m, Lw ++ (List.replicate τ ρ).flatten ++ Rw ∈ T.Can i) →
      (∃ j, 1 ≤ j ∧ Conj (relN T.Rel (i + 1)) A (List.replicate j ρ).flatten) →
      Cor714For T i (t + τ) ρ) :
    ∃ (K M₀ : ℕ) (W Z At : Wd m), K ≤ M₀ ∧
      (∀ M, M₀ ≤ M → T.can (i + 1) (List.replicate M A).flatten =
        W ++ (List.replicate (M - K) At).flatten ++ Z) ∧
      ∃ g : FreeGroup (Fin m),
        g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈ relN T.Rel (i + 1) := by
  have hi : (i : ℕ∞) ≤ R := rk_pred hi1
  have hle : relN T.Rel i ≤ relN T.Rel (i + 1) := T.N_mono (Nat.le_succ i)
  obtain ⟨K, M₀, W, Z, At₀, hKM, hcan, hconj0⟩ := hUpper A (fun h => hAn (hle h))
  have hconj0' : Conj (relN T.Rel (i + 1)) A At₀ := conj_mono hle hconj0
  have hAt₀n : FreeGroup.mk At₀ ^ n ∉ relN T.Rel (i + 1) := fun h =>
    hAn (conj_pow_mem hconj0' h)
  have hcyc : At₀ ∈ T.Cycl i := cycl_of_ihUpper T hi hKM hcan (fun h => hAt₀n (hle h))
  obtain ⟨Bt, hconjB, halt⟩ := h725 At₀ hcyc hAt₀n
  have hconjAB : Conj (relN T.Rel (i + 1)) A Bt := conj_trans hconj0' hconjB
  have hBn : FreeGroup.mk Bt ^ n ∉ relN T.Rel (i + 1) := fun h =>
    hAn (conj_pow_mem hconjAB h)
  obtain ⟨γ, Lw, Rw, Xt, hshape, hconjBX⟩ : ∃ (γ : ℕ) (Lw Rw Xt : Wd m),
      (∀ K, γ ≤ K → T.can (i + 1) (List.replicate K Bt).flatten =
        Lw ++ (List.replicate (K - γ) Xt).flatten ++ Rw) ∧
      Conj (relN T.Rel (i + 1)) Bt Xt := by
    rcases halt with ⟨hBc, X, W', hBdef, hW, hWf⟩ | ⟨hBc, hbd⟩
    · subst hBdef
      exact case_one T h7 h11 h12 hτ hn hi1 hUpper hBc hW hWf hBn
    · refine case_twoW T h7 h11 h12 ht hi1 hBc hBn hbd fun ρ hp hr hw ⟨j, hj, hB⟩ => ?_
      exact h714 ρ hp hr hw ⟨j, hj, by rw [← hB]; exact hconjAB⟩
  have hconjAX : Conj (relN T.Rel (i + 1)) A Xt := conj_trans hconjAB hconjBX
  have hXn : FreeGroup.mk Xt ^ n ∉ relN T.Rel (i + 1) := fun h =>
    hAn (conj_pow_mem hconjAX h)
  obtain ⟨K₀, W₀, Z₀, hfin⟩ := shape_of_conj T h7 h11 h12 hi1 hshape hXn hconjAB
  exact ⟨K₀, K₀, W₀, Z₀, Xt, le_refl _, hfin, hconjAX⟩

end TowerLevel

section Concrete

open RankR Ind S71 S71b S71c L510

variable {m n τ k : ℕ}

theorem rankStepT_act (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n)
    (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo k) (hlow : k ≤ 1 → S71d.SidesFree T)
    (ih11 : IH11C T) (H : P719a.Prop719Act T (DF T)) :
    RankStepT T (S71d.withDecQ T (DF T) (S71d.Fr T (DF T))) := by
  have c1 := comp_can_ext T (T.dec k)
  have i1 := comp_ih1 T (T.dec k)
  have i2 := comp_ih2 T (T.dec k) hτ (by omega)
  have i6 := comp_ih6 T (T.dec k) hτ hn hodd hT
  have i7 := comp_ih7 T (T.dec k) hτ hn hodd hT
  have i8 := comp_ih8 T (T.dec k) hτ hn hodd hT
  have iBase := comp_ihBase T (T.dec k) hτ hn hodd hT
  have HX : S71d.ExtraLetterWith T (DF T) (S71d.Fr T (DF T)) := by
    rcases Nat.lt_or_ge k 2 with hk | hk
    · exact S71d.extraLetter_of_sidesFree T (DF T) (by omega) i2 (hlow (by omega))
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      exact S71d.extraLetter_of_relSpec T (DF T) (by omega) (by omega) (comp_relSpec T _) i2
  have hg := fun A B (hA : A ∈ (DF T).Can) (hB : B ∈ (DF T).Can) =>
    S71d.selDecQ_good T (DF T) (S71d.Fr T (DF T)) (fun u v hu hv => S71d.fr_infix T (DF T) hu hv)
      (fun u hu => hu) c1 i1 i2 i6 i7 i8 (P719a.dec719_of_act T (DF T) c1 i2 H)
      (P719a.sidesQ_fr T (DF T) i2) HX hA hB
  have hMid : ∀ A B, A ∈ (S71d.withDecQ T (DF T) (S71d.Fr T (DF T))).Can →
      B ∈ (S71d.withDecQ T (DF T) (S71d.Fr T (DF T))).Can →
      ((S71d.withDecQ T (DF T) (S71d.Fr T (DF T))).dec A B).Holds n τ 0
        (setData T (S71d.withDecQ T (DF T) (S71d.Fr T (DF T)))).Rel
        (S71d.withDecQ T (DF T) (S71d.Fr T (DF T))).can (k + 1) A B :=
    fun A B hA hB => (hg A B hA hB).1.1
  exact
  { relSpec := compQ_relSpec T (T.dec k) _
    can_ext := compQ_can_ext T (T.dec k) _
    ih1 := compQ_ih1 T (T.dec k) _
    ih2 := compQ_ih2 T (T.dec k) _ hτ (by omega)
    ih4 := compQ_ih4 T (T.dec k) _ hτ hn hodd hT
    ih6 := compQ_ih6 T (T.dec k) _ hτ hn hodd hT
    ih7 := compQ_ih7 T (T.dec k) _ hτ hn hodd hT
    ih8 := compQ_ih8 T (T.dec k) _ hτ hn hodd hT
    ih10 := hMid
    ih10_succ := fun A B hA hB => (hg A B hA hB).1.2
    ih11 := ih11
    ih12 := Ind12.ih12_of_others T hT (S71d.withDecQ T (DF T) (S71d.Fr T (DF T))) c1 i1 i6 i8 iBase
      hMid (P719a.tailFree_of_act T (DF T) c1 i2 H) }

theorem std_inv_of (T : TowerFull m n τ 0 (k : ℕ∞)) (hC : (ctxR T).Axioms) (hτ : 4 ≤ τ)
    (hn : 36 * τ + 16 ≤ n) {X : Wd m} (hp : Primitive X)
    (htop : (List.replicate n X).flatten ∉ relDef T) (h78i : R78 (ctxR T) (FreeGroup.invRev X)) :
    Std (ctxR T) (5 * τ + 3) (thr n τ) mSeq (winv (ctxR T).inv X) := by
  rw [ctxR_winv]
  exact std_of T hτ hn (S41.primitive_invRev hp) (Rank2.htop_inv T hC htop) h78i

theorem cor714For_r78 (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)
    (hτ : 5 ≤ τ) (hn : 36 * τ + 16 ≤ n) {κ : ℕ} (hκ : κ + (7 * τ + 4) ≤ n)
    (hbr : ∀ A, A ∈ SCanAt (setData T (rankData T (tieCR T) dec)).toTower κ k →
      (setData T (rankData T (tieCR T) dec)).can (k + 1) A = canRw T (tieCR T) A)
    {X : Wd m} (h78 : R78 (ctxR T) X) (h78i : R78 (ctxR T) (FreeGroup.invRev X)) :
    Cor714For (setData T (rankData T (tieCR T) dec)).toTower k κ X := by
  intro hp hcr hrel L Rw N₀ hscan
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hSτ : (ctxR T).S ≤ (ctxR T).τ := by rw [ctxR_S, ctxR_τ]
  have htop : (List.replicate n X).flatten ∉ relDef T := by
    have := hrel (k + 1) (by omega) le_rfl
    rwa [show (setData T (rankData T (tieCR T) dec)).toTower.Rel (k + 1) = relDef T from
      setData_rel_succ T _] at this
  have hsc : ∀ N, N₀ ≤ N → L ++ (List.replicate N X).flatten ++ Rw ∈ S47.SCan (ctxR T) (κ : ℚ) :=
    fun N hN => scanAt_sub T (tieCR T) dec (hscan N hN)
  have HA : ∀ N, max N₀ 16 ≤ N →
      (ctxR T).WordHyp (5 * τ + 3) (L ++ (List.replicate N X).flatten ++ Rw) := by
    intro N hN
    refine wordHyp_of_scan rfl (by rw [ctxR_τ]; omega) ?_ (hsc N (by omega))
    rw [ctxR_τ, ctxR_n]
    exact_mod_cast hκ
  have K := std_of T (by omega) hn hp htop h78
  have Ki := std_inv_of T hC (by omega) hn hp htop h78i
  have K₀ := ctxR_std T (by omega) (by omega)
  have NB : Named8 (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) X (tieCR T) :=
    ⟨K₀, ctxR_can_winv T, ctxR_tri_winv T, right8_of hC hSτ K,
      L510.left712At_of_right K₀ (ctxR_can_winv T) (ctxR_tri_winv T) (right8_of hC hSτ Ki),
      L510.tieAgree_tieCR T (by omega) (by omega) 0 _, Thin.thinR_tower T hτ (by omega) K 0 _,
      Thin.thinL_tower T hτ (by omega) Ki 0 _⟩
  obtain ⟨γ, N₂, Lt, Rt, Y, hcj, hY⟩ := cor_7_14_8 hC hSτ K NB (N₁ := max N₀ 16) HA
  refine ⟨γ, max N₂ (max N₀ 16), Lt, Rt, Y, fun N hN => ?_, conj_of_cjR T (tieCR T) dec hcj⟩
  rw [hbr _ (hscan N (by omega))]
  exact hY N (by omega)

theorem sidesFree_of_inv (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 2 ≤ τ) (hI : S71d.Inv T) :
    k ≤ 1 → S71d.SidesFree T := by
  intro hk
  rcases Nat.lt_or_ge k 1 with h0 | h1
  · exact S71d.sidesFree_of_decTriv T hτ (hI.1 (by omega))
  · exact hI.2 (by omega)

end Concrete

section Rank2

open RankR Ind S71 S71b S71c L510

variable {m n τ : ℕ}

def Cor714Letter (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) : Prop :=
  ∀ X : Wd m, Primitive X → CycRed X → X ∉ (ctxR T).Root →
    (∃ d : Fin m × Bool, CycContains X (List.replicate τ d)) →
    (∀ c ∈ (ctxR T).Root, ¬ CycContains X (List.replicate τ c).flatten) →
    Cor714For (setData T (DF T)).toTower 1 (n - (9 * τ + 5)) X

theorem cor714For_rank2 (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hτ : 5 ≤ τ)
    (hn : 38 * τ + 18 ≤ n) (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo 1)
    (HL : Cor714Letter T) (X : Wd m) :
    Cor714For (setData T (DF T)).toTower 1 (n - (9 * τ + 5)) X := by
  intro hp hcr hrel L Rw N₀ hscan
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hlow : ∀ j, 1 ≤ j → j ≤ 1 → (List.replicate n X).flatten ∉ T.Rel j := by
    intro j hj1 hj
    have := hrel j hj1 (by omega)
    rwa [show (setData T (DF T)).toTower.Rel j = T.Rel j from setData_rel_of_le T _ hj] at this
  have htop : (List.replicate n X).flatten ∉ relDef T := by
    have := hrel (1 + 1) (by omega) le_rfl
    rwa [show (setData T (DF T)).toTower.Rel (1 + 1) = relDef T from
      setData_rel_succ T _] at this
  by_cases hroot : ∃ c ∈ (ctxR T).Root, CycContains X (List.replicate τ c).flatten
  · obtain ⟨c, hcR, hcc⟩ := hroot
    have h78 := Rank2.r78_of_cyc T hC hcR (by omega) hcc
    have hci : CycContains (FreeGroup.invRev X)
        (List.replicate τ (FreeGroup.invRev c)).flatten := by
      have := cycContains_invRev hcc
      rwa [S41.invRev_pow] at this
    have hcR' : FreeGroup.invRev c ∈ (ctxR T).Root := by
      have := hC.root_inv _ hcR
      rwa [ctxR_winv] at this
    have h78i := Rank2.r78_of_cyc T hC hcR' (by omega) hci
    exact cor714For_r78 T (T.dec 1) hτ (by omega) (by omega)
      (fun B hB => lemma622_at T (tieCR T) (T.dec 1) (hyp_tieCR T hτ hn hodd hT)
        (l617_tieCR T (by omega) (by omega) hT)
        (tieCorrEx_tieCR_done T hτ (by omega) hodd hT (rank1Sides_of_eq T (by omega) (by omega)))
        (by omega) (by omega) hB) h78 h78i hp hcr hrel L Rw N₀ hscan
  · simp only [not_exists, not_and] at hroot
    have hW : L ++ (List.replicate (N₀ + τ) X).flatten ++ Rw ∈ T.Can 1 := by
      have := (hscan (N₀ + τ) (by omega)).1
      rwa [setData_Can_of_le T _ le_rfl] at this
    have hXW : (List.replicate τ X).flatten <:+:
        L ++ (List.replicate (N₀ + τ) X).flatten ++ Rw := by
      refine ⟨L ++ (List.replicate N₀ X).flatten, Rw, ?_⟩
      rw [flatten_replicate_add]
      simp only [List.append_assoc]
    have hX := cycl_of T le_rfl (by omega) hp hcr hW hXW hlow
    rcases Low.r78_or_letter_two T hT hC (by omega) (by omega) hX hp hlow htop with h78 | ⟨d, hd⟩
    · exfalso
      obtain ⟨a₀, a₁, X₁, kr, mm, ha, -, hmm, hrot, -⟩ := h78
      apply hroot (a₀ ++ a₁) ha ⟨kr, ?_⟩
      rw [hrot]
      exact (pow_infix_block a₀ hmm).trans (List.prefix_append _ _).isInfix
    · exact HL X hp hcr (fun h => htop ((mem_root T).1 h)) ⟨d, hd⟩ hroot hp hcr hrel L Rw N₀
        hscan

end Rank2

end Final

end BurnsideOdd
