import BurnsideOdd.Section71i
import BurnsideOdd.CtxDecideB

namespace BurnsideOdd

namespace S71c

open RankR Ind

variable {m n τ k : ℕ}

def Cor714AtK {δ : ℕ} {R : ℕ∞} (T : Tower m n τ δ R) (i κ : ℕ) : Prop :=
  ∀ (L Rw C : Wd m) (N₀ : ℕ), Primitive C → FreeGroup.IsReduced (C ++ C) →
    (∀ j, 1 ≤ j → j ≤ i + 1 → (List.replicate n C).flatten ∉ T.Rel j) →
    (∀ N, N₀ ≤ N → L ++ (List.replicate N C).flatten ++ Rw ∈ S72c.SCanAt T κ i) →
    ∃ (γ N₁ : ℕ) (Lt Rt' Y : Wd m),
      (∀ N, N₁ ≤ N → T.can (i + 1) (L ++ (List.replicate N C).flatten ++ Rw) =
        Lt ++ (List.replicate (N - γ) Y).flatten ++ Rt') ∧
      S72c.Conj (relN T.Rel (i + 1)) C Y

section Ingredients

variable (T : TowerFull m n τ 0 (k : ℕ∞))

theorem reduced_ctxR {w : Wd m} (h : FreeGroup.IsReduced w) : L510.Reduced (ctxR T) w := by
  intro i c hi hi1
  have hc : List.IsChain (fun a b : Fin m × Bool => a.1 = b.1 → a.2 = b.2) w := h
  rw [List.isChain_iff_getElem] at hc
  have hl1 : i + 1 < w.length := by
    by_contra hcon
    rw [List.getElem?_eq_none (by omega)] at hi1
    exact absurd hi1 (by simp)
  have e0 : w[i]'(by omega) = c := by
    rw [List.getElem?_eq_getElem (by omega)] at hi
    exact Option.some.inj hi
  have e1 : w[i + 1]'hl1 = (ctxR T).inv c := by
    rw [List.getElem?_eq_getElem hl1] at hi1
    exact Option.some.inj hi1
  have := hc i hl1
  rw [e0, e1, ctxR_inv] at this
  have h2 := this rfl
  simp [TowerGlue.linv] at h2

theorem rootNotInv_ctxR (hn : 1 ≤ n) (hC : (ctxR T).Axioms) : L510.RootNotInv (ctxR T) := by
  refine L510.rootNotInv_of_reduced hC (fun a ha => reduced_ctxR T ?_)
  have h1 := (mem_root T).1 ha
  have hcyc : (List.replicate n a).flatten ∈ T.toTower.Cycl k := by
    unfold relDef at h1
    split_ifs at h1 with h0 h1'
    · exact h1.choose_spec.2.1
    · exact h1.choose_spec.2.1
    · exact h1.choose_spec.2.1
  have hcr : FreeGroup.IsReduced ((List.replicate n a).flatten ++ (List.replicate n a).flatten) :=
    S72c.cycRed_of_cycl T.toTower hcyc
  apply hcr.infix
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  refine ⟨[], (List.replicate n' a).flatten ++ (List.replicate (n' + 1) a).flatten, ?_⟩
  simp [List.replicate_succ, List.flatten_cons, List.append_assoc]

theorem cycl_of (hk : 1 ≤ k) (hn : 1 ≤ n) {X : Wd m} (hp : Primitive X) (hc : CycRed X)
    {B : Wd m} (hB : B ∈ T.Can k) (hXB : (List.replicate τ X).flatten <:+: B)
    (hlow : ∀ j, 1 ≤ j → j ≤ k → (List.replicate n X).flatten ∉ T.Rel j) :
    X ∈ T.toTower.Cycl k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine ⟨hc, ⟨B, hB, hXB⟩, X, 1, le_rfl, hp, by simp, fun j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0
    rw [T.toTower.ih3_zero]
    intro hm
    have hl := congrArg List.length (Set.mem_singleton_iff.mp hm)
    rw [length_flatten_replicate] at hl
    have := hp.length_pos
    simp only [List.length_nil, Nat.mul_eq_zero] at hl
    omega
  · exact hlow j h0 hj

theorem std_of (hτ : 4 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m} (hp : Primitive X)
    (htop : (List.replicate n X).flatten ∉ relDef T) (h78 : R78 (ctxR T) X) :
    Std (ctxR T) (5 * τ + 3) (thr n τ) mSeq X where
  hm := m_mem
  h21 := by have := thr_lam2 (τ := τ) hn; omega
  hlam := by
    show n + (6 * τ + 4 * τ + 6) ≤ thr n τ 2 + 2
    unfold thr
    simp only [show (2 : ℕ) ≠ 1 by decide, ite_false]
    omega
  hgap := by
    show thr n τ 2 + 2 * (τ + τ + 1) ≤ thr n τ 1
    have := thr_lam2 (τ := τ) hn
    omega
  hbbb := fun i p hp => m_BBb_free i p hp
  hτ4 := hτ
  hθ4 := by show 4 * τ + 1 ≤ 5 * τ + 3; omega
  prim := hp
  notRoot := fun h => htop ((mem_root T).1 h)
  r78 := h78

theorem ih11Prev_of {X : Wd m} (hp : Primitive X) (hc : CycRed X)
    (hrel : ∀ j, j ≤ k → (List.replicate n X).flatten ∉ T.Rel j) : S71b.IH11Prev (ctxR T) X := by
  intro L₁ R₁ L₂ R₂ N hN h1 h2
  rw [ctxR_Can] at h1 h2 ⊢
  exact T.ih11 k le_rfl X L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN

end Ingredients

section MemCan

variable (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool) (dec : Wd m → Wd m → Dec10 m)

theorem can_eq_canR_H (H : Sec6.Hyp (ctx6 T tieW)) (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n)
    (hT : T.toTower.RelSpecUpTo k) {A : Wd m}
    (hA : A ∈ S47.SCan (ctxR T) ((n : ℚ) - (8 * (τ : ℚ) + 5) - (2 * (τ : ℚ) + 1))) :
    (rankData T tieW dec).can A = canRw T tieW A := by
  rw [can_eq_canFull T tieW dec H]
  exact H.lemma622 (l617 T tieW hτ hn hT) hA

theorem memCan_iff_H (H : Sec6.Hyp (ctx6 T tieW)) (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n)
    (hT : T.toTower.RelSpecUpTo k) {A : Wd m} :
    A ∈ (rankData T tieW dec).Can ↔
      A ∈ S47.SCan (ctxR T) ((n : ℚ) - (8 * (τ : ℚ) + 5) - (2 * (τ : ℚ) + 1)) ∧
        canRw T tieW A = A := by
  have hle : ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1) ≤
      (n : ℚ) - (8 * (τ : ℚ) + 5) - (2 * (τ : ℚ) + 1) := by
    have : (36 * (τ : ℚ) + 14) ≤ n := by exact_mod_cast hn
    have : (5 : ℚ) ≤ τ := by exact_mod_cast hτ
    linarith
  have hsub : (rankData T tieW dec).Can ⊆
      S47.SCan (ctxR T) ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1) := by
    rw [Can_eq_range T tieW dec H]
    rintro _ ⟨X, rfl⟩
    obtain ⟨hX1, -⟩ := H.lamForm_spec X
    exact H.lem519 _ (H.lam_mu hX1)
  constructor
  · intro hA
    have hs := S47.scan_mono hle (hsub hA)
    refine ⟨hs, ?_⟩
    rw [← can_eq_canR_H T tieW dec H (by omega) (by omega) hT hs]
    exact ih6_of_hyp T tieW dec H (l617 T tieW (by omega) (by omega) hT) A hA
  · rintro ⟨hs, he⟩
    refine ⟨A, ?_⟩
    show canNew T tieW A = A
    exact (can_eq_canR_H T tieW dec H (by omega) (by omega) hT hs).trans he

end MemCan

section C714

variable (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool) (dec : Wd m → Wd m → Dec10 m)

theorem conj_of_cjR_gen {C : RankCtx (Fin m × Bool)} (ψ : FreeGroup (Fin m) →* C.G)
    (hψ : Function.Surjective ψ) (hcls : ∀ w, ψ (FreeGroup.mk w) = C.cls w)
    (N : Subgroup (FreeGroup (Fin m))) [hN : N.Normal] (hker : ψ.ker ≤ N)
    (hrt : ∀ a ∈ C.Root, FreeGroup.mk (List.replicate C.n a).flatten ∈ N)
    {X Y : Wd m} (h : CjR C X Y) :
    S72c.Conj N X Y := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', rfl⟩ := hψ g
  have hmap : (N.map ψ).Normal := hN.map ψ hψ
  have hle : relNr C ≤ N.map ψ := by
    apply Subgroup.normalClosure_le_normal
    rintro x ⟨a, ha, rfl⟩
    exact ⟨_, hrt a ha, hcls _⟩
  set x := (g' * FreeGroup.mk X * g'⁻¹)⁻¹ * FreeGroup.mk Y with hx
  have hxr : ψ x ∈ relNr C := by
    have := (QuotientGroup.eq (s := relNr C)).mp hg.symm
    have e : ψ x = (ψ g' * C.cls X * (ψ g')⁻¹)⁻¹ * C.cls Y := by
      rw [hx, map_mul, map_inv, map_mul, map_mul, map_inv, hcls, hcls]
    rw [e]
    exact this
  obtain ⟨y, hy, hyx⟩ := hle hxr
  have hk : y⁻¹ * x ∈ ψ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hyx, inv_mul_cancel]
  have hxN : x ∈ N := by
    have := N.mul_mem hy (hker hk)
    rwa [mul_inv_cancel_left] at this
  refine ⟨g', ?_⟩
  have h1 : x⁻¹ ∈ N := N.inv_mem hxN
  have h2 := hN.conj_mem _ h1 (FreeGroup.mk Y)
  have e : FreeGroup.mk Y * x⁻¹ * (FreeGroup.mk Y)⁻¹ =
      g' * FreeGroup.mk X * g'⁻¹ * (FreeGroup.mk Y)⁻¹ := by
    rw [hx]; group
  rwa [e] at h2

theorem relN_le_succ (Rel : ℕ → Set (Wd m)) (k : ℕ) : relN Rel k ≤ relN Rel (k + 1) := by
  unfold relN
  apply Subgroup.normalClosure_mono
  rintro _ ⟨w, ⟨j, hj, hw⟩, rfl⟩
  exact ⟨w, ⟨j, by omega, hw⟩, rfl⟩

theorem conj_of_cjR {X Y : Wd m} (h : CjR (ctxR T) X Y) :
    S72c.Conj (relN (setData T (rankData T tieW dec)).Rel (k + 1)) X Y := by
  have e : relN (setData T (rankData T tieW dec)).Rel (k + 1) =
      relN (setData T (D0 T)).Rel (k + 1) := by
    rw [relN_eq T _ rfl, relN_eq T _ rfl]
  rw [e]
  let ψ : FreeGroup (Fin m) →* (ctxR T).G :=
    QuotientGroup.mk' (relN (setData T (D0 T)).Rel (k + 1 - 1))
  refine conj_of_cjR_gen ψ (QuotientGroup.mk'_surjective _) (fun w => rfl) _ ?_ ?_ h
  · intro x hx
    rw [MonoidHom.mem_ker] at hx
    have hx' : x ∈ relN (setData T (D0 T)).Rel (k + 1 - 1) := (QuotientGroup.eq_one_iff x).mp hx
    rw [Nat.add_sub_cancel] at hx'
    exact relN_le_succ _ k hx'
  · intro a ha
    exact Subgroup.subset_normalClosure ⟨_, ⟨k + 1, le_rfl, ha⟩, rfl⟩

end C714

end S71c

end BurnsideOdd
