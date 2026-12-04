import BurnsideOdd.NLow2B
import BurnsideOdd.SeamW
import BurnsideOdd.Letter6C
import BurnsideOdd.SeamWB
import BurnsideOdd.Final7

namespace BurnsideOdd

namespace S72e

open S72 S72c

variable {m n τ δ : ℕ} {R : ℕ∞}

noncomputable def dd3 (T : Tower m n τ δ R) (i : ℕ) (X : Wd m) : ℕ :=
  (⌊dPrime T i X / ((n : ℚ) - 36 * τ - 16)⌋).toNat

theorem dd3_lt (T : Tower m n τ δ R) (i : ℕ) (hn : 36 * τ + 17 ≤ n) {A A' : Wd m}
    (h : dPrime T i A' + ((n : ℚ) - 36 * τ - 16) ≤ dPrime T i A) :
    dd3 T i A' < dd3 T i A := by
  have hn' : (36 * τ + 17 : ℚ) ≤ n := by exact_mod_cast hn
  set D : ℚ := (n : ℚ) - 36 * τ - 16 with hD
  have hDpos : 0 < D := by rw [hD]; linarith
  have hlt : dPrime T i A' / D ≤ dPrime T i A / D - 1 := by
    rw [div_sub_one (ne_of_gt hDpos), div_le_div_iff_of_pos_right hDpos]
    linarith
  have h0 : 0 ≤ dPrime T i A' / D := div_nonneg (dPrime_nonneg T i A') hDpos.le
  have f1 : (⌊dPrime T i A' / D⌋ : ℚ) ≤ dPrime T i A' / D := Int.floor_le _
  have f2 : dPrime T i A / D - 1 < (⌊dPrime T i A / D⌋ : ℚ) := Int.sub_one_lt_floor _
  have f3 : ⌊dPrime T i A' / D⌋ < ⌊dPrime T i A / D⌋ := by
    have : (⌊dPrime T i A' / D⌋ : ℚ) < (⌊dPrime T i A / D⌋ : ℚ) := by linarith
    exact_mod_cast this
  have f4 : 0 ≤ ⌊dPrime T i A' / D⌋ := Int.floor_nonneg.mpr h0
  unfold dd3
  rw [← hD]
  exact (Int.toNat_lt_toNat (by omega)).mpr f3

theorem turnP3 (T : Tower m n τ 0 R) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0) {i : ℕ}
    (hUpper : IH13At T i) (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R) (hC : (T.ctxS (i + 1) τ).Axioms)
    (hcl : S47.Classif (T.ctxS (i + 1) τ)) (hch : S47h.ClassifHigh (T.ctxS (i + 1) τ))
    (G : CutExact T i) (hτ : 3 ≤ τ) (hn : 38 * τ + 18 ≤ n)
    {A : Wd m} (hA : A ∈ T.Cycl i) (hAn : FreeGroup.mk A ^ n ∉ relN T.Rel (i + 1)) :
    (∀ K, 1 ≤ K → Bounded T (i + 1) (n - (10 * τ + 5)) (List.replicate K A).flatten) ∨
    (∃ A' : Wd m, A' ∈ T.Cycl i ∧ Conj (relN T.Rel (i + 1)) A A' ∧
      dPrime T i A' + ((n : ℚ) - 36 * τ - 16) ≤ dPrime T i A) ∨
    (∃ B : Wd m, B ∈ T.Can i ∧ Conj (relN T.Rel (i + 1)) A B ∧
      Bounded T (i + 1) (15 * τ + 6) B ∧ PairBd T (i + 1) (27 * τ + 12) B) := by
  have hτ2 : 2 ≤ τ := by omega
  have hnq : (38 * (τ : ℚ) + 18) ≤ n := by exact_mod_cast hn
  have hτq : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
  by_cases h0 : ∀ K, 1 ≤ K → Bounded T (i + 1) (n - (10 * τ + 5)) (List.replicate K A).flatten
  · exact Or.inl h0
  right
  obtain ⟨k, a, u, Rw, L⟩ := exists_longP T hC hAn (by omega) h0
  have hal : 0 < a.length := (hC.root_primitive a L.root).length_pos
  have hμ1 : mu n τ - τ = n - (9 * τ + 3) := by unfold mu; omega
  by_cases hbig : (mu n τ - τ) * a.length < u.length
  ·
    have L' := toLong725 L (by rw [hμ1]; omega) hbig
    by_cases hcase1 : A.rotate k = u ++ Rw ∧ ¬ Bounded T (i + 1) (8 * τ) Rw
    · obtain ⟨A', h1, h2, h3⟩ := gapCase1Q T h7 h11 h12 hUpper hi1 hC hcl hch G hτ (by omega)
        hA hAn L' hcase1.1 hcase1.2
      exact Or.inl ⟨A', h1, h2, by linarith⟩
    have hnot1 : A.rotate k = u ++ Rw → Bounded T (i + 1) (8 * τ) Rw := fun h => by
      by_contra hb
      exact hcase1 ⟨h, hb⟩
    rcases gapHighQ T h7 h11 h12 hi1 hC hcl hch hτ2 (by omega) hA hAn L' hnot1 with
      ⟨A', h1, h2, h3⟩ | ⟨B, h1, h2, h3⟩
    · exact Or.inl ⟨A', h1, h2, by linarith⟩
    · exact Or.inr ⟨B, h1, h2, bounded_le h3 (by omega), (pairBd_of_bounded h3).mono (by omega)⟩
  have hup : u.length ≤ (n - (9 * τ + 3)) * a.length := by rw [← hμ1]; omega
  have e93 : (n - (9 * τ + 3)) * a.length + (9 * τ + 3) * a.length = n * a.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have e93' : (9 * τ + 3) * a.length = 9 * (τ * a.length) + 3 * a.length := by ring
  have hlong := L.long
  have hlo1 : (n - (10 * τ + 6)) * a.length + a.length = (n - (10 * τ + 5)) * a.length := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  by_cases hcase1 : A.rotate k = u ++ Rw ∧ ¬ Bounded T (i + 1) (10 * τ + 4) Rw
  ·
    have hlow : u.length + τ * a.length ≤ n * a.length := by omega
    obtain ⟨b, M, P, Q, k', hb, hW, hcl1, hd⟩ := c1BlkLowH T h11 (ℓ := 3 * τ + 2) (by omega)
      hi1 hC hcl hch G hτ2 (th := n - (10 * τ + 5)) (by omega) (by omega) hA hAn L hcase1.1
      (fun h => hcase1.2 (bounded_le h (by omega))) hlow
    obtain ⟨y, hy⟩ : ∃ y, y = (List.replicate (3 * τ + 2) b).flatten := ⟨_, rfl⟩
    rw [← hy] at hcl1 hd
    have hconj : Conj (relN T.Rel (i + 1)) A (y ++ M ++ y) := conj_of_cl1_rotate T k' hcl1
    have hXn : FreeGroup.mk (y ++ M ++ y) ^ n ∉ relN T.Rel (i + 1) :=
      fun h => hAn (conj_pow_mem hconj h)
    have hsplit : (List.replicate (3 * τ + 2 + (3 * τ + 2)) b).flatten =
        y ++ (List.replicate τ b).flatten ++ (List.replicate (2 * τ + 2) b).flatten := by
      rw [show 3 * τ + 2 + (3 * τ + 2) = (3 * τ + 2) + τ + (2 * τ + 2) by omega,
        flatten_replicate_add, flatten_replicate_add, hy]
    have hW' : (P ++ y) ++ (List.replicate τ b).flatten ++
        ((List.replicate (2 * τ + 2) b).flatten ++ M ++ y) ++ (List.replicate τ b).flatten ++
        ((List.replicate (2 * τ + 2) b).flatten ++ Q) ∈ T.Can i := by
      rw [hsplit] at hW; simpa only [List.append_assoc] using hW
    have e : (List.replicate τ b).flatten ++ ((List.replicate (2 * τ + 2) b).flatten ++ M ++ y) =
        y ++ M ++ y := by
      have e1 : y = (List.replicate τ b).flatten ++ (List.replicate (2 * τ + 2) b).flatten := by
        rw [hy, ← flatten_replicate_add, show τ + (2 * τ + 2) = 3 * τ + 2 by omega]
      rw [e1]
      simp only [List.append_assoc]
    have hcyc := cycl_of_block T h11 hi1 hC hτ2 hb hW' (by rw [e]; exact hXn)
    rw [e] at hcyc
    have hyl : (3 * τ + 2) * b.length ≤ y.length := by rw [hy, length_flatten_replicate]
    have hfyy : FracPower b (y ++ y) :=
      ⟨(3 * τ + 2) + (3 * τ + 2), by rw [hy, ← flatten_replicate_add]⟩
    have h6 : dPrime T i (y ++ M ++ y) < dArt T i (y ++ M ++ y) + (3 * τ + 2) :=
      l6_big T hC hb hfyy hyl hyl
    have hth : ((n - (10 * τ + 5) : ℕ) : ℚ) = (n : ℚ) - 10 * τ - 5 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hth] at hd
    have hτ3 : (3 : ℚ) ≤ τ := by exact_mod_cast hτ
    exact Or.inl ⟨_, hcyc, hconj, by linarith⟩
  have hnot1 : A.rotate k = u ++ Rw → Bounded T (i + 1) (10 * τ + 4) Rw := fun h => by
    by_contra hb
    exact hcase1 ⟨h, hb⟩
  obtain ⟨Lw, Rw₀, hw⟩ := cycl_witness T hA
  obtain ⟨P, Q, hW⟩ : ∃ P Q : Wd m, P ++ A.rotate k ++ Q ∈ T.Can i := by
    have h2 : (List.replicate 2 A).flatten <:+: (List.replicate τ A).flatten :=
      (TowerFull.pow_prefix_le hτ2).isInfix
    rw [S41.pow_two] at h2
    obtain ⟨s, t, hst⟩ := ((rotate_infix_sq A k).trans h2).trans
      (⟨Lw, Rw₀, rfl⟩ : (List.replicate τ A).flatten <:+: Lw ++ (List.replicate τ A).flatten ++ Rw₀)
    exact ⟨s, t, by rw [hst]; exact hw⟩
  right
  rcases L.shape with hsh | ⟨hR0, hlt, hpre⟩
  · rw [hsh] at hW
    obtain ⟨B, hB, hcl1, hbd, hp⟩ := coreP2 T h7 h12 hi1 hC hcl (by omega) (by omega) hW L.root
      L.frac (by omega) (by omega) (maxR_of_longP T hC L hsh (by omega)) (hnot1 hsh)
    exact ⟨B, hB, conj_of_cl1_rotate T k (by rw [hcl1, hsh]), hbd, hp⟩
  · obtain ⟨K, hK⟩ := L.occ
    have h72 := long_lt T hC hAn L.root L.frac hK
    have hlen : (A.rotate k).length = A.length := List.length_rotate _ _
    have hle := hpre.length_le
    have hW' : P ++ (A.rotate k ++ []) ++ Q ∈ T.Can i := by rw [List.append_nil]; exact hW
    obtain ⟨B, hB, hcl1, hbd, hp⟩ := coreP2 T h7 h12 hi1 hC hcl (by omega) (by omega) hW' L.root
      (S47.frac_sub L.frac hpre.isInfix) (by omega) (by omega)
      (fun x hx hne => absurd (List.prefix_nil.mp hx) hne)
      (fun c v _ _ hin => by
        have := hin.length_le
        simp only [List.length_nil, Nat.le_zero] at this
        rw [this]; exact Nat.zero_le _)
    exact ⟨B, hB, conj_of_cl1_rotate T k (by rw [hcl1, List.append_nil]), hbd, hp⟩

theorem lemma_7_25P3 (T : Tower m n τ 0 R) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    {i : ℕ} (hUpper : IH13At T i) (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R)
    (hC : (T.ctxS (i + 1) τ).Axioms) (hcl : S47.Classif (T.ctxS (i + 1) τ))
    (hch : S47h.ClassifHigh (T.ctxS (i + 1) τ)) (G : CutExact T i)
    (hτ : 3 ≤ τ) (hn : 38 * τ + 18 ≤ n) : L725P T i (n - (10 * τ + 5)) := by
  suffices H : ∀ d, ∀ A : Wd m, dd3 T i A = d → A ∈ T.Cycl i →
      FreeGroup.mk A ^ n ∉ relN T.Rel (i + 1) →
      ∃ Bt : Wd m, Conj (relN T.Rel (i + 1)) A Bt ∧
        ((Bt ∈ T.Can i ∧ ∃ X W : Wd m, Bt = X ++ W ++ FreeGroup.invRev X ∧ CycRed W ∧
            FreeOf n T.Rel (3 * τ) (i + 1) W) ∨
          (Bt ∈ T.Cycl i ∧ ∀ K, 1 ≤ K →
            Bounded T (i + 1) (n - (10 * τ + 5)) (List.replicate K Bt).flatten)) by
    intro A hA hAn
    exact H _ A rfl hA hAn
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro A hd hA hAn
    rcases turnP3 T h7 h11 h12 hUpper hi1 hC hcl hch G hτ hn hA hAn with
      h0 | ⟨A', hA', hc, hlt⟩ | ⟨B, hB, hc, hbd, hp⟩
    · exact ⟨A, conj_refl' A, Or.inr ⟨hA, h0⟩⟩
    · obtain ⟨Bt, hcB, halt⟩ := ih (dd3 T i A') (by rw [← hd]; exact dd3_lt T i (by omega) hlt)
        A' rfl hA' (fun h => hAn (conj_pow_mem hc h))
      exact ⟨Bt, conj_trans hc hcB, halt⟩
    · exact case23_endP2 T h11 hi1 (κ := 15 * τ + 6) (K := 27 * τ + 12) (by omega) (by omega)
        (by omega) hAn hB hc hbd hp

end S72e

namespace Final

open S72 S72c S72e

section Concrete

open RankR Ind S71 S71b S71c L510

variable {m n τ k : ℕ}

theorem ih13_at_of_cor3 (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n)
    (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo k) (hI : P719a.Inv2 T) (ih11 : IH11C T)
    (H719 : P719a.Prop719Act T (DF T)) {A : Wd m}
    (hAn : FreeGroup.mk A ^ n ∉ relN (setData T (DF T)).Rel (k + 1))
    (h714 : ∀ ρ : Wd m, Primitive ρ → FreeGroup.IsReduced (ρ ++ ρ) →
      (∃ Lw Rw : Wd m, Lw ++ (List.replicate τ ρ).flatten ++ Rw ∈ T.Can k) →
      (∃ j, 1 ≤ j ∧ Conj (relN (setData T (DF T)).Rel (k + 1)) A (List.replicate j ρ).flatten) →
      Cor714For (setData T (DF T)).toTower k (n - (9 * τ + 5)) ρ) :
    ∃ (K M₀ : ℕ) (W Z At : Wd m), K ≤ M₀ ∧
      (∀ M, M₀ ≤ M → (DF T).can (List.replicate M A).flatten =
        W ++ (List.replicate (M - K) At).flatten ++ Z) ∧
      ∃ g : FreeGroup (Fin m),
        g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈ relN (setData T (DF T)).Rel (k + 1) := by
  have C := rankStepT_act T hτ (by omega) hodd hT (sidesFree_of_inv T (by omega) hI.1) ih11 H719
  set D' := S71d.withDecQ T (DF T) (S71d.Fr T (DF T)) with hD'
  have hspec : (setData T D').toTower.RelSpecAt (k + 1) := C.relSpec
  obtain ⟨hC, hcl, -⟩ := TowerFull.s47_hyps (setData T D') (k + 1) (by omega)
    (sub_cast k) (by omega) (by omega) (by omega) hspec
  have h3 := setData_ih3 (by omega) T D' hspec
  have hch := TowerFull.classifHigh_zero (setData T D') (k + 1) τ (by omega)
    (sub_cast k) h3 (by omega)
  have G : S72e.CutExact (assembleT (by omega) T D' C) k := fun t h =>
    Cut34.cuts_ctx (setData T D') (k + 1) τ (by omega) (sub_cast k) h3 (by omega) t h
  have e : n - (10 * τ + 5) + τ = n - (9 * τ + 5) := by omega
  have hCan : (assembleT (by omega) T D' C).Can k = T.Can k := setData_Can_of_le T D' le_rfl
  obtain ⟨K, M₀, W, Z, At, hK, hcan, hg⟩ := prop_7_26W (assembleT (by omega) T D' C)
    (assembleT_h7 (by omega) T _ C) (assembleT_h11 (by omega) T _ C)
    (assembleT_h12 (by omega) T _ C) (by omega) (by omega) le_rfl (t := n - (10 * τ + 5))
    (by omega) (assembleT_ihUpper (by omega) T _ C)
    (lemma_7_25P3 _ (assembleT_h7 (by omega) T _ C) (assembleT_h11 (by omega) T _ C)
      (assembleT_h12 (by omega) T _ C) (assembleT_ihUpper (by omega) T _ C) le_rfl hC hcl hch G
      (by omega) hn) hAn
    (fun ρ hp hr hw hj => by
      rw [e]
      rw [hCan] at hw
      exact h714 ρ hp hr hw hj)
  refine ⟨K, M₀, W, Z, At, hK, fun M hM => ?_, hg⟩
  have h1 := hcan M hM
  rwa [show (assembleT (by omega) T D' C).can (k + 1) = (DF T).can from
    setData_can_succ T D'] at h1

end Concrete

section Rank2

open RankR Ind S71 S71b S71c L510

variable {m n τ : ℕ}

theorem ih13Two_of_letter3 (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hτ : 5 ≤ τ)
    (hn : 38 * τ + 18 ≤ n) (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo 1)
    (hI : P719a.Inv2 T) (ih11 : IH11C T) (H719 : P719a.Prop719Act T (DF T))
    (HL : Cor714Letter T) : IH13C T :=
  fun _ hA => ih13_at_of_cor3 T hτ hn hodd hT hI ih11 H719 hA fun ρ _ _ _ _ =>
    cor714For_rank2 T hτ (by omega) hodd hT HL ρ

end Rank2

end Final

namespace P719a

open Ind RankR S71d Final

variable {m n τ k : ℕ}

theorem ih13_rankR_act3 (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n)
    (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo k) (hk : 2 ≤ k) (ih11 : IH11C T)
    (H719 : Prop719Act T (DF T)) : IH13C T := by
  have hI : Inv2 T :=
    ⟨⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩, fun h => absurd h (by omega)⟩
  have h714 := cor714AtK_ext8 T (T.dec k) (hyp_tieCR T hτ (by omega) hodd hT)
    (l617_tieCR T (by omega) (by omega) hT)
    (tieCorrEx_tieCR_done T hτ (by omega) hodd hT (rank1Sides_of_eq T (by omega) (by omega)))
    hk hτ (by omega)
  exact fun _ hA => ih13_at_of_cor3 T hτ hn hodd hT hI ih11 H719 hA
    fun ρ _ _ _ _ => cor714For_of h714 ρ

theorem remaining''_of_4n2 {k : ℕ} (T : TowerFull m n τ 0 ((k + 1 : ℕ) : ℕ∞)) (hτ : 15 ≤ τ)
    (hn : 38 * τ + 18 ≤ n) (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo (k + 1))
    (hI : Inv2 T) (R : Remaining4 T) : Remaining'' T := by
  cases k with
  | zero =>
    have h11 : IH11C T := R.ih11Two rfl
    exact ⟨h11, ih13Two_of_letter3 T (by omega) hn hodd hT hI h11 R.prop719 R.cor714Letter,
      R.prop719⟩
  | succ k =>
    have h11 : IH11C T := IH11F.ih11_ge3 T (by omega) hT hodd hτ (by omega)
    exact ⟨h11, ih13_rankR_act3 T (by omega) hn hodd hT (by omega) h11 R.prop719, R.prop719⟩

end P719a

namespace NLow2

open P719a Ind S71d Final5

variable {m n τ : ℕ}

theorem remaining''_of_mid6'' {k : ℕ} (T : TowerFull m n τ 0 ((k + 1 : ℕ) : ℕ∞))
    (hτ : 15 ≤ τ) (hn : 38 * τ + 18 ≤ n) (hodd : n % 2 = 1)
    (hT : T.toTower.RelSpecUpTo (k + 1)) (hI : Inv3 T) (R : RemainingMid5 T) : Remaining'' T :=
  remaining''_of_4n2 T hτ hn hodd hT hI.1
    ⟨prop719Act_of_gaps4 T (by omega) (by omega) hodd hT
      (gapSeamAtAct_of_prod T (by omega) (by omega) hodd hT
        (seamProd_holds38 T (by omega) (by omega) hodd hT))
      R.mid,
    ih11Two_of_inv3 T hτ (by omega) hodd hT hI, R.cor714Letter⟩

theorem infinite_of_mid6'' (hm : 2 ≤ m) (hτ : 15 ≤ τ) (hn : 38 * τ + 18 ≤ n) (hodd : n % 2 = 1)
    (h : ∀ (k : ℕ) (T : TowerFull m n τ 0 ((k + 1 : ℕ) : ℕ∞)), T.toTower.RelSpecUpTo (k + 1) →
      Inv3 T → RemainingMid5 T) : Infinite (Burnside m n) :=
  infinite_of_remaining_act3 hm (by omega) (by omega) hodd fun k T hT hI =>
    remaining''_of_mid6'' T hτ hn hodd hT hI (h k T hT hI)

theorem infinite_of_mid6_of'' (hm : 2 ≤ m) (hτ : 15 ≤ τ) (hn : 38 * τ + 18 ≤ n)
    (hodd : n % 2 = 1) (hL : Cor714LetterAll m n τ)
    (h : ∀ (k : ℕ) (T : TowerFull m n τ 0 ((k + 1 : ℕ) : ℕ∞)), T.toTower.RelSpecUpTo (k + 1) →
      Inv3 T → GapMidAct T (Final.DF T) (CyclFree T (Final.DF T))) : Infinite (Burnside m n) :=
  infinite_of_mid6'' hm hτ hn hodd fun k T hT hI => ⟨h k T hT hI, cor714LetterAt_of hL T hT hI⟩

theorem infinite_of_mid7'' (hm : 2 ≤ m) (hτ : 15 ≤ τ) (hn : 38 * τ + 18 ≤ n) (hodd : n % 2 = 1)
    (h : ∀ (k : ℕ) (T : TowerFull m n τ 0 ((k + 1 : ℕ) : ℕ∞)), T.toTower.RelSpecUpTo (k + 1) →
      Inv3 T → GapMidAct T (Final.DF T) (CyclFree T (Final.DF T))) : Infinite (Burnside m n) :=
  infinite_of_mid6_of'' hm hτ hn hodd (Final7.cor714LetterAll_holds (by omega) (by omega) hodd) h

end NLow2

end BurnsideOdd
