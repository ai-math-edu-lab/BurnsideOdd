import BurnsideOdd.IH13
import BurnsideOdd.BlockB

namespace BurnsideOdd

namespace S72e

open S72 S72c

variable {m n τ δ : ℕ} {R : ℕ∞}

theorem bounded_le {T : Tower m n τ δ R} {r κ κ' : ℕ} {w : Wd m}
    (h : Bounded T r κ w) (hle : κ ≤ κ') : Bounded T r κ' w :=
  fun a u ha hf hin => le_trans (h a u ha hf hin) (Nat.mul_le_mul_right _ hle)

theorem gapCase1Q (T : Tower m n τ 0 R) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0) {i : ℕ}
    (hUpper : IH13At T i) (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R) (hC : (T.ctxS (i + 1) τ).Axioms)
    (hcl : S47.Classif (T.ctxS (i + 1) τ)) (hch : S47h.ClassifHigh (T.ctxS (i + 1) τ))
    (G : CutExact T i) (hτ : 3 ≤ τ) (hn : 36 * τ + 17 ≤ n)
    {A : Wd m} {k : ℕ} {a u Rw : Wd m} (hA : A ∈ T.Cycl i)
    (hAn : FreeGroup.mk A ^ n ∉ relN T.Rel (i + 1)) (L : Long725 T i A k a u Rw)
    (hsh : A.rotate k = u ++ Rw) (hnb : ¬ Bounded T (i + 1) (8 * τ) Rw) :
    ∃ A' : Wd m, A' ∈ T.Cycl i ∧ Conj (relN T.Rel (i + 1)) A A' ∧
      dPrime T i A' + ((n : ℚ) - 36 * τ - 16) ≤ dPrime T i A := by
  have hτ2 : 2 ≤ τ := by omega
  by_cases hlow : n * a.length < u.length + τ * a.length ∧ u.length < n * a.length
  · exact gapCase1_low T h7 h12 hUpper hi1 hC hτ hn hA hAn L hsh hnb hlow.1 hlow.2
  by_cases hhigh : n * a.length ≤ u.length
  · obtain ⟨A', h1, h2, h3, h4⟩ :=
      gapCase1_high T h7 h12 hUpper hi1 hC hτ2 hn hA hAn L hsh hnb hhigh
    exact ⟨A', h1, h2, by linarith⟩
  have hout : u.length + τ * a.length ≤ n * a.length ∨ (n + τ + 1) * a.length ≤ u.length := by
    left
    by_contra hc
    push Not at hc hhigh
    exact hlow ⟨hc, hhigh⟩
  have gb := gapC1BlkOut_of T h11 hi1 hC hch G hτ2 hn (gapC1EstOut_of T hC hcl hch hτ2 hn)
  obtain ⟨b, M, P, Q, k', hb, hW, hcl1, hd⟩ := gb A k a u Rw hA hAn L hsh hnb hout
  obtain ⟨y, hy⟩ : ∃ y, y = (List.replicate (τ + 1) b).flatten := ⟨_, rfl⟩
  rw [← hy] at hcl1 hd
  have hconj : Conj (relN T.Rel (i + 1)) A (y ++ M ++ y) := conj_of_cl1_rotate T k' hcl1
  have hXn : FreeGroup.mk (y ++ M ++ y) ^ n ∉ relN T.Rel (i + 1) :=
    fun h => hAn (conj_pow_mem hconj h)
  have hsplit : (List.replicate (2 * τ + 2) b).flatten =
      y ++ (List.replicate τ b).flatten ++ b := by
    rw [pow_split3, hy]
  have hW' : (P ++ y) ++ (List.replicate τ b).flatten ++ (b ++ M ++ y) ++
      (List.replicate τ b).flatten ++ (b ++ Q) ∈ T.Can i := by
    rw [hsplit] at hW; simpa only [List.append_assoc] using hW
  have e : (List.replicate τ b).flatten ++ (b ++ M ++ y) = y ++ M ++ y := by
    rw [hy, flatten_replicate_add, S41.pow_one]; simp only [List.append_assoc]
  have hcyc := cycl_of_block T h11 hi1 hC hτ2 hb hW' (by rw [e]; exact hXn)
  rw [e] at hcyc
  have hyl : y.length = (τ + 1) * b.length := by rw [hy, length_flatten_replicate]
  have h6 : dPrime T i (y ++ M ++ y) < dArt T i (y ++ M ++ y) + 2 * (3 * τ + 2) :=
    l6_block T hC hb ⟨(τ + 1) + (τ + 1), by rw [hy, ← flatten_replicate_add]⟩ hyl.ge hyl.ge
  exact ⟨_, hcyc, hconj, by linarith⟩

theorem case23Q (T : Tower m n τ 0 R) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0) {i : ℕ}
    (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R)
    (hC : (T.ctxS (i + 1) τ).Axioms) (hcl : S47.Classif (T.ctxS (i + 1) τ))
    (hch : S47h.ClassifHigh (T.ctxS (i + 1) τ))
    (hτ : 2 ≤ τ) (hn : 36 * τ + 17 ≤ n) (gd : GapDel T i)
    {A : Wd m} {k : ℕ} {a u Rw u₀ Rw₀ P Q : Wd m} (hA : A ∈ T.Cycl i)
    (hAn : FreeGroup.mk A ^ n ∉ relN T.Rel (i + 1)) (L : Long725 T i A k a u Rw)
    (hnot1 : A.rotate k = u ++ Rw → Bounded T (i + 1) (8 * τ) Rw)
    (hrot : A.rotate k = u₀ ++ Rw₀) (hu₀u : u₀ <+: u) (hfu₀ : FracPower a u₀)
    (hlo : (n - (9 * τ + 4)) * a.length < u₀.length)
    (hmaxR : ∀ x : Wd m, x <+: Rw₀ → x ≠ [] → ¬ (T.ctxS (i + 1) τ).IsFrac (u₀ ++ x))
    (hRw₀ : Bounded T (i + 1) (8 * τ) Rw₀) (hW : P ++ (u₀ ++ Rw₀) ++ Q ∈ T.Can i) :
    (∃ A' : Wd m, A' ∈ T.Cycl i ∧ Conj (relN T.Rel (i + 1)) A A' ∧
      dPrime T i A' + ((n : ℚ) - 2 * (3 * τ + 2)) ≤ dPrime T i A) ∨
    (∃ B : Wd m, B ∈ T.Can i ∧ Conj (relN T.Rel (i + 1)) A B ∧
      Bounded T (i + 1) (13 * τ + 4) B) := by
  have hi : (i : ℕ∞) ≤ R := rk_pred hi1
  have hal : 0 < a.length := (hC.root_primitive a L.root).length_pos
  have e1 : (n - (9 * τ + 4)) * a.length + (9 * τ + 4) * a.length = n * a.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have e2 : (9 * τ + 4) * a.length = 9 * (τ * a.length) + 4 * a.length := by ring
  have e3 : (12 * τ + 5) * a.length ≤ n * a.length := Nat.mul_le_mul_right _ (by omega)
  have e4 : (12 * τ + 5) * a.length = 12 * (τ * a.length) + 5 * a.length := by ring
  have e5 : (n + 10 * τ + 3) * a.length = n * a.length + 10 * (τ * a.length) + 3 * a.length := by
    ring
  by_cases hvh : (n + 10 * τ + 3) * a.length < u₀.length
  ·
    left
    obtain ⟨c, hc, hcl', x, hx⟩ := S47h.high_decomp hC L.root hfu₀ (by
      show n * a.length ≤ u₀.length; omega)
    have hu₀ : u₀ = (List.replicate n c).flatten ++ x := hx.1
    obtain ⟨N, hxN⟩ := hx.2
    have hxl : u₀.length = n * c.length + x.length := by
      rw [hu₀, List.length_append, length_flatten_replicate]
    rw [hcl'] at hxl
    have hrot' : A.rotate k = (List.replicate n c).flatten ++ x ++ Rw₀ := by rw [hrot, hu₀]
    obtain ⟨hcyc, hconj⟩ := del_cycl T h11 hi1 hC hτ hA hAn hc hrot' hxN (by rw [hcl']; omega)
    have hd := gd A k a u Rw c x Rw₀ hA hAn L hnot1 hc ⟨N, hxN⟩ hrot' (by rw [← hu₀]; exact hu₀u)
      (by rw [← hu₀, hcl']; exact hvh)
    exact ⟨x ++ Rw₀, hcyc, hconj, hd⟩
  · right
    obtain ⟨P₀, ut, S₀, c, hXeq, hM, hc, hfc, hca, hlt1, hlt2, sP₀, sS₀⟩ :=
      decomp T h7 h12 hi1 hC (by omega) (by omega) hW L.root hfu₀ hlo hmaxR hRw₀
    have hX : P₀ ++ ut ++ S₀ ∈ T.Can i := by rw [← hXeq]; exact T.can_mem i hi _
    obtain ⟨v, hv, hbd⟩ : ∃ v : Wd m, cl1 T i v = cl1 T i ut ∧
        S72c.Bounded T (i + 1) (13 * τ + 4) (T.can i (P₀ ++ v ++ S₀)) := by
      by_cases hlow : ut.length < n * c.length
      · refine low_turn T hi1 hC hcl hX hM hc hfc hlow ?_ ?_ sP₀ sS₀
        · rw [hca]; omega
        · rw [hca]; omega
      · refine high_turn T hi1 hC hch (by omega) hX hM hc hfc (by omega) ?_ sP₀ sS₀
        rw [hca]; omega
    refine ⟨T.can i (P₀ ++ v ++ S₀), T.can_mem i hi _, conj_of_cl1_rotate T k ?_, hbd⟩
    rw [cl1_of_cls T (T.cls_can hi _), cl1_append, cl1_append, hv, ← cl1_append, ← cl1_append,
      ← hXeq, cl1_of_cls T (T.cls_can hi _), hrot]

theorem gapHighQ (T : Tower m n τ 0 R) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0) {i : ℕ}
    (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R)
    (hC : (T.ctxS (i + 1) τ).Axioms) (hcl : S47.Classif (T.ctxS (i + 1) τ))
    (hch : S47h.ClassifHigh (T.ctxS (i + 1) τ))
    (hτ : 2 ≤ τ) (hn : 36 * τ + 17 ≤ n)
    {A : Wd m} {k : ℕ} {a u Rw : Wd m} (hA : A ∈ T.Cycl i)
    (hAn : FreeGroup.mk A ^ n ∉ relN T.Rel (i + 1)) (L : Long725 T i A k a u Rw)
    (hnot1 : A.rotate k = u ++ Rw → Bounded T (i + 1) (8 * τ) Rw) :
    (∃ A' : Wd m, A' ∈ T.Cycl i ∧ Conj (relN T.Rel (i + 1)) A A' ∧
      dPrime T i A' + ((n : ℚ) - 2 * (3 * τ + 2)) ≤ dPrime T i A) ∨
    (∃ B : Wd m, B ∈ T.Can i ∧ Conj (relN T.Rel (i + 1)) A B ∧
      Bounded T (i + 1) (13 * τ + 4) B) := by
  have gd := gapDel_of T hC (by omega : 1 ≤ τ)
  have hμ1 : mu n τ - τ = n - (9 * τ + 3) := by unfold mu; omega
  obtain ⟨Lw, Rw₀, hw⟩ := cycl_witness T hA
  obtain ⟨P, Q, hW⟩ : ∃ P Q : Wd m, P ++ A.rotate k ++ Q ∈ T.Can i := by
    have h2 : (List.replicate 2 A).flatten <:+: (List.replicate τ A).flatten :=
      (TowerFull.pow_prefix_le hτ).isInfix
    rw [S41.pow_two] at h2
    obtain ⟨s, t, hst⟩ := ((rotate_infix_sq A k).trans h2).trans
      (⟨Lw, Rw₀, rfl⟩ : (List.replicate τ A).flatten <:+: Lw ++ (List.replicate τ A).flatten ++ Rw₀)
    exact ⟨s, t, by rw [hst]; exact hw⟩
  have hlo0 : (n - (9 * τ + 4)) * a.length + a.length = (mu n τ - τ) * a.length := by
    rw [← Nat.succ_mul, hμ1]
    congr 1
    omega
  have hlong := L.long
  rcases L.shape with hsh | ⟨hR0, hlt, hpre⟩
  · rw [hsh] at hW
    exact case23Q T h7 h11 h12 hi1 hC hcl hch hτ hn gd hA hAn L hnot1 hsh (List.prefix_refl _)
      L.frac (by omega) (maxR_of_long T hC L hsh (by omega)) (hnot1 hsh) hW
  · obtain ⟨K, hK⟩ := L.occ
    have h72 := long_lt T hC hAn L.root L.frac hK
    have hlen : (A.rotate k).length = A.length := List.length_rotate _ _
    have hle := hpre.length_le
    have hW' : P ++ (A.rotate k ++ []) ++ Q ∈ T.Can i := by rw [List.append_nil]; exact hW
    exact case23Q T h7 h11 h12 hi1 hC hcl hch hτ hn gd hA hAn L hnot1 (List.append_nil _).symm hpre
      (S47.frac_sub L.frac hpre.isInfix) (by omega)
      (fun x hx hne => absurd (List.prefix_nil.mp hx) hne)
      (fun c v _ _ hin => by
        have := hin.length_le
        simp only [List.length_nil, Nat.le_zero] at this
        rw [this]; exact Nat.zero_le _) hW'

def L725P (T : Tower m n τ δ R) (i t : ℕ) : Prop :=
  ∀ A : Wd m, A ∈ T.Cycl i → FreeGroup.mk A ^ n ∉ relN T.Rel (i + 1) →
    ∃ Bt : Wd m, Conj (relN T.Rel (i + 1)) A Bt ∧
      ((Bt ∈ T.Can i ∧ ∃ X W : Wd m, Bt = X ++ W ++ FreeGroup.invRev X ∧ CycRed W ∧
          FreeOf n T.Rel (3 * τ) (i + 1) W) ∨
        (Bt ∈ T.Cycl i ∧ ∀ K, 1 ≤ K → Bounded T (i + 1) t (List.replicate K Bt).flatten))

end S72e

namespace Final

open Ind RankR

variable {m n τ k : ℕ}

structure RankStepT (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m) : Prop where
  relSpec : (setData T D).toTower.RelSpecAt (k + 1)
  can_ext : ∀ A, D.can A = D.can (T.can k A)
  ih1 : D.Can = D.can '' T.Can k
  ih2 : D.Can ⊆ T.Can k
  ih4 : ∀ A, A ∈ T.Can k →
    (∀ a u : Wd m, (List.replicate n a).flatten ∈ D.Rel → FracPower a u → u <:+: A →
      2 * u.length + (10 * τ + 4) * a.length ≤ n * a.length) → A ∈ D.Can
  ih6 : ∀ A, A ∈ D.Can → D.can A = A
  ih7 : ∀ A, D.can (FreeGroup.invRev A) = FreeGroup.invRev (D.can A)
  ih8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k + 1) ↔
    D.can A = D.can B
  ih10 : ∀ A B, A ∈ D.Can → B ∈ D.Can →
    (D.dec A B).Holds n τ 0 (setData T D).Rel D.can (k + 1) A B
  ih10_succ : ∀ A B, A ∈ D.Can → B ∈ D.Can → (D.dec A B).Refines (T.dec k A B)
  ih11 : ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
    (∀ j, j ≤ k + 1 → (List.replicate n A).flatten ∉ (setData T D).Rel j) →
    L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ D.Can →
    L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ D.Can →
    ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ D.Can
  ih12 : ∀ (A A₁ : Wd m), A ∈ D.Can → A₁ <+: A →
    ∃ A₁' D₁ D₃ : Wd m, CanTriAt n τ (setData T D).Rel (k + 1) (k + 1) D₁ [] D₃ ∧
      A₁ = A₁' ++ D₁ ∧ D.can A₁ = A₁' ++ D₃

def assembleT (hn : 1 ≤ n) (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m)
    (C : RankStepT T D) : Tower m n τ 0 ((k + 1 : ℕ) : ℕ∞) where
  Rel := (setData T D).Rel
  Can := (setData T D).Can
  can := (setData T D).can
  can_zero := (setData T D).can_zero
  can_succ := fun i hi A => by
    rcases cast_le_succ_cases hi with h | h
    · exact (setData T D).can_succ i h A
    · obtain rfl : i = k := by omega
      rw [setData_can_succ, setData_can_of_le T D le_rfl]
      exact C.can_ext A
  ih1_zero := (setData T D).ih1_zero
  ih1 := fun i hi => by
    rcases cast_le_succ_cases hi with h | h
    · exact (setData T D).ih1 i h
    · obtain rfl : i = k := by omega
      rw [setData_Can_succ, setData_can_succ, setData_Can_of_le T D le_rfl]
      exact C.ih1
  ih2 := fun i hi => by
    rcases cast_le_succ_cases hi with h | h
    · exact (setData T D).ih2 i h
    · obtain rfl : i = k := by omega
      rw [setData_Can_succ, setData_Can_of_le T D le_rfl]
      exact C.ih2
  ih3_zero := (setData T D).ih3_zero
  ih3_pow := fun i hi hi1 => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih3_pow i h hi1
    · exact (setData_ih3 hn T D C.relSpec).1
  ih3_shift := fun i hi => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih3_shift i h
    · exact (setData_ih3 hn T D C.relSpec).2.1
  ih3_inv := fun i hi => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih3_inv i h
    · exact (setData_ih3 hn T D C.relSpec).2.2.1
  ih3_disj := fun i j hi hj hne => by
    rcases cast_le_succ_cases hi with h | rfl <;> rcases cast_le_succ_cases hj with h' | rfl
    · exact (setData T D).ih3_disj i j h h' hne
    · exact (setData_ih3 hn T D C.relSpec).2.2.2 i (by have := cast_le_cast h; omega)
    · exact ((setData_ih3 hn T D C.relSpec).2.2.2 j
        (by have := cast_le_cast h'; omega)).symm
    · exact absurd rfl hne
  ih4 := fun i hi A hA hfrac => by
    rcases cast_le_succ_cases hi with h | h
    · exact (setData T D).ih4 i h A hA hfrac
    · obtain rfl : i = k := by omega
      rw [setData_Can_succ]
      rw [setData_Can_of_le T D le_rfl] at hA
      refine C.ih4 A hA (fun a u hrel hf hu => hfrac a u ?_ hf hu)
      rw [setData_rel_succ]
      exact hrel
  ih6 := fun i hi A hA => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih6 i h A hA
    · rw [setData_can_succ]
      rw [setData_Can_succ] at hA
      exact C.ih6 A hA
  ih8 := fun i hi A B => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih8 i h A B
    · rw [setData_can_succ]
      exact C.ih8 A B
  dec := (setData T D).dec
  ih10 := fun i hi A B hA hB => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih10 i h A B hA hB
    · rw [setData_can_succ, setData_dec_succ]
      rw [setData_Can_succ] at hA hB
      exact C.ih10 A B hA hB
  ih10_succ := fun i hi A B hA hB => by
    rcases cast_le_succ_cases hi with h | h
    · exact (setData T D).ih10_succ i h A B hA hB
    · obtain rfl : i = k := by omega
      rw [setData_dec_succ, setData_dec_of_le T D le_rfl]
      rw [setData_Can_succ] at hA hB
      exact C.ih10_succ A B hA hB

section AsmT

variable (hn : 1 ≤ n) (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m) (C : RankStepT T D)

theorem assembleT_h7 : (assembleT hn T D C).H7 := by
  intro i hi A
  rcases cast_le_succ_cases hi with h | rfl
  · exact (setData T D).ih7 i h A
  · change (setData T D).can (k + 1) (FreeGroup.invRev A) =
      FreeGroup.invRev ((setData T D).can (k + 1) A)
    rw [setData_can_succ]
    exact C.ih7 A

theorem assembleT_h11 : (assembleT hn T D C).H11 := by
  intro i hi A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN
  rcases cast_le_succ_cases hi with h | rfl
  · exact (setData T D).ih11 i h A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN
  · change _ ∈ (setData T D).Can (k + 1) at h1 h2 ⊢
    rw [setData_Can_succ] at h1 h2 ⊢
    exact C.ih11 A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN

theorem assembleT_h12 : (assembleT hn T D C).H12 0 := by
  intro i hi A A₁ hA hpre
  rcases cast_le_succ_cases hi with h | rfl
  · exact (setData T D).ih12 i h A A₁ hA hpre
  · change A ∈ (setData T D).Can (k + 1) at hA
    rw [setData_Can_succ] at hA
    obtain ⟨A₁', D₁, D₃, ht, he, hc⟩ := C.ih12 A A₁ hA hpre
    refine ⟨A₁', D₁, D₃, ht, he, ?_⟩
    change (setData T D).can (k + 1) A₁ = _
    rw [setData_can_succ]
    exact hc

theorem assembleT_ihUpper : S72c.IH13At (assembleT hn T D C) k :=
  (setData T D).ih13 k le_rfl

end AsmT

section Concrete

variable (T : TowerFull m n τ 0 (k : ℕ∞))

def IH11C : Prop :=
  ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
    (∀ j, j ≤ k + 1 → (List.replicate n A).flatten ∉ (setData T (DF T)).Rel j) →
    L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ (DF T).Can →
    L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ (DF T).Can →
    ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ (DF T).Can

def IH13C : Prop :=
  ∀ (A : Wd m), FreeGroup.mk A ^ n ∉ relN (setData T (DF T)).Rel (k + 1) →
    ∃ (K M₀ : ℕ) (W Z At : Wd m), K ≤ M₀ ∧
      (∀ M, M₀ ≤ M → (DF T).can (List.replicate M A).flatten =
        W ++ (List.replicate (M - K) At).flatten ++ Z) ∧
      ∃ g : FreeGroup (Fin m),
        g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈ relN (setData T (DF T)).Rel (k + 1)

end Concrete

end Final

end BurnsideOdd
