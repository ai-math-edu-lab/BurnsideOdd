import BurnsideOdd.Assembly

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Low

open Ind RankR

variable {m : ℕ}

abbrev li (c : Fin m × Bool) : Fin m × Bool := (c.1, !c.2)

theorem li_ne (c : Fin m × Bool) : li c ≠ c := by
  obtain ⟨x, b⟩ := c
  cases b <;> simp [li]

theorem li_li (c : Fin m × Bool) : li (li c) = c := by
  obtain ⟨x, b⟩ := c
  simp [li]

def NF (n : ℕ) (A : Wd m) : Prop :=
  FreeGroup.IsReduced A ∧ ∀ (c : Fin m × Bool) (k : ℕ), List.replicate k c <:+: A → 2 * k < n

theorem NF.infix {n : ℕ} {A B : Wd m} (h : NF n A) (hB : B <:+: A) : NF n B :=
  ⟨FreeGroup.IsReduced.infix h.1 hB, fun c k hk => h.2 c k (hk.trans hB)⟩

theorem nf_nil {n : ℕ} (hn : 0 < n) : NF n ([] : Wd m) := by
  refine ⟨FreeGroup.IsReduced.nil, fun c k hk => ?_⟩
  have := hk.length_le
  simp at this
  omega

theorem eq_of_mem_rep {c e : Fin m × Bool} {k : ℕ} (h : e ∈ List.replicate k c) : e = c :=
  List.eq_of_mem_replicate h

theorem rep_le_one {L : Wd m} (h : List.IsChain (fun a b : Fin m × Bool => a.1 ≠ b.1) L)
    {c : Fin m × Bool} {k : ℕ} (hk : List.replicate k c <:+: L) : k ≤ 1 := by
  by_contra hk1
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hi : [c, c] <:+: L := by
    refine List.IsInfix.trans ?_ hk
    exact ⟨[], List.replicate j c, by simp [List.replicate_succ]⟩
  have := (h.infix hi)
  rw [List.isChain_cons_cons] at this
  exact this.1 rfl

theorem isReduced_of_chain {L : Wd m} (h : List.IsChain (fun a b : Fin m × Bool => a.1 ≠ b.1) L) :
    FreeGroup.IsReduced L :=
  h.imp fun _ _ hab e => absurd e hab

theorem nf_of_chain {n : ℕ} (hn : 3 ≤ n) {L : Wd m}
    (h : List.IsChain (fun a b : Fin m × Bool => a.1 ≠ b.1) L) : NF n L :=
  ⟨isReduced_of_chain h, fun c k hk => by have := rep_le_one h hk; omega⟩

theorem isReduced_rep (k : ℕ) (c : Fin m × Bool) : FreeGroup.IsReduced (List.replicate k c) :=
  List.isChain_replicate_of_rel k (fun _ => rfl)

theorem nf_rep {n k : ℕ} (c : Fin m × Bool) (hk : 2 * k < n) : NF n (List.replicate k c) := by
  refine ⟨isReduced_rep k c, fun e j hj => ?_⟩
  have := hj.length_le
  simp at this
  omega

theorem NF.append {n : ℕ} {X Y : Wd m} (hX : NF n X) (hY : NF n Y)
    (hj : ∀ a ∈ X.getLast?, ∀ b ∈ Y.head?, a.1 ≠ b.1) : NF n (X ++ Y) := by
  refine ⟨?_, fun c k hk => ?_⟩
  · unfold FreeGroup.IsReduced
    exact List.IsChain.append hX.1 hY.1 fun a ha b hb e => absurd e (hj a ha b hb)
  · rcases List.infix_append_iff_ne_nil.mp hk with h | h | ⟨l₁, l₂, h1, h2, e, s1, p2⟩
    · exact hX.2 c k h
    · exact hY.2 c k h
    · exfalso
      have hl1 : ∀ x ∈ l₁, x = c := fun x hx => eq_of_mem_rep (e ▸ List.mem_append_left _ hx)
      have hl2 : ∀ x ∈ l₂, x = c := fun x hx => eq_of_mem_rep (e ▸ List.mem_append_right _ hx)
      obtain ⟨a, ha⟩ : ∃ a, l₁.getLast? = some a := by
        cases h : l₁.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp h) h1
        | some a => exact ⟨a, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, l₂.head? = some b := by
        cases l₂ with
        | nil => exact absurd rfl h2
        | cons b _ => exact ⟨b, rfl⟩
      have hXa : X.getLast? = some a := by
        obtain ⟨t, rfl⟩ := s1
        rw [List.getLast?_append, ha]
        rfl
      have hYb : Y.head? = some b := by
        obtain ⟨t, rfl⟩ := p2
        rw [List.head?_append, hb]
        rfl
      have ea : a = c := hl1 a (List.mem_of_getLast? ha)
      have eb : b = c := hl2 b (List.mem_of_head? hb)
      exact hj a hXa b hYb (by rw [ea, eb])

theorem NF.glue {n : ℕ} {P M S : Wd m} (h1 : NF n (P ++ M)) (h2 : NF n (M ++ S))
    {a b : Fin m × Bool} (hab : [a, b] <:+: M) (hne : a.1 ≠ b.1) : NF n (P ++ M ++ S) := by
  have hM0 : M ≠ [] := by
    rintro rfl
    have := hab.length_le
    simp at this
  refine ⟨?_, fun c k hk => ?_⟩
  · unfold FreeGroup.IsReduced
    refine List.IsChain.append h1.1 ((h2.1.infix List.infix_append_right)) ?_
    intro x hx y hy
    have hx' : x ∈ M.getLast? := by
      rw [List.getLast?_append_of_ne_nil _ hM0] at hx
      exact hx
    have h2c : List.IsChain _ (M ++ S) := h2.1
    exact (List.isChain_append.mp h2c).2.2 x hx' y hy
  · rcases List.infix_append_iff.mp hk with h | h | ⟨l₁, l₂, e, s1, p2⟩
    · exact h1.2 c k h
    · exact h2.2 c k (h.trans List.infix_append_right)
    · rcases List.suffix_or_suffix_of_suffix s1 (List.suffix_append P M) with h | h
      · refine h2.2 c k ?_
        rw [e]
        obtain ⟨t, rfl⟩ := h
        obtain ⟨u, rfl⟩ := p2
        exact ⟨t, u, by simp⟩
      · exfalso
        have hMk : [a, b] <:+: List.replicate k c := by
          rw [e]
          exact hab.trans (h.isInfix.trans List.infix_append_left)
        have ea : a = c := eq_of_mem_rep (hMk.subset (by simp))
        have eb : b = c := eq_of_mem_rep (hMk.subset (by simp))
        exact hne (by rw [ea, eb])

open Classical in
noncomputable def push (n : ℕ) (c : Fin m × Bool) : Wd m → Wd m
  | [] => [c]
  | d :: L => if d = li c then L
      else if List.replicate (n / 2) c <+: d :: L then
        List.replicate (n / 2) (li c) ++ (d :: L).drop (n / 2)
      else c :: d :: L

noncomputable def can1 (n : ℕ) (X : Wd m) : Wd m := X.foldr (push n) []

theorem can1_cons (n : ℕ) (c : Fin m × Bool) (X : Wd m) :
    can1 n (c :: X) = push n c (can1 n X) := rfl

theorem nf_push {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 = 1) (c : Fin m × Bool) {L : Wd m}
    (hL : NF n L) : NF n (push n c L) := by
  have h2 : 2 * (n / 2) + 1 = n := by omega
  have h1 : 1 ≤ n / 2 := by omega
  cases L with
  | nil => exact nf_of_chain hn (List.isChain_singleton c)
  | cons d L' =>
    simp only [push]
    split_ifs with hd hp
    · exact hL.infix (List.suffix_cons d L').isInfix
    · obtain ⟨R, hR⟩ := hp
      have hdrop : (d :: L').drop (n / 2) = R := by rw [← hR]; simp
      rw [hdrop]
      have hRnf : NF n R := hL.infix (by rw [← hR]; exact List.infix_append_right)
      refine NF.append (nf_rep _ (by omega)) hRnf ?_
      intro a ha b hb e
      have ea : a = li c := eq_of_mem_rep (List.mem_of_getLast? ha)
      rw [ea] at e
      obtain ⟨R', rfl⟩ : ∃ R', R = b :: R' := by
        cases R with
        | nil => simp at hb
        | cons b' R' => simp at hb; exact ⟨R', by rw [hb]⟩
      have hred : List.IsChain (fun a b : Fin m × Bool => a.1 = b.1 → a.2 = b.2)
          (List.replicate (n / 2) c ++ b :: R') := by
        have := hL.1
        rw [← hR] at this
        exact this
      have hcb := (List.isChain_append.mp hred).2.2 c (by
        rw [List.getLast?_replicate, ite_eq_right_iff.mpr (fun h => absurd h (by omega))]; rfl) b rfl
      have eb : b = c := Prod.ext e.symm (hcb e).symm
      have := hL.2 c (n / 2 + 1) ⟨[], R', by rw [← hR, eb]; simp [List.replicate_succ']⟩
      omega
    · refine ⟨?_, fun e k hk => ?_⟩
      · rw [FreeGroup.isReduced_cons_cons]
        refine ⟨fun e1 => ?_, hL.1⟩
        by_contra e2
        apply hd
        obtain ⟨c1, c2⟩ := c
        obtain ⟨d1, d2⟩ := d
        simp only at e1 e2
        subst e1
        cases c2 <;> cases d2 <;> simp_all [li]
      · rcases List.infix_cons_iff.mp hk with h | h
        · rcases List.prefix_cons_iff.mp h with h0 | ⟨t, ht, htp⟩
          · have := congrArg List.length h0
            simp at this
            omega
          · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
              cases k with
              | zero => simp at ht
              | succ k' => exact ⟨k', rfl⟩
            rw [List.replicate_succ] at ht
            obtain ⟨rfl, rfl⟩ := List.cons.inj ht
            by_contra hlt
            apply hp
            exact List.IsPrefix.trans
              ⟨List.replicate (k' - n / 2) e, by rw [← List.replicate_add]; congr 1; omega⟩ htp
        · exact hL.2 e k h

theorem nf_can1 {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 = 1) (X : Wd m) : NF n (can1 n X) := by
  induction X with
  | nil => exact nf_nil (by omega)
  | cons c X ih => exact nf_push hn hodd c ih

section Eqv

variable {N : Subgroup (FreeGroup (Fin m))} [hNn : N.Normal]

theorem invRev_rep (b : ℕ) (c : Fin m × Bool) :
    FreeGroup.invRev (List.replicate b c) = List.replicate b (li c) := by
  simp [FreeGroup.invRev, List.map_replicate, List.reverse_replicate]

theorem mk_rep_li (b : ℕ) (c : Fin m × Bool) :
    FreeGroup.mk (List.replicate b (li c)) = (FreeGroup.mk (List.replicate b c))⁻¹ := by
  rw [FreeGroup.inv_mk, invRev_rep]

theorem flip_mem {n : ℕ} (hN : ∀ c : Fin m × Bool, FreeGroup.mk (List.replicate n c) ∈ N)
    (L R : Wd m) (c : Fin m × Bool) {a b : ℕ} (hab : a + b = n) :
    (FreeGroup.mk (L ++ List.replicate a c ++ R))⁻¹ *
      FreeGroup.mk (L ++ List.replicate b (li c) ++ R) ∈ N := by
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
    mk_rep_li]
  set x := FreeGroup.mk L
  set y := FreeGroup.mk R
  set p := FreeGroup.mk (List.replicate a c)
  set q := FreeGroup.mk (List.replicate b c)
  have hqp : q * p = FreeGroup.mk (List.replicate n c) := by
    rw [FreeGroup.mul_mk, ← List.replicate_add, show b + a = n by omega]
  have e : (x * p * y)⁻¹ * (x * q⁻¹ * y) = y⁻¹ * (q * p)⁻¹ * y⁻¹⁻¹ := by group
  rw [e, hqp]
  exact hNn.conj_mem _ (inv_mem (hN c)) _

theorem push_mem {n : ℕ} (hodd : n % 2 = 1)
    (hN : ∀ c : Fin m × Bool, FreeGroup.mk (List.replicate n c) ∈ N) (c : Fin m × Bool)
    (L : Wd m) : (FreeGroup.mk (c :: L))⁻¹ * FreeGroup.mk (push n c L) ∈ N := by
  cases L with
  | nil =>
    show (FreeGroup.mk [c])⁻¹ * FreeGroup.mk [c] ∈ N
    rw [inv_mul_cancel]
    exact one_mem N
  | cons d L' =>
    simp only [push]
    split_ifs with hd hp
    · have e : FreeGroup.mk (c :: d :: L') = FreeGroup.mk L' := by
        rw [hd, show c :: li c :: L' = [c] ++ [li c] ++ L' from rfl, ← FreeGroup.mul_mk,
          ← FreeGroup.mul_mk, show [li c] = List.replicate 1 (li c) from rfl, mk_rep_li,
          show List.replicate 1 c = [c] from rfl, mul_inv_cancel, one_mul]
      rw [e, inv_mul_cancel]
      exact one_mem N
    · obtain ⟨R, hR⟩ := hp
      have hdrop : (d :: L').drop (n / 2) = R := by rw [← hR]; simp
      rw [hdrop, ← hR]
      have e : c :: (List.replicate (n / 2) c ++ R) = [] ++ List.replicate (n / 2 + 1) c ++ R := by
        simp [List.replicate_succ]
      rw [e, show List.replicate (n / 2) (li c) ++ R = [] ++ List.replicate (n / 2) (li c) ++ R
        from rfl]
      exact flip_mem hN [] R c (by omega)
    · rw [inv_mul_cancel]
      exact one_mem N

theorem can1_mem {n : ℕ} (hodd : n % 2 = 1)
    (hN : ∀ c : Fin m × Bool, FreeGroup.mk (List.replicate n c) ∈ N) (X : Wd m) :
    (FreeGroup.mk X)⁻¹ * FreeGroup.mk (can1 n X) ∈ N := by
  induction X with
  | nil =>
    show (FreeGroup.mk [])⁻¹ * FreeGroup.mk [] ∈ N
    rw [inv_mul_cancel]
    exact one_mem N
  | cons c X ih =>
    rw [can1_cons]
    have h2 := push_mem hodd hN c (can1 n X)
    have e : (FreeGroup.mk (c :: X))⁻¹ * FreeGroup.mk (push n c (can1 n X)) =
        ((FreeGroup.mk X)⁻¹ * FreeGroup.mk (can1 n X)) *
          ((FreeGroup.mk (c :: can1 n X))⁻¹ * FreeGroup.mk (push n c (can1 n X))) := by
      rw [show c :: X = [c] ++ X from rfl, show c :: can1 n X = [c] ++ can1 n X from rfl,
        ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
      group
    rw [e]
    exact mul_mem ih h2

end Eqv

theorem frac_rep {d : Fin m × Bool} {x : Wd m} (hf : FracPower [d] x) :
    x = List.replicate x.length d := by
  obtain ⟨N, hN⟩ := hf
  rw [List.flatten_replicate_singleton] at hN
  exact List.eq_replicate_iff.mpr ⟨rfl, fun e he => eq_of_mem_rep (hN.subset he)⟩

section Concrete

variable {n τ : ℕ} (T : TowerFull m n τ 0 ((0 : ℕ) : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem rel1_letter (c : Fin m × Bool) : List.replicate n c ∈ relDef T := by
  unfold relDef
  simp only [↓reduceIte]
  refine ⟨[c], by rw [List.flatten_replicate_singleton], ?_, rfl⟩
  show FreeGroup.IsReduced (List.replicate n c ++ List.replicate n c)
  rw [← List.replicate_add]
  exact isReduced_rep _ _

theorem relN_normal (D : RankData m) : (relN (setData T D).Rel (0 + 1)).Normal := by
  unfold relN
  exact Subgroup.normalClosure_normal

theorem relN_letter (D : RankData m) (hD : D.Rel = relDef T) (c : Fin m × Bool) :
    FreeGroup.mk (List.replicate n c) ∈ relN (setData T D).Rel (0 + 1) := by
  apply Subgroup.subset_normalClosure
  refine ⟨_, ⟨0 + 1, le_rfl, ?_⟩, rfl⟩
  rw [setData_rel_succ, hD]
  exact rel1_letter T c

theorem canRw_self_of_nf (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) (tieW : Wd m → ℕ → Bool)
    {A : Wd m} (hA : NF n A)
    (hs : A ∈ S47.SCan (ctxR T) ((n : ℚ) - (8 * (τ : ℚ) + 5) - (2 * (τ : ℚ) + 1))) :
    canRw T tieW A = A := by
  have hR := r1_ctxR T (by omega) (by omega)
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have HX : (ctxR T).WordHyp (5 * τ + 3) A := wordHyp_of_bounded T (by omega) (by
    have : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
    linarith) hs
  have K := std_ctxR T (by omega) (by omega)
  have hnil : (ctxR T).canCfgW (5 * τ + 3) (thr n τ) mSeq (tieW A) A = [] := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro a ha
    have haL := (SideSys.mem_canCfg.mp ha).1
    obtain ⟨NU, NV, hU, hV, hw⟩ := (SideSys.mem_canCfg_iff_winsV haL).mp ha
    obtain ⟨⟨γu, zu, Bu, hAu, hzu, hNU⟩, -⟩ := hU
    obtain ⟨⟨γv, zv, Bv, hAv, hzv, hNV⟩, -⟩ := hV
    obtain ⟨P, u, S, hlong, hPa⟩ := ofWord_label_occ hC HX haL
    obtain ⟨δu, -, hmu, hsu⟩ := hzu
    obtain ⟨δv, -, hmv, hsv⟩ := hzv
    subst hPa
    have s1 := (R1S.sides_general hR K HX hlong hsu).1 (by
      rw [hmu]
      simp only [List.not_mem_nil, false_iff, not_not]
      exact hAu.2.2.1)
    have s2 := (R1S.sides_general hR K HX hlong hsv).2 (by
      rw [hmv]
      simp)
    obtain ⟨hAe, -, c, hc, hf, -⟩ := hlong
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp (hR.root_len c hc)
    have hu := frac_rep hf
    have h2 := hA.2 d u.length (by rw [← hu, hAe]; exact List.infix_append _ _ _)
    rw [ctxR_n] at s2
    rcases hw with h | ⟨h, -⟩ <;> omega
  unfold canRw
  rw [RankCtx.canR_eq, hnil]
  exact TState.ofWord_word _ _ _

theorem can_self_of_nf (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) (hodd : n % 2 = 1)
    (hT : T.toTower.RelSpecUpTo 0) {A : Wd m} (hA : NF n A) :
    (rankData T (tieCR T) dec).can A = A := by
  have H := Final.hyp_tieCR T hτ hn hodd hT
  have L6 := Final.l617_tieCR T (by omega) (by omega) hT
  have hR := r1_ctxR T (by omega) (by omega)
  have hA0 : A ∈ T.Can 0 := T.toTower.mem_can_zero_of_isReduced hA.1
  have hs : A ∈ S47.SCan (ctxR T) ((n : ℚ) - (8 * (τ : ℚ) + 5) - (2 * (τ : ℚ) + 1)) := by
    refine ⟨by rw [ctxR_Can]; exact hA0, fun c hc x hx hf => ?_⟩
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp (hR.root_len c hc)
    have hxr := frac_rep hf
    have h2 := hA.2 d x.length (hxr ▸ hx)
    simp only [List.length_singleton, Nat.cast_one, mul_one]
    have h3 : 2 * (x.length : ℚ) < n := by exact_mod_cast h2
    have h4 : (38 * (τ : ℚ) + 18) ≤ n := by exact_mod_cast hn
    have h5 : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
    linarith
  show canNew T (tieCR T) A = A
  rw [← canFull_eq T (tieCR T) H A, H.lemma622 L6 hs]
  exact canRw_self_of_nf T hτ hn (tieCR T) hA hs

theorem can1_eq (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) (hodd : n % 2 = 1)
    (hT : T.toTower.RelSpecUpTo 0) (X : Wd m) :
    (rankData T (tieCR T) dec).can X = can1 n X := by
  have h8 := Final.comp_ih8 T dec hτ hn hodd hT X (can1 n X)
  have := relN_normal T (rankData T (tieCR T) dec)
  rw [← can_self_of_nf T dec hτ hn hodd hT (nf_can1 (by omega) hodd X)]
  exact h8.mp (can1_mem hodd (relN_letter T _ rfl) X)

theorem mem_can1_iff (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) (hodd : n % 2 = 1)
    (hT : T.toTower.RelSpecUpTo 0) {A : Wd m} :
    A ∈ (rankData T (tieCR T) dec).Can ↔ NF n A := by
  constructor
  · rintro ⟨Y, rfl⟩
    have e : canNew T (tieCR T) Y = (rankData T (tieCR T) dec).can Y := rfl
    rw [e, can1_eq T dec hτ hn hodd hT]
    exact nf_can1 (by omega) hodd Y
  · intro h
    exact ⟨A, can_self_of_nf T dec hτ hn hodd hT h⟩

end Concrete

theorem exists_run_prefix (c : Fin m × Bool) :
    ∀ L : Wd m, ∃ b L₀, L = List.replicate b c ++ L₀ ∧ L₀.head? ≠ some c
  | [] => ⟨0, [], rfl, by simp⟩
  | d :: L => by
    by_cases hd : d = c
    · obtain ⟨b, L₀, e, h⟩ := exists_run_prefix c L
      exact ⟨b + 1, L₀, by rw [e, hd, List.replicate_succ]; rfl, h⟩
    · exact ⟨0, d :: L, rfl, by simpa using hd⟩

theorem exists_run_suffix (c : Fin m × Bool) (L : Wd m) :
    ∃ L₀ a, L = L₀ ++ List.replicate a c ∧ L₀.getLast? ≠ some c := by
  obtain ⟨a, L₁, e, h⟩ := exists_run_prefix c L.reverse
  refine ⟨L₁.reverse, a, ?_, by rw [List.getLast?_reverse]; exact h⟩
  have := congrArg List.reverse e
  rw [List.reverse_reverse, List.reverse_append, List.reverse_replicate] at this
  exact this

theorem head_of_prefix_all {c : Fin m × Bool} {l Y : Wd m} (hne : l ≠ [])
    (hall : ∀ x ∈ l, x = c) (hp : l <+: Y) : Y.head? = some c := by
  obtain ⟨t, rfl⟩ := hp
  cases l with
  | nil => exact absurd rfl hne
  | cons y l => simp [hall y (by simp)]

theorem last_of_suffix_all {c : Fin m × Bool} {l X : Wd m} (hne : l ≠ [])
    (hall : ∀ x ∈ l, x = c) (hs : l <:+ X) : X.getLast? = some c := by
  obtain ⟨t, rfl⟩ := hs
  obtain ⟨z, hz⟩ : ∃ z, l.getLast? = some z := by
    cases h : l.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
    | some z => exact ⟨z, rfl⟩
  rw [List.getLast?_append, hz, hall z (List.mem_of_getLast? hz)]
  rfl

theorem run_split {c : Fin m × Bool} {k s : ℕ} {X Y : Wd m}
    (hX : X.getLast? ≠ some c) (hY : Y.head? ≠ some c)
    (h : List.replicate k c <:+: X ++ List.replicate s c ++ Y) :
    List.replicate k c <:+: X ∨ List.replicate k c <:+: Y ∨ k ≤ s := by
  rcases List.infix_append_iff_ne_nil.mp h with h1 | h1 | ⟨l₁, l₂, n1, n2, e1, s1, p2⟩
  · rcases List.infix_append_iff_ne_nil.mp h1 with h2 | h2 | ⟨l₃, l₄, n3, n4, e2, s3, p4⟩
    · exact Or.inl h2
    · have := h2.length_le
      simp at this
      exact Or.inr (Or.inr this)
    · exfalso
      exact hX (last_of_suffix_all n3
        (fun x hx => eq_of_mem_rep (e2 ▸ List.mem_append_left _ hx)) s3)
  · exact Or.inr (Or.inl h1)
  · exfalso
    exact hY (head_of_prefix_all n2
      (fun x hx => eq_of_mem_rep (e1 ▸ List.mem_append_right _ hx)) p2)

theorem adj_eq {L₁ L₂ : Wd m} {a b : Fin m × Bool}
    (h : FreeGroup.IsReduced (L₁ ++ a :: b :: L₂)) (e : a.1 = b.1) : a = b := by
  have h' : List.IsChain (fun a b : Fin m × Bool => a.1 = b.1 → a.2 = b.2) (a :: b :: L₂) :=
    List.IsChain.infix h List.infix_append_right
  rw [List.isChain_cons_cons] at h'
  exact Prod.ext e (h'.1 e)

theorem all_eq_of_no_break : ∀ {L : Wd m} {a : Fin m × Bool}, FreeGroup.IsReduced (a :: L) →
    (∀ x y, [x, y] <:+: a :: L → x.1 = y.1) → ∀ z ∈ a :: L, z = a
  | [], a, _, _, z, hz => by simpa using hz
  | b :: L, a, hr, hb, z, hz => by
    have eab : a = b := by
      have := hb a b ⟨[], L, rfl⟩
      exact adj_eq (L₁ := []) hr this
    have ih := all_eq_of_no_break (L := L) (a := b) (FreeGroup.IsReduced.infix hr
      (List.suffix_cons a (b :: L)).isInfix)
      (fun x y hxy => hb x y (hxy.trans (List.suffix_cons a (b :: L)).isInfix))
    rcases List.mem_cons.mp hz with rfl | hz
    · rfl
    · rw [ih z hz, eab]

theorem flatten_rep_succ (j : ℕ) (A : Wd m) :
    (List.replicate (j + 1) A).flatten = (List.replicate j A).flatten ++ A := by
  rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]

theorem pow_prefix (L R A : Wd m) {j t : ℕ} (h : j ≤ t) :
    L ++ (List.replicate j A).flatten <:+: L ++ (List.replicate t A).flatten ++ R := by
  obtain ⟨d, rfl⟩ : ∃ d, t = j + d := ⟨t - j, by omega⟩
  rw [List.replicate_add, List.flatten_append]
  exact ⟨[], (List.replicate d A).flatten ++ R, by simp only [List.nil_append, List.append_assoc]⟩

theorem pow_suffix (L R A : Wd m) {j t : ℕ} (h : j ≤ t) :
    (List.replicate j A).flatten ++ R <:+: L ++ (List.replicate t A).flatten ++ R := by
  obtain ⟨d, rfl⟩ : ∃ d, t = d + j := ⟨t - j, by omega⟩
  rw [List.replicate_add, List.flatten_append]
  exact ⟨L ++ (List.replicate d A).flatten, [], by simp only [List.append_nil, List.append_assoc]⟩

theorem flatten_rep_two (A : Wd m) : (List.replicate 2 A).flatten = A ++ A := by
  simp [List.replicate_succ]

theorem flatten_rep_one (A : Wd m) : (List.replicate 1 A).flatten = A := by
  simp

section Rank1

variable {n τ : ℕ} (T : TowerFull m n τ 0 ((0 : ℕ) : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)
variable (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo 0)

theorem fr_run (D : RankData m) (hD : D.Rel = relDef T) {α : ℕ} (hα : 1 ≤ α) (p : ℕ)
    (e : Fin m × Bool) : FreeMod n (setData T D).Rel α (0 + 1) (List.replicate p e) := by
  refine ⟨isReduced_rep p e, fun V hV hVr hin => ?_⟩
  have hV0 : V ≠ [] := by
    rintro rfl
    exact absurd (hV [] 0 rfl) (by omega)
  have hVe : ∀ x ∈ V, x = e := by
    intro x hx
    obtain ⟨j, rfl⟩ : ∃ j, α = j + 1 := ⟨α - 1, by omega⟩
    have : x ∈ (List.replicate (j + 1) V).flatten := by
      rw [List.replicate_succ, List.flatten_cons]
      exact List.mem_append_left _ hx
    exact eq_of_mem_rep (hin.subset this)
  have hVr' : V = (List.replicate V.length [e]).flatten := by
    rw [List.flatten_replicate_singleton]
    exact List.eq_replicate_iff.mpr ⟨rfl, hVe⟩
  have h1 : V.length = 1 := hV _ _ hVr'
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h1
  have hxe : x = e := hVe x (by simp)
  apply hVr 1 le_rfl le_rfl
  rw [show (1 : ℕ) = 0 + 1 from rfl, setData_rel_succ, hD, List.flatten_replicate_singleton, hxe]
  exact rel1_letter T e

include hτ hn hodd hT

theorem tailFree_rank1 : Ind12.TailFree T (rankData T (tieCR T) dec) := by
  intro A A₁ hA hpre
  rw [mem_can1_iff T dec hτ hn hodd hT] at hA
  refine ⟨A₁, [], List.prefix_refl _, ?_, S71d.freeMod_nil' _ (by omega)⟩
  rw [List.append_nil]
  exact can_self_of_nf T dec hτ hn hodd hT (hA.infix hpre.isInfix)

theorem prop719Nil_rank1 :
    S71d.Prop719Nil T (rankData T (tieCR T) dec) (S71d.Fr1 T (rankData T (tieCR T) dec)) := by
  intro A B A'' B'' hA hB hA'' hB'' hW
  rw [mem_can1_iff T dec hτ hn hodd hT] at hA hB
  have nA := hA.infix hA''.isInfix
  have nB := hB.infix hB''.isInfix
  have hWr : FreeGroup.IsReduced (A'' ++ B'') := T.toTower.mem_can_isReduced le_rfl hW
  have hτ1 : 1 ≤ τ - 1 := by omega
  by_cases hnf : NF n (A'' ++ B'')
  · refine ⟨A'', [], B'', List.prefix_refl _, List.suffix_refl _, ?_,
      S71d.freeMod_nil' _ hτ1, fun _ _ => can_self_of_nf T dec hτ hn hodd hT hnf⟩
    rw [List.append_nil]
    exact can_self_of_nf T dec hτ hn hodd hT hnf
  · have : ∃ c k, List.replicate k c <:+: A'' ++ B'' ∧ n ≤ 2 * k := by
      by_contra hno
      apply hnf
      refine ⟨hWr, fun c k hk => ?_⟩
      by_contra h2
      exact hno ⟨c, k, hk, by omega⟩
    obtain ⟨c, k, hk, hkn⟩ := this
    obtain ⟨A₀, a, eA, hA₀⟩ := exists_run_suffix c A''
    obtain ⟨b, B₀, eB, hB₀⟩ := exists_run_prefix c B''
    have eW : A'' ++ B'' = A₀ ++ List.replicate (a + b) c ++ B₀ := by
      rw [eA, eB, List.replicate_add]
      simp only [List.append_assoc]
    have ha : 2 * a < n := nA.2 c a (by rw [eA]; exact List.infix_append_right)
    have hb : 2 * b < n := nB.2 c b (by rw [eB]; exact List.infix_append_left)
    have hk1 : 1 ≤ k := by omega
    rw [eW] at hk
    have hab : k ≤ a + b := by
      rcases run_split hA₀ hB₀ hk with h | h | h
      · have := nA.2 c k (by rw [eA]; exact h.trans List.infix_append_left); omega
      · have := nB.2 c k (by rw [eB]; exact h.trans List.infix_append_right); omega
      · exact h
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    set p := n - (a + b) with hp
    have hp1 : 1 ≤ p := by omega
    have hp2 : 2 * p < n := by omega
    have jA : ∀ x ∈ A₀.getLast?, ∀ y ∈ (List.replicate p (li c)).head?, x.1 ≠ y.1 := by
      intro x hx y hy exy
      have hy' : y = li c := eq_of_mem_rep (List.mem_of_head? hy)
      rw [hy'] at exy
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have hred : FreeGroup.IsReduced (A₀.dropLast ++ x :: c :: List.replicate a' c) := by
        have e1 : A₀ = A₀.dropLast ++ [x] :=
          (List.dropLast_append_getLast? x hx).symm
        have := hA''.isInfix
        have h2 := FreeGroup.IsReduced.infix hA.1 hA''.isInfix
        rw [eA, e1] at h2
        simpa [List.replicate_succ] using h2
      have := adj_eq hred exy
      rw [this] at hx
      exact hA₀ hx
    have jB : ∀ x ∈ (A₀ ++ List.replicate p (li c)).getLast?, ∀ y ∈ B₀.head?, x.1 ≠ y.1 := by
      intro x hx y hy exy
      have hx' : x = li c := by
        rw [List.getLast?_append, List.getLast?_replicate, ite_eq_right_iff.mpr (fun h => absurd h (by omega))] at hx
        simp at hx
        exact hx.symm
      rw [hx'] at exy
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      obtain ⟨B₁, rfl⟩ : ∃ B₁, B₀ = y :: B₁ := by
        cases B₀ with
        | nil => simp at hy
        | cons y' B₁ => simp at hy; exact ⟨B₁, by rw [hy]⟩
      have hred : FreeGroup.IsReduced (List.replicate b' c ++ c :: y :: B₁) := by
        have h2 := FreeGroup.IsReduced.infix hB.1 hB''.isInfix
        rw [eB] at h2
        simpa [List.replicate_succ'] using h2
      have := adj_eq hred exy
      rw [← this] at hB₀
      exact hB₀ rfl
    have nW' : NF n (A₀ ++ List.replicate p (li c) ++ B₀) :=
      NF.append (NF.append (nA.infix (by rw [eA]; exact List.infix_append_left))
        (nf_rep _ hp2) jA) (nB.infix (by rw [eB]; exact List.infix_append_right)) jB
    have hcan : (rankData T (tieCR T) dec).can (A'' ++ B'') =
        A₀ ++ List.replicate p (li c) ++ B₀ := by
      rw [← can_self_of_nf T dec hτ hn hodd hT nW']
      have h8 := Final.comp_ih8 T dec hτ hn hodd hT (A'' ++ B'')
        (A₀ ++ List.replicate p (li c) ++ B₀)
      have := relN_normal T (rankData T (tieCR T) dec)
      refine h8.mp ?_
      rw [eW]
      exact flip_mem (relN_letter T _ rfl) A₀ B₀ c (by omega)
    refine ⟨A₀, List.replicate p (li c), B₀, ⟨_, eA.symm⟩, ⟨_, eB.symm⟩, hcan,
      fr_run T _ rfl hτ1 p (li c), fun h1 _ => ?_⟩
    exfalso
    have := congrArg List.length eA
    rw [h1, List.length_append, List.length_replicate] at this
    omega

theorem ih11_rank1 : ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
    (∀ j, j ≤ 0 + 1 → (List.replicate n A).flatten ∉
      (setData T (rankData T (tieCR T) dec)).Rel j) →
    L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ (rankData T (tieCR T) dec).Can →
    L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ (rankData T (tieCR T) dec).Can →
    ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ (rankData T (tieCR T) dec).Can := by
  intro A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN
  rw [mem_can1_iff T dec hτ hn hodd hT] at h1 h2 ⊢
  have hAr : FreeGroup.IsReduced A := FreeGroup.IsReduced.infix hc List.infix_append_left
  obtain ⟨a₀, A', rfl⟩ : ∃ a₀ A', A = a₀ :: A' := by
    cases A with
    | nil => exact absurd (hp [] 0 rfl) (by omega)
    | cons a₀ A' => exact ⟨a₀, A', rfl⟩
  have hbr : ∃ x y, [x, y] <:+: a₀ :: A' ∧ x.1 ≠ y.1 := by
    by_contra hno
    have hno' : ∀ x y, [x, y] <:+: a₀ :: A' → x.1 = y.1 := by
      intro x y hxy
      by_contra h3
      exact hno ⟨x, y, hxy, h3⟩
    have hall := all_eq_of_no_break hAr hno'
    have e : a₀ :: A' = (List.replicate (a₀ :: A').length [a₀]).flatten := by
      rw [List.flatten_replicate_singleton]
      exact List.eq_replicate_iff.mpr ⟨rfl, hall⟩
    have hl := hp _ _ e
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hl
    apply hrel 1 le_rfl
    rw [show (1 : ℕ) = 0 + 1 from rfl, setData_rel_succ, hx]
    show List.flatten (List.replicate n [x]) ∈ relDef T
    rw [List.flatten_replicate_singleton]
    exact rel1_letter T x
  obtain ⟨x, y, hxy, hne⟩ := hbr
  set A := a₀ :: A'
  have hτ2 : 2 ≤ τ := by omega
  have hAA : NF n (A ++ A) := by
    refine h1.infix ?_
    have := pow_prefix L₁ R₁ A (j := 2) (t := τ) (by omega)
    rw [flatten_rep_two] at this
    exact List.infix_append_right.trans this
  have hL : ∀ j, NF n (L₁ ++ (List.replicate (j + 1) A).flatten) := by
    intro j
    induction j with
    | zero => exact h1.infix (pow_prefix L₁ R₁ A (by omega))
    | succ i ih =>
      have e : L₁ ++ (List.replicate (i + 1 + 1) A).flatten =
          (L₁ ++ (List.replicate i A).flatten) ++ A ++ A := by
        rw [flatten_rep_succ, flatten_rep_succ]
        simp only [List.append_assoc]
      rw [e]
      refine NF.glue ?_ hAA hxy hne
      rw [flatten_rep_succ] at ih
      simpa only [List.append_assoc] using ih
  obtain ⟨i, rfl⟩ : ∃ i, N = i + 1 := ⟨N - 1, by omega⟩
  have e : L₁ ++ (List.replicate (i + 1) A).flatten ++ R₂ =
      (L₁ ++ (List.replicate i A).flatten) ++ A ++ R₂ := by
    rw [flatten_rep_succ]
    simp only [List.append_assoc]
  rw [e]
  refine NF.glue ?_ ?_ hxy hne
  · have := hL i
    rw [flatten_rep_succ] at this
    simpa only [List.append_assoc] using this
  · refine h2.infix ?_
    have := pow_suffix L₂ R₂ A (j := 1) (t := τ) (by omega)
    rwa [flatten_rep_one] at this

end Rank1

end Low

end BurnsideOdd
