import BurnsideOdd.Induction
import BurnsideOdd.Section47b
import BurnsideOdd.Section6
import BurnsideOdd.Prop520Word
import BurnsideOdd.IH12
import BurnsideOdd.ComplLeft
import BurnsideOdd.Section72c
import BurnsideOdd.InvTurn
import BurnsideOdd.Lemma617
import BurnsideOdd.TurnCorrC
import BurnsideOdd.Lemma519

namespace BurnsideOdd

namespace RankR

open Ind

variable {m n τ k : ℕ}

def relDef (T : TowerFull m n τ 0 (k : ℕ∞)) : Set (Wd m) :=
  if k = 0 then
    {w | ∃ x : Wd m, w = (List.replicate n x).flatten ∧ w ∈ T.toTower.Cycl k ∧ x.length = 1}
  else if k = 1 then
    {w | ∃ x : Wd m, w = (List.replicate n x).flatten ∧ w ∈ T.toTower.Cycl k ∧
      Primitive x ∧ 1 < x.length ∧
      ∀ a : Wd m, CycRed a → a ≠ [] → ¬ CycContains x (List.replicate τ a).flatten}
  else
    {w | ∃ x : Wd m, w = (List.replicate n x).flatten ∧ w ∈ T.toTower.Cycl k ∧ Primitive x ∧
      ∀ a : Wd m, CycRed a → Primitive a → CycContains x (List.replicate τ a).flatten →
        ∃ j, 1 ≤ j ∧ j ≤ k ∧ (List.replicate n a).flatten ∈ T.Rel j}

theorem relSpec_of (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m) (hD : D.Rel = relDef T) :
    (setData T D).toTower.RelSpecAt (k + 1) := by
  have hcyc : (setData T D).toTower.Cycl k = T.toTower.Cycl k :=
    (setData_extends T D).cycl_eq (Nat.lt_succ_self k)
  have hrel : (setData T D).Rel (k + 1) = relDef T := by rw [setData_rel_succ, hD]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hk : k = 0 := by omega
    subst hk
    show (setData T D).Rel (0 + 1) = _
    rw [hrel, relDef, ite_eq_left rfl, hcyc]
  · have hk : k = 1 := by omega
    subst hk
    show (setData T D).Rel (1 + 1) = _
    rw [hrel, relDef, ite_eq_right (by omega), ite_eq_left rfl, hcyc]
  · rw [hrel, relDef, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel, hcyc]
    ext w
    constructor
    · rintro ⟨x, h1, h2, h3, h4⟩
      refine ⟨x, h1, h2, h3, fun a ha1 ha2 ha3 => ?_⟩
      obtain ⟨j, hj1, hj2, hj⟩ := h4 a ha1 ha2 ha3
      exact ⟨j, hj1, hj2, by rw [setData_rel_of_le T D hj2]; exact hj⟩
    · rintro ⟨x, h1, h2, h3, h4⟩
      refine ⟨x, h1, h2, h3, fun a ha1 ha2 ha3 => ?_⟩
      obtain ⟨j, hj1, hj2, hj⟩ := h4 a ha1 ha2 ha3
      exact ⟨j, hj1, hj2, by rw [← setData_rel_of_le T D hj2]; exact hj⟩

def D0 (T : TowerFull m n τ 0 (k : ℕ∞)) : RankData m where
  Rel := relDef T
  Can := ∅
  can := id
  dec := fun _ _ => ⟨[], [], [], [], [], []⟩

instance relN_normal (Rel : ℕ → Set (Wd m)) (i : ℕ) : (relN Rel i).Normal := by
  unfold relN
  infer_instance

noncomputable def ctxR (T : TowerFull m n τ 0 (k : ℕ∞)) : RankCtx (Fin m × Bool) :=
  (setData T (D0 T)).toTower.ctxS (k + 1) τ

section Ctx

variable (T : TowerFull m n τ 0 (k : ℕ∞))

theorem ctxR_n : (ctxR T).n = n := rfl
theorem ctxR_τ : (ctxR T).τ = τ := rfl
theorem ctxR_S : (ctxR T).S = τ := rfl
theorem ctxR_inv : (ctxR T).inv = TowerGlue.linv := rfl

theorem mem_root {a : Wd m} : a ∈ (ctxR T).Root ↔ (List.replicate n a).flatten ∈ relDef T := by
  show (List.replicate n a).flatten ∈ (setData T (D0 T)).Rel (k + 1) ↔ _
  rw [setData_rel_succ]
  rfl

theorem ctxR_Can : (ctxR T).Can = T.Can k := by
  show (setData T (D0 T)).Can (k + 1 - 1) = _
  rw [Nat.add_sub_cancel, setData_Can_of_le T _ le_rfl]

theorem ctxR_can : (ctxR T).can = T.can k := by
  show (setData T (D0 T)).can (k + 1 - 1) = _
  rw [Nat.add_sub_cancel, setData_can_of_le T _ le_rfl]

theorem ctxR_Tri : (ctxR T).Tri = T.toTower.Tri k := by
  show (setData T (D0 T)).toTower.Tri (k + 1 - 1) = _
  rw [Nat.add_sub_cancel]
  exact (setData_extends T (D0 T)).tri_eq (by omega)

theorem hyps (hn : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) :
    (ctxR T).Axioms ∧ S47.Classif (ctxR T) ∧ (ctxR T).S ≤ (ctxR T).τ :=
  (setData T (D0 T)).s47_hyps (k + 1) (by omega) (sub_cast k) hn hτ hτn
    (relSpec_of T (D0 T) rfl)

theorem ih3 (hn : 1 ≤ n) : (setData T (D0 T)).toTower.IH3At (k + 1) :=
  setData_ih3 hn T (D0 T) (relSpec_of T (D0 T) rfl)

end Ctx

def thr (n τ : ℕ) (j : ℕ) : ℕ := if j = 1 then 2 * n - (22 * τ + 10) else n + 10 * τ + 4

abbrev mSeq : ℕ → ℕ := BurnsideOdd.m

noncomputable def canRw (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool) (X : Wd m) :
    Wd m :=
  (ctxR T).canR (5 * τ + 3) (thr n τ) mSeq (tieW X) X

abbrev turnR (C : RankCtx (Fin m × Bool)) : Wd m → Wd m → ℚ → Prop := S47i.TurnGR C

def relPrev (T : TowerFull m n τ 0 (k : ℕ∞)) : Set (Wd m) := {w | ∃ j, j ≤ k ∧ w ∈ T.Rel j}

def kapEQ (n τ : ℕ) : ℚ := (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 + τ + (2 * τ + 1)

noncomputable def prodR (T : TowerFull m n τ 0 (k : ℕ∞)) (A B : Wd m) : Wd m :=
  S47h.prod (ctxR T) (kapEQ n τ) (4 * τ) A B

def stabR (T : TowerFull m n τ 0 (k : ℕ∞)) (A : Wd m) : Set (Wd m) :=
  {B | A ∈ S47.SCan (ctxR T) ((n : ℚ) - (8 * (τ : ℚ) + 5)) ∧
    Relation.ReflTransGen (fun X Y => X ∈ (Set.univ : Set (Wd m)) ∧ Y ∈ (Set.univ : Set (Wd m)) ∧
      ∃ q, 9 * (τ : ℚ) + 5 ≤ q ∧ turnR (ctxR T) X Y q) A B}

noncomputable def ctx6 (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool) :
    Sec6.Ctx m where
  n := n
  τ := τ
  RelPrev := relPrev T
  RelTop := relDef T
  CanPrev := T.Can k
  canPrev := T.can k
  canR := canRw T tieW
  SCan := S47.SCan (ctxR T)
  turn := turnR (ctxR T)
  prod := prodR T
  stab := stabR T
  Free := S47.Free (ctxR T) τ
  lam := (n : ℚ) / 2 + 3 * (τ : ℚ) + 1
  mu := (n : ℚ) - (8 * (τ : ℚ) + 5)
  lamR := (n : ℚ) / 2 + 3 * (τ : ℚ) + 1
  pe := kapEQ n τ + 4 * (τ : ℚ)

def NR (T : TowerFull m n τ 0 (k : ℕ∞)) : Subgroup (FreeGroup (Fin m)) :=
  Subgroup.normalClosure (FreeGroup.mk '' (relPrev T ∪ relDef T))

def HasLamForm (T : TowerFull m n τ 0 (k : ℕ∞)) (X : Wd m) : Prop :=
  ∃ A' ∈ S47.SCan (ctxR T) ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1), Sec6.Eqv (NR T) X A'

open Classical in
noncomputable def lamForm (T : TowerFull m n τ 0 (k : ℕ∞)) (X : Wd m) : Wd m :=
  if h : HasLamForm T X then Classical.choose h else X

noncomputable def canNew (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool) (A : Wd m) :
    Wd m :=
  canRw T tieW (lamForm T (T.can k A))

noncomputable def rankData (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)
    (dec : Wd m → Wd m → Dec10 m) : RankData m where
  Rel := relDef T
  Can := Set.range (canNew T tieW)
  can := canNew T tieW
  dec := dec

section Easy

variable (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool) (dec : Wd m → Wd m → Dec10 m)

theorem relSpec : (setData T (rankData T tieW dec)).toTower.RelSpecAt (k + 1) :=
  relSpec_of T _ rfl

theorem can_ext : ∀ A, (rankData T tieW dec).can A = (rankData T tieW dec).can (T.can k A) := by
  intro A
  show canRw T tieW (lamForm T (T.can k A)) = canRw T tieW (lamForm T (T.can k (T.can k A)))
  rw [T.toTower.can_can le_rfl]

theorem ih1 : (rankData T tieW dec).Can = (rankData T tieW dec).can '' T.Can k := by
  ext X
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨T.can k A, T.toTower.can_mem k le_rfl A, (can_ext T tieW dec A).symm⟩
  · rintro ⟨A, -, rfl⟩
    exact ⟨A, rfl⟩

theorem wordHyp_of_lam (hτ : 1 ≤ τ) (hn : 22 * τ + 12 ≤ n) {Y : Wd m}
    (hY : Y ∈ S47.SCan (ctxR T) ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1)) :
    (ctxR T).WordHyp (5 * τ + 3) Y := by
  refine RankCtx.wordHyp_art rfl hτ hY.1 ?_
  intro P u S a hA _ ha hf
  have hb := hY.2 a ha u ⟨P, S, hA.symm⟩ hf
  have hn' : (22 * (τ : ℚ) + 12) ≤ n := by exact_mod_cast hn
  have ha0 : (0 : ℚ) ≤ a.length := Nat.cast_nonneg _
  have key : (u.length : ℚ) + (8 * (τ : ℚ) + 5) * a.length ≤ (n : ℚ) * a.length := by
    nlinarith [mul_nonneg (sub_nonneg.2 hn') ha0]
  have key' : u.length + (8 * τ + 5) * a.length ≤ n * a.length := by exact_mod_cast key
  show u.length + (7 * τ + 4) * a.length ≤ n * a.length
  exact budget_le (by omega) key'

theorem canRw_mem (hτ : 2 ≤ τ) (hn : 22 * τ + 12 ≤ n) {Y : Wd m}
    (hY : Y ∈ S47.SCan (ctxR T) ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1)) : canRw T tieW Y ∈ T.Can k := by
  have hC := (hyps T (by omega) hτ (by omega)).1
  have h := RankCtx.canR_mem hC (wordHyp_of_lam T (by omega) hn hY) (thr n τ) mSeq (tieW Y)
  rw [ctxR_Can] at h
  exact h

theorem ih2 (hτ : 2 ≤ τ) (hn : 22 * τ + 12 ≤ n) (h472 : ∀ X ∈ T.Can k, HasLamForm T X) :
    (rankData T tieW dec).Can ⊆ T.Can k := by
  rintro _ ⟨A, rfl⟩
  have hex := h472 _ (T.toTower.can_mem k le_rfl A)
  show canRw T tieW (lamForm T (T.can k A)) ∈ T.Can k
  unfold lamForm
  rw [dite_eq_left hex]
  exact canRw_mem T tieW hτ hn (Classical.choose_spec hex).1

end Easy

section Fields

variable (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)

theorem cubeFree_singleton (x : Fin m × Bool) : CubeFree [x] := by
  intro u hu h
  have h1 := h.length_le
  have h2 := List.length_pos_of_ne_nil hu
  simp only [List.length_append, List.length_singleton] at h1
  omega

theorem cubeFree_nil : CubeFree ([] : Wd m) := by
  intro u hu h
  have h1 := h.length_le
  have h2 := List.length_pos_of_ne_nil hu
  simp only [List.length_append, List.length_nil] at h1
  omega

theorem letter_can (hn : 10 * τ + 10 ≤ n) (x : Fin m × Bool) : [x] ∈ T.Can k :=
  T.toTower.mem_can_of_cubeFree hn FreeGroup.IsReduced.singleton (cubeFree_singleton x) k le_rfl

theorem nil_can (hn : 10 * τ + 10 ≤ n) : ([] : Wd m) ∈ T.Can k :=
  T.toTower.mem_can_of_cubeFree hn FreeGroup.IsReduced.nil cubeFree_nil k le_rfl

theorem free_of_tri (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) {D₁ D₂ D₃ : Wd m}
    (h : T.toTower.Tri k D₁ D₂ D₃) :
    S47.Free (ctxR T) τ D₁ ∧ S47.Free (ctxR T) τ D₂ ∧ S47.Free (ctxR T) τ D₃ := by
  have hC := (hyps T (by omega) hτ (by omega)).1
  have ht : (ctxR T).Tri D₁ D₂ D₃ := by rw [ctxR_Tri]; exact h
  exact ⟨fun c hc => hC.side_runs D₁ ⟨_, _, _, ht, Or.inl rfl⟩ c hc,
    fun c hc => hC.side_runs D₂ ⟨_, _, _, ht, Or.inr (Or.inl rfl)⟩ c hc,
    fun c hc => hC.side_runs D₃ ⟨_, _, _, ht, Or.inr (Or.inr rfl)⟩ c hc⟩

theorem f_canPrev_mem : ∀ A, (ctx6 T tieW).canPrev A ∈ (ctx6 T tieW).CanPrev :=
  fun A => T.toTower.can_mem k le_rfl A

theorem f_ih6 : ∀ A ∈ (ctx6 T tieW).CanPrev, (ctx6 T tieW).canPrev A = A :=
  fun A hA => T.ih6 k le_rfl A hA

theorem f_ih8 : ∀ A B, (ctx6 T tieW).canPrev A = (ctx6 T tieW).canPrev B ↔
    Sec6.Eqv (ctx6 T tieW).Nprev A B :=
  fun A B => (T.ih8 k le_rfl A B).symm

theorem f_ihBase : ∀ A L U R, A ∈ (ctx6 T tieW).CanPrev → A = L ++ U ++ R → U ≠ [] →
    ¬ Sec6.Eqv (ctx6 T tieW).Nprev [] U := by
  intro A L U R hA hLUR hU h
  apply T.ih9 k le_rfl A U hA ⟨L, R, hLUR.symm⟩ hU
  have h' : (FreeGroup.mk ([] : Wd m))⁻¹ * FreeGroup.mk U ∈ relN T.Rel k := h
  rwa [← FreeGroup.one_eq_mk, inv_one, one_mul] at h'

theorem f_ih12 (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) : ∀ A A₁, A ∈ (ctx6 T tieW).CanPrev →
    A₁ <+: A → ∃ A₁' D, A₁' <+: A₁ ∧ (ctx6 T tieW).Free D ∧
      (ctx6 T tieW).canPrev A₁ = A₁' ++ D := by
  intro A A₁ hA hpre
  obtain ⟨A₁', D₁, D₃, htri, he, hc⟩ := T.ih12 k le_rfl A A₁ hA hpre
  exact ⟨A₁', D₃, ⟨D₁, he.symm⟩, (free_of_tri T hτ hn htri).2.2, hc⟩

theorem f_ihMid (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) : ∀ A x, A ∈ (ctx6 T tieW).CanPrev →
    ∃ A' D z, A' <+: A ∧ (ctx6 T tieW).Free D ∧ z.length ≤ 1 ∧
      (ctx6 T tieW).canPrev (A ++ [x]) = A' ++ D ++ z := by
  intro A x hA
  obtain ⟨htri, hA', hB', -, hcan⟩ := T.ih10 k le_rfl A [x] hA (letter_can T (by omega) x)
  refine ⟨_, _, _, ⟨_, (List.append_assoc _ _ _).symm.trans hA'.symm⟩,
    (free_of_tri T hτ hn htri).2.2, ?_, hcan⟩
  have := congrArg List.length hB'
  simp only [List.length_append, List.length_singleton, FreeGroup.invRev_length] at this
  omega

theorem f_scan_sub : ∀ κ, (ctx6 T tieW).SCan κ ⊆ (ctx6 T tieW).CanPrev := fun _ X hX => by
  have h := hX.1
  rw [ctxR_Can] at h
  exact h

theorem f_scan_mono : ∀ κ κ', κ ≤ κ' → (ctx6 T tieW).SCan κ ⊆ (ctx6 T tieW).SCan κ' :=
  fun _ _ h => S47.scan_mono h

theorem f_bounded (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) : ∀ κ A B q, A ∈ (ctx6 T tieW).SCan κ →
    (ctx6 T tieW).turn A B q → q ≤ κ := by
  rintro κ A B q hA ⟨L, u, R, a, v, t, -, rfl⟩
  have hC := (hyps T (by omega) hτ (by omega)).1
  have h1 : (u.length : ℚ) ≤ κ * a.length :=
    hA.2 a t.root u ⟨L, R, t.hA.symm⟩ (S47h.compl_fracPower t.compl)
  have ha : (0 : ℚ) < a.length := by exact_mod_cast S47.root_pos hC t.root
  rw [div_le_iff₀ ha]
  exact h1

theorem f_nil_mem (hn : 34 * τ + 14 ≤ n) : [] ∈ (ctx6 T tieW).SCan (ctx6 T tieW).lam :=
  S47.nil_mem (show (0 : ℚ) ≤ (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 from by
      have := Nat.cast_nonneg (α := ℚ) n
      have := Nat.cast_nonneg (α := ℚ) τ
      linarith)
    (by rw [ctxR_Can]; exact nil_can T (by omega))

theorem f_letter_mem (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) :
    ∀ x, [x] ∈ (ctx6 T tieW).SCan (ctx6 T tieW).lam := fun x =>
  S47.letter_mem (hyps T (by omega) hτ (by omega)).1
    (show (1 : ℚ) ≤ (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 from by
      have := Nat.cast_nonneg (α := ℚ) n
      have := Nat.cast_nonneg (α := ℚ) τ
      linarith)
    (by rw [ctxR_Can]; exact letter_can T (by omega) x)

theorem f_no_turn_nil : ∀ B q, ¬ (ctx6 T tieW).turn [] B q := by
  rintro B q ⟨L, u, R, a, v, t, hu, -⟩
  apply hu
  have h := congrArg List.length t.hA
  simp only [List.length_nil, List.length_append] at h
  exact List.length_eq_zero_iff.mp (by omega)

theorem f_scan_inv (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) : ∀ κ A, A ∈ (ctx6 T tieW).SCan κ →
    FreeGroup.invRev A ∈ (ctx6 T tieW).SCan κ := by
  intro κ A hA
  have hC := (hyps T (by omega) hτ (by omega)).1
  have hinv : ∀ X ∈ (ctxR T).Can, winv (ctxR T).inv X ∈ (ctxR T).Can := by
    intro X hX
    rw [ctxR_Can] at hX ⊢
    rw [ctxR_inv, TowerGlue.winv_linv]
    exact T.invRev_mem_can le_rfl hX
  have h := S47.scan_inv hC hinv hA
  rwa [ctxR_inv, TowerGlue.winv_linv] at h

theorem relN_le_NR : relN T.Rel k ≤ NR T :=
  Subgroup.normalClosure_mono (Set.image_mono Set.subset_union_left)

theorem f_turn_equiv : ∀ A B q, (ctx6 T tieW).turn A B q → Sec6.Eqv (ctx6 T tieW).N A B := by
  rintro A B q ⟨L, u, R, a, v, t, -, -⟩
  show (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ NR T
  have hroot : (List.replicate n a).flatten ∈ relDef T := (mem_root T).1 t.root
  have hB : B = T.can k (L ++ v ++ R) := by rw [t.hB, ctxR_can]
  have hu : FreeGroup.mk u = FreeGroup.mk (List.replicate n a).flatten * FreeGroup.mk v := by
    rcases t.compl with ⟨w, huw, hvw⟩ | ⟨huv, -⟩
    · have huw' : u ++ w = (List.replicate n a).flatten := huw
      have hv : v = FreeGroup.invRev w := by rw [hvw, ctxR_inv, TowerGlue.winv_linv]
      rw [← huw', hv, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
      group
    · rw [huv, ← FreeGroup.mul_mk]
      rfl
  have h1 : (FreeGroup.mk (L ++ v ++ R))⁻¹ * FreeGroup.mk B ∈ NR T := by
    rw [hB]
    exact relN_le_NR T (T.toTower.can_equiv le_rfl _)
  have h2 : FreeGroup.mk (List.replicate n a).flatten ∈ NR T :=
    Subgroup.subset_normalClosure ⟨_, Or.inr hroot, rfl⟩
  have hN : (NR T).Normal := Subgroup.normalClosure_normal
  have h3 := hN.conj_mem _ (inv_mem h2) (FreeGroup.mk v * FreeGroup.mk R)⁻¹
  have e : (FreeGroup.mk A)⁻¹ * FreeGroup.mk B =
      ((FreeGroup.mk v * FreeGroup.mk R)⁻¹ * (FreeGroup.mk (List.replicate n a).flatten)⁻¹ *
        (FreeGroup.mk v * FreeGroup.mk R)⁻¹⁻¹) *
      ((FreeGroup.mk (L ++ v ++ R))⁻¹ * FreeGroup.mk B) := by
    rw [t.hA]
    simp only [← FreeGroup.mul_mk]
    rw [hu]
    group
  rw [e]
  exact mul_mem h3 h1

theorem f_rel_cyc (hn : 1 ≤ n) : ∀ P Q, P ++ Q ∈ (ctx6 T tieW).RelPrev ∪ (ctx6 T tieW).RelTop →
    Q ++ P ∈ (ctx6 T tieW).RelPrev ∪ (ctx6 T tieW).RelTop := by
  rintro P Q (⟨j, hj, hw⟩ | hw)
  · left
    refine ⟨j, hj, ?_⟩
    have h := T.ih3_shift j (rk_mono hj le_rfl) _ hw P.length
    rwa [List.rotate_append_length_eq] at h
  · right
    have h3 := (ih3 T hn).2.1
    have hw' : P ++ Q ∈ (setData T (D0 T)).Rel (k + 1) := by
      rw [setData_rel_succ]
      exact hw
    have h := h3 _ hw' P.length
    rw [List.rotate_append_length_eq, setData_rel_succ] at h
    exact h

theorem f_cor474 : ∀ A B, A ∈ (ctx6 T tieW).SCan (ctx6 T tieW).mu → (ctx6 T tieW).PathBase A B →
    B ∈ (ctx6 T tieW).stab A :=
  fun _ _ hA h => ⟨hA, h⟩

theorem turnG_inv (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) {A B L u R a v : Wd m}
    (t : S47h.TurnG (ctxR T) A B L u R a v) :
    ∃ b, b.length = a.length ∧ S47h.TurnG (ctxR T) (winv (ctxR T).inv A) (winv (ctxR T).inv B)
      (winv (ctxR T).inv R) (winv (ctxR T).inv u) (winv (ctxR T).inv L) b (winv (ctxR T).inv v) := by
  have hC := (hyps T (by omega) hτ (by omega)).1
  have hal := S47.root_pos hC t.root
  have hw : ∀ X : Wd m, FreeGroup.invRev X = winv (ctxR T).inv X :=
    fun X => (TowerGlue.winv_linv X).symm
  obtain ⟨b, hb, hbl, hcomp⟩ : ∃ b, b ∈ (ctxR T).Root ∧ b.length = a.length ∧
      ((ctxR T).IsCompl b (winv (ctxR T).inv u) (winv (ctxR T).inv v) ∨
        S47h.ComplHigh (ctxR T) b (winv (ctxR T).inv u) (winv (ctxR T).inv v)) := by
    rcases t.compl with hv | hv
    ·
      obtain ⟨w, -, hwv⟩ := RankCtx.IsCompl.rotate_pow hv hal
      exact ⟨winv (ctxR T).inv (a.rotate u.length), hC.root_inv _ (hC.root_rotate a t.root _),
        by rw [winv_length, List.length_rotate], Or.inl ⟨v, hwv, rfl⟩⟩
    ·
      obtain ⟨hu', N, hvN⟩ := hv
      have h1 := append_rotate_pow hal hvN (ctxR T).n
      have h2 := append_rotate_pow hal hvN v.length
      have hcl : (a.rotate v.length).length = a.length := List.length_rotate _ _
      have hsuf : v <:+ (List.replicate v.length (a.rotate v.length)).flatten := by
        have p1 : v <:+ v ++ (List.replicate v.length (a.rotate v.length)).flatten := by
          rw [h2]; exact List.suffix_append _ _
        have p2 : (List.replicate v.length (a.rotate v.length)).flatten <:+
            v ++ (List.replicate v.length (a.rotate v.length)).flatten := List.suffix_append _ _
        refine List.suffix_of_suffix_length_le p1 p2 ?_
        rw [length_flatten_replicate, hcl]
        exact Nat.le_mul_of_pos_right _ hal
      obtain ⟨s', hs'⟩ := hsuf
      refine ⟨winv (ctxR T).inv (a.rotate v.length),
        hC.root_inv _ (hC.root_rotate a t.root _), by rw [winv_length, hcl], Or.inr ⟨?_, v.length, ?_⟩⟩
      · rw [hu', ← h1, winv_append, winv_pow]
      · exact ⟨winv (ctxR T).inv s', by rw [← winv_append, hs', winv_pow]⟩
  refine ⟨b, hbl, ⟨?_, ?_, hC.maxOcc_winv t.max, hb, hcomp, ?_⟩⟩
  · rw [t.hA, winv_append, winv_append, List.append_assoc]
  · have h1 : A ∈ T.Can k := by rw [← ctxR_Can]; exact t.can
    rw [ctxR_Can, ← hw]
    exact T.invRev_mem_can le_rfl h1
  · rw [t.hB, ctxR_can, ← hw, ← T.ih7 k le_rfl, hw, winv_append, winv_append, List.append_assoc]

theorem f_turn_inv (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) : ∀ A B q, (ctx6 T tieW).turn A B q →
    (ctx6 T tieW).turn (FreeGroup.invRev A) (FreeGroup.invRev B) q := by
  rintro A B q ⟨L, u, R, a, v, t, hu, rfl⟩
  have hw : ∀ X : Wd m, FreeGroup.invRev X = winv (ctxR T).inv X :=
    fun X => (TowerGlue.winv_linv X).symm
  obtain ⟨b, hbl, t'⟩ := turnG_inv T hτ hn t
  refine ⟨winv (ctxR T).inv R, winv (ctxR T).inv u, winv (ctxR T).inv L, b,
    winv (ctxR T).inv v, by rw [hw, hw]; exact t', ?_, ?_⟩
  · intro e
    apply hu
    have := congrArg List.length e
    rw [winv_length, List.length_nil] at this
    exact List.length_eq_zero_iff.mp this
  · rw [winv_length, hbl]

end Fields

section Mu2

variable (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)

theorem wordHyp_of_bounded (hτ : 1 ≤ τ) {κ : ℚ} (hκ : κ + 7 * (τ : ℚ) + 4 ≤ n) {Y : Wd m}
    (hY : Y ∈ S47.SCan (ctxR T) κ) : (ctxR T).WordHyp (5 * τ + 3) Y := by
  refine RankCtx.wordHyp_art rfl hτ hY.1 ?_
  intro P u S a hA _ ha hf
  have hb := hY.2 a ha u ⟨P, S, hA.symm⟩ hf
  have ha0 : (0 : ℚ) ≤ a.length := Nat.cast_nonneg _
  have key : (u.length : ℚ) + (7 * (τ : ℚ) + 4) * a.length ≤ (n : ℚ) * a.length := by
    nlinarith [mul_nonneg (sub_nonneg.2 hκ) ha0]
  show u.length + (7 * τ + 4) * a.length ≤ n * a.length
  exact_mod_cast key

theorem turnR_of_turnStep (hC : (ctxR T).Axioms) {X Y : Wd m} (hX : X ∈ (ctxR T).Can)
    (h : (ctxR T).TurnStep X Y) :
    ∃ q, (τ : ℚ) + 1 ≤ q ∧ turnR (ctxR T) X Y q := by
  obtain ⟨P, u, S, a, v, hXe, hmax, ha, hc, hl, hY⟩ := h
  have hal := S47.root_pos hC ha
  have hu : u ≠ [] := by
    intro e
    rw [e] at hl
    simp only [List.length_nil, Nat.le_zero, Nat.mul_eq_zero] at hl
    omega
  refine ⟨(u.length : ℚ) / a.length, ?_, S47i.TurnGR.of_data ⟨hXe, hX, hmax, ha, hc, hY⟩ hu rfl⟩
  have ha' : (0 : ℚ) < a.length := by exact_mod_cast hal
  rw [le_div_iff₀ ha']
  exact_mod_cast hl

theorem canR_turns_mu2 (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) {A : Wd m}
    (hA : A ∈ S47.SCan (ctxR T) ((n : ℚ) - (8 * (τ : ℚ) + 5))) :
    Relation.ReflTransGen (fun X Y => ∃ q, turnR (ctxR T) X Y q) A (canRw T tieW A) := by
  have hC := (hyps T (by omega) hτ (by omega)).1
  have HA := wordHyp_of_bounded T (by omega) (by linarith) hA
  have h := RankCtx.canR_turns hC HA (thr n τ) mSeq (tieW A)
  have key : ∀ Y, Relation.ReflTransGen (ctxR T).TurnStep A Y →
      Y ∈ (ctxR T).Can ∧ Relation.ReflTransGen (fun X Y => ∃ q, turnR (ctxR T) X Y q) A Y := by
    intro Y hY
    induction hY with
    | refl => exact ⟨hA.1, Relation.ReflTransGen.refl⟩
    | @tail Y₁ Y₂ _ hst ih =>
      obtain ⟨hmem, hpath⟩ := ih
      obtain ⟨q, -, ht⟩ := turnR_of_turnStep T hC hmem hst
      have hmem' : Y₂ ∈ (ctxR T).Can := by
        obtain ⟨_, _, _, _, _, t, -, -⟩ := ht
        rw [t.hB]
        exact hC.can_mem _
      exact ⟨hmem', hpath.tail ⟨q, ht⟩⟩
  exact (key _ h).2

theorem thr_ok (hτ : 4 ≤ τ) (hn : 32 * τ + 14 ≤ n) :
    n + 2 * τ + 4 * (τ + τ + 1) ≤ thr n τ (mSeq 1) ∧
    (∀ p, 2 * (5 * τ + 3) + 4 * (τ + τ + 1) ≤ thr n τ (mSeq p)) ∧
    (∀ p, thr n τ (mSeq p) + 2 * (2 * τ) + 4 * (τ + τ + 1) + 2 * (5 * τ + 3) ≤ 2 * n) := by
  have hm1 : mSeq 1 = 1 := m_values.1
  refine ⟨?_, fun p => ?_, fun p => ?_⟩
  · rw [hm1]
    unfold thr
    simp only [ite_true]
    omega
  · unfold thr
    split_ifs <;> omega
  · unfold thr
    split_ifs <;> omega

theorem thr_lam2 (hn : 36 * τ + 16 ≤ n) : thr n τ 2 + 2 * (2 * τ + 1) ≤ thr n τ 1 := by
  unfold thr
  simp only [show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true]
  omega

end Mu2

section Translate

variable (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)

theorem lem471_of_steps (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n)
    (h : ∀ (μ₁ μ₂ : ℚ) (A : Wd m), ((ctxR T).n : ℚ) / 2 + 3 * (ctxR T).τ + 1 ≤ μ₂ → μ₂ ≤ μ₁ →
      μ₁ ≤ ((ctxR T).n : ℚ) - 7 * (ctxR T).τ - 3 → A ∈ S47.SCan (ctxR T) μ₁ →
      ∃ B ∈ S47.SCan (ctxR T) μ₂, Relation.ReflTransGen (fun X Y =>
        X ∈ S47.SCan (ctxR T) (μ₁ + S47.eps (ctxR T)) ∧ Y ∈ S47.SCan (ctxR T) (μ₁ + S47.eps (ctxR T)) ∧
          ∃ L u R a v, S47.TurnData (ctxR T) X Y L u R a v ∧
            (μ₂ - S47.eps (ctxR T)) * a.length < u.length) A B) :
    ∀ (μ₁ μ₂ : ℚ) A, ((ctx6 T tieW).n : ℚ) / 2 + 3 * (ctx6 T tieW).τ + 1 ≤ μ₂ → μ₂ ≤ μ₁ →
      μ₁ ≤ ((ctx6 T tieW).n : ℚ) - 7 * (ctx6 T tieW).τ - 3 → A ∈ (ctx6 T tieW).SCan μ₁ →
      ∃ B ∈ (ctx6 T tieW).SCan μ₂, (ctx6 T tieW).Path (fun q => μ₂ - (ctx6 T tieW).eps < q)
        ((ctx6 T tieW).SCan (μ₁ + (ctx6 T tieW).eps)) A B := by
  intro μ₁ μ₂ A h2 h21 h1 hA
  have hC := (hyps T (by omega) hτ (by omega)).1
  obtain ⟨B, hB, hp⟩ := h μ₁ μ₂ A h2 h21 h1 hA
  refine ⟨B, hB, Relation.ReflTransGen.mono (fun X Y hXY => ?_) _ _ hp⟩
  obtain ⟨hX, hY, L, u, R, a, v, t, hlt⟩ := hXY
  have hal : (0 : ℚ) < a.length := by exact_mod_cast S47.root_pos hC t.root
  have hε : (0 : ℚ) ≤ μ₂ - S47.eps (ctxR T) := by
    have h2' : (n : ℚ) / 2 + 3 * τ + 1 ≤ μ₂ := h2
    have : (34 * (τ : ℚ) + 14) ≤ n := by exact_mod_cast hn
    have : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
    show (0 : ℚ) ≤ μ₂ - (2 * (τ : ℚ) + 1)
    linarith
  have hu : u ≠ [] := by
    intro e
    rw [e] at hlt
    simp only [List.length_nil, Nat.cast_zero] at hlt
    nlinarith
  refine ⟨hX, hY, (u.length : ℚ) / a.length, ?_, S47i.TurnGR.of_data t hu rfl⟩
  show μ₂ - S47.eps (ctxR T) < (u.length : ℚ) / a.length
  rw [lt_div_iff₀ hal]
  exact hlt

noncomputable def relR (T : TowerFull m n τ 0 (k : ℕ∞)) : Subgroup (ctxR T).G :=
  Subgroup.normalClosure
    {g | ∃ a ∈ (ctxR T).Root, g = (ctxR T).cls (List.replicate (ctxR T).n a).flatten}

theorem eqv_of_relR {A A' : Wd m}
    (h : (QuotientGroup.mk ((ctxR T).cls A) : (ctxR T).G ⧸ relR T) =
      QuotientGroup.mk ((ctxR T).cls A')) : Sec6.Eqv (NR T) A A' := by
  rw [QuotientGroup.eq] at h
  let ρ : FreeGroup (Fin m) →* (ctxR T).G :=
    QuotientGroup.mk' (relN (setData T (D0 T)).toTower.Rel (k + 1 - 1))
  have hρ : ∀ w, ρ (FreeGroup.mk w) = (ctxR T).cls w := fun w => rfl
  have hNR : (NR T).Normal := Subgroup.normalClosure_normal
  have hmap : ((NR T).map ρ).Normal :=
    Subgroup.Normal.map hNR ρ (QuotientGroup.mk'_surjective _)
  have hle : relR T ≤ (NR T).map ρ := by
    apply Subgroup.normalClosure_le_normal
    rintro g ⟨a, ha, rfl⟩
    refine ⟨FreeGroup.mk (List.replicate n a).flatten,
      Subgroup.subset_normalClosure ⟨_, Or.inr ((mem_root T).1 ha), rfl⟩, ?_⟩
    exact hρ _
  have hx : ρ ((FreeGroup.mk A)⁻¹ * FreeGroup.mk A') ∈ (NR T).map ρ := by
    rw [map_mul, map_inv, hρ, hρ]
    exact hle h
  obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx
  have hker : y⁻¹ * ((FreeGroup.mk A)⁻¹ * FreeGroup.mk A') ∈
      relN (setData T (D0 T)).toTower.Rel (k + 1 - 1) :=
    QuotientGroup.eq.mp hyx
  have hle2 : relN (setData T (D0 T)).toTower.Rel (k + 1 - 1) ≤ NR T := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨w, ⟨j, hj, hw⟩, rfl⟩
    have hj' : j ≤ k := by omega
    rw [setData_rel_of_le T _ hj'] at hw
    exact Subgroup.subset_normalClosure ⟨w, Or.inl ⟨j, hj', hw⟩, rfl⟩
  have := mul_mem hy (hle2 hker)
  rwa [mul_inv_cancel_left] at this

theorem cor472_of_cls
    (h : ∀ A ∈ (ctxR T).Can, ∃ A', A' ∈ S47.SCan (ctxR T) ((ctxR T).n / 2 + 3 * (ctxR T).τ + 1) ∧
      (QuotientGroup.mk ((ctxR T).cls A) : (ctxR T).G ⧸ relR T) = QuotientGroup.mk ((ctxR T).cls A')) :
    ∀ A ∈ (ctx6 T tieW).CanPrev, ∃ A' ∈ (ctx6 T tieW).SCan (ctx6 T tieW).lam,
      Sec6.Eqv (ctx6 T tieW).N A A' := by
  intro A hA
  have hA2 : A ∈ (ctxR T).Can := by rw [ctxR_Can]; exact hA
  obtain ⟨A', hA', he⟩ := h A hA2
  exact ⟨A', hA', eqv_of_relR T he⟩

end Translate

theorem invRev_infix {x y : Wd m} (h : x <:+: y) :
    FreeGroup.invRev x <:+: FreeGroup.invRev y := by
  obtain ⟨s, t, hst⟩ := h
  refine ⟨FreeGroup.invRev t, FreeGroup.invRev s, ?_⟩
  rw [← hst, FreeGroup.invRev_append, FreeGroup.invRev_append, List.append_assoc]

theorem cancel_common {X₀ Y₀ W A' G₁ Z G₂ B' : Wd m}
    (hX : X₀ ++ FreeGroup.invRev W = A' ++ G₁ ++ Z)
    (hY : W ++ Y₀ = FreeGroup.invRev Z ++ G₂ ++ B')
    (hred : FreeGroup.reduce ((X₀ ++ FreeGroup.invRev W) ++ (W ++ Y₀)) =
      (A' ++ G₁) ++ (G₂ ++ B')) :
    A' ++ G₁ <+: X₀ ∧ G₂ ++ B' <:+ Y₀ := by
  have hmk : FreeGroup.mk ((X₀ ++ FreeGroup.invRev W) ++ (W ++ Y₀)) =
      FreeGroup.mk (X₀ ++ Y₀) := by
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  have hr : FreeGroup.reduce ((X₀ ++ FreeGroup.invRev W) ++ (W ++ Y₀)) =
      FreeGroup.reduce (X₀ ++ Y₀) := by
    rw [← FreeGroup.toWord_mk, hmk, FreeGroup.toWord_mk]
  have hle : (FreeGroup.reduce (X₀ ++ Y₀)).length ≤ (X₀ ++ Y₀).length :=
    (FreeGroup.Red.sublist FreeGroup.reduce.red).length_le
  rw [hr] at hred
  have l1 := congrArg List.length hred
  have l2 := congrArg List.length hX
  have l3 := congrArg List.length hY
  simp only [List.length_append, FreeGroup.invRev_length] at l1 l2 l3 hle
  have hWZ : W.length ≤ Z.length := by omega
  have hs1 : FreeGroup.invRev W <:+ A' ++ G₁ ++ Z := by rw [← hX]; exact List.suffix_append _ _
  have hs2 : Z <:+ A' ++ G₁ ++ Z := List.suffix_append _ _
  have hs : FreeGroup.invRev W <:+ Z :=
    List.suffix_of_suffix_length_le hs1 hs2 (by rw [FreeGroup.invRev_length]; exact hWZ)
  obtain ⟨Z₀, hZ₀⟩ := hs
  constructor
  · refine ⟨Z₀, ?_⟩
    rw [← hZ₀, ← List.append_assoc] at hX
    exact (List.append_cancel_right hX).symm
  · refine ⟨FreeGroup.invRev Z₀, ?_⟩
    rw [← hZ₀, FreeGroup.invRev_append, FreeGroup.invRev_invRev] at hY
    simp only [List.append_assoc] at hY
    have := List.append_cancel_left hY
    exact this.symm

section Free

variable (T : TowerFull m n τ 0 (k : ℕ∞))

abbrev FreeR (X : Wd m) : Prop := S47.Free (ctxR T) τ X

theorem freeR_infix {X Y : Wd m} (h : FreeR T X) (hY : Y <:+: X) : FreeR T Y :=
  fun c hc hin => h c hc (hin.trans hY)

theorem freeR_invRev (hC : (ctxR T).Axioms) {X : Wd m} (h : FreeR T X) :
    FreeR T (FreeGroup.invRev X) := by
  intro c hc hin
  apply h _ (hC.root_inv c hc)
  have h2 := invRev_infix hin
  rw [FreeGroup.invRev_invRev, invRev_flatten_replicate] at h2
  rw [ctxR_inv, TowerGlue.winv_linv]
  exact h2

end Free

section Bk

theorem bounded_short_z {α : Type*} {C : RankCtx α} {j : ℕ} {D z : List α}
    (hD : S47.Short C j D) (hz : z.length ≤ 1) : S47.Bounded C j (D ++ z) := by
  intro c hc x hx hf
  obtain ⟨x₁, x₂, rfl, i1, i2⟩ := S44b.infix_append_split hx
  have b1 := hD c hc x₁ i1 (S47.frac_sub hf ⟨[], x₂, by simp⟩)
  have b2 := i2.length_le
  have : (x₁ ++ x₂).length ≤ j * c.length := by rw [List.length_append]; omega
  exact_mod_cast this

variable (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)

theorem short_of_freeR (hτ : 2 ≤ τ) (hτn : τ ≤ n) {D : Wd m} (hD : FreeR T D) :
    S47.Short (ctxR T) τ D :=
  (S47.free_iff_short (hyps T (by omega) hτ hτn).1 τ D).1 hD

theorem open_bk1 (hτ : 2 ≤ τ) (hτn : τ ≤ n) :
    ∀ (κ : ℚ) A A' D z, ((ctx6 T tieW).n : ℚ) / 2 ≤ κ → A ∈ (ctx6 T tieW).SCan κ →
      A' <+: A → (ctx6 T tieW).Free D → z.length ≤ 1 → A' ++ D ++ z ∈ (ctx6 T tieW).CanPrev →
      A' ++ D ++ z ∈ (ctx6 T tieW).SCan (κ + (ctx6 T tieW).τ) := by
  intro κ A A' D z _ hA hpre hD hz hmem
  have hS := short_of_freeR T hτ hτn hD
  have hA' : A ∈ S47.SCan (ctxR T) κ := hA
  show A' ++ D ++ z ∈ S47.SCan (ctxR T) (κ + τ)
  refine ⟨by rw [ctxR_Can]; exact hmem, ?_⟩
  rw [List.append_assoc]
  exact (hA'.2.infix hpre.isInfix).append (bounded_short_z hS hz)

theorem open_bk2 (hτ : 2 ≤ τ) (hτn : τ ≤ n) :
    ∀ (κ : ℚ) A L U R D E, ((ctx6 T tieW).n : ℚ) / 2 ≤ κ → A ∈ (ctx6 T tieW).SCan κ →
      A = L ++ U ++ R → (ctx6 T tieW).Free D → (ctx6 T tieW).Free E →
      D ++ U ++ E ∈ (ctx6 T tieW).CanPrev →
      D ++ U ++ E ∈ (ctx6 T tieW).SCan (κ + 2 * (ctx6 T tieW).τ) := by
  intro κ A L U R D E _ hA he hD hE hmem
  have hSD := short_of_freeR T hτ hτn hD
  have hSE := short_of_freeR T hτ hτn hE
  have hA' : A ∈ S47.SCan (ctxR T) κ := hA
  show D ++ U ++ E ∈ S47.SCan (ctxR T) (κ + 2 * τ)
  refine ⟨by rw [ctxR_Can]; exact hmem, ?_⟩
  have hb := (hSD.bounded.append (hA'.2.infix ⟨L, R, he.symm⟩)).append hSE.bounded
  exact hb.mono (le_of_eq (by ring))

end Bk

section Sub

variable (T : TowerFull m n τ 0 (k : ℕ∞))

theorem can_sub_cases (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) {A L U R : Wd m}
    (hA : A ∈ T.Can k) (he : A = L ++ U ++ R) :
    (∃ D U' E L' R', U = L' ++ U' ++ R' ∧ FreeR T D ∧ FreeR T E ∧
        T.can k U = D ++ U' ++ E) ∨
      (FreeR T U ∧ ∃ D₁ D₂ E₁ E₂, FreeR T D₁ ∧ FreeR T D₂ ∧ FreeR T E₁ ∧ FreeR T E₂ ∧
        T.can k U = D₁ ++ D₂ ++ E₁ ++ E₂) := by
  have hC := (hyps T (by omega) hτ (by omega)).1
  obtain ⟨P₁, D₁, D₃, triD, e1, e2⟩ := T.ih12 k le_rfl A (L ++ U) hA ⟨R, he.symm⟩
  obtain ⟨fD₁, -, fD₃⟩ := free_of_tri T hτ hn triD
  rcases List.append_eq_append_iff.mp e1 with ⟨U₁, hP, hU⟩ | ⟨c', hL, hD⟩
  ·
    left
    have hmem : L ++ (U₁ ++ D₃) ∈ T.Can k := by
      have := T.toTower.can_mem k le_rfl (L ++ U)
      rw [e2, hP, List.append_assoc] at this
      exact this
    obtain ⟨V, E₂, E₃, triE, f1, f2⟩ :=
      T.ih12Suffix k (by simp) _ (U₁ ++ D₃) hmem ⟨L, rfl⟩
    obtain ⟨-, -, fE₃⟩ := free_of_tri T hτ hn triE
    have hc : T.can k U = T.can k (U₁ ++ D₃) := by
      apply (T.toTower.cls_eq_iff le_rfl).mp
      have ht := T.toTower.triAt_cls triD
      rw [T.toTower.cls_nil, mul_one] at ht
      rw [hU, T.toTower.cls_append, T.toTower.cls_append, ht]
    rcases List.append_eq_append_iff.mp f1 with ⟨a', -, hD₃⟩ | ⟨c', hU₁, hV⟩
    · refine ⟨E₃, [], V, U, [], by simp, fE₃, freeR_infix T fD₃ ⟨a', [], by rw [hD₃]; simp⟩, ?_⟩
      rw [hc, f2]
      simp
    · refine ⟨E₃, c', D₃, E₂, D₁, by rw [hU, hU₁], fE₃, fD₃, ?_⟩
      rw [hc, f2, hV, List.append_assoc]
  ·
    right
    refine ⟨freeR_infix T fD₁ ⟨c', [], by rw [hD]; simp⟩, ?_⟩
    obtain ⟨L₁, F₁, F₃, triF, g1, g2⟩ :=
      T.ih12 k le_rfl A L hA ⟨U ++ R, by rw [he, List.append_assoc]⟩
    obtain ⟨fF₁, -, fF₃⟩ := free_of_tri T hτ hn triF
    have hXm : FreeGroup.invRev (T.can k L) ∈ T.Can k :=
      T.invRev_mem_can le_rfl (T.toTower.can_mem k le_rfl L)
    have hYm : T.can k (L ++ U) ∈ T.Can k := T.toTower.can_mem k le_rfl _
    obtain ⟨triG, hX', hY', hred, hcan⟩ := T.ih10 k le_rfl _ _ hXm hYm
    obtain ⟨-, -, fG₃⟩ := free_of_tri T hτ hn triG
    have hc : T.can k U = T.can k (FreeGroup.invRev (T.can k L) ++ T.can k (L ++ U)) := by
      apply (T.toTower.cls_eq_iff le_rfl).mp
      rw [T.toTower.cls_append, T.toTower.cls_invRev, T.toTower.cls_can le_rfl,
        T.toTower.cls_can le_rfl, T.toTower.cls_append]
      group
    have hL₁ : L₁ <+: L := ⟨F₁, g1.symm⟩
    have hP₁ : P₁ <+: L := ⟨c', hL.symm⟩
    rcases le_total L₁.length P₁.length with hl | hl
    · obtain ⟨Q, hQ⟩ := List.prefix_of_prefix_length_le hL₁ hP₁ hl
      have hF : F₁ = Q ++ c' := by
        have : L₁ ++ F₁ = L₁ ++ (Q ++ c') := by rw [← g1, hL, ← hQ, List.append_assoc]
        exact List.append_cancel_left this
      have fQ : FreeR T Q := freeR_infix T fF₁ ⟨[], c', by rw [hF]; simp⟩
      have hXe : FreeGroup.invRev (T.can k L) = FreeGroup.invRev F₃ ++ FreeGroup.invRev L₁ := by
        rw [g2, FreeGroup.invRev_append]
      have hYe : T.can k (L ++ U) = L₁ ++ (Q ++ D₃) := by rw [e2, ← hQ, List.append_assoc]
      obtain ⟨h1, h2⟩ := cancel_common (X₀ := FreeGroup.invRev F₃) (W := L₁) (Y₀ := Q ++ D₃)
        (hXe.symm.trans hX') (hYe.symm.trans hY')
        (by rw [← hXe, ← hYe]; exact hred)
      have fA := freeR_infix T (freeR_invRev T hC fF₃) ((List.prefix_append _ _).trans h1).isInfix
      obtain ⟨B₁, B₂, hB, i1, i2⟩ :=
        S44b.infix_append_split ((List.suffix_append _ _).trans h2).isInfix
      refine ⟨_, _, B₁, B₂, fA, fG₃, freeR_infix T fQ i1, freeR_infix T fD₃ i2, ?_⟩
      rw [hc, hcan, hB]
      simp only [List.append_assoc]
    · obtain ⟨Q', hQ'⟩ := List.prefix_of_prefix_length_le hP₁ hL₁ hl
      have hc' : c' = Q' ++ F₁ := by
        have : P₁ ++ c' = P₁ ++ (Q' ++ F₁) := by rw [← hL, g1, ← hQ', List.append_assoc]
        exact List.append_cancel_left this
      have fQ' : FreeR T Q' := freeR_infix T fD₁ ⟨[], F₁ ++ U, by rw [hD, hc']; simp⟩
      have hXe : FreeGroup.invRev (T.can k L) =
          (FreeGroup.invRev F₃ ++ FreeGroup.invRev Q') ++ FreeGroup.invRev P₁ := by
        rw [g2, ← hQ', FreeGroup.invRev_append, FreeGroup.invRev_append, List.append_assoc]
      have hYe : T.can k (L ++ U) = P₁ ++ D₃ := e2
      obtain ⟨h1, h2⟩ := cancel_common (X₀ := FreeGroup.invRev F₃ ++ FreeGroup.invRev Q')
        (W := P₁) (Y₀ := D₃)
        (hXe.symm.trans hX') (hYe.symm.trans hY')
        (by rw [← hXe, ← hYe]; exact hred)
      obtain ⟨A₁, A₂, hA₁₂, i1, i2⟩ :=
        S44b.infix_append_split ((List.prefix_append _ _).trans h1).isInfix
      have fB := freeR_infix T fD₃ ((List.suffix_append _ _).trans h2).isInfix
      refine ⟨A₁, A₂, _, _, freeR_infix T (freeR_invRev T hC fF₃) i1,
        freeR_infix T (freeR_invRev T hC fQ') i2, fG₃, fB, ?_⟩
      rw [hc, hcan, hA₁₂]

variable (tieW : Wd m → ℕ → Bool)

theorem open_sub_scan (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) :
    ∀ (κ : ℚ) A L U R, ((ctx6 T tieW).n : ℚ) / 2 ≤ κ → A ∈ (ctx6 T tieW).SCan κ →
      A = L ++ U ++ R → (ctx6 T tieW).canPrev U ∈ (ctx6 T tieW).SCan (κ + 2 * (ctx6 T tieW).τ) := by
  intro κ A L U R hκ hA he
  have hA' : A ∈ S47.SCan (ctxR T) κ := hA
  have hAk : A ∈ T.Can k := by have := hA'.1; rwa [ctxR_Can] at this
  have hmem : T.can k U ∈ T.Can k := T.toTower.can_mem k le_rfl U
  rcases can_sub_cases T hτ hn hAk he with ⟨D, U', E, L', R', hU, hD, hE, hc⟩ |
      ⟨-, D₁, D₂, E₁, E₂, h1, h2, h3, h4, hc⟩
  · show T.can k U ∈ _
    rw [hc]
    exact open_bk2 T tieW hτ (by omega) κ A (L ++ L') U' (R' ++ R) D E hκ hA
      (by rw [he, hU]; simp only [List.append_assoc]) hD hE (by rw [← hc]; exact hmem)
  · show T.can k U ∈ S47.SCan (ctxR T) (κ + 2 * τ)
    refine ⟨by rw [ctxR_Can]; exact hmem, ?_⟩
    rw [hc]
    have b := (((short_of_freeR T hτ (by omega) h1).bounded.append
      (short_of_freeR T hτ (by omega) h2).bounded).append
      (short_of_freeR T hτ (by omega) h3).bounded).append
      (short_of_freeR T hτ (by omega) h4).bounded
    refine b.mono ?_
    have hκ' : (n : ℚ) / 2 ≤ κ := hκ
    have : (34 * (τ : ℚ) + 14) ≤ n := by exact_mod_cast hn
    linarith

end Sub

section Discharge

variable (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)

theorem relSpec0 : (setData T (D0 T)).toTower.RelSpecAt (k + 1) := relSpec_of T (D0 T) rfl

theorem kapE_eq : (ctx6 T tieW).kapE = kapEQ n τ := by
  simp only [Sec6.Ctx.kapE, Sec6.Ctx.kap, Sec6.Ctx.eps, kapEQ]
  rfl

theorem f_inv_turn (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) : ∀ A B q, (ctx6 T tieW).turn A B q →
    ((ctx6 T tieW).τ : ℚ) ≤ q → q < ((ctx6 T tieW).n : ℚ) - (3 * (ctx6 T tieW).τ + 1) →
    ∃ q', (ctx6 T tieW).turn B A q' ∧ ((ctx6 T tieW).n : ℚ) - q - 2 * (ctx6 T tieW).τ < q' := by
  intro A B q ht h1 h2
  have H := hyps T (by omega) hτ (by omega)
  exact S47i.inv_turnGR H.1 H.2.2 ht h1 h2

theorem f_lem476 (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) : ∀ A B D q, (ctx6 T tieW).turn A B q →
    q < (ctx6 T tieW).n → ((ctx6 T tieW).n : ℚ) / 2 - 3 * (ctx6 T tieW).τ - 1 ≤ q →
    D ∈ (ctx6 T tieW).CanPrev →
    (∃ q', ((ctx6 T tieW).τ : ℚ) + 1 ≤ q' ∧
      (ctx6 T tieW).turn ((ctx6 T tieW).canPrev (A ++ D)) ((ctx6 T tieW).canPrev (B ++ D)) q') ∨
    (∃ q', ((ctx6 T tieW).n : ℚ) - (3 * (ctx6 T tieW).τ + 1) < q' ∧
      (ctx6 T tieW).turn ((ctx6 T tieW).canPrev (B ++ D)) ((ctx6 T tieW).canPrev (A ++ D)) q') := by
  intro A B D q ht hqn hq hD
  have H := hyps T (by omega) hτ (by omega)
  have hMid : S47i.IH10I (ctxR T) := (setData T (D0 T)).ih10I (k + 1) τ (by omega) (sub_cast k)
  have h424 : S47i.Lem424M (ctxR T) :=
    (setData T (D0 T)).lem424M_zero (k + 1) τ (by omega) (sub_cast k) (ih3 T (by omega))
  have hD' : D ∈ (ctxR T).Can := by rw [ctxR_Can]; exact hD
  have h := S47i.lem476GR H.1 H.2.2 hMid h424 (show 12 * τ + 6 ≤ n by omega) ht hqn hq hD'
  rw [ctxR_can] at h
  exact h

theorem seam_data (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) {A B : Wd m}
    (hA : A ∈ S47.SCan (ctxR T) (kapEQ n τ)) (hB : B ∈ S47.SCan (ctxR T) (kapEQ n τ)) :
    ∃ A₁ D C₁, (ctxR T).can (A ++ B) = A₁ ++ D ++ C₁ ∧ A₁ <+: A ∧ C₁ <:+ B ∧
      (ctxR T).Side D ∧ prodR T A B ∈ S47.SCan (ctxR T) (kapEQ n τ + 4 * (τ : ℚ)) := by
  have hn' : (34 * (τ : ℚ) + 14) ≤ n := by exact_mod_cast hn
  have t0 : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
  obtain ⟨A₁, D, C₁, h1, h2, h3, h4, -, -, h7⟩ := (setData T (D0 T)).lemma_4_70_tower (k + 1)
    (by omega) (sub_cast k) hτ (by omega) (relSpec0 T) (κ := kapEQ n τ)
    (by unfold kapEQ; linarith) (by unfold kapEQ; push_cast; linarith) hA hB
  refine ⟨A₁, D, C₁, h1, h2, h3, h4, ?_⟩
  have e : kapEQ n τ + ((4 * τ : ℕ) : ℚ) = kapEQ n τ + 4 * (τ : ℚ) := by push_cast; ring
  rw [← e]
  exact h7

theorem f_lem470 (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) : ∀ A B, A ∈ (ctx6 T tieW).SCan (ctx6 T tieW).kapE →
    B ∈ (ctx6 T tieW).SCan (ctx6 T tieW).kapE → (ctx6 T tieW).prod A B ∈ (ctx6 T tieW).SCan (ctx6 T tieW).pe := by
  intro A B hA hB
  rw [kapE_eq] at hA hB
  obtain ⟨-, -, -, -, -, -, -, h⟩ := seam_data T hτ hn hA hB
  exact h

theorem f_prod_triv (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) : ∀ A B, A ∈ (ctx6 T tieW).SCan (ctx6 T tieW).kapE →
    B ∈ (ctx6 T tieW).SCan (ctx6 T tieW).kapE →
    (ctx6 T tieW).canPrev (A ++ B) ∈ (ctx6 T tieW).SCan (ctx6 T tieW).kapE →
    (ctx6 T tieW).prod A B = (ctx6 T tieW).canPrev (A ++ B) := by
  intro A B _ _ hZ
  have hC := (hyps T (by omega) hτ (by omega)).1
  have hn' : (34 * (τ : ℚ) + 14) ≤ n := by exact_mod_cast hn
  have t0 : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
  rw [kapE_eq] at hZ
  have hZ' : (ctxR T).can (A ++ B) ∈ S47.SCan (ctxR T) (kapEQ n τ + S47.eps (ctxR T)) := by
    rw [ctxR_can]
    exact S47.scan_mono (by show kapEQ n τ ≤ kapEQ n τ + (2 * (τ : ℚ) + 1); linarith) hZ
  have h := S47h.prod_triv hC (κ := kapEQ n τ) (m := 4 * τ)
    (by show (n : ℚ) / 2 + τ ≤ kapEQ n τ; unfold kapEQ; linarith)
    (by show 2 * τ + 1 ≤ 4 * τ; omega) hZ'
  rw [ctxR_can] at h
  exact h

theorem f_seam_first (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) : ∀ A B Y q,
    A ∈ (ctx6 T tieW).SCan (ctx6 T tieW).kapE → B ∈ (ctx6 T tieW).SCan (ctx6 T tieW).kapE →
    (ctx6 T tieW).turn ((ctx6 T tieW).canPrev (A ++ B)) Y q →
    (ctx6 T tieW).kapE + (ctx6 T tieW).eps < q → Y ∈ (ctx6 T tieW).SCan (ctx6 T tieW).kapE →
    (ctx6 T tieW).prod A B = Y := by
  intro A B Y q hA hB ht hq hY
  have H := hyps T (by omega) hτ (by omega)
  have hn' : (34 * (τ : ℚ) + 14) ≤ n := by exact_mod_cast hn
  have t0 : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
  rw [kapE_eq] at hA hB hY hq
  obtain ⟨A₁, D, C₁, h1, h2, h3, h4, -⟩ := seam_data T hτ hn hA hB
  obtain ⟨P, u, S, a, v, t, -, rfl⟩ := ht
  have hal : (0 : ℚ) < a.length := by exact_mod_cast S47.root_pos H.1 t.root
  have hk : (kapEQ n τ + S47.eps (ctxR T)) * a.length < u.length := by
    have := (lt_div_iff₀ hal).mp hq
    exact this
  have t' : S47h.TurnG (ctxR T) ((ctxR T).can (A ++ B)) Y P u S a v := by
    have e : (ctxR T).can (A ++ B) = (ctx6 T tieW).canPrev (A ++ B) := by
      rw [ctxR_can]; rfl
    rw [e]; exact t
  exact S47h.seam_first H.1 H.2.2 (show 1 ≤ τ by omega) (κ := kapEQ n τ) (m := 4 * τ)
    (by show (n : ℚ) / 2 + τ ≤ kapEQ n τ; unfold kapEQ; linarith)
    (by show 2 * τ + 1 ≤ 4 * τ; omega) hA hB h1 h2 h3 h4 t' hk
    (S47.scan_mono (by push_cast; linarith) hY)

theorem f_cor472 (hτ : 5 ≤ τ) (hn : 32 * τ + 6 ≤ n) : ∀ A ∈ (ctx6 T tieW).CanPrev,
    ∃ A' ∈ (ctx6 T tieW).SCan (ctx6 T tieW).lam, Sec6.Eqv (ctx6 T tieW).N A A' :=
  cor472_of_cls T tieW fun A hA =>
    (setData T (D0 T)).cor_4_72_tower (k + 1) (by omega) (sub_cast k) hτ hn (relSpec0 T) hA

theorem f_lem471 (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) : ∀ (μ₁ μ₂ : ℚ) A,
    ((ctx6 T tieW).n : ℚ) / 2 + 3 * (ctx6 T tieW).τ + 1 ≤ μ₂ → μ₂ ≤ μ₁ →
    μ₁ ≤ ((ctx6 T tieW).n : ℚ) - 7 * (ctx6 T tieW).τ - 3 → A ∈ (ctx6 T tieW).SCan μ₁ →
    ∃ B ∈ (ctx6 T tieW).SCan μ₂, (ctx6 T tieW).Path (fun q => μ₂ - (ctx6 T tieW).eps < q)
      ((ctx6 T tieW).SCan (μ₁ + (ctx6 T tieW).eps)) A B :=
  lem471_of_steps T tieW hτ hn fun _ _ _ h2 h21 h1 hA => by
    have H := hyps T (by omega) hτ (by omega)
    exact S47d.lemma_4_71 H.1 H.2.2 h2 h21 h1 hA

theorem f_pref (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) (hT : T.toTower.RelSpecUpTo k) :
    ∀ R s, R ∈ (ctx6 T tieW).RelPrev ∪ (ctx6 T tieW).RelTop → s ≤ (R.length + 1) / 2 →
      (ctx6 T tieW).canPrev (R.take s) ∈ (ctx6 T tieW).SCan (ctx6 T tieW).kap := by
  intro R s hR hs
  have hsp := setData_relSpecUpTo T hT (D0 T) (relSpec0 T)
  have hRel : ∃ i, i ≤ k + 1 ∧ R ∈ (setData T (D0 T)).Rel i := by
    rcases hR with ⟨j, hj, hw⟩ | hw
    · exact ⟨j, by omega, by rw [setData_rel_of_le T (D0 T) hj]; exact hw⟩
    · exact ⟨k + 1, le_rfl, by rw [setData_rel_succ]; exact hw⟩
  obtain ⟨i, hi, hw⟩ := hRel
  have h := L617.pref (setData T (D0 T)) hn hτ (r := k + 1) (by omega) (sub_cast k) hsp hi hw hs
  rw [Nat.add_sub_cancel, setData_can_of_le T (D0 T) le_rfl] at h
  exact h

theorem f_top (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) : ∀ R, R ∈ (ctx6 T tieW).RelTop →
    ∃ q, (ctx6 T tieW).kapE + (ctx6 T tieW).eps < q ∧
      (ctx6 T tieW).turn ((ctx6 T tieW).canPrev R) ((ctx6 T tieW).canPrev []) q := by
  intro R hR
  have hC := (hyps T (by omega) hτ (by omega)).1
  have hw : R ∈ (setData T (D0 T)).Rel (k + 1) := by rw [setData_rel_succ]; exact hR
  obtain ⟨L, u, M, b, v, t, hlt⟩ :=
    L617.top_turn (setData T (D0 T)) (by omega) hτ (r := k + 1) (by omega) (sub_cast k)
      (relSpec0 T) hw
  rw [Nat.add_sub_cancel, setData_can_of_le T (D0 T) le_rfl] at t
  have hb : (0 : ℚ) < b.length := by exact_mod_cast S47.root_pos hC t.root
  have hu : u ≠ [] := by
    intro e
    rw [e, List.length_nil, Nat.cast_zero] at hlt
    have : (0 : ℚ) ≤ (n : ℚ) / 2 + 8 * τ + 3 := by positivity
    nlinarith
  refine ⟨(u.length : ℚ) / b.length, ?_, S47i.TurnGR.of_data t hu rfl⟩
  rw [lt_div_iff₀ hb]
  have e : (ctx6 T tieW).kapE + (ctx6 T tieW).eps = (n : ℚ) / 2 + 8 * τ + 3 := by
    simp only [Sec6.Ctx.kapE, Sec6.Ctx.kap, Sec6.Ctx.eps]
    show (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 + τ + (2 * τ + 1) + (2 * τ + 1) = _
    ring
  rw [e]
  exact hlt

theorem f_canR_turns (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) : ∀ A ∈ (ctx6 T tieW).SCan (ctx6 T tieW).mu,
    Relation.ReflTransGen (fun X Y => ∃ q, (ctx6 T tieW).turn X Y q) A ((ctx6 T tieW).canR A) :=
  fun _ hA => canR_turns_mu2 T tieW hτ hn hA

theorem f_lem519 (hτ : 4 ≤ τ) (hn : 32 * τ + 14 ≤ n) :
    ∀ A ∈ (ctx6 T tieW).SCan (ctx6 T tieW).mu, (ctx6 T tieW).canR A ∈ (ctx6 T tieW).SCan (ctx6 T tieW).lamR := by
  intro A hA
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have hA' : A ∈ S47.SCan (ctxR T) ((n : ℚ) - (8 * (τ : ℚ) + 5)) := hA
  have HA := wordHyp_of_bounded T (by omega) (by linarith) hA'
  obtain ⟨h1, -, -⟩ := thr_ok hτ hn
  have h := RankCtx.canR_mem_SCan hC HA (lam := thr n τ) (m := mSeq) h1 (tieW A)
    (G := 6 * τ + 2) (by show 4 * τ + 2 * τ + 2 ≤ 6 * τ + 2; omega)
    (by show 2 * (5 * τ + 3) + 4 * τ + 4 * τ + 4 ≤ n + (6 * τ + 2); omega)
  have e : ((ctxR T).n : ℚ) / 2 + ((6 * τ + 2 : ℕ) : ℚ) / 2 = (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 := by
    show (n : ℚ) / 2 + ((6 * τ + 2 : ℕ) : ℚ) / 2 = _
    push_cast
    ring
  rw [e] at h
  exact h

theorem seamAt_inv (hC : (ctxR T).Axioms) {θ : ℚ} {Z P w S : Wd m}
    (h : S47h.SeamAt (ctxR T) θ Z P w S) :
    S47h.SeamAt (ctxR T) θ (winv (ctxR T).inv Z) (winv (ctxR T).inv S) (winv (ctxR T).inv w)
      (winv (ctxR T).inv P) := by
  have ii : ∀ X : Wd m, winv (ctxR T).inv (winv (ctxR T).inv X) = X :=
    winv_winv hC.inv_inv
  obtain ⟨hZ, hM, ⟨c, hc, hf, hl⟩, hu⟩ := h
  refine ⟨?_, hC.maxOcc_winv hM, ⟨winv (ctxR T).inv c, hC.root_inv c hc,
    fracPower_winv _ hf, by rw [winv_length, winv_length]; exact hl⟩, ?_⟩
  · rw [hZ, winv_append, winv_append, List.append_assoc]
  · intro P₂ w₂ S₂ hZ₂ hM₂ ⟨c₂, hc₂, hf₂, hl₂⟩
    have hZ' : Z = winv (ctxR T).inv S₂ ++ winv (ctxR T).inv w₂ ++ winv (ctxR T).inv P₂ := by
      rw [← ii Z, hZ₂, winv_append, winv_append, List.append_assoc]
    have hM' := hC.maxOcc_winv hM₂
    obtain ⟨e1, e2⟩ := hu _ _ _ hZ' hM' ⟨winv (ctxR T).inv c₂, hC.root_inv _ hc₂,
      fracPower_winv _ hf₂, by rw [winv_length, winv_length]; exact hl₂⟩
    have e3 : winv (ctxR T).inv P₂ = S := by
      have h3 : P ++ w ++ S = P ++ w ++ winv (ctxR T).inv P₂ := by rw [← hZ, hZ', e1, e2]
      exact (List.append_cancel_left h3).symm
    exact ⟨by rw [← e3, ii], by rw [← e2, ii]⟩

theorem run_inv (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) {κ : ℚ} {mm : ℕ} {b : Bool} {Z E : Wd m}
    (h : S47h.Run (ctxR T) κ mm b Z E) :
    S47h.Run (ctxR T) κ mm b (winv (ctxR T).inv Z) (winv (ctxR T).inv E) := by
  have hC := (hyps T (by omega) hτ (by omega)).1
  have hw : ∀ X : Wd m, FreeGroup.invRev X = winv (ctxR T).inv X :=
    fun X => (TowerGlue.winv_linv X).symm
  induction h with
  | stop hZ =>
    refine S47h.Run.stop ?_
    rw [← hw]
    exact f_scan_inv T (fun _ _ => false) hτ hn _ _ hZ
  | step hs ht _ ih =>
    obtain ⟨b', -, t'⟩ := turnG_inv T hτ hn ht
    exact S47h.Run.step (seamAt_inv T hC hs) t' ih

theorem f_prod_inv (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) : ∀ A B,
    A ∈ (ctx6 T tieW).SCan (ctx6 T tieW).kapE → B ∈ (ctx6 T tieW).SCan (ctx6 T tieW).kapE →
    (ctx6 T tieW).prod (FreeGroup.invRev B) (FreeGroup.invRev A) =
      FreeGroup.invRev ((ctx6 T tieW).prod A B) := by
  intro A B hA hB
  have hC := (hyps T (by omega) hτ (by omega)).1
  have hn' : (34 * (τ : ℚ) + 14) ≤ n := by exact_mod_cast hn
  have t0 : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
  have hw : ∀ X : Wd m, FreeGroup.invRev X = winv (ctxR T).inv X :=
    fun X => (TowerGlue.winv_linv X).symm
  rw [kapE_eq] at hA hB
  have hκ : (n : ℚ) / 2 + τ ≤ kapEQ n τ := by unfold kapEQ; linarith
  obtain ⟨-, -, -, -, -, -, -, -, hrun, -⟩ := (setData T (D0 T)).lemma_4_70_tower (k + 1)
    (by omega) (sub_cast k) hτ (by omega) (relSpec0 T) (κ := kapEQ n τ) hκ
    (by unfold kapEQ; push_cast; linarith) hA hB
  have hrun' : S47h.Run (ctxR T) (kapEQ n τ) (4 * τ) true ((ctxR T).can (A ++ B))
      (prodR T A B) := hrun
  have hr := run_inv T hτ hn hrun'
  have e : winv (ctxR T).inv ((ctxR T).can (A ++ B)) =
      (ctxR T).can (FreeGroup.invRev B ++ FreeGroup.invRev A) := by
    rw [← hw, ← FreeGroup.invRev_append, ctxR_can, T.ih7 k le_rfl]
  rw [e] at hr
  show S47h.prod (ctxR T) (kapEQ n τ) (4 * τ) _ _ = _
  rw [S47h.prod_eq hC (S47h.thr_tau (κ := kapEQ n τ) (m := 4 * τ) hκ
    (by show 2 * τ + 1 ≤ 4 * τ; omega)) hr, hw]
  rfl

end Discharge

theorem l617 (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool) (hτ : 2 ≤ τ)
    (hn : 34 * τ + 14 ≤ n) (hT : T.toTower.RelSpecUpTo k) : Sec6.Lemma617Input (ctx6 T tieW) :=
  ⟨f_pref T tieW hτ hn hT, f_top T tieW hτ hn⟩

section Components

variable (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool) (dec : Wd m → Wd m → Dec10 m)

theorem relN_eq (D : RankData m) (hD : D.Rel = relDef T) :
    relN (setData T D).Rel (k + 1) = NR T := by
  unfold relN NR
  congr 2
  ext w
  constructor
  · rintro ⟨j, hj, hw⟩
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · left
      exact ⟨j, by omega, by rwa [setData_rel_of_le T D (by omega)] at hw⟩
    · right
      obtain rfl : j = k + 1 := by omega
      rwa [setData_rel_succ, hD] at hw
  · rintro (⟨j, hj, hw⟩ | hw)
    · exact ⟨j, by omega, by rw [setData_rel_of_le T D hj]; exact hw⟩
    · exact ⟨k + 1, le_rfl, by rw [setData_rel_succ, hD]; exact hw⟩

theorem relN_rankData : relN (setData T (rankData T tieW dec)).Rel (k + 1) = (ctx6 T tieW).N :=
  relN_eq T _ rfl

theorem canFull_eq (H : Sec6.Hyp (ctx6 T tieW)) (A : Wd m) : H.canFull A = canNew T tieW A := by
  have hm : T.can k A ∈ T.Can k := T.toTower.can_mem k le_rfl A
  have hex : HasLamForm T (T.can k A) := H.cor472 _ hm
  have e1 : H.lamForm ((ctx6 T tieW).canPrev A) = Classical.choose (H.cor472 _ hm) := by
    unfold Sec6.Hyp.lamForm
    exact dite_eq_left hm
  have e2 : lamForm T (T.can k A) = Classical.choose hex := by
    unfold lamForm
    exact dite_eq_left hex
  show (ctx6 T tieW).canR (H.lamForm ((ctx6 T tieW).canPrev A)) =
    canRw T tieW (lamForm T (T.can k A))
  rw [e1, e2]
  rfl

theorem can_eq_canFull (H : Sec6.Hyp (ctx6 T tieW)) : (rankData T tieW dec).can = H.canFull :=
  funext fun A => (canFull_eq T tieW H A).symm

theorem Can_eq_range (H : Sec6.Hyp (ctx6 T tieW)) :
    (rankData T tieW dec).Can = Set.range H.canFull := by
  rw [← can_eq_canFull T tieW dec H]
  rfl

theorem ih8_of_hyp (H : Sec6.Hyp (ctx6 T tieW)) (L6 : Sec6.Lemma617Input (ctx6 T tieW)) :
    ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T (rankData T tieW dec)).Rel (k + 1) ↔
      (rankData T tieW dec).can A = (rankData T tieW dec).can B := by
  intro A B
  rw [relN_rankData, can_eq_canFull T tieW dec H]
  exact (H.prop624_ih8 L6 A B).symm

theorem ih6_of_hyp (H : Sec6.Hyp (ctx6 T tieW)) (L6 : Sec6.Lemma617Input (ctx6 T tieW)) :
    ∀ A, A ∈ (rankData T tieW dec).Can → (rankData T tieW dec).can A = A := by
  intro A hA
  rw [Can_eq_range T tieW dec H] at hA
  rw [can_eq_canFull T tieW dec H]
  exact H.prop624_ih6 L6 hA

theorem ih9_of_hyp (H : Sec6.Hyp (ctx6 T tieW)) (L6 : Sec6.Lemma617Input (ctx6 T tieW)) :
    ∀ A u, A ∈ (rankData T tieW dec).Can → u <:+: A → u ≠ [] →
      FreeGroup.mk u ∉ relN (setData T (rankData T tieW dec)).Rel (k + 1) := by
  intro A u hA hu hne
  rw [Can_eq_range T tieW dec H] at hA
  obtain ⟨s, t, hst⟩ := hu
  rw [relN_rankData]
  exact H.cor628 L6 hA hst.symm hne

variable (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) (hT : T.toTower.RelSpecUpTo k)
include hτ hn hT

omit hT in
theorem ih2_of_open : (rankData T tieW dec).Can ⊆ T.Can k :=
  ih2 T tieW dec (by omega) (by omega) (fun X hX => f_cor472 T tieW hτ (by omega) X hX)

end Components

section Bridge72

variable (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool) (dec : Wd m → Wd m → Dec10 m)

theorem scanAt_sub {κ : ℕ} {A : Wd m}
    (h : A ∈ S72c.SCanAt (setData T (rankData T tieW dec)).toTower κ k) :
    A ∈ S47.SCan (ctxR T) (κ : ℚ) := by
  obtain ⟨hA, hb⟩ := h
  refine ⟨by rw [ctxR_Can]; rw [setData_Can_of_le T _ le_rfl] at hA; exact hA, ?_⟩
  intro c hc x hx hf
  have hc' : c ∈ S72.Rt (setData T (rankData T tieW dec)).toTower (k + 1) := by
    show (List.replicate n c).flatten ∈ (setData T (rankData T tieW dec)).Rel (k + 1)
    rw [setData_rel_succ]
    exact (mem_root T).1 hc
  have := hb c x hc' hf hx
  exact_mod_cast this

end Bridge72

end RankR

end BurnsideOdd
