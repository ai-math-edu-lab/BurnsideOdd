import BurnsideOdd.LowRankB
import BurnsideOdd.Prop719D

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace P719a

open Ind S71d

variable {m : ℕ}

section Act

variable {n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m)

def Act (A'' E B'' : Wd m) : Prop :=
  (∃ A B : Wd m, A ∈ D.Can ∧ B ∈ D.Can ∧ (T.dec k A B).A' = A'' ∧ (T.dec k A B).D₃ = E ∧
      (T.dec k A B).B' = B'') ∨
  (B'' = [] ∧ ∃ A A₁ E₁ : Wd m, A ∈ D.Can ∧ A₁ <+: A ∧ CanTriAt n τ T.Rel k k E₁ [] E ∧
      A₁ = A'' ++ E₁ ∧ T.can k A₁ = A'' ++ E)

def Prop719ActWith (Qm : Wd m → Prop) : Prop :=
  ∀ A B A'' E B'' : Wd m, P719.Hyp719 T D A B A'' E B'' → Act T D A'' E B'' →
    ∃ P M Q : Wd m, P <+: A'' ∧ Q <:+ B'' ∧ D.can (A'' ++ E ++ B'') = P ++ M ++ Q ∧
      Qm M ∧ (P = A'' → Q = B'' → D.can (A'' ++ E ++ B'') = A'' ++ E ++ B'')

def Prop719Act : Prop := Prop719ActWith T D (Fr T D)

theorem hyp_dec (h2 : D.Can ⊆ T.Can k) {A B : Wd m} (hA : A ∈ D.Can) (hB : B ∈ D.Can) :
    P719.Hyp719 T D A B (T.dec k A B).A' (T.dec k A B).D₃ (T.dec k A B).B' ∧
      Act T D (T.dec k A B).A' (T.dec k A B).D₃ (T.dec k A B).B' := by
  obtain ⟨⟨-, -, f3, -⟩, eA, eB, -, ec⟩ := T.ih10 k le_rfl A B (h2 hA) (h2 hB)
  refine ⟨⟨hA, hB, ⟨(T.dec k A B).D₁ ++ (T.dec k A B).X, by rw [← List.append_assoc]; exact eA.symm⟩,
    ⟨FreeGroup.invRev (T.dec k A B).X ++ (T.dec k A B).D₂, eB.symm⟩, f3,
    by rw [← ec]; exact T.toTower.can_mem k le_rfl _⟩, Or.inl ⟨A, B, hA, hB, rfl, rfl, rfl⟩⟩

theorem dec719_of_act {Qm : Wd m → Prop} (hext : ∀ A, D.can A = D.can (T.can k A))
    (h2 : D.Can ⊆ T.Can k) (H : Prop719ActWith T D Qm) : Dec719 T D Qm := by
  intro A B hA hB
  obtain ⟨-, -, -, -, ec⟩ := T.ih10 k le_rfl A B (h2 hA) (h2 hB)
  obtain ⟨hH, hAct⟩ := hyp_dec T D h2 hA hB
  obtain ⟨P, M, Q, hP, hQ, hW, hM, hc⟩ := H A B _ _ _ hH hAct
  refine ⟨P, M, Q, hP, hQ, by rw [hext, ec, hW], hM, fun e1 e2 => ?_⟩
  rw [hext, ec]
  exact hc e1 e2

theorem tailFree_of_act (hext : ∀ A, D.can A = D.can (T.can k A)) (h2 : D.Can ⊆ T.Can k)
    (H : Prop719Act T D) : Ind12.TailFree T D := by
  intro A A₁ hA hpre
  obtain ⟨A₁', E₁, E₃, htri, eA₁, ec⟩ := T.ih12 k le_rfl A A₁ (h2 hA) hpre
  obtain ⟨P, M, Q, hP, hQ, hW, hM, -⟩ := H A A A₁' E₃ []
    ⟨hA, hA, List.IsPrefix.trans ⟨E₁, eA₁.symm⟩ hpre, List.nil_suffix, htri.2.2.1,
      by rw [List.append_nil, ← ec]; exact T.toTower.can_mem k le_rfl _⟩
    (Or.inr ⟨rfl, A, A₁, E₁, hA, hpre, htri, eA₁, ec⟩)
  have hQ0 : Q = [] := List.eq_nil_of_suffix_nil hQ
  refine ⟨P, M, List.IsPrefix.trans hP ⟨E₁, eA₁.symm⟩, ?_, hM⟩
  rw [hext, ec, ← List.append_nil (A₁' ++ E₃), hW, hQ0, List.append_nil]

theorem sidesQ_fr (h2 : D.Can ⊆ T.Can k) : SidesQ T D (Fr T D) := by
  intro A B hA hB
  obtain ⟨⟨f1, f2, -, -⟩, -⟩ := T.ih10 k le_rfl A B (h2 hA) (h2 hB)
  exact ⟨fr_of_lower T D f1, fr_of_lower T D f2⟩

end Act

section Step

variable {n τ k : ℕ}

theorem rankStep_act (hn : 1 ≤ n) (hτ : 3 ≤ τ) (T : TowerFull m n τ 0 (k : ℕ∞))
    (D : RankData m) (hT : T.toTower.RelSpecUpTo k) (hlow : k ≤ 1 → SidesFree T)
    (relSpec : (setData T D).toTower.RelSpecAt (k + 1))
    (can_ext : ∀ A, D.can A = D.can (T.can k A))
    (ih1 : D.Can = D.can '' T.Can k) (ih2 : D.Can ⊆ T.Can k)
    (ih4 : ∀ A, A ∈ T.Can k →
      (∀ a u : Wd m, (List.replicate n a).flatten ∈ D.Rel → FracPower a u → u <:+: A →
        2 * u.length + (10 * τ + 4) * a.length ≤ n * a.length) → A ∈ D.Can)
    (ih6 : ∀ A, A ∈ D.Can → D.can A = A)
    (ih7 : ∀ A, D.can (FreeGroup.invRev A) = FreeGroup.invRev (D.can A))
    (ih8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k + 1) ↔
      D.can A = D.can B)
    (ih9 : ∀ A u, A ∈ D.Can → u <:+: A → u ≠ [] →
      FreeGroup.mk u ∉ relN (setData T D).Rel (k + 1))
    (ih11 : ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
      (∀ j, j ≤ k + 1 → (List.replicate n A).flatten ∉ (setData T D).Rel j) →
      L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ D.Can →
      L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ D.Can →
      ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ D.Can)
    (ih13 : ∀ (A : Wd m), FreeGroup.mk A ^ n ∉ relN (setData T D).Rel (k + 1) →
      ∃ (K M₀ : ℕ) (W Z At : Wd m), K ≤ M₀ ∧
        (∀ M, M₀ ≤ M → D.can (List.replicate M A).flatten =
          W ++ (List.replicate (M - K) At).flatten ++ Z) ∧
        ∃ g : FreeGroup (Fin m),
          g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈ relN (setData T D).Rel (k + 1))
    (H : Prop719Act T D) : RankStep T (withDecQ T D (Fr T D)) := by
  have HX : ExtraLetterWith T D (Fr T D) := by
    rcases Nat.lt_or_ge k 2 with hk | hk
    · exact extraLetter_of_sidesFree T D (by omega) ih2 (hlow (by omega))
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
      exact extraLetter_of_relSpec T D hn hτ relSpec ih2
  exact (Low.rankStepQ' T D (Fr T D) (fun u v hu hv => fr_infix T D hu hv) (fun u hu => hu) hT
    relSpec can_ext ih1 ih2 ih4 ih6 ih7 ih8 ih9 ih11 ih13 (tailFree_of_act T D can_ext ih2 H)
    (dec719_of_act T D can_ext ih2 H) (sidesQ_fr T D ih2) HX).1

end Step

section Runs

def Lr (w : Wd m) : Prop := ∀ a ∈ w, ∀ b ∈ w, a = b

theorem lr_infix {u v : Wd m} (hu : Lr u) (h : v <:+: u) : Lr v :=
  fun a ha b hb => hu a (h.subset ha) b (h.subset hb)

theorem lr_rep (j : ℕ) (c : Fin m × Bool) : Lr (List.replicate j c) :=
  fun _ ha _ hb => (Low.eq_of_mem_rep ha).trans (Low.eq_of_mem_rep hb).symm

theorem lr_nil : Lr ([] : Wd m) := fun _ ha => absurd ha List.not_mem_nil

theorem lr_single (x : Fin m × Bool) : Lr [x] := by
  intro a ha b hb
  simp only [List.mem_singleton] at ha hb
  rw [ha, hb]

theorem lr_eq_rep {w : Wd m} (h : Lr w) : w = [] ∨ ∃ c, w = List.replicate w.length c := by
  cases w with
  | nil => exact Or.inl rfl
  | cons c w' =>
    exact Or.inr ⟨c, List.eq_replicate_iff.mpr ⟨rfl, fun b hb => h b hb c (by simp)⟩⟩

theorem freeMod_lr {n τ : ℕ} (T : TowerFull m n τ 0 ((0 : ℕ) : ℕ∞)) (D : RankData m)
    (hD : D.Rel = RankR.relDef T) {α : ℕ} (hα : 1 ≤ α) {w : Wd m} (h : Lr w) :
    FreeMod n (setData T D).Rel α (0 + 1) w := by
  rcases lr_eq_rep h with rfl | ⟨c, hc⟩
  · exact freeMod_nil' _ hα
  · rw [hc]
    exact Low.fr_run T D hD hα _ c

end Runs

section Rank1L

open Low

variable {n τ : ℕ}

theorem prop719NilL_rank1 (T : TowerFull m n τ 0 ((0 : ℕ) : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)
    (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo 0) :
    S71d.Prop719Nil T (RankR.rankData T (RankR.tieCR T) dec) Lr := by
  intro A B A'' B'' hA hB hA'' hB'' hW
  rw [mem_can1_iff T dec hτ hn hodd hT] at hA hB
  have nA := hA.infix hA''.isInfix
  have nB := hB.infix hB''.isInfix
  have hWr : FreeGroup.IsReduced (A'' ++ B'') := T.toTower.mem_can_isReduced le_rfl hW
  by_cases hnf : NF n (A'' ++ B'')
  · refine ⟨A'', [], B'', List.prefix_refl _, List.suffix_refl _, ?_,
      lr_nil, fun _ _ => can_self_of_nf T dec hτ hn hodd hT hnf⟩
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
        have h2 := FreeGroup.IsReduced.infix hA.1 hA''.isInfix
        rw [eA, e1] at h2
        simpa [List.replicate_succ] using h2
      have := adj_eq hred exy
      rw [this] at hx
      exact hA₀ hx
    have jB : ∀ x ∈ (A₀ ++ List.replicate p (li c)).getLast?, ∀ y ∈ B₀.head?, x.1 ≠ y.1 := by
      intro x hx y hy exy
      have hx' : x = li c := by
        rw [List.getLast?_append, List.getLast?_replicate,
          ite_eq_right_iff.mpr (fun h => absurd h (by omega))] at hx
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
    have hcan : (RankR.rankData T (RankR.tieCR T) dec).can (A'' ++ B'') =
        A₀ ++ List.replicate p (li c) ++ B₀ := by
      rw [← can_self_of_nf T dec hτ hn hodd hT nW']
      have h8 := Final.comp_ih8 T dec hτ hn hodd hT (A'' ++ B'')
        (A₀ ++ List.replicate p (li c) ++ B₀)
      have := relN_normal T (RankR.rankData T (RankR.tieCR T) dec)
      refine h8.mp ?_
      rw [eW]
      exact flip_mem (relN_letter T _ rfl) A₀ B₀ c (by omega)
    refine ⟨A₀, List.replicate p (li c), B₀, ⟨_, eA.symm⟩, ⟨_, eB.symm⟩, hcan,
      lr_rep p (li c), fun h1 _ => ?_⟩
    exfalso
    have := congrArg List.length eA
    rw [h1, List.length_append, List.length_replicate] at this
    omega

end Rank1L

section Thin

variable {n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m)

noncomputable def selDecL : Wd m → Wd m → Dec10 m := fun A B => by
  classical
  exact if h : ∃ d, Good T D A B d ∧ Lr d.D₁ ∧ Lr d.D₂ ∧ Lr d.D₃ then Classical.choose h
    else ⟨[], [], [], [], [], []⟩

noncomputable def withDecL : RankData m := { D with dec := selDecL T D }

theorem selDecL_good (hQF : ∀ u, Lr u → Fr T D u)
    (hext : ∀ A, D.can A = D.can (T.can k A)) (h1 : D.Can = D.can '' T.Can k)
    (h2 : D.Can ⊆ T.Can k) (h6 : ∀ A, A ∈ D.Can → D.can A = A)
    (h7 : ∀ A, D.can (FreeGroup.invRev A) = FreeGroup.invRev (D.can A))
    (h8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k + 1) ↔
      D.can A = D.can B)
    (H : Dec719 T D Lr) (hE : SidesQ T D Lr) (HX : ExtraLetterWith T D Lr) {A B : Wd m}
    (hA : A ∈ D.Can) (hB : B ∈ D.Can) :
    Good T D A B (selDecL T D A B) ∧ Lr (selDecL T D A B).D₁ ∧
      Lr (selDecL T D A B).D₂ ∧ Lr (selDecL T D A B).D₃ := by
  have h : ∃ d, Good T D A B d ∧ Lr d.D₁ ∧ Lr d.D₂ ∧ Lr d.D₃ :=
    cor_7_20Q T D Lr (fun _ _ hu hv => lr_infix hu hv) hQF hext h1 h2 h6 h7 h8 H hE HX hA hB
  unfold selDecL
  split_ifs
  exact Classical.choose_spec h

theorem rankStepL (hT : T.toTower.RelSpecUpTo k)
    (relSpec : (setData T D).toTower.RelSpecAt (k + 1))
    (can_ext : ∀ A, D.can A = D.can (T.can k A))
    (ih1 : D.Can = D.can '' T.Can k) (ih2 : D.Can ⊆ T.Can k)
    (ih4 : ∀ A, A ∈ T.Can k →
      (∀ a u : Wd m, (List.replicate n a).flatten ∈ D.Rel → FracPower a u → u <:+: A →
        2 * u.length + (10 * τ + 4) * a.length ≤ n * a.length) → A ∈ D.Can)
    (ih6 : ∀ A, A ∈ D.Can → D.can A = A)
    (ih7 : ∀ A, D.can (FreeGroup.invRev A) = FreeGroup.invRev (D.can A))
    (ih8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k + 1) ↔
      D.can A = D.can B)
    (ih9 : ∀ A u, A ∈ D.Can → u <:+: A → u ≠ [] →
      FreeGroup.mk u ∉ relN (setData T D).Rel (k + 1))
    (ih11 : ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
      (∀ j, j ≤ k + 1 → (List.replicate n A).flatten ∉ (setData T D).Rel j) →
      L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ D.Can →
      L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ D.Can →
      ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ D.Can)
    (ih13 : ∀ (A : Wd m), FreeGroup.mk A ^ n ∉ relN (setData T D).Rel (k + 1) →
      ∃ (K M₀ : ℕ) (W Z At : Wd m), K ≤ M₀ ∧
        (∀ M, M₀ ≤ M → D.can (List.replicate M A).flatten =
          W ++ (List.replicate (M - K) At).flatten ++ Z) ∧
        ∃ g : FreeGroup (Fin m),
          g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈ relN (setData T D).Rel (k + 1))
    (tail : Ind12.TailFree T D) (hQF : ∀ u, Lr u → Fr T D u) (HQ : Dec719 T D Lr)
    (hE : SidesQ T D Lr) (HX : ExtraLetterWith T D Lr) :
    RankStep T (withDecL T D) ∧
      ∀ A B, A ∈ D.Can → B ∈ D.Can →
        Lr ((withDecL T D).dec A B).D₁ ∧ Lr ((withDecL T D).dec A B).D₂ ∧
          Lr ((withDecL T D).dec A B).D₃ := by
  have hg := fun A B (hA : A ∈ D.Can) (hB : B ∈ D.Can) =>
    selDecL_good T D hQF can_ext ih1 ih2 ih6 ih7 ih8 HQ hE HX hA hB
  have hMid : ∀ A B, A ∈ (withDecL T D).Can → B ∈ (withDecL T D).Can →
      ((withDecL T D).dec A B).Holds n τ 0 (setData T (withDecL T D)).Rel
        (withDecL T D).can (k + 1) A B := fun A B hA hB => (hg A B hA hB).1.1
  have hrs : RankStep T (withDecL T D) :=
    { relSpec := relSpec
      can_ext := can_ext
      ih1 := ih1
      ih2 := ih2
      ih4 := ih4
      ih6 := ih6
      ih7 := ih7
      ih8 := ih8
      ih9 := ih9
      ih10 := hMid
      ih10_succ := fun A B hA hB => (hg A B hA hB).1.2
      ih11 := ih11
      ih12 := Ind12.ih12_of_others T hT (withDecL T D) can_ext ih1 ih6 ih8 ih9 hMid tail
      ih13 := ih13 }
  exact ⟨hrs, fun A B hA hB => (hg A B hA hB).2⟩

def Thin1 : Prop :=
  ∀ A B, A ∈ T.Can k → B ∈ T.Can k →
    Lr (T.dec k A B).D₁ ∧ Lr (T.dec k A B).D₂ ∧ Lr (T.dec k A B).D₃

theorem thin1_assemble (hn : 1 ≤ n) (hτ : 2 ≤ τ) (hT : T.toTower.RelSpecUpTo k)
    (C : RankStep T D)
    (hS : ∀ A B, A ∈ D.Can → B ∈ D.Can →
      Lr (D.dec A B).D₁ ∧ Lr (D.dec A B).D₂ ∧ Lr (D.dec A B).D₃) :
    Thin1 (assemble hn hτ T hT D C) := by
  intro A B hA hB
  have e : (assemble hn hτ T hT D C).Can (k + 1) = D.Can := setData_Can_succ T D
  rw [e] at hA hB
  have e2 : (assemble hn hτ T hT D C).dec (k + 1) = D.dec := setData_dec_succ T D
  rw [e2]
  exact hS A B hA hB

end Thin

section Induction

variable {n τ : ℕ}

def Inv2 {k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) : Prop :=
  Inv T ∧ (k = 1 → Thin1 T)

structure Remaining'' {k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) : Prop where
  ih11 : ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
    (∀ j, j ≤ k + 1 → (List.replicate n A).flatten ∉ (setData T (Final.DF T)).Rel j) →
    L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ (Final.DF T).Can →
    L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ (Final.DF T).Can →
    ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ (Final.DF T).Can
  ih13 : ∀ (A : Wd m), FreeGroup.mk A ^ n ∉ relN (setData T (Final.DF T)).Rel (k + 1) →
    ∃ (K M₀ : ℕ) (W Z At : Wd m), K ≤ M₀ ∧
      (∀ M, M₀ ≤ M → (Final.DF T).can (List.replicate M A).flatten =
        W ++ (List.replicate (M - K) At).flatten ++ Z) ∧
      ∃ g : FreeGroup (Fin m),
        g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈ relN (setData T (Final.DF T)).Rel (k + 1)
  prop719 : Prop719Act T (Final.DF T)

end Induction

section Gaps

variable {n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m)

def GapClauseAct : Prop :=
  ∀ A B A'' E B'' M : Wd m, P719.Hyp719 T D A B A'' E B'' → Act T D A'' E B'' →
    D.can (A'' ++ E ++ B'') = A'' ++ M ++ B'' → D.can (A'' ++ E ++ B'') = A'' ++ E ++ B''

def GapMidAct (Qm : Wd m → Prop) : Prop :=
  ∀ A B A'' E B'' : Wd m, P719.Hyp719 T D A B A'' E B'' → Act T D A'' E B'' →
    D.can (A'' ++ E ++ B'') ≠ A'' ++ E ++ B'' → Qm (P719.mid D A'' E B'')

theorem prop719ActWith_of_gaps (Qm : Wd m → Prop) (hQE : ∀ E, FreeMod n T.Rel τ k E → Qm E)
    (G1 : GapClauseAct T D) (G2 : GapMidAct T D Qm) : Prop719ActWith T D Qm := by
  intro A B A'' E B'' hH hAct
  by_cases hC : D.can (A'' ++ E ++ B'') = A'' ++ E ++ B''
  · exact ⟨A'', E, B'', List.prefix_refl _, List.suffix_refl _, hC, hQE E hH.2.2.2.2.1,
      fun _ _ => hC⟩
  · refine ⟨P719.lcp (D.can (A'' ++ E ++ B'')) A'', P719.mid D A'' E B'',
      P719.dQ (D.can (A'' ++ E ++ B'')) A'' B'', P719.lcp_prefix_right _ _, P719.dQ_suffix _ _ _,
      P719.decomp _ _ _, G2 A B A'' E B'' hH hAct hC, fun hP hQ => ?_⟩
    apply G1 A B A'' E B'' (P719.mid D A'' E B'') hH hAct
    have e := P719.decomp (D.can (A'' ++ E ++ B'')) A'' B''
    rw [hP, hQ] at e
    exact e

theorem prop719Act_of_cyclFree (hext : ∀ A, D.can A = D.can (T.can k A))
    (h1 : D.Can = D.can '' T.Can k) (h2 : D.Can ⊆ T.Can k) (hτ : 2 ≤ τ) (hn : 1 ≤ n)
    (H : Prop719ActWith T D (CyclFree T D)) : Prop719Act T D := by
  intro A B A'' E B'' hH hAct
  obtain ⟨P, M, Q, hP, hQ, hc, hM, hcons⟩ := H A B A'' E B'' hH hAct
  exact ⟨P, M, Q, hP, hQ, hc, fr_of_cyclFree T D hτ hn (h2 (can_mem_D T D hext h1 _))
    ⟨P, Q, by rw [hc]⟩ hM, hcons⟩

end Gaps

section GapsConcrete

variable {n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)
  (dec : Wd m → Wd m → Dec10 m)

def GapSeamAtAct (κ : ℚ) : Prop :=
  ∀ A B A'' E B'' M : Wd m, P719.Hyp719 T (RankR.rankData T tieW dec) A B A'' E B'' →
    Act T (RankR.rankData T tieW dec) A'' E B'' →
    A'' ++ E ++ B'' ∉ S47.SCan (RankR.ctxR T) κ →
      (RankR.rankData T tieW dec).can (A'' ++ E ++ B'') ≠ A'' ++ M ++ B''

theorem gapClauseAct_of_seamAtAct (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {κ : ℚ}
    (hκ : κ + 7 * (τ : ℚ) + 4 ≤ n) (hEq : P719.CanEqAt T tieW dec κ)
    (G : GapSeamAtAct T tieW dec κ) : GapClauseAct T (RankR.rankData T tieW dec) := by
  intro A B A'' E B'' M hH hAct hc
  by_cases hZ : A'' ++ E ++ B'' ∈ S47.SCan (RankR.ctxR T) κ
  · exact P719.gapClause_at T tieW dec hτ hn hκ hEq hH.2.2.2.2.1 hZ hc
  · exact absurd hc (G A B A'' E B'' M hH hAct hZ)

theorem prop719Act_rankR (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n)
    (G1 : GapClauseAct T (RankR.rankData T tieW dec))
    (G2 : GapMidAct T (RankR.rankData T tieW dec) (CyclFree T (RankR.rankData T tieW dec))) :
    Prop719Act T (RankR.rankData T tieW dec) :=
  prop719Act_of_cyclFree T _ (RankR.can_ext T tieW dec) (RankR.ih1 T tieW dec)
    (RankR.ih2_of_open T tieW dec hτ hn) (by omega) (by omega)
    (prop719ActWith_of_gaps T _ _ (fun _ hE => P719.cyclFree_of_free T hE) G1 G2)

end GapsConcrete

end P719a

end BurnsideOdd
