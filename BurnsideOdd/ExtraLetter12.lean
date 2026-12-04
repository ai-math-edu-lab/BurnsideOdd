import BurnsideOdd.Section71d
import BurnsideOdd.Section44b
import BurnsideOdd.Section41

namespace BurnsideOdd

namespace S71d

open Ind

variable {m : ℕ}

theorem freeMod_nil' {n α k : ℕ} (Rel : ℕ → Set (Wd m)) (hα : 1 ≤ α) : FreeMod n Rel α k [] := by
  refine ⟨FreeGroup.IsReduced.nil, fun a ha _ hin => ?_⟩
  have h1 := hin.length_le
  rw [length_flatten_replicate, List.length_nil] at h1
  have h2 := ha.length_pos
  have : 1 * a.length ≤ α * a.length := Nat.mul_le_mul_right _ hα
  omega

section Sides

variable {n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m)

def SidesFree : Prop :=
  ∀ A B, A ∈ T.Can k → B ∈ T.Can k →
    FreeMod n T.Rel (τ - 1) k (T.dec k A B).D₁ ∧ FreeMod n T.Rel (τ - 1) k (T.dec k A B).D₂

theorem extraLetter_of_sidesFree (hτ : 1 ≤ τ) (h2 : D.Can ⊆ T.Can k) (hS : SidesFree T) :
    ExtraLetter T D := by
  intro A B hA hB
  obtain ⟨-, eA, eB, -, -⟩ := T.ih10 k le_rfl A B (h2 hA) (h2 hB)
  obtain ⟨s1, s2⟩ := hS A B (h2 hA) (h2 hB)
  have hAr := T.toTower.mem_can_isReduced le_rfl (h2 hA)
  have hBr := T.toTower.mem_can_isReduced le_rfl (h2 hB)
  generalize T.dec k A B = e at *
  obtain ⟨j, hj⟩ : ∃ j, τ = j + 1 := ⟨τ - 1, by omega⟩
  have hj' : τ - 1 = j := by omega
  rw [hj'] at s1 s2
  constructor
  · intro y x hyx
    have hsub : x :: e.D₁ <:+: A := ⟨y, e.X, by rw [eA, hyx]; simp⟩
    refine ⟨FreeGroup.IsReduced.infix hAr hsub, fun V hVp hVrel hV => ?_⟩
    have hV0 : V ≠ [] := fun h => by have := hVp.length_pos; simp [h] at this
    rw [hj] at hV
    refine s1.2 V hVp (fun i h1 h3 => ?_) (infix_cons_pow hV0 hV)
    have := hVrel i h1 (by omega)
    rwa [setData_rel_of_le T D h3] at this
  · intro x y hxy
    have hsub : e.D₂ ++ [x] <:+: B :=
      ⟨FreeGroup.invRev e.X, y, by rw [eB, hxy]; simp⟩
    refine ⟨FreeGroup.IsReduced.infix hBr hsub, fun V hVp hVrel hV => ?_⟩
    have hV0 : V ≠ [] := fun h => by have := hVp.length_pos; simp [h] at this
    rw [hj] at hV
    refine s2.2 V hVp (fun i h1 h3 => ?_) (infix_snoc_pow hV0 hV)
    have := hVrel i h1 (by omega)
    rwa [setData_rel_of_le T D h3] at this

def DecTriv : Prop :=
  ∀ A B, (T.dec k A B).D₁ = [] ∧ (T.dec k A B).D₂ = [] ∧ (T.dec k A B).D₃ = []

theorem sidesFree_of_decTriv (hτ : 2 ≤ τ) (h : DecTriv T) : SidesFree T := by
  intro A B _ _
  rw [(h A B).1, (h A B).2.1]
  exact ⟨freeMod_nil' _ (by omega), freeMod_nil' _ (by omega)⟩

end Sides

noncomputable def towerZeroWith (n τ : ℕ) (hτ : 1 ≤ τ) (sel : Wd m → Wd m → Dec10 m)
    (hsel : ∀ A B, FreeGroup.IsReduced A → FreeGroup.IsReduced B →
      (sel A B).Holds n τ 0 (Prop41.rel0 m) (fun w => FreeGroup.reduce w) 0 A B) :
    TowerFull m n τ 0 ((0 : ℕ) : ℕ∞) :=
  ({ Prop41.towerZero m n τ 0 hτ with
      dec := fun _ => sel
      ih10 := fun i hi A B hA hB => by
        obtain rfl := Prop41.rk_zero hi
        exact hsel A B (Prop41.isReduced_of_mem_range hA) (Prop41.isReduced_of_mem_range hB)
      ih10_succ := fun i hi => absurd hi (Prop41.not_succ_le_zero i) } :
    TowerFull m n τ 0 0).restrict (zero_le_cast 0)

noncomputable def trivSel (n τ : ℕ) (A B : Wd m) : Dec10 m := by
  classical
  exact if h : ∃ d : Dec10 m, d.D₁ = [] ∧ d.D₂ = [] ∧ d.D₃ = [] ∧
      d.Holds n τ 0 (Prop41.rel0 m) (fun w => FreeGroup.reduce w) 0 A B then
    h.choose else ⟨[], [], [], [], [], []⟩

theorem trivSel_spec (n τ : ℕ) (hτ : 1 ≤ τ) {A B : Wd m} (hA : FreeGroup.IsReduced A)
    (hB : FreeGroup.IsReduced B) :
    (trivSel n τ A B).Holds n τ 0 (Prop41.rel0 m) (fun w => FreeGroup.reduce w) 0 A B := by
  classical
  have hex : ∃ d : Dec10 m, d.D₁ = [] ∧ d.D₂ = [] ∧ d.D₃ = [] ∧
      d.Holds n τ 0 (Prop41.rel0 m) (fun w => FreeGroup.reduce w) 0 A B := by
    obtain ⟨A', X, B', h1, h2, h3⟩ := Prop41.exists_cancel A B hA hB
    refine ⟨⟨A', [], [], [], B', X⟩, rfl, rfl, rfl, Prop41.tri_nil n τ 0 (0 + 0) hτ, ?_, ?_, ?_, ?_⟩
    · simp only [List.append_nil]
      exact h1
    · simp only [List.append_nil]
      exact h2
    · simp only [List.append_nil, List.nil_append]
      exact h3
    · simp only [List.append_nil]
      exact h3
  unfold trivSel
  split
  · next h => exact h.choose_spec.2.2.2
  · next h => exact absurd hex h

theorem trivSel_triv (n τ : ℕ) (A B : Wd m) :
    (trivSel n τ A B).D₁ = [] ∧ (trivSel n τ A B).D₂ = [] ∧ (trivSel n τ A B).D₃ = [] := by
  classical
  unfold trivSel
  split
  · next h => exact ⟨h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.1⟩
  · exact ⟨rfl, rfl, rfl⟩

noncomputable def towerZeroTriv (n τ : ℕ) (hτ : 1 ≤ τ) : TowerFull m n τ 0 ((0 : ℕ) : ℕ∞) :=
  towerZeroWith n τ hτ (trivSel n τ) (fun _ _ hA hB => trivSel_spec n τ hτ hA hB)

theorem towerZeroTriv_decTriv (n τ : ℕ) (hτ : 1 ≤ τ) :
    DecTriv (towerZeroTriv (m := m) n τ hτ) := fun A B => trivSel_triv n τ A B

section Gen

variable {n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m)

def Dec719 (Qm : Wd m → Prop) : Prop :=
  ∀ A B, A ∈ D.Can → B ∈ D.Can →
    ∃ P M Q : Wd m, P <+: (T.dec k A B).A' ∧ Q <:+ (T.dec k A B).B' ∧
      D.can (A ++ B) = P ++ M ++ Q ∧ Qm M ∧
      (P = (T.dec k A B).A' → Q = (T.dec k A B).B' → D.can (A ++ B) = T.can k (A ++ B))

def SidesQ (Qm : Wd m → Prop) : Prop :=
  ∀ A B, A ∈ D.Can → B ∈ D.Can → Qm (T.dec k A B).D₁ ∧ Qm (T.dec k A B).D₂

def ExtraLetterWith (Qm : Wd m → Prop) : Prop :=
  ∀ A B : Wd m, A ∈ D.Can → B ∈ D.Can →
    (∀ (y : Wd m) (x : Fin m × Bool), (T.dec k A B).A' = y ++ [x] →
      Qm (x :: (T.dec k A B).D₁)) ∧
    (∀ (x : Fin m × Bool) (y : Wd m), (T.dec k A B).B' = x :: y →
      Qm ((T.dec k A B).D₂ ++ [x]))

def Prop719Nil (Qm : Wd m → Prop) : Prop :=
  ∀ (A B A'' B'' : Wd m), A ∈ D.Can → B ∈ D.Can → A'' <+: A → B'' <:+ B →
    A'' ++ B'' ∈ T.Can k →
    ∃ P M Q : Wd m, P <+: A'' ∧ Q <:+ B'' ∧ D.can (A'' ++ B'') = P ++ M ++ Q ∧
      Qm M ∧ (P = A'' → Q = B'' → D.can (A'' ++ B'') = A'' ++ B'')

theorem dec719_of_nil {Qm : Wd m → Prop} (hD : DecTriv T) (hext : ∀ A, D.can A = D.can (T.can k A))
    (h2 : D.Can ⊆ T.Can k) (H : Prop719Nil T D Qm) : Dec719 T D Qm := by
  intro A B hA hB
  obtain ⟨-, eA, eB, -, ec⟩ := T.ih10 k le_rfl A B (h2 hA) (h2 hB)
  obtain ⟨d1, d2, d3⟩ := hD A B
  rw [d1] at eA
  rw [d2] at eB
  rw [d3] at ec
  simp only [List.append_nil] at eA eB ec
  obtain ⟨P, M, Q, hP, hQ, hW, hM, hc⟩ := H A B (T.dec k A B).A' (T.dec k A B).B' hA hB
    ⟨_, eA.symm⟩ ⟨_, eB.symm⟩ (by rw [← ec]; exact T.toTower.can_mem k le_rfl _)
  refine ⟨P, M, Q, hP, hQ, by rw [hext, ec, hW], hM, fun e1 e2 => ?_⟩
  rw [hext, ec]
  exact hc e1 e2

theorem cor_7_20Q (Qm : Wd m → Prop) (hQc : ∀ u v, Qm u → v <:+: u → Qm v)
    (hQF : ∀ u, Qm u → Fr T D u)
    (hext : ∀ A, D.can A = D.can (T.can k A)) (h1 : D.Can = D.can '' T.Can k)
    (h2 : D.Can ⊆ T.Can k) (h6 : ∀ A, A ∈ D.Can → D.can A = A)
    (h7 : ∀ A, D.can (FreeGroup.invRev A) = FreeGroup.invRev (D.can A))
    (h8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k + 1) ↔
      D.can A = D.can B)
    (H : Dec719 T D Qm) (hE : SidesQ T D Qm) (HX : ExtraLetterWith T D Qm) {A B : Wd m}
    (hA : A ∈ D.Can) (hB : B ∈ D.Can) :
    ∃ d : Dec10 m, (d.Holds n τ 0 (setData T D).Rel D.can (k + 1) A B ∧
      d.Refines (T.dec k A B)) ∧ Qm d.D₁ ∧ Qm d.D₂ ∧ Qm d.D₃ := by
  have hCmem := can_mem_D T D hext h1 (A ++ B)
  have hBb : FreeGroup.invRev B ∈ D.Can := by
    have := can_mem_D T D hext h1 (FreeGroup.invRev B)
    rwa [h7, h6 B hB] at this
  have hAb : FreeGroup.invRev A ∈ D.Can := by
    have := can_mem_D T D hext h1 (FreeGroup.invRev A)
    rwa [h7, h6 A hA] at this
  have hAB : (FreeGroup.mk (A ++ B))⁻¹ * FreeGroup.mk (D.can (A ++ B)) ∈
      relN (setData T D).Rel (k + 1) := (h8 _ _).mpr (h6 _ hCmem).symm
  have hAB' := hAB
  rw [← FreeGroup.mul_mk] at hAB'
  have hCB : D.can (D.can (A ++ B) ++ FreeGroup.invRev B) = A := by
    rw [(h8 _ _).mp ?_, h6 A hA]
    rw [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    exact grp_right _ _ _ _ hAB'
  have hAC : D.can (FreeGroup.invRev A ++ D.can (A ++ B)) = B := by
    rw [(h8 _ _).mp ?_, h6 B hB]
    rw [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    exact grp_left _ _ _ _ hAB'
  obtain ⟨P, M, Q, hP, hQ, hC, hMf, hcons⟩ := H A B hA hB
  obtain ⟨P', M', Q', hP', hQ', hA', hM'f, -⟩ := H _ _ hCmem hBb
  obtain ⟨P'', M'', Q'', hP'', hQ'', hB'', hM''f, -⟩ := H _ _ hAb hCmem
  rw [hCB] at hA'
  rw [hAC] at hB''
  obtain ⟨-, eA, eB, ered, ec⟩ := T.ih10 k le_rfl A B (h2 hA) (h2 hB)
  obtain ⟨-, eC, eBb, eredC, -⟩ := T.ih10 k le_rfl _ _ (h2 hCmem) (h2 hBb)
  obtain ⟨-, eAb, eC2, eredAC, -⟩ := T.ih10 k le_rfl _ _ (h2 hAb) (h2 hCmem)
  have HXAB := HX A B hA hB
  obtain ⟨f1, f2⟩ := hE A B hA hB
  generalize T.dec k (D.can (A ++ B)) (FreeGroup.invRev B) = e1 at *
  generalize T.dec k (FreeGroup.invRev A) (D.can (A ++ B)) = e2 at *
  generalize T.dec k A B = e at *
  generalize hCdef : D.can (A ++ B) = C at *
  have lA := congrArg List.length eA
  have lB := congrArg List.length eB
  have lC := congrArg List.length eC
  have lC2 := congrArg List.length eC2
  have lCP := congrArg List.length hC
  have lA' := congrArg List.length hA'
  have lB'' := congrArg List.length hB''
  simp only [List.length_append, FreeGroup.invRev_length] at lA lB lC lC2 lCP lA' lB''
  have lP := hP.length_le
  have lQ := hQ.length_le
  have lP' := hP'.length_le
  have lQ'' := hQ''.length_le
  have redAB : FreeGroup.IsReduced ((e.A' ++ e.D₁) ++ (e.D₂ ++ e.B')) := by
    rw [← ered]
    exact FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem
  have redCB : FreeGroup.IsReduced ((e1.A' ++ e1.D₁) ++ (e1.D₂ ++ e1.B')) := by
    rw [← eredC]
    exact FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem
  have redAC : FreeGroup.IsReduced ((e2.A' ++ e2.D₁) ++ (e2.D₂ ++ e2.B')) := by
    rw [← eredAC]
    exact FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem
  have eB' : B = FreeGroup.invRev e.X ++ (e.D₂ ++ e.B') := by rw [eB, List.append_assoc]
  have eBb' : FreeGroup.invRev B = FreeGroup.invRev e1.X ++ (e1.D₂ ++ e1.B') := by
    rw [eBb, List.append_assoc]
  have eC2' : C = FreeGroup.invRev e2.X ++ (e2.D₂ ++ e2.B') := by rw [eC2, List.append_assoc]
  have sufB : e.B' <:+ B := ⟨_, eB.symm⟩
  have sufBb : e1.B' <:+ FreeGroup.invRev B := ⟨_, eBb.symm⟩
  have bQ'X : Q'.length ≤ e.X.length :=
    cancel_bound eA eB' redAB ⟨P' ++ M', hA'.symm⟩ (hQ'.trans sufBb)
  have bQY : Q.length ≤ e1.X.length := by
    refine cancel_bound eC eBb' redCB ⟨P ++ M, hC.symm⟩ ?_
    rw [FreeGroup.invRev_invRev]
    exact hQ.trans sufB
  have bP''X : P''.length ≤ e.X.length := by
    have h := cancel_bound eA eB' redAB (G := FreeGroup.invRev P'') ?_ ?_
    · rwa [FreeGroup.invRev_length] at h
    · have h3 : P'' <+: FreeGroup.invRev A := hP''.trans ⟨_, (by rw [List.append_assoc] at eAb; exact eAb.symm)⟩
      have h4 := invRev_suffix_of_prefix h3
      rwa [FreeGroup.invRev_invRev] at h4
    · exact invRev_suffix_of_prefix ⟨M'' ++ Q'', by rw [← List.append_assoc]; exact hB''.symm⟩
  have hPA : P <+: A := hP.trans ⟨e.D₁ ++ e.X, by rw [← List.append_assoc]; exact eA.symm⟩
  have hPC : P <+: C := ⟨M ++ Q, by rw [← List.append_assoc]; exact hC.symm⟩
  have hP'A : P' <+: A := ⟨M' ++ Q', by rw [← List.append_assoc]; exact hA'.symm⟩
  have hP'C : P' <+: C :=
    hP'.trans ⟨e1.D₁ ++ e1.X, by rw [← List.append_assoc]; exact eC.symm⟩
  have hsM : seg C P.length (C.length - Q.length) = M :=
    seg_eq hC rfl (by omega)
  have hsM' : seg A P'.length (A.length - Q'.length) = M' :=
    seg_eq hA' rfl (by omega)
  have hsE1 : seg A e.A'.length (A.length - e.X.length) = e.D₁ :=
    seg_eq eA rfl (by omega)
  obtain ⟨t, ht1, ht2, ht3, ht4, ht5, ht6, ht7⟩ := left_fold Qm
    (fun u v hu hv => hQc u v hu hv) A C e.A'.length (A.length - e.X.length)
    P.length P'.length Q.length (by omega) lP (by omega) (by rw [pre_take hPA, pre_take hPC])
    (by rw [hsM]; exact hMf) (by omega) (by rw [pre_take hP'A, pre_take hP'C])
    (fun _ => hQc _ _ (hsM' ▸ hM'f) (seg_sub A le_rfl (by omega)))
    (by rw [hsE1]; exact f1)
    (fun hh => by
      rcases List.eq_nil_or_concat e.A' with h0 | ⟨y, x, hyx⟩
      · rw [h0] at hh
        simp at hh
      · rw [List.concat_eq_append] at hyx
        have ly : e.A'.length = y.length + 1 := by rw [hyx]; simp
        have eA2 : A = y ++ (x :: e.D₁) ++ e.X := by rw [eA, hyx]; simp
        rw [seg_eq eA2 (by omega) (by simp; omega)]
        exact HXAB.1 y x hyx)
  have bt : t ≤ e2.X.length := by
    have h := cancel_bound eAb eC2' redAC (G := FreeGroup.invRev (A.take t))
      (invRev_suffix_of_prefix (List.take_prefix _ _))
      (by rw [ht4]; exact invRev_suffix_of_prefix (List.take_prefix _ _))
    rw [FreeGroup.invRev_length, List.length_take] at h
    omega
  have sQ''C : Q'' <:+ C := hQ''.trans ⟨_, eC2.symm⟩
  have hQB : Q <:+ B := hQ.trans sufB
  have hQC : Q <:+ C := ⟨P ++ M, hC.symm⟩
  have hQ''B : Q'' <:+ B := ⟨P'' ++ M'', hB''.symm⟩
  have hBX : B.length - (B.length - e.X.length) = e.X.length := by omega
  have hsM'' : seg B P''.length (B.length - Q''.length) = M'' := seg_eq hB'' rfl (by omega)
  have hsE2 : seg B e.X.length (B.length - e.B'.length) = e.D₂ :=
    seg_eq eB FreeGroup.invRev_length.symm (by rw [FreeGroup.invRev_length]; omega)
  obtain ⟨s, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := right_fold Qm
    (fun u v hu hv => hQc u v hu hv) B C e.B'.length (B.length - e.X.length)
    Q.length Q''.length t (by omega) (by omega) lQ ht3
    (by rw [suf_drop hQB, suf_drop hQC]) ht6 (by omega)
    (by rw [suf_drop hQ''B, suf_drop sQ''C])
    (fun _ => by rw [hBX]; exact hQc _ _ (hsM'' ▸ hM''f) (seg_sub B bP''X le_rfl))
    (by rw [hBX, hsE2]; exact f2)
    (fun hh => by
      obtain ⟨x, y, hxy⟩ : ∃ x y, e.B' = x :: y := by
        cases h : e.B' with
        | nil => rw [h] at hh; simp at hh
        | cons x y => exact ⟨x, y, rfl⟩
      have eB2 : B = FreeGroup.invRev e.X ++ (e.D₂ ++ [x]) ++ y := by rw [eB, hxy]; simp
      have ly : e.B'.length = y.length + 1 := by rw [hxy]; simp
      rw [hBX, seg_eq eB2 FreeGroup.invRev_length.symm (by simp; omega)]
      exact HXAB.2 x y hxy)
  rw [hBX] at hs5
  have eqA : A = A.take t ++ seg A t (A.length - e.X.length) ++ e.X := by
    have h := split3 A (t := t) (a := A.length - e.X.length) (by omega)
    have hd : A.drop (A.length - e.X.length) = e.X := by
      rw [suf_drop ⟨_, eA.symm⟩]
    rw [hd] at h
    exact h
  have eqB : B = FreeGroup.invRev e.X ++ seg B e.X.length (B.length - s) ++
      B.drop (B.length - s) := by
    have h := split3 B (t := e.X.length) (a := B.length - s) (by omega)
    have hd : B.take e.X.length = FreeGroup.invRev e.X := by
      have h3 := pre_take (L₁ := FreeGroup.invRev e.X) (L₂ := B)
        ⟨e.D₂ ++ e.B', by rw [← List.append_assoc]; exact eB.symm⟩
      rwa [FreeGroup.invRev_length] at h3
    rw [hd] at h
    exact h
  have eqC : C = A.take t ++ seg C t (C.length - s) ++ B.drop (B.length - s) := by
    have h := split3 C (t := t) (a := C.length - s) (by omega)
    rw [ht4, hs4]
    exact h
  have eqAB : A ++ B = A.take t ++ seg A t (A.length - e.X.length) ++ e.X ++
      (FreeGroup.invRev e.X ++ seg B e.X.length (B.length - s) ++ B.drop (B.length - s)) := by
    rw [← eqA, ← eqB]
  refine ⟨⟨A.take t, seg A t (A.length - e.X.length), seg B e.X.length (B.length - s),
    seg C t (C.length - s), B.drop (B.length - s), e.X⟩, ⟨⟨⟨hQF _ ht5, hQF _ hs5, hQF _ hs6, ?_⟩, eqA, eqB, ?_, ?_⟩,
    ?_, ?_, ?_⟩, ht5, hs5, hs6⟩
  ·
    have hN := hAB
    rw [eqAB, eqC] at hN
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk] at hN
    exact tri_rel _ _ _ _ _ _ _ hN
  ·
    show FreeGroup.reduce (A ++ B) = _
    rw [ered, take_seg A (by omega), seg_drop B (by omega)]
    have hta : A.take (A.length - e.X.length) = e.A' ++ e.D₁ := by
      have h := pre_take (⟨e.X, eA.symm⟩ : e.A' ++ e.D₁ <+: A)
      have e3 : (e.A' ++ e.D₁).length = A.length - e.X.length := by simp; omega
      rw [e3] at h
      exact h
    have hdb : B.drop e.X.length = e.D₂ ++ e.B' := by
      have h := suf_drop (⟨FreeGroup.invRev e.X, eB'.symm⟩ : e.D₂ ++ e.B' <:+ B)
      have e3 : B.length - (e.D₂ ++ e.B').length = e.X.length := by simp; omega
      rw [e3] at h
      exact h
    rw [hta, hdb]
  · show D.can (A ++ B) = _
    rw [hCdef]
    exact eqC
  · exact List.prefix_of_prefix_length_le (List.take_prefix t A)
      ⟨e.D₁ ++ e.X, by rw [← List.append_assoc]; exact eA.symm⟩ (by simp; omega)
  · exact List.suffix_of_suffix_length_le (List.drop_suffix _ B) sufB (by simp; omega)
  · intro hd1 hd2
    have l1 := congrArg List.length hd1
    have l2 := congrArg List.length hd2
    simp only at l1 l2
    rw [length_seg A (by omega)] at l1
    rw [length_seg B (by omega)] at l2
    have lt : t = e.A'.length := by omega
    have ls : s = e.B'.length := by omega
    have hPe : P = e.A' := hP.eq_of_length (by have := ht7 lt; omega)
    have hQe : Q = e.B' := hQ.eq_of_length (by have := hs7 ls; omega)
    have hcan := hcons hPe hQe
    rw [ec] at hcan
    have hAA : A.take t = e.A' := by
      rw [lt]
      exact pre_take ⟨e.D₁ ++ e.X, by rw [← List.append_assoc]; exact eA.symm⟩
    have hBB : B.drop (B.length - s) = e.B' := by
      rw [ls]
      exact suf_drop sufB
    rw [hAA, hBB] at eqC
    have h := eqC.symm.trans hcan
    show seg C t (C.length - s) = e.D₃
    exact List.append_cancel_left (List.append_cancel_right h)

noncomputable def selDecQ (Qm : Wd m → Prop) : Wd m → Wd m → Dec10 m := fun A B => by
  classical
  exact if h : ∃ d, Good T D A B d ∧ Qm d.D₁ ∧ Qm d.D₂ then Classical.choose h
    else ⟨[], [], [], [], [], []⟩

noncomputable def withDecQ (Qm : Wd m → Prop) : RankData m := { D with dec := selDecQ T D Qm }

theorem selDecQ_good (Qm : Wd m → Prop) (hQ : ∀ u v, Qm u → v <:+: u → Qm v)
    (hQF : ∀ u, Qm u → Fr T D u)
    (hext : ∀ A, D.can A = D.can (T.can k A)) (h1 : D.Can = D.can '' T.Can k)
    (h2 : D.Can ⊆ T.Can k) (h6 : ∀ A, A ∈ D.Can → D.can A = A)
    (h7 : ∀ A, D.can (FreeGroup.invRev A) = FreeGroup.invRev (D.can A))
    (h8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k + 1) ↔
      D.can A = D.can B)
    (H : Dec719 T D Qm) (hE : SidesQ T D Qm) (HX : ExtraLetterWith T D Qm) {A B : Wd m}
    (hA : A ∈ D.Can) (hB : B ∈ D.Can) :
    Good T D A B (selDecQ T D Qm A B) ∧ Qm (selDecQ T D Qm A B).D₁ ∧
      Qm (selDecQ T D Qm A B).D₂ := by
  have h : ∃ d, Good T D A B d ∧ Qm d.D₁ ∧ Qm d.D₂ := by
    obtain ⟨d, hd, q1, q2, -⟩ := cor_7_20Q T D Qm hQ hQF hext h1 h2 h6 h7 h8 H hE HX hA hB
    exact ⟨d, hd, q1, q2⟩
  unfold selDecQ
  split_ifs
  exact Classical.choose_spec h

end Gen

section Steps

variable {n τ k : ℕ}

abbrev Fr1 (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m) : Wd m → Prop :=
  FreeMod n (setData T D).Rel (τ - 1) (k + 1)

theorem sidesFree_assemble (hn : 1 ≤ n) (hτ : 2 ≤ τ) (T : TowerFull m n τ 0 (k : ℕ∞))
    (hT : T.toTower.RelSpecUpTo k) (D : RankData m) (C : RankStep T D)
    (hS : ∀ A B, A ∈ D.Can → B ∈ D.Can →
      FreeMod n (setData T D).Rel (τ - 1) (k + 1) (D.dec A B).D₁ ∧
        FreeMod n (setData T D).Rel (τ - 1) (k + 1) (D.dec A B).D₂) :
    SidesFree (assemble hn hτ T hT D C) := by
  intro A B hA hB
  have hA' : A ∈ D.Can := by
    have e : (assemble hn hτ T hT D C).Can (k + 1) = D.Can := setData_Can_succ T D
    rw [e] at hA
    exact hA
  have hB' : B ∈ D.Can := by
    have e : (assemble hn hτ T hT D C).Can (k + 1) = D.Can := setData_Can_succ T D
    rw [e] at hB
    exact hB
  have e : (assemble hn hτ T hT D C).dec (k + 1) = D.dec := setData_dec_succ T D
  rw [e]
  exact hS A B hA' hB'

end Steps

section Induction12

variable {n τ : ℕ}

def Inv {k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) : Prop :=
  (k = 0 → DecTriv T) ∧ (k = 1 → SidesFree T)

end Induction12

end S71d

end BurnsideOdd
