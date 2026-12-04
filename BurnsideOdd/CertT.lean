import BurnsideOdd.CertS
import BurnsideOdd.CanRwInv

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace CertM

open GapMid CertP S71c

section Generic

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {A : List α}

theorem mirLab_inv (hC : C.Axioms) (H : C.WordHyp θ A) {a : ℕ}
    (ha : a ∈ (TState.ofWord C θ A).labels) :
    RankR.mirLab C θ (winv C.inv A) (RankR.mirLab C θ A a) = a := by
  obtain ⟨P, u, S, h, hP⟩ := RankR.ofWord_label_occ hC H ha
  rw [← hP]
  exact RankR.mirLab_mirLab hC h

theorem mirLab_mem (hC : C.Axioms) (H : C.WordHyp θ A) (Hw : C.WordHyp θ (winv C.inv A)) {a : ℕ}
    (ha : a ∈ (TState.ofWord C θ A).labels) :
    RankR.mirLab C θ A a ∈ (TState.ofWord C θ (winv C.inv A)).labels := by
  rw [RankR.ofWord_labels_mirror hC H Hw]
  exact List.mem_map_of_mem (List.mem_reverse.mpr ha)

theorem mem_mirLab (hC : C.Axioms) (H : C.WordHyp θ A) (Hw : C.WordHyp θ (winv C.inv A)) {y : ℕ}
    (hy : y ∈ (TState.ofWord C θ (winv C.inv A)).labels) :
    RankR.mirLab C θ (winv C.inv A) y ∈ (TState.ofWord C θ A).labels ∧
      RankR.mirLab C θ A (RankR.mirLab C θ (winv C.inv A) y) = y := by
  rw [RankR.ofWord_labels_mirror hC H Hw] at hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  have hx' := List.mem_reverse.mp hx
  rw [mirLab_inv hC H hx']
  exact ⟨hx', rfl⟩

theorem mirLab_lt (hC : C.Axioms) (H : C.WordHyp θ A) {a b : ℕ}
    (ha : a ∈ (TState.ofWord C θ A).labels) (hb : b ∈ (TState.ofWord C θ A).labels) (hab : a < b) :
    RankR.mirLab C θ A b < RankR.mirLab C θ A a := by
  obtain ⟨P, u, S, h, hP⟩ := RankR.ofWord_label_occ hC H ha
  obtain ⟨P₂, u₂, S₂, h₂, hP₂⟩ := RankR.ofWord_label_occ hC H hb
  rw [← hP, ← hP₂, RankR.mirLab_eq h, RankR.mirLab_eq h₂]
  have l0 := TC.maxOcc_end_lt_of_start_lt (C := C) (h.1.symm.trans h₂.1) h.2.1 h₂.2.1
    (by omega)
  have l1 := congrArg List.length h.1
  have l2 := congrArg List.length h₂.1
  simp only [List.length_append] at l1 l2
  omega

end Generic

section TowerM

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

abbrev LiveAT (X : Wd m) : ℕ → Prop := LiveA (RankR.ctxR T) (5 * τ + 3) X (turnedX T X)

def TransportEA (X : Wd m) (E : ℕ ≃ ℕ) : Prop :=
  0 < (turnedX T X).length →
    ∀ (kind : Bool) (seq σ : List ℕ),
      (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Cand (RankR.ctxR T) (RankR.thr n τ) RankR.mSeq
        kind seq σ →
      seq[0]? = some ((turnedX T X).getD 0 0) →
      (2 < seq.length ∨ LiveAT T X (pt seq 1)) →
      ∃ (kind' : Bool) (seq' σ' : List ℕ),
        (RankR.ctxR T).WordHyp (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) ∧
        (TState.ofWord (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)).Cand
          (RankR.ctxR T) (RankR.thr n τ) RankR.mSeq kind' seq' σ' ∧
        ((seq.map E <+: seq' ∧ ∀ a ∈ seq, LiveAT T X a) ∨
          (seq.dropLast.map E <+: seq' ∧ (∀ a ∈ seq.dropLast, LiveAT T X a) ∧ 3 ≤ seq.length ∧
            ¬ LiveAT T X (pt seq (seq.length - 1))))

theorem transportEA_of (hτ : 4 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ))) {E : ℕ ≃ ℕ}
    (H : Corr0 (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (RankR.canRw T (RankR.tieCR T) X) E
      (LiveAT T X)) : TransportEA T X E := by
  intro ht kind seq σ hc h0 hgood
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) hn (RankR.tieCR T) hX
  have HX := HR.self
  obtain ⟨-, hlo, hhi⟩ := RankR.thr_ok (n := n) (τ := τ) hτ (by omega)
  have hlo' : ∀ p, 2 * (5 * τ + 3) + 4 * ((RankR.ctxR T).S + (RankR.ctxR T).τ + 1) ≤
      RankR.thr n τ (RankR.mSeq p) := by rw [RankR.ctxR_S, RankR.ctxR_τ]; exact hlo
  have hhi' : ∀ p, RankR.thr n τ (RankR.mSeq p) + 2 * (2 * (RankR.ctxR T).S) +
      4 * ((RankR.ctxR T).S + (RankR.ctxR T).τ + 1) + 2 * (5 * τ + 3) ≤ 2 * (RankR.ctxR T).n := by
    rw [RankR.ctxR_S, RankR.ctxR_τ, RankR.ctxR_n]; exact hhi
  have hY := HX.sysAx hC
  have hcfg := SideSys.canCfg_cfg hY (RankR.thr n τ) RankR.mSeq (RankR.tieCR T X)
  have hlen : 2 ≤ seq.length := hc.common.two
  have hlivep : ∀ p a, seq[p]? = some a → p + 1 < seq.length → LiveAT T X a := by
    intro p a hp hpl
    by_cases haσ : a ∈ turnedX T X
    · exact liveA_turned hC HX hlo' hhi' (bigCompl_of_scan T hX) haσ
    · rcases Nat.eq_zero_or_pos p with e | e
      · subst e
        rw [h0] at hp
        cases hp
        exact absurd (getD_mem ht) haσ
      · exact liveA_inner hC HX hcfg.2 hlo' hhi' hc e hpl hp haσ
  have hlastm : pt seq (seq.length - 1) ∈ seq := pt_mem (by omega)
  by_cases hl : LiveAT T X (pt seq (seq.length - 1))
  · have hlive : ∀ a ∈ seq, LiveAT T X a := by
      intro a ha
      obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp ha
      have hpl : p < seq.length := (List.getElem?_eq_some_iff.mp hp).1
      by_cases hpe : p + 1 < seq.length
      · exact hlivep p a hp hpe
      · have : p = seq.length - 1 := by omega
        subst this
        have : pt seq (seq.length - 1) = a := by simp [pt, hp]
        rw [← this]
        exact hl
    obtain ⟨kind', seq', γ, hγ, hpre⟩ := cand_transport_new0 hC HX HR.canR hcfg.1 hcfg.2 H hc hlive
    exact ⟨kind', seq', γ, HR.canR, hγ, Or.inl ⟨hpre, hlive⟩⟩
  · have h3 : 2 < seq.length := by
      rcases hgood with h | h
      · exact h
      · by_contra hle
        have e : seq.length - 1 = 1 := by omega
        rw [e] at hl
        exact hl h
    have hsplit : seq = seq.dropLast ++ [pt seq (seq.length - 1)] := by
      have hne : seq ≠ [] := by
        intro e
        rw [e] at hlen
        simp at hlen
      have e1 := List.dropLast_append_getLast hne
      have e2 : seq.getLast hne = pt seq (seq.length - 1) := by
        rw [List.getLast_eq_getElem]
        simp only [pt]
        rw [List.getElem?_eq_getElem (by omega)]
        rfl
      rw [← e2]
      exact e1.symm
    have hdl : seq.dropLast.length = seq.length - 1 := List.length_dropLast
    have key : ∀ i, i < seq.dropLast.length → seq.dropLast[i]? = seq[i]? := by
      intro i hi
      have h' : (seq.dropLast ++ [pt seq (seq.length - 1)])[i]? = seq.dropLast[i]? :=
        List.getElem?_append_left hi
      rw [← hsplit] at h'
      exact h'.symm
    have hlive : ∀ a ∈ seq.dropLast, LiveAT T X a := by
      intro a ha
      obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp ha
      have hpl : p < seq.dropLast.length := (List.getElem?_eq_some_iff.mp hp).1
      rw [key p hpl] at hp
      exact hlivep p a hp (by omega)
    have hcσ : pt seq (seq.length - 1) ∉ turnedX T X :=
      fun h => hl (liveA_turned hC HX hlo' hhi' (bigCompl_of_scan T hX) h)
    have hc' := hc
    rw [hsplit] at hc'
    obtain ⟨kind', seq', γ, hγ, hpre⟩ :=
      certE_last_dead_new0 hC HX HR.canR hcfg.1 hcfg.2 H hc' (by omega) hcσ
        (short_of_not_liveA hC HX hcfg.2 hlo' hhi' (hc.common.consecutive.subset hlastm) hcσ hl)
        hl hlive
    exact ⟨kind', seq', γ, HR.canR, hγ, Or.inr ⟨hpre, hlive, h3, hl⟩⟩

theorem side_mirror (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {A : Wd m}
    (H : (RankR.ctxR T).WordHyp (5 * τ + 3) A) {γ : List ℕ}
    (hγ : ∀ c ∈ γ, c ∈ (TState.ofWord (RankR.ctxR T) (5 * τ + 3) A).labels) {a : ℕ}
    (ha : a ∈ (TState.ofWord (RankR.ctxR T) (5 * τ + 3) A).labels) (z' : Wd m) (B : ℕ) :
    (TState.ofWord (RankR.ctxR T) (5 * τ + 3) (winv (RankR.ctxR T).inv A)).Side (RankR.ctxR T)
        (γ.map (RankR.mirLab (RankR.ctxR T) (5 * τ + 3) A))
        (RankR.mirLab (RankR.ctxR T) (5 * τ + 3) A a) z' B ↔
      ∃ z, (TState.ofWord (RankR.ctxR T) (5 * τ + 3) A).Side (RankR.ctxR T) γ a z B ∧
        z' = winv (RankR.ctxR T).inv z := by
  have K := RankR.ctxR_std T (by omega) (by omega)
  have hC := K.ax
  have Hw := L510.wordHyp_winv hC (RankR.ctxR_can_winv T) H
  have hinj : ∀ a ∈ (TState.ofWord (RankR.ctxR T) (5 * τ + 3) A).labels,
      ∀ b ∈ (TState.ofWord (RankR.ctxR T) (5 * τ + 3) A).labels,
      RankR.mirLab (RankR.ctxR T) (5 * τ + 3) A a = RankR.mirLab (RankR.ctxR T) (5 * τ + 3) A b →
        a = b := by
    intro a ha b hb e
    rw [← mirLab_inv hC H ha, ← mirLab_inv hC H hb, e]
  exact RankR.msim_side K (RankR.ctxR_can_winv T) (RankR.ctxR_tri_winv T)
    (TState.ofWord_invG hC H) (TState.ofWord_nodup hC H) (TState.ofWord_invG hC Hw)
    (TState.ofWord_nodup hC Hw) hinj (RankR.ofWord_msim hC H Hw) hγ ha z' B

theorem turned_mirror (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {X : Wd m}
    (HX : (RankR.ctxR T).WordHyp (5 * τ + 3) X) {x : ℕ} (hx : x ∈ labsX T X) :
    x ∈ turnedX T X ↔
      RankR.mirLab (RankR.ctxR T) (5 * τ + 3) X x ∈ turnedX T (winv (RankR.ctxR T).inv X) := by
  have hC := (RankR.hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨P, u, S, h, hP⟩ := RankR.ofWord_label_occ hC HX hx
  rw [← hP, RankR.mirLab_eq h]
  exact turned_winv T hτ hn HX h

theorem liveA_winv (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {X : Wd m}
    (HX : (RankR.ctxR T).WordHyp (5 * τ + 3) X) {x : ℕ} (hx : x ∈ labsX T X) :
    LiveAT T (winv (RankR.ctxR T).inv X) (RankR.mirLab (RankR.ctxR T) (5 * τ + 3) X x) ↔
      LiveAT T X x := by
  have hC := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HXi := L510.wordHyp_winv hC (RankR.ctxR_can_winv T) HX
  have hww : winv (RankR.ctxR T).inv (winv (RankR.ctxR T).inv X) = X := winv_winv hC.inv_inv X
  have hσX : ∀ c ∈ turnedX T X, c ∈ labsX T X := fun c hc => turned_mem_labels T hc
  constructor
  · intro h
    refine ⟨hx, fun δ hδ hδσ z b hz => ?_⟩
    have hδl : ∀ c ∈ δ, c ∈ labsX T X := fun c hc => hσX c (hδσ c hc)
    have h2 := (side_mirror T hτ hn HX hδl hx (winv (RankR.ctxR T).inv z) b).mpr ⟨z, hz, rfl⟩
    have hnd : (δ.map (RankR.mirLab (RankR.ctxR T) (5 * τ + 3) X)).Nodup :=
      hδ.map_on (fun a ha c hc e => by
        rw [← mirLab_inv hC HX (hδl a ha), ← mirLab_inv hC HX (hδl c hc), e])
    have hsub : ∀ c ∈ δ.map (RankR.mirLab (RankR.ctxR T) (5 * τ + 3) X),
        c ∈ turnedX T (winv (RankR.ctxR T).inv X) := by
      intro c hc
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact (turned_mirror T hτ hn HX (hδl c' hc')).mp (hδσ c' hc')
    have := h.2 _ hnd hsub _ b h2
    rwa [winv_length] at this
  · intro h
    refine ⟨mirLab_mem hC HX HXi hx, fun δ' hδ' hδ'σ z' b hz' => ?_⟩
    have hδ'l : ∀ c ∈ δ', c ∈ labsX T (winv (RankR.ctxR T).inv X) :=
      fun c hc => turned_mem_labels T (hδ'σ c hc)
    set δ := δ'.map (RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (winv (RankR.ctxR T).inv X)) with hδdef
    have hmap : δ.map (RankR.mirLab (RankR.ctxR T) (5 * τ + 3) X) = δ' := by
      rw [hδdef, List.map_map]
      conv_rhs => rw [← List.map_id δ']
      exact List.map_congr_left (fun y hy => (mem_mirLab hC HX HXi (hδ'l y hy)).2)
    have hδl : ∀ c ∈ δ, c ∈ labsX T X := by
      intro c hc
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
      exact (mem_mirLab hC HX HXi (hδ'l y hy)).1
    have hδσ : ∀ c ∈ δ, c ∈ turnedX T X := by
      intro c hc
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
      have hm := mem_mirLab hC HX HXi (hδ'l y hy)
      apply (turned_mirror T hτ hn HX hm.1).mpr
      rw [hm.2]
      exact hδ'σ y hy
    have hδnd : δ.Nodup :=
      hδ'.map_on (fun a ha c hc e => by
        rw [← (mem_mirLab hC HX HXi (hδ'l a ha)).2, ← (mem_mirLab hC HX HXi (hδ'l c hc)).2, e])
    rw [← hmap] at hz'
    obtain ⟨z, hz, rfl⟩ := (side_mirror T hτ hn HX hδl hx z' b).mp hz'
    rw [winv_length]
    exact h.2 δ hδnd hδσ z b hz

theorem corr0_mirror (hτ : 5 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    (hCi : RankR.canRw T (RankR.tieCR T) (winv (RankR.ctxR T).inv X) =
      winv (RankR.ctxR T).inv (RankR.canRw T (RankR.tieCR T) X))
    {E : ℕ ≃ ℕ}
    (H : Corr (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (RankR.canRw T (RankR.tieCR T) X) E
      (LiveT T X)) :
    ∃ Em : ℕ ≃ ℕ,
      Corr0 (RankR.ctxR T) (5 * τ + 3) (winv (RankR.ctxR T).inv X)
        (turnedX T (winv (RankR.ctxR T).inv X))
        (RankR.canRw T (RankR.tieCR T) (winv (RankR.ctxR T).inv X)) Em
        (LiveAT T (winv (RankR.ctxR T).inv X)) ∧
      ∀ x, LiveAT T X x → Em (RankR.mirLab (RankR.ctxR T) (5 * τ + 3) X x) =
        RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (E x) := by
  classical
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) hn (RankR.tieCR T) hX
  have HX := HR.self
  have HC : (RankR.ctxR T).WordHyp (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) := HR.canR
  have HXi := L510.wordHyp_winv hC (RankR.ctxR_can_winv T) HX
  have HCw := L510.wordHyp_winv hC (RankR.ctxR_can_winv T) HC
  have hσnd : (turnedX T X).Nodup := (SideSys.canCfg_cfg (HX.sysAx hC) _ _ _).1
  have hσ'nd : (turnedX T (winv (RankR.ctxR T).inv X)).Nodup :=
    (SideSys.canCfg_cfg (HXi.sysAx hC) _ _ _).1
  have hlive : ∀ x, LiveAT T X x → LiveT T X x := fun x h => h.live hσnd _
  let f := RankR.mirLab (RankR.ctxR T) (5 * τ + 3) X
  let f' := RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (winv (RankR.ctxR T).inv X)
  let g := RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
  have hback : ∀ y, LiveAT T (winv (RankR.ctxR T).inv X) y →
      f' y ∈ labsX T X ∧ f (f' y) = y ∧ LiveAT T X (f' y) := by
    intro y hy
    obtain ⟨h1, h2⟩ := mem_mirLab hC HX HXi hy.1
    refine ⟨h1, h2, (liveA_winv T hτ (by omega) HX h1).mp ?_⟩
    rw [h2]
    exact hy
  let D := (labsX T (winv (RankR.ctxR T).inv X)).filter
    (fun y => decide (LiveAT T (winv (RankR.ctxR T).inv X) y))
  let F : ℕ → ℕ := fun y => g (E (f' y))
  have hmemD : ∀ y, y ∈ D ↔ LiveAT T (winv (RankR.ctxR T).inv X) y := by
    intro y
    simp only [D, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hginj : ∀ a ∈ (TState.ofWord (RankR.ctxR T) (5 * τ + 3)
      (RankR.canRw T (RankR.tieCR T) X)).labels, ∀ b ∈ (TState.ofWord (RankR.ctxR T) (5 * τ + 3)
      (RankR.canRw T (RankR.tieCR T) X)).labels, g a = g b → a = b := by
    intro a ha b hb e
    rw [← mirLab_inv hC HC ha, ← mirLab_inv hC HC hb]
    exact congrArg _ e
  have hinjF : ∀ a ∈ D, ∀ b ∈ D, F a = F b → a = b := by
    intro a ha b hb e
    obtain ⟨-, ea, la⟩ := hback a ((hmemD a).mp ha)
    obtain ⟨-, eb, lb⟩ := hback b ((hmemD b).mp hb)
    have e1 := hginj _ (H.mem _ (hlive _ la)).2 _ (H.mem _ (hlive _ lb)).2 e
    have e2 := E.injective e1
    rw [← ea, ← eb, e2]
  obtain ⟨Em, hEm⟩ := exists_equiv_extend F D hinjF
  have hclosed : ∀ x, LiveAT T X x → Em (f x) = g (E x) := by
    intro x hx
    have hfx : LiveAT T (winv (RankR.ctxR T).inv X) (f x) := (liveA_winv T hτ (by omega) HX hx.1).mpr hx
    rw [hEm _ ((hmemD _).mpr hfx)]
    show g (E (f' (f x))) = g (E x)
    rw [show f' (f x) = x from mirLab_inv hC HX hx.1]
  refine ⟨Em, ?_, hclosed⟩
  rw [hCi]
  refine ⟨?_, ?_, ?_⟩
  ·
    intro y hy
    obtain ⟨-, e, l⟩ := hback y hy
    refine ⟨hy.1, ?_⟩
    rw [← e, hclosed _ l]
    exact mirLab_mem hC HC HCw (H.mem _ (hlive _ l)).2
  ·
    intro y₁ y₂ h₁ h₂ hlt
    obtain ⟨m₁, e₁, l₁⟩ := hback y₁ h₁
    obtain ⟨m₂, e₂, l₂⟩ := hback y₂ h₂
    have hx : f' y₂ < f' y₁ := by
      rcases Nat.lt_trichotomy (f' y₁) (f' y₂) with h | h | h
      · have := mirLab_lt hC HX m₁ m₂ h
        change f (f' y₂) < f (f' y₁) at this
        rw [e₁, e₂] at this
        omega
      · have : y₁ = y₂ := by rw [← e₁, ← e₂, h]
        omega
      · exact h
    have hE := H.mono _ _ (hlive _ l₂) (hlive _ l₁) hx
    have hg := mirLab_lt hC HC (H.mem _ (hlive _ l₂)).2 (H.mem _ (hlive _ l₁)).2 hE
    rw [← e₁, ← e₂, hclosed _ l₁, hclosed _ l₂]
    exact hg
  ·
    intro γ' hγ' hγ'L a' ha' z b
    obtain ⟨γ, hγdef⟩ : ∃ γ : List ℕ, γ = γ'.map f' := ⟨_, rfl⟩
    have hγmap : γ.map f = γ' := by
      rw [hγdef, List.map_map]
      conv_rhs => rw [← List.map_id γ']
      exact List.map_congr_left (fun y hy => (hback y (hγ'L y hy)).2.1)
    have hγL : ∀ x ∈ γ, LiveAT T X x := by
      intro x hx
      rw [hγdef] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact (hback y (hγ'L y hy)).2.2
    have hγnd : γ.Nodup := by
      rw [hγdef]
      exact hγ'.map_on (fun a ha c hc e => by
        rw [← (hback a (hγ'L a ha)).2.1, ← (hback c (hγ'L c hc)).2.1]
        exact congrArg f e)
    obtain ⟨-, ha'e, haL⟩ := hback a' ha'
    have hEmap : γ'.map Em = (γ.map E).map g := by
      rw [← hγmap, List.map_map, List.map_map]
      exact List.map_congr_left (fun x hx => hclosed x (hγL x hx))
    have hEa : Em a' = g (E (f' a')) := by
      rw [← hclosed _ haL, ha'e]
    rw [hEmap, hEa]
    have hγE : ∀ c ∈ γ.map E, c ∈ (TState.ofWord (RankR.ctxR T) (5 * τ + 3)
        (RankR.canRw T (RankR.tieCR T) X)).labels := by
      intro c hc
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      exact (H.mem x (hlive x (hγL x hx))).2
    rw [side_mirror T hτ (by omega) HC hγE (H.mem _ (hlive _ haL)).2 z b]
    have hσl : ∀ c ∈ turnedX T X, c ∈ labsX T X := fun c hc => turned_mem_labels T hc
    have hsl : ∀ c ∈ sdiff (turnedX T X) γ, c ∈ labsX T X := by
      intro c hc
      rcases mem_sdiff.mp hc with h | h
      · exact hσl c h.1
      · exact (hγL c h.1).1
    have key : ∀ x ∈ labsX T X, (f x ∈ sdiff (turnedX T (winv (RankR.ctxR T).inv X)) γ' ↔
        x ∈ sdiff (turnedX T X) γ) := by
      intro x hx
      have t1 := turned_mirror T hτ (by omega) HX hx
      have t2 : f x ∈ γ' ↔ x ∈ γ := by
        constructor
        · intro h
          rw [hγdef]
          exact List.mem_map.mpr ⟨f x, h, mirLab_inv hC HX hx⟩
        · intro h
          rw [hγdef] at h
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
          rw [(hback y (hγ'L y hy)).2.1]
          exact hy
      rw [mem_sdiff, mem_sdiff, ← t1, t2]
    have hperm : (sdiff (turnedX T (winv (RankR.ctxR T).inv X)) γ').Perm
        ((sdiff (turnedX T X) γ).map f) := by
      have hnd2 : ((sdiff (turnedX T X) γ).map f).Nodup :=
        (sdiff_nodup hσnd hγnd).map_on (fun a ha c hc e => by
          rw [← mirLab_inv hC HX (hsl a ha), ← mirLab_inv hC HX (hsl c hc)]
          exact congrArg _ e)
      refine (List.perm_ext_iff_of_nodup (sdiff_nodup hσ'nd hγ') hnd2).mpr (fun y => ?_)
      constructor
      · intro hy
        have hyl : y ∈ labsX T (winv (RankR.ctxR T).inv X) := by
          rcases mem_sdiff.mp hy with h | h
          · exact turned_mem_labels T h.1
          · exact (hγ'L y h.1).1
        obtain ⟨m1, e1⟩ := mem_mirLab hC HX HXi hyl
        refine List.mem_map.mpr ⟨f' y, (key _ m1).mp ?_, e1⟩
        rw [show f (f' y) = y from e1]
        exact hy
      · intro hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact (key x (hsl x hx)).mpr hx
    rw [TState.side_perm hC HXi.S_pos HXi.S_le HXi.τ_le (TState.ofWord_invG hC HXi) hperm
      (sdiff_nodup hσ'nd hγ')]
    have ha'f : a' = f (f' a') := ha'e.symm
    conv_lhs => rw [ha'f]
    rw [side_mirror T hτ (by omega) HX hsl (hback a' ha').1 z b]
    exact exists_congr (fun z0 => and_congr_left (fun _ =>
      H.side γ hγnd (fun x hx => hlive x (hγL x hx)) _ (hlive _ haL) z0 b))

theorem transportE_mirror (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) (hT : T.toTower.RelSpecUpTo k)
    (hodd : n % 2 = 1) :
    ∀ X : Wd m, X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) →
      ∃ (q₀ : ℕ) (Bk : ℕ → CanAlt.Blk (Fin m × Bool)) (E : ℕ ≃ ℕ),
        AltDecFull T X q₀ Bk ∧ AltStage' T X q₀ Bk ∧ AltProlong' T X q₀ Bk ∧
        CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
          (RankR.canRw T (RankR.tieCR T) X) E (LiveT T X) ∧
        Corr (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (RankR.canRw T (RankR.tieCR T) X) E
          (LiveT T X) ∧
        PosTE' T X q₀ Bk E ∧ TransportE T X E ∧ TransportEA T X E ∧
        RankR.canRw T (RankR.tieCR T) (winv (RankR.ctxR T).inv X) =
          winv (RankR.ctxR T).inv (RankR.canRw T (RankR.tieCR T) X) ∧
        (∀ x ∈ labsX T X, LiveAT T (winv (RankR.ctxR T).inv X)
          (RankR.mirLab (RankR.ctxR T) (5 * τ + 3) X x) ↔ LiveAT T X x) ∧
        ∃ Em : ℕ ≃ ℕ,
          Corr0 (RankR.ctxR T) (5 * τ + 3) (winv (RankR.ctxR T).inv X)
            (turnedX T (winv (RankR.ctxR T).inv X))
            (RankR.canRw T (RankR.tieCR T) (winv (RankR.ctxR T).inv X)) Em
            (LiveAT T (winv (RankR.ctxR T).inv X)) ∧
          (∀ x, LiveAT T X x → Em (RankR.mirLab (RankR.ctxR T) (5 * τ + 3) X x) =
            RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (E x)) ∧
          TransportEA T (winv (RankR.ctxR T).inv X) Em := by
  intro X hX
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have hσnd : (turnedX T X).Nodup := (SideSys.canCfg_cfg (HX.sysAx hC) _ _ _).1
  obtain ⟨q₀, Bk, E, hA, hS, hPr, HT, H, hP, htr⟩ := transportE_final T hτ hn X hX
  obtain ⟨hXi, hCi⟩ := canRwWinv_holds T hT hodd hτ hn
    (κ := (n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) (by push_cast; linarith) X hX
  obtain ⟨Em, H', hcl⟩ := corr0_mirror T hτ (by omega) hX hCi H
  refine ⟨q₀, Bk, E, hA, hS, hPr, HT, H, hP, htr,
    transportEA_of T (by omega) (by omega) hX (H.toCorr0.restrict (fun x h => h.live hσnd _)),
    hCi, fun x hx => liveA_winv T hτ (by omega) HX hx, Em, H', hcl,
    transportEA_of T (by omega) (by omega) hXi H'⟩

end TowerM

end CertM

end BurnsideOdd
