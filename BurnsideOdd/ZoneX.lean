import BurnsideOdd.ZoneV

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510 TurnProp

section Gen

variable {α : Type*} {C : RankCtx α}

theorem liveA_of_final_gen (hC : C.Axioms) {θ : ℕ} {X : List α} (HX : C.WordHyp θ X)
    {σ : List ℕ} (hσ : σ.Nodup) (hσX : ∀ c ∈ σ, c ∈ (TState.ofWord C θ X).labels) {x : ℕ}
    (hxl : x ∈ (TState.ofWord C θ X).labels) (hxσ : x ∉ σ)
    (hfin : ∀ (z : List α) (b : ℕ), (TState.ofWord C θ X).Side C σ x z b → θ * b ≤ z.length)
    (hnb : ¬ ((∃ p ∈ σ, succOf p (TState.ofWord C θ X).labels = some x) ∧
      (∃ q ∈ σ, succOf x (TState.ofWord C θ X).labels = some q))) :
    CertM.LiveA C θ X σ x := by
  have hY := HX.sysAx hC
  have hnil : ∀ (z : List α) (b : ℕ), (TState.ofWord C θ X).Side C [] x z b → θ * b ≤ z.length :=
    fun z b h => CertM.side_nil_long hC HX h
  refine ⟨hxl, fun δ hδ hδσ z b hz => ?_⟩
  have cmp : ∀ γ : List ℕ, γ.Nodup → (∀ m ∈ γ, m ∈ (TState.ofWord C θ X).labels) → x ∉ γ →
      ((∃ m ∈ δ, succOf m (TState.ofWord C θ X).labels = some x) ↔
        (∃ m ∈ γ, succOf m (TState.ofWord C θ X).labels = some x)) →
      ((∃ m ∈ δ, succOf x (TState.ofWord C θ X).labels = some m) ↔
        (∃ m ∈ γ, succOf x (TState.ofWord C θ X).labels = some m)) →
      (∀ (z' : List α) (b' : ℕ), (TState.ofWord C θ X).Side C γ x z' b' → θ * b' ≤ z'.length) →
      θ * b ≤ z.length := by
    intro γ hγ hγX hxγ hP hQ hlong
    obtain ⟨z', b', hz'⟩ := hY.exists_side hxl hγ
    obtain ⟨e1, e2⟩ := hY.congr hxl hδ hγ (fun m hm => hσX m (hδσ m hm)) hγX
      ⟨fun h => absurd (hδσ x h) hxσ, fun h => absurd h hxγ⟩ hP hQ hz hz'
    have := hlong z' b' hz'
    rw [e1, e2]; exact this
  by_cases hP : ∃ m ∈ δ, succOf m (TState.ofWord C θ X).labels = some x
  · have hPσ : ∃ m ∈ σ, succOf m (TState.ofWord C θ X).labels = some x := by
      obtain ⟨m, hm, e⟩ := hP; exact ⟨m, hδσ m hm, e⟩
    have hQσ : ¬ ∃ q ∈ σ, succOf x (TState.ofWord C θ X).labels = some q := fun h => hnb ⟨hPσ, h⟩
    exact cmp σ hσ hσX hxσ ⟨fun _ => hPσ, fun _ => hP⟩
      ⟨fun ⟨q, hq, e⟩ => absurd ⟨q, hδσ q hq, e⟩ hQσ, fun h => absurd h hQσ⟩ hfin
  · by_cases hQ : ∃ m ∈ δ, succOf x (TState.ofWord C θ X).labels = some m
    · have hQσ : ∃ m ∈ σ, succOf x (TState.ofWord C θ X).labels = some m := by
        obtain ⟨m, hm, e⟩ := hQ; exact ⟨m, hδσ m hm, e⟩
      have hPσ : ¬ ∃ p ∈ σ, succOf p (TState.ofWord C θ X).labels = some x :=
        fun h => hnb ⟨h, hQσ⟩
      exact cmp σ hσ hσX hxσ ⟨fun h => absurd h hP, fun h => absurd h hPσ⟩
        ⟨fun _ => hQσ, fun _ => hQ⟩ hfin
    · exact cmp [] List.nodup_nil (by simp) (by simp)
        ⟨fun h => absurd h hP, fun ⟨m, hm, _⟩ => absurd hm (by simp)⟩
        ⟨fun h => absurd h hQ, fun ⟨m, hm, _⟩ => absurd hm (by simp)⟩ hnil

end Gen

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem liveT_of_final_nb (hτ : 4 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ))) {z : ℕ}
    (hzl : z ∈ (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).labels)
    (hz : z ∉ turnedX T X) {w : Wd m} {B : ℕ}
    (hw : (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Side (RankR.ctxR T) (turnedX T X) z w B)
    (hbig : (5 * τ + 3) * B ≤ w.length)
    (hnb : ¬ ((∃ p ∈ turnedX T X,
        succOf p (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).labels = some z) ∧
      (∃ q ∈ turnedX T X,
        succOf z (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).labels = some q))) :
    CertM.LiveT T X z := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) hn (RankR.tieCR T) hX
  have HX := HR.self
  have hY := HX.sysAx hC
  have hσs : (turnedX T X).Pairwise (· < ·) := S71c.canCfgW_sorted hC HX _ _ _
  have hσnd : (turnedX T X).Nodup := hσs.imp (fun h => ne_of_lt h)
  have hlab' : ∀ c ∈ turnedX T X, c ∈ (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).labels :=
    fun c hc => mem_labels_of_canCfg hc
  have hfin : ∀ (z' : Wd m) (b : ℕ), (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Side
      (RankR.ctxR T) (turnedX T X) z z' b → (5 * τ + 3) * b ≤ z'.length := by
    intro z' b hz'
    obtain ⟨e1, e2⟩ := hY.congr hzl hσnd hσnd hlab' hlab' Iff.rfl Iff.rfl Iff.rfl hw hz'
    rw [← e1, ← e2]; exact hbig
  exact (liveA_of_final_gen hC HX hσnd hlab' hzl hz hfin hnb).live hσnd _

theorem nb_not_both (hτ : 4 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ))) {j : ℕ}
    (hj1 : j + 1 < (turnedX T X).length) {z : ℕ}
    (h1 : (turnedX T X).getD j 0 < z) (h2 : z < (turnedX T X).getD (j + 1) 0)
    (hor : (∃ z' ∈ (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).labels,
        z < z' ∧ z' < (turnedX T X).getD (j + 1) 0) ∨
      (∃ z' ∈ (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).labels,
        (turnedX T X).getD j 0 < z' ∧ z' < z)) :
    ¬ ((∃ p ∈ turnedX T X,
        succOf p (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).labels = some z) ∧
      (∃ q ∈ turnedX T X,
        succOf z (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).labels = some q)) := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) hn (RankR.tieCR T) hX
  have HX := HR.self
  have hσs : (turnedX T X).Pairwise (· < ·) := S71c.canCfgW_sorted hC HX _ _ _
  have hsort := TState.ofWord_sorted hC HX
  have hj : j < (turnedX T X).length := by omega
  have split : ∀ q ∈ turnedX T X, q ≤ (turnedX T X).getD j 0 ∨
      (turnedX T X).getD (j + 1) 0 ≤ q := by
    intro q hq
    obtain ⟨i, hi, e⟩ := CertP.mem_getD hq
    rcases Nat.lt_or_ge j i with h | h
    · right
      rcases Nat.eq_or_lt_of_le (show j + 1 ≤ i by omega) with h' | h'
      · rw [← e, h']
      · rw [← e]; exact (CertP.getD_lt_getD hσs h' hi).le
    · left
      rcases Nat.eq_or_lt_of_le h with h' | h'
      · rw [← e, h']
      · rw [← e]; exact (CertP.getD_lt_getD hσs h' hj).le
  rintro ⟨⟨p, hp, ep⟩, ⟨q, hq, eq⟩⟩
  rcases hor with ⟨z', hz', a1, a2⟩ | ⟨z', hz', a1, a2⟩
  · obtain ⟨hzq, hmin⟩ := CertM.succOf_lt_le _ hsort eq
    have := hmin z' hz' a1
    rcases split q hq with h | h <;> omega
  · obtain ⟨hpz, hmin⟩ := CertM.succOf_lt_le _ hsort ep
    rcases split p hp with h | h
    · have := hmin z' hz' (by omega)
      omega
    · omega

set_option maxHeartbeats 1000000 in
theorem between_img3 (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {X : Wd m}
    (hXd : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {j : ℕ} (hj1 : j + 1 < (turnedX T X).length) {u : Wd m}
    (hT1 : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
      (E ((turnedX T X).getD j 0)) u)
    (hT2 : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
      (E ((turnedX T X).getD (j + 1) 0)) u)
    (hall : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
      E ((turnedX T X).getD j 0) < c → c < E ((turnedX T X).getD (j + 1) 0) → w = u)
    {N : ℕ} {wN : Wd m}
    (hN : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) N wN)
    (hN1 : E ((turnedX T X).getD j 0) < N) (hN2 : N < E ((turnedX T X).getD (j + 1) 0))
    {N' : ℕ} {wN' : Wd m}
    (hN' : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) N' wN')
    (hN'1 : E ((turnedX T X).getD j 0) < N') (hN'2 : N' < E ((turnedX T X).getD (j + 1) 0))
    (hNN : N ≠ N') :
    ∃ x, CertM.LiveT T X x ∧ E x = N := by
  classical
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) :=
    scan_mono (by push_cast; linarith) hXd
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have HCw : (RankR.ctxR T).WordHyp (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) := HR.canR
  have hSτ : (RankR.ctxR T).S = τ := RankR.ctxR_S T
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hσs : (turnedX T X).Pairwise (· < ·) := S71c.canCfgW_sorted hC HX _ _ _
  have hj : j < (turnedX T X).length := by omega
  have hθ1 : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3 := by rw [hττ]; omega
  obtain ⟨P, x, k, y, S, b, h0⟩ := CorrT.occ_turned T hC HX hj
  obtain ⟨a, B1, -, -, hcut1, hpos1, hf1⟩ := CorrT.blk_data T hC HX hX hA hj
  obtain ⟨hba, hend0⟩ := hf1 P x k y S b h0
  obtain ⟨w1, c1, ho1, hle1, hcov1, hc1, hfc1, hcl1⟩ :=
    CorrT.img_turn T (by omega) (by omega) hX hA hS HT hj h0
  have ew1 : w1 = u := OccAt.unique ho1 hT1
  subst ew1
  obtain ⟨P', x', k', y', S', b', h0'⟩ := CorrT.occ_turned T hC HX hj1
  obtain ⟨a2, B2, hvb2, -, -, -, hf2⟩ := CorrT.blk_data T hC HX hX hA hj1
  obtain ⟨hba2, -⟩ := hf2 P' x' k' y' S' b' h0'
  obtain ⟨w2, c2, ho2, hle2, hcov2, hc2, hfc2, hcl2⟩ :=
    CorrT.img_turn T (by omega) (by omega) hX hA hS HT hj1 h0'
  have ew2 : w2 = w1 := OccAt.unique ho2 hT2
  subst ew2
  have hc1p := (hC.root_primitive c1 hc1).length_pos
  simp only [CertP.remPos] at hle1 hcov1 hle2 hcov2
  have hu1 : (τ + 1) * c1.length ≤ w2.length := by rw [hcl1]; omega
  have ec2 : c2.length = c1.length :=
    hC.root_length_eq hc1 hc2 hfc1 hfc2 (by rw [hττ]; exact hu1)
  have hbb' : b'.length = c1.length := by rw [← hcl2, ec2]
  obtain ⟨a0, ha0, hfa0, hθa0⟩ := ho1.root
  have ea0 : a0.length = c1.length := hC.root_length_eq hc1 ha0 hfc1 hfa0 (by rw [hττ]; exact hu1)
  rw [ea0] at hθa0
  have hend1 := ho1.end_le
  have hend2 := ho2.end_le
  have hQ2 := GapMid.altLen_succ X q₀ Bk j hpos1
  obtain ⟨hℓ1, hpq1, hqX1⟩ := hpos1
  have hKl : (((Bk j).D ++ (Bk j).v ++ (Bk j).E).take (Bk j).ℓ).length = (Bk j).ℓ := by
    rw [List.length_take]; omega
  obtain ⟨hPl, hlj⟩ := TState.ofWord_occ hC HX h0
  have hoj : OccAt (RankR.ctxR T) (5 * τ + 3) X ((turnedX T X).getD j 0) (x ++ k ++ y) :=
    ⟨P, S, hlj, hPl⟩
  obtain ⟨hPl', hlj'⟩ := TState.ofWord_occ hC HX h0'
  have hoj' : OccAt (RankR.ctxR T) (5 * τ + 3) X ((turnedX T X).getD (j + 1) 0)
      (x' ++ k' ++ y') := ⟨P', S', hlj', hPl'⟩
  obtain ⟨-, hb'r, hfb', hkb'⟩ := occAux_data _ _ _ h0'
  have hcore := hA.2.2.1 j hj1 P' x' k' y' S' b' h0'
  simp only [List.length_append] at hcore hend0
  have hlj0 : CertM.LiveT T X ((turnedX T X).getD j 0) :=
    CertM.live_turned_tower T (by omega) (by omega) (RankR.tieCR T) hX (CertP.getD_mem hj) _
  have hlj1 : CertM.LiveT T X ((turnedX T X).getD (j + 1) 0) :=
    CertM.live_turned_tower T (by omega) (by omega) (RankR.tieCR T) hX (CertP.getD_mem hj1) _
  have hult : (turnedX T X).getD j 0 < (turnedX T X).getD (j + 1) 0 :=
    CertP.getD_lt_getD hσs (by omega) hj1
  obtain ⟨A₁, hA₁⟩ : ∃ v, v = (CanAlt.altWord X q₀ Bk j).length + (Bk j).ℓ := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ v, v = c1.length := ⟨_, rfl⟩
  obtain ⟨tL, htL⟩ : ∃ v, v = τ * L := ⟨_, rfl⟩
  have e1 : (τ + 1) * L = tL + L := by rw [htL]; ring
  have e2 : (τ + τ + 1) * L = 2 * tL + L := by rw [htL]; ring
  have e3 : (5 * τ + 3) * L = 5 * tL + 3 * L := by rw [htL]; ring
  have e4 : (9 * τ + 5) * L = 9 * tL + 5 * L := by rw [htL]; ring
  rw [← hL] at hθa0 hu1 hbb' ec2 hc1p
  rw [e3] at hθa0
  rw [e1] at hu1
  have hcov1' : (CanAlt.altWord X q₀ Bk j).length + (Bk j).D.length + (tL + L) ≤
      E ((turnedX T X).getD j 0) + w2.length := by rw [← e1, hL, hcl1]; exact hcov1
  have hcov2' : (CanAlt.altWord X q₀ Bk (j + 1)).length + (Bk (j + 1)).D.length + (tL + L) ≤
      E ((turnedX T X).getD (j + 1) 0) + w2.length := by rw [← e1, ← hbb']; exact hcov2
  rw [hττ, hbb', e1] at hkb'
  have key : ∀ c ∈ (Finset.range (RankR.canRw T (RankR.tieCR T) X).length).filter
      (fun c => E ((turnedX T X).getD j 0) < c ∧ c < E ((turnedX T X).getD (j + 1) 0) ∧
        ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w),
      ∃ z, (z ∈ (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).labels ∧ z ∉ turnedX T X ∧
          ∃ (wf : Wd m) (Bf : ℕ), (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Side (RankR.ctxR T)
            (turnedX T X) z wf Bf ∧ (5 * τ + 3) * Bf ≤ wf.length) ∧
        (turnedX T X).getD j 0 < z ∧ z < (turnedX T X).getD (j + 1) 0 ∧
        ∃ (Wz r : Wd m), OccAt (RankR.ctxR T) (5 * τ + 3) X z Wz ∧ r ∈ (RankR.ctxR T).Root ∧
          FracPower r Wz ∧ r.length = L ∧
          z ≤ (Bk j).p + (max c A₁ - A₁) ∧
          (Bk j).p + (min (c + w2.length) (CanAlt.altWord X q₀ Bk (j + 1)).length - A₁) ≤
            z + Wz.length ∧
          tL + L ≤ min (c + w2.length) (CanAlt.altWord X q₀ Bk (j + 1)).length - max c A₁ := by
    intro c hcm
    rw [Finset.mem_filter] at hcm
    obtain ⟨-, h1c, hc2, wc, hoc⟩ := hcm
    have ewc : wc = w2 := hall c wc hoc h1c hc2
    subst wc
    have hcQ : c < (CanAlt.altWord X q₀ Bk (j + 1)).length := by
      by_contra hge
      exact CorrT.lab_before_img T (by omega) (by omega) hX hA hS HT hj1 hoc (by omega) hc2
    have sp := span_parts hC (by rw [hSτ]; omega) (by rw [hSτ, hττ]; omega) B1 B2 hc1 hfc1
      (by rw [hcl1, hba]) ho1 ho2 hoc hle1
      (by rw [hττ, ← hba, ← hcl1, ← hL, e1]; exact hcov1') hle2 h1c hc2 hcQ
    rw [hSτ, hττ, ← hba, ← hcl1, ← hL, e2, ← hA₁] at sp
    obtain ⟨sp1, sp2, sp3, sp4⟩ := sp
    obtain ⟨c', w', hoc', h1c', hc2', hcc'⟩ : ∃ c' w', OccAt (RankR.ctxR T) (5 * τ + 3)
        (RankR.canRw T (RankR.tieCR T) X) c' w' ∧ E ((turnedX T X).getD j 0) < c' ∧
        c' < E ((turnedX T X).getD (j + 1) 0) ∧ c' ≠ c := by
      by_cases h : N = c
      · exact ⟨N', wN', hN', hN'1, hN'2, fun e => hNN (h.trans e.symm)⟩
      · exact ⟨N, wN, hN, hN1, hN2, h⟩
    have ew' : w' = w2 := hall c' w' hoc' h1c' hc2'
    subst w'
    have hcQ' : c' < (CanAlt.altWord X q₀ Bk (j + 1)).length := by
      by_contra hge
      exact CorrT.lab_before_img T (by omega) (by omega) hX hA hS HT hj1 hoc' (by omega) hc2'
    have sp' := span_parts hC (by rw [hSτ]; omega) (by rw [hSτ, hττ]; omega) B1 B2 hc1 hfc1
      (by rw [hcl1, hba]) ho1 ho2 hoc' hle1
      (by rw [hττ, ← hba, ← hcl1, ← hL, e1]; exact hcov1') hle2 h1c' hc2' hcQ'
    rw [hSτ, hττ, ← hba, ← hcl1, ← hL, e2, ← hA₁] at sp'
    obtain ⟨-, -, sp3', sp4'⟩ := sp'
    have sp3'' : A₁ < c' + (2 * tL + L) := lt_of_le_of_lt (le_max_right _ _) sp3'
    have sp4'' : c' + w2.length < (CanAlt.altWord X q₀ Bk (j + 1)).length + (2 * tL + L) :=
      lt_of_lt_of_le sp4' (Nat.add_le_add_right (min_le_right _ _) _)
    have hend := hoc.end_le
    by_cases hcut : (Bk j).ℓ < ((Bk j).D ++ (Bk j).v ++ (Bk j).E).length
    · exfalso
      have hqp := hcut1 hcut
      rw [hqp, Nat.sub_self, Nat.add_zero, ← hA₁] at hQ2
      omega
    have hℓeq : (Bk j).ℓ = ((Bk j).D ++ (Bk j).v ++ (Bk j).E).length := by omega
    have hunc := hℓeq
    simp only [List.length_append] at hℓeq
    have hmin : min ((Bk j).ℓ - (Bk j).D.length) (Bk j).v.length = (Bk j).v.length := by omega
    rw [hmin] at sp2
    obtain ⟨a₀', hB0⟩ := hA.2.1 j hj
    have hvb := blk_vbigD T hC HX hXd (δ := 0)
      (by push_cast; linarith) hB0
    have ha₀' : a₀'.length = L := by
      obtain ⟨P0, x0, k0, y0, S0, b0, -, -, -, -, -, -, -, -, -, h00, -, hab0, -⟩ := hB0
      obtain ⟨-, -, -, -, -, eb⟩ := TState.occ_unique hC h0 h00
      rw [hab0, eb, hL, hcl1]
    have hvb' : 7 * tL + 5 * L < (Bk j).v.length := by
      have e5 : (7 * τ + 5 + 0) * L = 7 * tL + 5 * L := by rw [htL]; ring
      rw [ha₀', e5] at hvb
      exact hvb
    obtain ⟨A', hA'⟩ : ∃ v, v = max c A₁ := ⟨_, rfl⟩
    obtain ⟨B', hB'⟩ : ∃ v, v = min (c + w2.length) (CanAlt.altWord X q₀ Bk (j + 1)).length :=
      ⟨_, rfl⟩
    rw [← hA'] at sp3
    rw [← hB'] at sp4
    have hA'c : c ≤ A' := hA' ▸ le_max_left _ _
    have hA'A : A₁ ≤ A' := hA' ▸ le_max_right _ _
    have hB'c : B' ≤ c + w2.length := hB' ▸ min_le_left _ _
    have hB'Q : B' ≤ (CanAlt.altWord X q₀ Bk (j + 1)).length := hB' ▸ min_le_right _ _
    have hlen : 5 * tL + 3 * L < B' - A' := by
      rcases Nat.lt_or_gt_of_ne hcc' with h | h
      ·
        have ov := OccAt.overlap hC hoc' hoc h hc1 hfc1 hc1 hfc1
        rw [Nat.min_self, hττ, ← hL, e1] at ov
        have hAe : A' = c := by rw [hA']; exact max_eq_left (by omega)
        omega
      ·
        have ov := OccAt.overlap hC hoc hoc' h hc1 hfc1 hc1 hfc1
        rw [Nat.min_self, hττ, ← hL, e1] at ov
        have hBe : B' = c + w2.length := by rw [hB']; exact min_eq_left (by omega)
        omega
    have hQK : (CanAlt.altWord X q₀ Bk j).length +
        (((Bk j).D ++ (Bk j).v ++ (Bk j).E).take (Bk j).ℓ).length = A₁ := by rw [hKl, hA₁]
    obtain ⟨i₀, hi₀⟩ : ∃ v, v = (Bk j).p + (A' - A₁) := ⟨_, rfl⟩
    have hwin : win (RankR.canRw T (RankR.tieCR T) X) A' (B' - A') = win X i₀ (B' - A') := by
      have := win_stretch B1.word hpq1 hqX1 (i := A') (l := B' - A') (by omega) (by omega)
      rw [hQK, ← hi₀] at this
      exact this
    have hYc : FracPower c1 (win X i₀ (B' - A')) := by
      rw [← hwin]
      apply S71.fracPower_infix hfc1
      have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X) (i := c) (l := w2.length)
        (j := A') (m := B' - A') hA'c (by omega) hend
      rw [hoc.win] at hsub
      exact hsub
    have hYl : (win X i₀ (B' - A')).length = B' - A' := win_length (by omega)
    have hsplit := split_win (X := X) (i := i₀) (l := B' - A')
    obtain ⟨P₀, xz, wz', S₀, hP₀, hS₀, hmax⟩ := RankCtx.exists_maxOcc (RankR.ctxR T)
      ⟨c1, hc1, hYc⟩ (X.take i₀) (X.drop (i₀ + (B' - A')))
    have hXz : X = P₀ ++ (xz ++ win X i₀ (B' - A') ++ wz') ++ S₀ := by
      conv_lhs => rw [hsplit, hP₀, hS₀]
      simp only [List.append_assoc]
    have hPx : P₀.length + xz.length = i₀ := by
      have := congrArg List.length hP₀
      rw [List.length_take, List.length_append] at this
      omega
    obtain ⟨r, hr, hfr⟩ := hmax.1
    have hYr : FracPower r (win X i₀ (B' - A')) := S71.fracPower_infix hfr ⟨xz, wz', rfl⟩
    have hrl : r.length = L := by
      rw [hL]
      exact hC.root_length_eq hc1 hr hYc hYr (by rw [hττ, hYl, ← hL, e1]; omega)
    have hlong : (RankR.ctxR T).LongOcc (5 * τ + 3) X P₀ (xz ++ win X i₀ (B' - A') ++ wz') S₀ :=
      ⟨hXz, hmax, r, hr, hfr, by rw [hrl, e3]; simp only [List.length_append]; omega⟩
    have hoz : OccAt (RankR.ctxR T) (5 * τ + 3) X P₀.length (xz ++ win X i₀ (B' - A') ++ wz') :=
      ⟨P₀, S₀, hlong, rfl⟩
    have hWzl : (xz ++ win X i₀ (B' - A') ++ wz').length = xz.length + (B' - A') + wz'.length := by
      simp only [List.length_append, hYl]
    have hzj : (turnedX T X).getD j 0 < P₀.length := by
      by_contra hle
      push Not at hle
      rcases Nat.eq_or_lt_of_le hle with he | hlt
      · rw [he] at hoz
        have := OccAt.unique hoz hoj
        have := congrArg List.length this
        simp only [List.length_append, hYl] at this
        omega
      · have := OccAt.lt_end hC hθ1 hoz hoj hlt
        rw [hWzl] at this
        simp only [List.length_append] at this
        omega
    have hzj1 : P₀.length < (turnedX T X).getD (j + 1) 0 := by
      by_contra hge
      push Not at hge
      rcases Nat.eq_or_lt_of_le hge with he | hlt
      ·
        exfalso
        rw [he] at hoj'
        have eW := OccAt.unique hoz hoj'
        obtain ⟨a₃, hB3⟩ := hA.2.1 (j + 1) hj1
        obtain ⟨P0, x0, k0, y0, S0, b0, Pt, xt, vv, L', D₁, D₂, E₁, E₂, R', h03, ha3, hab3, hv3,
          -, -, -, -, -, -, -, hf3, -⟩ := hB3
        obtain ⟨e1', e2', e3', e4', e5', -⟩ := TState.occ_unique hC h0' h03
        subst e1' e2' e3' e4' e5'
        obtain ⟨-, hb0r, hfb0, hkb0⟩ := occAux_data _ _ _ h03
        have hYW : win X i₀ (B' - A') <:+: x' ++ k' ++ y' := by rw [← eW]; exact ⟨xz, wz', rfl⟩
        have hYb0 : FracPower b0 (win X i₀ (B' - A')) := S71.fracPower_infix hfb0 hYW
        have R1 := rot_of_frac hC hc1 hb0r hYc hYb0 (by rw [hττ, hYl, ← hL, e1]; omega)
        obtain ⟨wv, hwv, -⟩ := hv3
        obtain ⟨K₀, s₀, t₀, hst⟩ := hfb0
        have r3 := hC.rotate_eq_of_common ha3 hb0r (X := xt) (Y := s₀ ++ x') (u'' := k')
          ⟨y' ++ wv, by rw [← hwv]; simp only [List.append_assoc]⟩
          ⟨y' ++ t₀, by rw [← hst]; simp only [List.append_assoc]⟩ (by rw [hab3]; exact hkb0)
        have hDl2 := B2.Dl
        have hvl2 := B2.vl
        have hl2 := B2.len
        rw [hττ, ← hba2, hbb', e1] at hDl2 hvl2
        have hvin : win (RankR.canRw T (RankR.tieCR T) X)
            ((CanAlt.altWord X q₀ Bk (j + 1)).length + (Bk (j + 1)).D.length) (tL + L) <:+:
              (Bk (j + 1)).v := by
          rw [blk_win B2.word B2.hℓ (by omega)]
          exact win_in (show CanAlt.altWord X q₀ Bk (j + 1) ++ (Bk (j + 1)).D ++ (Bk (j + 1)).v ++
              (Bk (j + 1)).E = (CanAlt.altWord X q₀ Bk (j + 1) ++ (Bk (j + 1)).D) ++
              (Bk (j + 1)).v ++ (Bk (j + 1)).E by simp only [List.append_assoc])
            (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
        have hWv3 := S71.fracPower_infix hf3 hvin
        have hWvc : FracPower c1 (win (RankR.canRw T (RankR.tieCR T) X)
            ((CanAlt.altWord X q₀ Bk (j + 1)).length + (Bk (j + 1)).D.length) (tL + L)) := by
          apply S71.fracPower_infix hfc1
          have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X)
            (i := E ((turnedX T X).getD (j + 1) 0)) (l := w2.length)
            (j := (CanAlt.altWord X q₀ Bk (j + 1)).length + (Bk (j + 1)).D.length) (m := tL + L)
            hle2 (by omega) hend2
          rw [ho2.win] at hsub
          exact hsub
        have R2 := rot_of_frac hC hc1 (hC.root_inv a₃ ha3) hWvc hWv3
          (by rw [hττ, win_length (by omega), ← hL, e1])
        have hb0p := (hC.root_primitive b0 hb0r).length_pos
        obtain ⟨i₁, j₁, e⟩ := rot_trans hb0p
          (rot_trans (show 0 < c1.length by rw [← hL]; exact hc1p) R2 (rot_symm R1)) ⟨_, _, r3⟩
        exact S71c.rootNotInv_ctxR T (by omega) hC a₃ ha3 i₁ j₁ e
      · have ov := OccAt.overlap hC hoj' hoz hlt hb'r hfb' hr hfr
        rw [hrl, hbb', Nat.min_self, hττ, e1] at ov
        simp only [List.length_append] at ov
        omega
    have hzσ : P₀.length ∉ turnedX T X := by
      intro hm
      obtain ⟨i', hi', e⟩ := CertP.mem_getD hm
      rcases Nat.lt_or_ge j i' with h | h
      · rcases Nat.eq_or_lt_of_le (show j + 1 ≤ i' by omega) with h' | h'
        · subst h'; omega
        · have := CertP.getD_lt_getD hσs h' hi'; omega
      · rcases Nat.eq_or_lt_of_le h with h' | h'
        · subst h'; omega
        · have := CertP.getD_lt_getD hσs h' hj; omega
    obtain ⟨hzlab, xz', kz, yz, bz, hWz, hoccz⟩ := TState.ofWord_occ_of_long hC HX hlong
    obtain ⟨-, hbz, hfbz, -⟩ := occAux_data _ _ _ hoccz
    have hbzl : bz.length = L := by
      have hYbz : FracPower bz (win X i₀ (B' - A')) :=
        S71.fracPower_infix hfbz (by rw [← hWz]; exact ⟨xz, wz', rfl⟩)
      rw [hL]
      exact hC.root_length_eq hc1 hbz hYc hYbz (by rw [hττ, hYl, ← hL, e1]; omega)
    have hlt' : ∀ c' ∈ (turnedX T X).take (j + 1), c' < P₀.length := fun c' hc' =>
      lt_of_le_of_lt (CorrT.mem_take_le hσs hj hc') hzj
    have hgt' : ∀ c' ∈ (turnedX T X).drop (j + 1), P₀.length < c' := fun c' hc' =>
      lt_of_lt_of_le hzj1 (CorrT.mem_drop_ge hσs hj1 hc')
    have hfin := final_side T (by omega) (by omega) hX hA hS hj hunc hoccz hlt' hgt'
      (A' := A') (B' := B') (by omega) hB'Q (by rw [hbzl, e1]; omega) (by omega)
      (by rw [← hWz, hWzl]; omega) hoc hA'c hB'c

    exact ⟨P₀.length, ⟨hzlab, hzσ, w2, bz.length, hfin, by rw [hbzl, e3]; omega⟩, hzj, hzj1, _, r, hoz, hr, hfr, hrl, by omega, by omega, by omega⟩
  obtain ⟨Ls, hLs⟩ : ∃ s : Finset ℕ, s = (Finset.range (RankR.canRw T (RankR.tieCR T) X).length).filter
      (fun c => E ((turnedX T X).getD j 0) < c ∧ c < E ((turnedX T X).getD (j + 1) 0) ∧
        ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w) := ⟨_, rfl⟩
  rw [← hLs] at key
  have memL : ∀ c, c ∈ Ls ↔ c < (RankR.canRw T (RankR.tieCR T) X).length ∧
      (E ((turnedX T X).getD j 0) < c ∧ c < E ((turnedX T X).getD (j + 1) 0) ∧
        ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w) := by
    intro c
    rw [hLs, Finset.mem_filter, Finset.mem_range]
  choose! zf hzf using key
  obtain ⟨Is, hIs⟩ : ∃ s : Finset ℕ, s = Ls.filter (fun c => ∃ x, CertM.LiveT T X x ∧ E x = c) :=
    ⟨_, rfl⟩
  have hpos : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
      c < (RankR.canRw T (RankR.tieCR T) X).length := by
    intro c w ho
    have he := ho.end_le
    obtain ⟨aE, haE, -, hθE⟩ := ho.root
    have := (hC.root_primitive aE haE).length_pos
    have : 0 < (5 * τ + 3) * aE.length := Nat.mul_pos (by omega) this
    omega
  have inj_aux : ∀ c c', c ∈ Ls → c' ∈ Ls → zf c = zf c' → c < c' → False := by
    intro c c' hc hc' hz hlt
    obtain ⟨-, -, -, Wz, r, hoz, hr, hfr, hrl, hz1, hz2, hz3⟩ := hzf c hc
    obtain ⟨-, -, -, Wz', r', hoz', -, -, -, hz1', hz2', hz3'⟩ := hzf c' hc'
    rw [← hz] at hoz' hz1' hz2'
    have eW := OccAt.unique hoz' hoz
    subst Wz'
    obtain ⟨-, h1c, hc2, wc, hoc⟩ := (memL c).1 hc
    obtain ⟨-, h1c', hc2', wc', hoc'⟩ := (memL c').1 hc'
    have e := hall c wc hoc h1c hc2
    have e' := hall c' wc' hoc' h1c' hc2'
    subst wc wc'
    have hl2 := B2.len
    have hQK : (CanAlt.altWord X q₀ Bk j).length +
        (((Bk j).D ++ (Bk j).v ++ (Bk j).E).take (Bk j).ℓ).length = A₁ := by rw [hKl, hA₁]
    have hm1 : max c A₁ ≤ max c' A₁ := max_le_max (le_of_lt hlt) le_rfl
    have hAc1 : c ≤ max c A₁ := le_max_left _ _
    have hAc2 : A₁ ≤ max c A₁ := le_max_right _ _
    have hAc1' : c' ≤ max c' A₁ := le_max_left _ _
    have hBc1 : min (c + w2.length) (CanAlt.altWord X q₀ Bk (j + 1)).length ≤ c + w2.length :=
      min_le_left _ _
    have hBc2 : min (c + w2.length) (CanAlt.altWord X q₀ Bk (j + 1)).length ≤
        min (c' + w2.length) (CanAlt.altWord X q₀ Bk (j + 1)).length := min_le_min (by omega) le_rfl
    have hBc2' : min (c' + w2.length) (CanAlt.altWord X q₀ Bk (j + 1)).length ≤
        (CanAlt.altWord X q₀ Bk (j + 1)).length := min_le_right _ _
    generalize max c A₁ = Ac at *
    generalize max c' A₁ = Ac' at *
    generalize min (c + w2.length) (CanAlt.altWord X q₀ Bk (j + 1)).length = Bc at *
    generalize min (c' + w2.length) (CanAlt.altWord X q₀ Bk (j + 1)).length = Bc' at *
    have hwin := win_stretch B1.word hpq1 hqX1 (i := Ac) (l := Bc' - Ac) (by omega) (by omega)
    rw [hQK] at hwin
    have hXW : win X ((Bk j).p + (Ac - A₁)) (Bc' - Ac) <:+: Wz := by
      have hsub := win_sub X (i := zf c) (l := Wz.length) (j := (Bk j).p + (Ac - A₁))
        (m := Bc' - Ac) (by omega) (by omega) hoz.end_le
      rw [hoz.win] at hsub
      exact hsub
    have hv : FracPower r (win (RankR.canRw T (RankR.tieCR T) X) Ac (Bc' - Ac)) := by
      rw [hwin]; exact S71.fracPower_infix hfr hXW
    have hcv := occ_cover hC hoc hr hv (by omega) (by rw [hττ, hrl, e1]; omega)
    have ov := OccAt.overlap hC hoc hoc' hlt hc1 hfc1 hc1 hfc1
    rw [Nat.min_self, hττ, ← hL, e1] at ov
    omega
  have hliveZ : ∀ c ∈ Ls, CertM.LiveT T X (zf c) := by
    intro c hc
    obtain ⟨⟨hzl, hzσ, wf, Bf, hwf, hbf⟩, hz1, hz2, -⟩ := hzf c hc
    have hNL : N ∈ Ls := (memL N).2 ⟨hpos _ _ hN, hN1, hN2, wN, hN⟩
    have hNL' : N' ∈ Ls := (memL N').2 ⟨hpos _ _ hN', hN'1, hN'2, wN', hN'⟩
    obtain ⟨c', hc', hcc'⟩ : ∃ c' ∈ Ls, c' ≠ c := by
      by_cases h : N = c
      · exact ⟨N', hNL', fun e => hNN (h.trans e.symm)⟩
      · exact ⟨N, hNL, h⟩
    obtain ⟨⟨hzl', -, -⟩, hz1', hz2', -⟩ := hzf c' hc'
    have hne : zf c ≠ zf c' := fun e => by
      rcases Nat.lt_or_gt_of_ne hcc' with h | h
      · exact inj_aux c' c hc' hc e.symm h
      · exact inj_aux c c' hc hc' e h
    refine liveT_of_final_nb T (by omega) (by omega) hX hzl hzσ hwf hbf
      (nb_not_both T (by omega) (by omega) hX hj1 hz1 hz2 ?_)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨zf c', hzl', h, hz2'⟩
    · exact Or.inr ⟨zf c', hzl', hz1', h⟩
  have hmaps : ∀ c ∈ Ls, E (zf c) ∈ Is := by
    intro c hc
    obtain ⟨-, hz1, hz2, -⟩ := hzf c hc
    have hl := hliveZ c hc
    have hm1 := HT.1.mono _ _ hlj0 hl hz1
    have hm2 := HT.1.mono _ _ hl hlj1 hz2
    obtain ⟨wE, hoE⟩ := OccAt.of_label hC HCw (HT.1.mem _ hl).2
    rw [hIs, Finset.mem_filter, memL]
    exact ⟨⟨hpos _ _ hoE, hm1, hm2, wE, hoE⟩, zf c, hl, rfl⟩
  have hinj : Set.InjOn (fun c => E (zf c)) (Ls : Set ℕ) := by
    intro c hc c' hc' he
    have hz := E.injective he
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact inj_aux c c' hc hc' hz hlt
    · exact inj_aux c' c hc' hc hz.symm hlt
  have hcard : Ls.card ≤ Is.card := Finset.card_le_card_of_injOn _ hmaps hinj
  have heq : Is = Ls := Finset.eq_of_subset_of_card_le (by rw [hIs]; exact Finset.filter_subset _ _)
    hcard
  have hNL : N ∈ Ls := (memL N).2 ⟨hpos _ _ hN, hN1, hN2, wN, hN⟩
  rw [← heq, hIs, Finset.mem_filter] at hNL
  exact hNL.2

set_option maxHeartbeats 1000000 in
theorem between_img4 (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {X : Wd m}
    (hXd : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {j : ℕ} (hj1 : j + 1 < (turnedX T X).length) {u : Wd m}
    (hT1 : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
      (E ((turnedX T X).getD j 0)) u)
    (hT2 : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
      (E ((turnedX T X).getD (j + 1) 0)) u)
    (hall : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
      E ((turnedX T X).getD j 0) < c → c < E ((turnedX T X).getD (j + 1) 0) → w = u)
    {N : ℕ} {wN : Wd m}
    (hN : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) N wN)
    (hN1 : E ((turnedX T X).getD j 0) < N) (hN2 : N < E ((turnedX T X).getD (j + 1) 0))
    (hbig : ∀ ρ ∈ (RankR.ctxR T).Root, FracPower ρ u → (9 * τ + 5) * ρ.length ≤ u.length) :
    ∃ x, CertM.LiveT T X x ∧ E x = N := by
  classical
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) :=
    scan_mono (by push_cast; linarith) hXd
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have HCw : (RankR.ctxR T).WordHyp (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) := HR.canR
  have hSτ : (RankR.ctxR T).S = τ := RankR.ctxR_S T
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hσs : (turnedX T X).Pairwise (· < ·) := S71c.canCfgW_sorted hC HX _ _ _
  have hj : j < (turnedX T X).length := by omega
  have hθ1 : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3 := by rw [hττ]; omega
  obtain ⟨P, x, k, y, S, b, h0⟩ := CorrT.occ_turned T hC HX hj
  obtain ⟨a, B1, -, -, hcut1, hpos1, hf1⟩ := CorrT.blk_data T hC HX hX hA hj
  obtain ⟨hba, hend0⟩ := hf1 P x k y S b h0
  obtain ⟨w1, c1, ho1, hle1, hcov1, hc1, hfc1, hcl1⟩ :=
    CorrT.img_turn T (by omega) (by omega) hX hA hS HT hj h0
  have ew1 : w1 = u := OccAt.unique ho1 hT1
  subst ew1
  obtain ⟨P', x', k', y', S', b', h0'⟩ := CorrT.occ_turned T hC HX hj1
  obtain ⟨a2, B2, hvb2, -, -, -, hf2⟩ := CorrT.blk_data T hC HX hX hA hj1
  obtain ⟨hba2, -⟩ := hf2 P' x' k' y' S' b' h0'
  obtain ⟨w2, c2, ho2, hle2, hcov2, hc2, hfc2, hcl2⟩ :=
    CorrT.img_turn T (by omega) (by omega) hX hA hS HT hj1 h0'
  have ew2 : w2 = w1 := OccAt.unique ho2 hT2
  subst ew2
  have hc1p := (hC.root_primitive c1 hc1).length_pos
  simp only [CertP.remPos] at hle1 hcov1 hle2 hcov2
  have hu1 : (τ + 1) * c1.length ≤ w2.length := by rw [hcl1]; omega
  have ec2 : c2.length = c1.length :=
    hC.root_length_eq hc1 hc2 hfc1 hfc2 (by rw [hττ]; exact hu1)
  have hbb' : b'.length = c1.length := by rw [← hcl2, ec2]
  obtain ⟨a0, ha0, hfa0, hθa0⟩ := ho1.root
  have ea0 : a0.length = c1.length := hC.root_length_eq hc1 ha0 hfc1 hfa0 (by rw [hττ]; exact hu1)
  rw [ea0] at hθa0
  have hend1 := ho1.end_le
  have hend2 := ho2.end_le
  have hQ2 := GapMid.altLen_succ X q₀ Bk j hpos1
  obtain ⟨hℓ1, hpq1, hqX1⟩ := hpos1
  have hKl : (((Bk j).D ++ (Bk j).v ++ (Bk j).E).take (Bk j).ℓ).length = (Bk j).ℓ := by
    rw [List.length_take]; omega
  obtain ⟨hPl, hlj⟩ := TState.ofWord_occ hC HX h0
  have hoj : OccAt (RankR.ctxR T) (5 * τ + 3) X ((turnedX T X).getD j 0) (x ++ k ++ y) :=
    ⟨P, S, hlj, hPl⟩
  obtain ⟨hPl', hlj'⟩ := TState.ofWord_occ hC HX h0'
  have hoj' : OccAt (RankR.ctxR T) (5 * τ + 3) X ((turnedX T X).getD (j + 1) 0)
      (x' ++ k' ++ y') := ⟨P', S', hlj', hPl'⟩
  obtain ⟨-, hb'r, hfb', hkb'⟩ := occAux_data _ _ _ h0'
  have hcore := hA.2.2.1 j hj1 P' x' k' y' S' b' h0'
  simp only [List.length_append] at hcore hend0
  have hlj0 : CertM.LiveT T X ((turnedX T X).getD j 0) :=
    CertM.live_turned_tower T (by omega) (by omega) (RankR.tieCR T) hX (CertP.getD_mem hj) _
  have hlj1 : CertM.LiveT T X ((turnedX T X).getD (j + 1) 0) :=
    CertM.live_turned_tower T (by omega) (by omega) (RankR.tieCR T) hX (CertP.getD_mem hj1) _
  have hult : (turnedX T X).getD j 0 < (turnedX T X).getD (j + 1) 0 :=
    CertP.getD_lt_getD hσs (by omega) hj1
  obtain ⟨A₁, hA₁⟩ : ∃ v, v = (CanAlt.altWord X q₀ Bk j).length + (Bk j).ℓ := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ v, v = c1.length := ⟨_, rfl⟩
  obtain ⟨tL, htL⟩ : ∃ v, v = τ * L := ⟨_, rfl⟩
  have e1 : (τ + 1) * L = tL + L := by rw [htL]; ring
  have e2 : (τ + τ + 1) * L = 2 * tL + L := by rw [htL]; ring
  have e3 : (5 * τ + 3) * L = 5 * tL + 3 * L := by rw [htL]; ring
  have e4 : (9 * τ + 5) * L = 9 * tL + 5 * L := by rw [htL]; ring
  rw [← hL] at hθa0 hu1 hbb' ec2 hc1p
  rw [e3] at hθa0
  rw [e1] at hu1
  have hcov1' : (CanAlt.altWord X q₀ Bk j).length + (Bk j).D.length + (tL + L) ≤
      E ((turnedX T X).getD j 0) + w2.length := by rw [← e1, hL, hcl1]; exact hcov1
  have hcov2' : (CanAlt.altWord X q₀ Bk (j + 1)).length + (Bk (j + 1)).D.length + (tL + L) ≤
      E ((turnedX T X).getD (j + 1) 0) + w2.length := by rw [← e1, ← hbb']; exact hcov2
  rw [hττ, hbb', e1] at hkb'
  have key : ∀ c ∈ (Finset.range (RankR.canRw T (RankR.tieCR T) X).length).filter
      (fun c => E ((turnedX T X).getD j 0) < c ∧ c < E ((turnedX T X).getD (j + 1) 0) ∧
        ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w),
      ∃ z, CertM.LiveT T X z ∧ (turnedX T X).getD j 0 < z ∧ z < (turnedX T X).getD (j + 1) 0 ∧
        ∃ (Wz r : Wd m), OccAt (RankR.ctxR T) (5 * τ + 3) X z Wz ∧ r ∈ (RankR.ctxR T).Root ∧
          FracPower r Wz ∧ r.length = L ∧
          z ≤ (Bk j).p + (max c A₁ - A₁) ∧
          (Bk j).p + (min (c + w2.length) (CanAlt.altWord X q₀ Bk (j + 1)).length - A₁) ≤
            z + Wz.length ∧
          tL + L ≤ min (c + w2.length) (CanAlt.altWord X q₀ Bk (j + 1)).length - max c A₁ := by
    intro c hcm
    rw [Finset.mem_filter] at hcm
    obtain ⟨-, h1c, hc2, wc, hoc⟩ := hcm
    have ewc : wc = w2 := hall c wc hoc h1c hc2
    subst wc
    have hcQ : c < (CanAlt.altWord X q₀ Bk (j + 1)).length := by
      by_contra hge
      exact CorrT.lab_before_img T (by omega) (by omega) hX hA hS HT hj1 hoc (by omega) hc2
    have sp := span_parts hC (by rw [hSτ]; omega) (by rw [hSτ, hττ]; omega) B1 B2 hc1 hfc1
      (by rw [hcl1, hba]) ho1 ho2 hoc hle1
      (by rw [hττ, ← hba, ← hcl1, ← hL, e1]; exact hcov1') hle2 h1c hc2 hcQ
    rw [hSτ, hττ, ← hba, ← hcl1, ← hL, e2, ← hA₁] at sp
    obtain ⟨sp1, sp2, sp3, sp4⟩ := sp
    have hend := hoc.end_le
    by_cases hcut : (Bk j).ℓ < ((Bk j).D ++ (Bk j).v ++ (Bk j).E).length
    · exfalso
      have hqp := hcut1 hcut
      rw [hqp, Nat.sub_self, Nat.add_zero, ← hA₁] at hQ2
      omega
    have hℓeq : (Bk j).ℓ = ((Bk j).D ++ (Bk j).v ++ (Bk j).E).length := by omega
    have hunc := hℓeq
    simp only [List.length_append] at hℓeq
    have hmin : min ((Bk j).ℓ - (Bk j).D.length) (Bk j).v.length = (Bk j).v.length := by omega
    rw [hmin] at sp2
    have hvb' : 9 * tL + 5 * L ≤ w2.length := by
      have := hbig c1 hc1 hfc1
      rw [← hL, e4] at this
      exact this
    obtain ⟨A', hA'⟩ : ∃ v, v = max c A₁ := ⟨_, rfl⟩
    obtain ⟨B', hB'⟩ : ∃ v, v = min (c + w2.length) (CanAlt.altWord X q₀ Bk (j + 1)).length :=
      ⟨_, rfl⟩
    rw [← hA'] at sp3
    rw [← hB'] at sp4
    have hA'c : c ≤ A' := hA' ▸ le_max_left _ _
    have hA'A : A₁ ≤ A' := hA' ▸ le_max_right _ _
    have hB'c : B' ≤ c + w2.length := hB' ▸ min_le_left _ _
    have hB'Q : B' ≤ (CanAlt.altWord X q₀ Bk (j + 1)).length := hB' ▸ min_le_right _ _
    have hlen : 5 * tL + 3 * L < B' - A' := by omega
    have hQK : (CanAlt.altWord X q₀ Bk j).length +
        (((Bk j).D ++ (Bk j).v ++ (Bk j).E).take (Bk j).ℓ).length = A₁ := by rw [hKl, hA₁]
    obtain ⟨i₀, hi₀⟩ : ∃ v, v = (Bk j).p + (A' - A₁) := ⟨_, rfl⟩
    have hwin : win (RankR.canRw T (RankR.tieCR T) X) A' (B' - A') = win X i₀ (B' - A') := by
      have := win_stretch B1.word hpq1 hqX1 (i := A') (l := B' - A') (by omega) (by omega)
      rw [hQK, ← hi₀] at this
      exact this
    have hYc : FracPower c1 (win X i₀ (B' - A')) := by
      rw [← hwin]
      apply S71.fracPower_infix hfc1
      have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X) (i := c) (l := w2.length)
        (j := A') (m := B' - A') hA'c (by omega) hend
      rw [hoc.win] at hsub
      exact hsub
    have hYl : (win X i₀ (B' - A')).length = B' - A' := win_length (by omega)
    have hsplit := split_win (X := X) (i := i₀) (l := B' - A')
    obtain ⟨P₀, xz, wz', S₀, hP₀, hS₀, hmax⟩ := RankCtx.exists_maxOcc (RankR.ctxR T)
      ⟨c1, hc1, hYc⟩ (X.take i₀) (X.drop (i₀ + (B' - A')))
    have hXz : X = P₀ ++ (xz ++ win X i₀ (B' - A') ++ wz') ++ S₀ := by
      conv_lhs => rw [hsplit, hP₀, hS₀]
      simp only [List.append_assoc]
    have hPx : P₀.length + xz.length = i₀ := by
      have := congrArg List.length hP₀
      rw [List.length_take, List.length_append] at this
      omega
    obtain ⟨r, hr, hfr⟩ := hmax.1
    have hYr : FracPower r (win X i₀ (B' - A')) := S71.fracPower_infix hfr ⟨xz, wz', rfl⟩
    have hrl : r.length = L := by
      rw [hL]
      exact hC.root_length_eq hc1 hr hYc hYr (by rw [hττ, hYl, ← hL, e1]; omega)
    have hlong : (RankR.ctxR T).LongOcc (5 * τ + 3) X P₀ (xz ++ win X i₀ (B' - A') ++ wz') S₀ :=
      ⟨hXz, hmax, r, hr, hfr, by rw [hrl, e3]; simp only [List.length_append]; omega⟩
    have hoz : OccAt (RankR.ctxR T) (5 * τ + 3) X P₀.length (xz ++ win X i₀ (B' - A') ++ wz') :=
      ⟨P₀, S₀, hlong, rfl⟩
    have hWzl : (xz ++ win X i₀ (B' - A') ++ wz').length = xz.length + (B' - A') + wz'.length := by
      simp only [List.length_append, hYl]
    have hzj : (turnedX T X).getD j 0 < P₀.length := by
      by_contra hle
      push Not at hle
      rcases Nat.eq_or_lt_of_le hle with he | hlt
      · rw [he] at hoz
        have := OccAt.unique hoz hoj
        have := congrArg List.length this
        simp only [List.length_append, hYl] at this
        omega
      · have := OccAt.lt_end hC hθ1 hoz hoj hlt
        rw [hWzl] at this
        simp only [List.length_append] at this
        omega
    have hzj1 : P₀.length < (turnedX T X).getD (j + 1) 0 := by
      by_contra hge
      push Not at hge
      rcases Nat.eq_or_lt_of_le hge with he | hlt
      ·
        exfalso
        rw [he] at hoj'
        have eW := OccAt.unique hoz hoj'
        obtain ⟨a₃, hB3⟩ := hA.2.1 (j + 1) hj1
        obtain ⟨P0, x0, k0, y0, S0, b0, Pt, xt, vv, L', D₁, D₂, E₁, E₂, R', h03, ha3, hab3, hv3,
          -, -, -, -, -, -, -, hf3, -⟩ := hB3
        obtain ⟨e1', e2', e3', e4', e5', -⟩ := TState.occ_unique hC h0' h03
        subst e1' e2' e3' e4' e5'
        obtain ⟨-, hb0r, hfb0, hkb0⟩ := occAux_data _ _ _ h03
        have hYW : win X i₀ (B' - A') <:+: x' ++ k' ++ y' := by rw [← eW]; exact ⟨xz, wz', rfl⟩
        have hYb0 : FracPower b0 (win X i₀ (B' - A')) := S71.fracPower_infix hfb0 hYW
        have R1 := rot_of_frac hC hc1 hb0r hYc hYb0 (by rw [hττ, hYl, ← hL, e1]; omega)
        obtain ⟨wv, hwv, -⟩ := hv3
        obtain ⟨K₀, s₀, t₀, hst⟩ := hfb0
        have r3 := hC.rotate_eq_of_common ha3 hb0r (X := xt) (Y := s₀ ++ x') (u'' := k')
          ⟨y' ++ wv, by rw [← hwv]; simp only [List.append_assoc]⟩
          ⟨y' ++ t₀, by rw [← hst]; simp only [List.append_assoc]⟩ (by rw [hab3]; exact hkb0)
        have hDl2 := B2.Dl
        have hvl2 := B2.vl
        have hl2 := B2.len
        rw [hττ, ← hba2, hbb', e1] at hDl2 hvl2
        have hvin : win (RankR.canRw T (RankR.tieCR T) X)
            ((CanAlt.altWord X q₀ Bk (j + 1)).length + (Bk (j + 1)).D.length) (tL + L) <:+:
              (Bk (j + 1)).v := by
          rw [blk_win B2.word B2.hℓ (by omega)]
          exact win_in (show CanAlt.altWord X q₀ Bk (j + 1) ++ (Bk (j + 1)).D ++ (Bk (j + 1)).v ++
              (Bk (j + 1)).E = (CanAlt.altWord X q₀ Bk (j + 1) ++ (Bk (j + 1)).D) ++
              (Bk (j + 1)).v ++ (Bk (j + 1)).E by simp only [List.append_assoc])
            (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
        have hWv3 := S71.fracPower_infix hf3 hvin
        have hWvc : FracPower c1 (win (RankR.canRw T (RankR.tieCR T) X)
            ((CanAlt.altWord X q₀ Bk (j + 1)).length + (Bk (j + 1)).D.length) (tL + L)) := by
          apply S71.fracPower_infix hfc1
          have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X)
            (i := E ((turnedX T X).getD (j + 1) 0)) (l := w2.length)
            (j := (CanAlt.altWord X q₀ Bk (j + 1)).length + (Bk (j + 1)).D.length) (m := tL + L)
            hle2 (by omega) hend2
          rw [ho2.win] at hsub
          exact hsub
        have R2 := rot_of_frac hC hc1 (hC.root_inv a₃ ha3) hWvc hWv3
          (by rw [hττ, win_length (by omega), ← hL, e1])
        have hb0p := (hC.root_primitive b0 hb0r).length_pos
        obtain ⟨i₁, j₁, e⟩ := rot_trans hb0p
          (rot_trans (show 0 < c1.length by rw [← hL]; exact hc1p) R2 (rot_symm R1)) ⟨_, _, r3⟩
        exact S71c.rootNotInv_ctxR T (by omega) hC a₃ ha3 i₁ j₁ e
      · have ov := OccAt.overlap hC hoj' hoz hlt hb'r hfb' hr hfr
        rw [hrl, hbb', Nat.min_self, hττ, e1] at ov
        simp only [List.length_append] at ov
        omega
    have hzσ : P₀.length ∉ turnedX T X := by
      intro hm
      obtain ⟨i', hi', e⟩ := CertP.mem_getD hm
      rcases Nat.lt_or_ge j i' with h | h
      · rcases Nat.eq_or_lt_of_le (show j + 1 ≤ i' by omega) with h' | h'
        · subst h'; omega
        · have := CertP.getD_lt_getD hσs h' hi'; omega
      · rcases Nat.eq_or_lt_of_le h with h' | h'
        · subst h'; omega
        · have := CertP.getD_lt_getD hσs h' hj; omega
    obtain ⟨hzlab, xz', kz, yz, bz, hWz, hoccz⟩ := TState.ofWord_occ_of_long hC HX hlong
    obtain ⟨-, hbz, hfbz, -⟩ := occAux_data _ _ _ hoccz
    have hbzl : bz.length = L := by
      have hYbz : FracPower bz (win X i₀ (B' - A')) :=
        S71.fracPower_infix hfbz (by rw [← hWz]; exact ⟨xz, wz', rfl⟩)
      rw [hL]
      exact hC.root_length_eq hc1 hbz hYc hYbz (by rw [hττ, hYl, ← hL, e1]; omega)
    have hlt' : ∀ c' ∈ (turnedX T X).take (j + 1), c' < P₀.length := fun c' hc' =>
      lt_of_le_of_lt (CorrT.mem_take_le hσs hj hc') hzj
    have hgt' : ∀ c' ∈ (turnedX T X).drop (j + 1), P₀.length < c' := fun c' hc' =>
      lt_of_lt_of_le hzj1 (CorrT.mem_drop_ge hσs hj1 hc')
    have hfin := final_side T (by omega) (by omega) hX hA hS hj hunc hoccz hlt' hgt'
      (A' := A') (B' := B') (by omega) hB'Q (by rw [hbzl, e1]; omega) (by omega)
      (by rw [← hWz, hWzl]; omega) hoc hA'c hB'c
    have hlive := liveT_of_final T (by omega) (by omega) hX hzlab hzσ hfin
      (by rw [hbzl, e4]; omega)
    exact ⟨P₀.length, hlive, hzj, hzj1, _, r, hoz, hr, hfr, hrl, by omega, by omega, by omega⟩
  obtain ⟨Ls, hLs⟩ : ∃ s : Finset ℕ, s = (Finset.range (RankR.canRw T (RankR.tieCR T) X).length).filter
      (fun c => E ((turnedX T X).getD j 0) < c ∧ c < E ((turnedX T X).getD (j + 1) 0) ∧
        ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w) := ⟨_, rfl⟩
  rw [← hLs] at key
  have memL : ∀ c, c ∈ Ls ↔ c < (RankR.canRw T (RankR.tieCR T) X).length ∧
      (E ((turnedX T X).getD j 0) < c ∧ c < E ((turnedX T X).getD (j + 1) 0) ∧
        ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w) := by
    intro c
    rw [hLs, Finset.mem_filter, Finset.mem_range]
  choose! zf hzf using key
  obtain ⟨Is, hIs⟩ : ∃ s : Finset ℕ, s = Ls.filter (fun c => ∃ x, CertM.LiveT T X x ∧ E x = c) :=
    ⟨_, rfl⟩
  have hpos : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
      c < (RankR.canRw T (RankR.tieCR T) X).length := by
    intro c w ho
    have he := ho.end_le
    obtain ⟨aE, haE, -, hθE⟩ := ho.root
    have := (hC.root_primitive aE haE).length_pos
    have : 0 < (5 * τ + 3) * aE.length := Nat.mul_pos (by omega) this
    omega
  have hmaps : ∀ c ∈ Ls, E (zf c) ∈ Is := by
    intro c hc
    obtain ⟨hl, hz1, hz2, -⟩ := hzf c hc
    have hm1 := HT.1.mono _ _ hlj0 hl hz1
    have hm2 := HT.1.mono _ _ hl hlj1 hz2
    obtain ⟨wE, hoE⟩ := OccAt.of_label hC HCw (HT.1.mem _ hl).2
    rw [hIs, Finset.mem_filter, memL]
    exact ⟨⟨hpos _ _ hoE, hm1, hm2, wE, hoE⟩, zf c, hl, rfl⟩
  have inj_aux : ∀ c c', c ∈ Ls → c' ∈ Ls → zf c = zf c' → c < c' → False := by
    intro c c' hc hc' hz hlt
    obtain ⟨-, -, -, Wz, r, hoz, hr, hfr, hrl, hz1, hz2, hz3⟩ := hzf c hc
    obtain ⟨-, -, -, Wz', r', hoz', -, -, -, hz1', hz2', hz3'⟩ := hzf c' hc'
    rw [← hz] at hoz' hz1' hz2'
    have eW := OccAt.unique hoz' hoz
    subst Wz'
    obtain ⟨-, h1c, hc2, wc, hoc⟩ := (memL c).1 hc
    obtain ⟨-, h1c', hc2', wc', hoc'⟩ := (memL c').1 hc'
    have e := hall c wc hoc h1c hc2
    have e' := hall c' wc' hoc' h1c' hc2'
    subst wc wc'
    have hl2 := B2.len
    have hQK : (CanAlt.altWord X q₀ Bk j).length +
        (((Bk j).D ++ (Bk j).v ++ (Bk j).E).take (Bk j).ℓ).length = A₁ := by rw [hKl, hA₁]
    have hm1 : max c A₁ ≤ max c' A₁ := max_le_max (le_of_lt hlt) le_rfl
    have hAc1 : c ≤ max c A₁ := le_max_left _ _
    have hAc2 : A₁ ≤ max c A₁ := le_max_right _ _
    have hAc1' : c' ≤ max c' A₁ := le_max_left _ _
    have hBc1 : min (c + w2.length) (CanAlt.altWord X q₀ Bk (j + 1)).length ≤ c + w2.length :=
      min_le_left _ _
    have hBc2 : min (c + w2.length) (CanAlt.altWord X q₀ Bk (j + 1)).length ≤
        min (c' + w2.length) (CanAlt.altWord X q₀ Bk (j + 1)).length := min_le_min (by omega) le_rfl
    have hBc2' : min (c' + w2.length) (CanAlt.altWord X q₀ Bk (j + 1)).length ≤
        (CanAlt.altWord X q₀ Bk (j + 1)).length := min_le_right _ _
    generalize max c A₁ = Ac at *
    generalize max c' A₁ = Ac' at *
    generalize min (c + w2.length) (CanAlt.altWord X q₀ Bk (j + 1)).length = Bc at *
    generalize min (c' + w2.length) (CanAlt.altWord X q₀ Bk (j + 1)).length = Bc' at *
    have hwin := win_stretch B1.word hpq1 hqX1 (i := Ac) (l := Bc' - Ac) (by omega) (by omega)
    rw [hQK] at hwin
    have hXW : win X ((Bk j).p + (Ac - A₁)) (Bc' - Ac) <:+: Wz := by
      have hsub := win_sub X (i := zf c) (l := Wz.length) (j := (Bk j).p + (Ac - A₁))
        (m := Bc' - Ac) (by omega) (by omega) hoz.end_le
      rw [hoz.win] at hsub
      exact hsub
    have hv : FracPower r (win (RankR.canRw T (RankR.tieCR T) X) Ac (Bc' - Ac)) := by
      rw [hwin]; exact S71.fracPower_infix hfr hXW
    have hcv := occ_cover hC hoc hr hv (by omega) (by rw [hττ, hrl, e1]; omega)
    have ov := OccAt.overlap hC hoc hoc' hlt hc1 hfc1 hc1 hfc1
    rw [Nat.min_self, hττ, ← hL, e1] at ov
    omega
  have hinj : Set.InjOn (fun c => E (zf c)) (Ls : Set ℕ) := by
    intro c hc c' hc' he
    have hz := E.injective he
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact inj_aux c c' hc hc' hz hlt
    · exact inj_aux c' c hc' hc hz.symm hlt
  have hcard : Ls.card ≤ Is.card := Finset.card_le_card_of_injOn _ hmaps hinj
  have heq : Is = Ls := Finset.eq_of_subset_of_card_le (by rw [hIs]; exact Finset.filter_subset _ _)
    hcard
  have hNL : N ∈ Ls := (memL N).2 ⟨hpos _ _ hN, hN1, hN2, wN, hN⟩
  rw [← heq, hIs, Finset.mem_filter] at hNL
  exact hNL.2

end Tower

end GapMid

end BurnsideOdd
