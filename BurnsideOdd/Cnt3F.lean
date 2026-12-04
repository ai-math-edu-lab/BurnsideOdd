import BurnsideOdd.Cnt3

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.Cnt3

open RankCtx Ind S71 S71b S71c S71d L510 GapMid Flank Cnt7

section SideF

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 1600000 in
theorem sideG4F (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1) (hτ : 5 ≤ τ)
    (hn : 36 * τ + 17 ≤ n) {L R R' : Wd m}
    (hX : L ++ R ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    (hA : L ++ R' ∈ (RankR.rankData T (RankR.tieCR T) dec).Can) {st p : ℕ} (hstp : st < p)
    (hst : ∀ Y : Wd m, Y <+: L → Y <+: RankR.canRw T (RankR.tieCR T) (L ++ R) →
      Y.length ≤ st)
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hAD : CertP.AltDecFull T (L ++ R) q₀ Bk)
    (F : ℕ ≃ ℕ) (Lv : ℕ → Prop) (hlab : ∀ x, Lv x → x ∈ labsX T (L ++ R))
    (hmono : ∀ x y, Lv x → Lv y → x < y → F x < F y)
    (hpre : ∀ x, Lv x → x < q₀ → F x = x)
    (hstart : 0 < (turnedX T (L ++ R)).length →
      F ((turnedX T (L ++ R)).getD 0 0) ≤ CertP.remPos (L ++ R) q₀ Bk 0)
    (hTr : TransportG T (L ++ R) F Lv) :
    ∃ e : ℕ, (p ≤ e → ZoneSide T (RankR.canRw T (RankR.tieCR T) (L ++ R)) st e) ∧
      (∀ s : Finset ℕ, (∀ y ∈ s, (∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ R) y o ∧
        y + o.length < L.length) ∧ ∃ a, Lv a ∧ e < F a ∧ a ≤ y) → s.card ≤ 2) ∧
      (∀ s : Finset ℕ, (∀ y ∈ s, ((∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ R) y o ∧
        y + o.length < L.length) ∧ ∃ a, Lv a ∧ e < F a ∧ a ≤ y) ∧
          ∃ j, j < (turnedX T (L ++ R)).length ∧ (turnedX T (L ++ R)).getD j 0 < y) →
        s.card ≤ 1) ∧
      (((∀ s : Finset ℕ, (∀ y ∈ s, ((∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ R) y o ∧
          y + o.length < L.length) ∧ ∃ a, Lv a ∧ e < F a ∧ a ≤ y) ∧ Lv y) → s.card ≤ 1) ∧
        (∀ s : Finset ℕ, (∀ y ∈ s, (((∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ R) y o ∧
          y + o.length < L.length) ∧ ∃ a, Lv a ∧ e < F a ∧ a ≤ y) ∧ Lv y) ∧
          ∃ j, j < (turnedX T (L ++ R)).length ∧ (turnedX T (L ++ R)).getD j 0 < y) →
            s.card = 0)) ∨
       (e = st ∧ 0 < (turnedX T (L ++ R)).length ∧
        (∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ R) ((turnedX T (L ++ R)).getD 0 0) o ∧
          (turnedX T (L ++ R)).getD 0 0 + o.length < L.length) ∧
        (∀ y, ((∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ R) y o ∧
          y + o.length < L.length) ∧ ∃ a, Lv a ∧ st < F a ∧ a ≤ y) →
            (turnedX T (L ++ R)).getD 0 0 ≤ y) ∧
        (¬ ∃ x₁ x₂ x₃ : ℕ, x₁ ∈ labsX T (L ++ R) ∧ x₂ ∈ labsX T (L ++ R) ∧
          x₃ ∈ labsX T (L ++ R) ∧ (turnedX T (L ++ R)).getD 0 0 ≤ x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
          EndIn (RankR.ctxR T) (5 * τ + 3) (L ++ R) L x₃) ∧
        ∀ (kind : Bool) (seq σ : List ℕ),
          (TState.ofWord (RankR.ctxR T) (5 * τ + 3) (L ++ R)).Cand (RankR.ctxR T) (RankR.thr n τ)
            RankR.mSeq kind seq σ → seq[0]? = some ((turnedX T (L ++ R)).getD 0 0) →
          (TState.ofWord (RankR.ctxR T) (5 * τ + 3) (L ++ R')).Cand (RankR.ctxR T) (RankR.thr n τ)
            RankR.mSeq kind seq σ)) ∧
      (p ≤ e → (∀ y, ((∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ R) y o ∧
          y + o.length < L.length) ∧ ∃ a, Lv a ∧ e < F a ∧ a ≤ y) → False) ∧
        0 < (turnedX T (L ++ R)).length ∧ F ((turnedX T (L ++ R)).getD 0 0) ≤ e) := by
  classical
  let _ := RankR.fbOrd m
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hκ : ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ) := by
    push_cast; linarith
  have HX := wordHyp_Z T hτ hκ hX
  have hθ1 : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3 := by rw [RankR.ctxR_τ]; omega
  have aend : ∀ a y o, Lv a → a ≤ y → OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ R) y o →
      y + o.length < L.length →
      ∃ oa, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ R) a oa ∧ a + oa.length < L.length := by
    intro a y o ha hay ho hyo
    rcases Nat.eq_or_lt_of_le hay with h | h
    · subst h; exact ⟨o, ho, hyo⟩
    · obtain ⟨oa, hoa⟩ := OccAt.of_label hC HX (hlab a ha)
      have := OccAt.lt_end hC hθ1 hoa ho h
      exact ⟨oa, hoa, by omega⟩
  have ylab : ∀ y o, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ R) y o → y ∈ labsX T (L ++ R) :=
    fun y o ho => occAt_mem hC HX ho
  have hpreC : (L ++ R).take q₀ <+: RankR.canRw T (RankR.tieCR T) (L ++ R) := by
    rcases Nat.eq_zero_or_pos (turnedX T (L ++ R)).length with h0 | ht
    · rw [hAD.1, h0]; simp [CanAlt.altWord]
    · obtain ⟨Rest, hW, -⟩ := canRw_GD T hC HX hX hAD ht
      exact ⟨(Bk 0).D ++ Rest, by rw [hW]; simp only [List.append_assoc]⟩
  have hq₀X : q₀ ≤ (L ++ R).length := by
    have := hpreC.length_le
    rw [List.length_take] at this
    rcases Nat.eq_zero_or_pos (turnedX T (L ++ R)).length with h0 | ht
    · rw [hAD.2.2.2.1 (List.length_eq_zero_iff.mpr (List.length_eq_zero_iff.mp h0))]
    · obtain ⟨w, Pp, Ss, hl, hPl⟩ := OccAt.of_label hC HX (SideSys.mem_canCfg.mp
        (show (turnedX T (L ++ R)).getD 0 0 ∈ turnedX T (L ++ R) by
          rw [CanAlt.getD_lt _ ht]; exact List.getElem_mem ht)).1
      obtain ⟨-, x, kk, y, b, -, ho⟩ := TState.ofWord_occ_of_long hC HX hl
      rw [hPl] at ho
      obtain ⟨hq₀, -⟩ := (hAD.2.2.2.2 ht).2 Pp x kk y Ss b ho
      have := congrArg List.length hl.1
      simp only [List.length_append] at this hq₀ ⊢
      have := TState.ofWord_occ hC HX ho
      obtain ⟨-, hl'⟩ := this
      have := congrArg List.length hl'.1
      simp only [List.length_append] at this
      omega
  have hmin : ∀ x, x < q₀ → x < L.length → x < st := by
    intro x h1 h2
    have hY1 : (L ++ R).take (x + 1) <+: L := by
      rw [List.take_append_of_le_length (by omega)]; exact List.take_prefix _ _
    have hY2 : (L ++ R).take (x + 1) <+: RankR.canRw T (RankR.tieCR T) (L ++ R) := by
      refine List.IsPrefix.trans ?_ hpreC
      have e : (L ++ R).take (x + 1) = ((L ++ R).take q₀).take (x + 1) := by
        rw [List.take_take]; congr 1; omega
      rw [e]; exact List.take_prefix _ _
    have := hst _ hY1 hY2
    rw [List.length_take] at this
    simp only [List.length_append] at this
    omega
  have empty_of : ∀ s : Finset ℕ, (∀ x ∈ s, False) → s.card ≤ 2 := by
    intro s h
    rw [Finset.eq_empty_of_forall_notMem h]; simp
  have empty_of1 : ∀ s : Finset ℕ, (∀ x ∈ s, False) → s.card ≤ 1 := by
    intro s h
    rw [Finset.eq_empty_of_forall_notMem h]; simp
  have empty_of0 : ∀ s : Finset ℕ, (∀ x ∈ s, False) → s.card = 0 := by
    intro s h
    rw [Finset.eq_empty_of_forall_notMem h]; simp
  rcases Nat.eq_zero_or_pos (turnedX T (L ++ R)).length with h0 | ht
  ·
    have hq : q₀ = (L ++ R).length :=
      hAD.2.2.2.1 h0
    have kill : ∀ y, ((∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ R) y o ∧
        y + o.length < L.length) ∧ ∃ a, Lv a ∧ st < F a ∧ a ≤ y) → False := by
      intro y hy
      obtain ⟨⟨o, ho, hend⟩, a, hl, he, hay⟩ := hy
      obtain ⟨oa, hoa, hena⟩ := aend a y o hl hay ho hend
      have hxL : a < L.length := by omega
      have hxq : a < q₀ := by rw [hq]; simp only [List.length_append]; omega
      have := hmin a hxq hxL
      rw [hpre a hl hxq] at he
      omega
    exact ⟨st, fun h => absurd h (by omega), fun s hs => empty_of s fun y hy => kill y (hs y hy),
      fun s hs => empty_of1 s fun y hy => kill y (hs y hy).1,
      Or.inl ⟨fun s hs => empty_of1 s fun y hy => kill y (hs y hy).1,
        fun s hs => empty_of0 s fun y hy => kill y (hs y hy).1.1⟩, fun h => absurd h (by omega)⟩
  have hu0mem : (turnedX T (L ++ R)).getD 0 0 ∈ turnedX T (L ++ R) := by
    rw [CanAlt.getD_lt _ ht]; exact List.getElem_mem ht
  obtain ⟨w, Pp, Ss, hl, hPl⟩ := OccAt.of_label hC HX (SideSys.mem_canCfg.mp hu0mem).1
  have hTu : Turned T (RankR.tieCR T) (L ++ R) Pp w Ss := ⟨hl, by rw [hPl]; exact hu0mem⟩
  have ho0 : OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ R) Pp.length w := ⟨Pp, Ss, hl, rfl⟩
  obtain ⟨-, x0, kk, y0, b0, -, hoc⟩ := TState.ofWord_occ_of_long hC HX hl
  rw [hPl] at hoc
  obtain ⟨-, D₁, hD₁s, hD₁⟩ := (hAD.2.2.2.2 ht).2 Pp x0 kk y0 Ss b0 hoc
  have htl : ((L ++ R).take q₀).length = q₀ := by rw [List.length_take]; omega
  have hq₀P : q₀ ≤ Pp.length := by
    have := congrArg List.length hD₁; simp only [List.length_append] at this; omega
  have hWG : L ++ R = (L ++ R).take q₀ ++ D₁ ++ (w ++ Ss) := by
    rw [← List.append_assoc, hD₁]; exact hl.1
  have lowx : ∀ x o, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ R) x o → x < Pp.length → x < q₀ := by
    intro x o ho hx
    by_contra hq
    push Not at hq
    have := first_le_shift T hC hWG hD₁s (by rw [htl]; exact hq)
      (by have := congrArg List.length hD₁; simp only [List.length_append] at this; omega) ho ho0
    omega
  have hge : ∀ y, ((∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ R) y o ∧
      y + o.length < L.length) ∧ ∃ a, Lv a ∧ st < F a ∧ a ≤ y) → Pp.length ≤ y := by
    rintro y ⟨⟨o, ho, hend⟩, a, hla, he, hay⟩
    obtain ⟨oa, hoa, hena⟩ := aend a y o hla hay ho hend
    by_contra hx
    push Not at hx
    have hxq := lowx a oa hoa (by omega)
    have := hmin a hxq (by omega)
    rw [hpre a hla hxq] at he
    omega
  have hσs : (turnedX T (L ++ R)).Pairwise (· < ·) := S71c.canCfgW_sorted hC HX _ _ _
  have hPj : ∀ j, j < (turnedX T (L ++ R)).length → Pp.length ≤ (turnedX T (L ++ R)).getD j 0 := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [hPl, h]
    · rw [hPl]; exact (CertP.getD_lt_getD hσs h hj).le
  rcases Nat.lt_or_ge (Pp.length + w.length) L.length with hPu | hPu
  swap
  ·
    have kill : ∀ y, ((∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ R) y o ∧
        y + o.length < L.length) ∧ ∃ a, Lv a ∧ st < F a ∧ a ≤ y) → False := by
      intro y hy
      have h1 := hge y hy
      obtain ⟨⟨o, ho, hend⟩, -⟩ := hy
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · subst h
        have := OccAt.unique ho ho0
        subst this
        omega
      · have := OccAt.lt_end hC hθ1 ho0 ho h
        omega
    exact ⟨st, fun h => absurd h (by omega), fun s hs => empty_of s fun y hy => kill y (hs y hy),
      fun s hs => empty_of1 s fun y hy => kill y (hs y hy).1,
      Or.inl ⟨fun s hs => empty_of1 s fun y hy => kill y (hs y hy).1,
        fun s hs => empty_of0 s fun y hy => kill y (hs y hy).1.1⟩, fun h => absurd h (by omega)⟩
  obtain ⟨HA, hfix⟩ := FloorWide.W.N37.W.N37.S.GapMid.canon_data T dec hT hodd hτ hn hA
  by_cases hR : ∀ (kind : Bool) (seq σ : List ℕ),
      (TState.ofWord (RankR.ctxR T) (5 * τ + 3) (L ++ R)).Cand (RankR.ctxR T) (RankR.thr n τ)
        RankR.mSeq kind seq σ → seq[0]? = some Pp.length →
      (TState.ofWord (RankR.ctxR T) (5 * τ + 3) (L ++ R')).Cand (RankR.ctxR T) (RankR.thr n τ)
        RankR.mSeq kind seq σ
  · by_cases h2 : ∃ x₁ x₂ x₃ : ℕ, x₁ ∈ labsX T (L ++ R) ∧ x₂ ∈ labsX T (L ++ R) ∧
        x₃ ∈ labsX T (L ++ R) ∧ Pp.length ≤ x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
        EndIn (RankR.ctxR T) (5 * τ + 3) (L ++ R) L x₃
    swap
    ·
      refine ⟨st, fun h => absurd h (by omega), fun s hs => ?_, fun s hs => ?_,
        Or.inr ⟨rfl, ht, ⟨w, by rw [← hPl]; exact ho0, by rw [← hPl]; exact hPu⟩,
          fun y hy => by rw [← hPl]; exact hge y hy, fun h => h2 (by rw [hPl]; exact h),
          fun kind seq σ hc h0 => hR kind seq σ hc (by rw [hPl]; exact h0)⟩, fun h => absurd h (by omega)⟩
      · apply card_le_two_of
        intro a ha b hb c hc hab hbc
        obtain ⟨⟨oa, hoa, -⟩, -⟩ := hs a ha
        obtain ⟨⟨ob, hob, -⟩, -⟩ := hs b hb
        obtain ⟨⟨oc, hoc', henc⟩, -⟩ := hs c hc
        exact h2 ⟨a, b, c, ylab a oa hoa, ylab b ob hob, ylab c oc hoc', hge a (hs a ha),
          hab, hbc, endIn_of_occ T hoc' henc⟩
      · have key : ∀ a b, a ∈ s → b ∈ s → a < b → False := by
          intro a b ha hb hab
          obtain ⟨⟨⟨oa, hoa, -⟩, -⟩, ja, hja, hjalt⟩ := hs a ha
          obtain ⟨⟨⟨ob, hob, hend⟩, -⟩, -⟩ := hs b hb
          have h0le := hPj ja hja
          exact h2 ⟨Pp.length, a, b, occAt_mem hC HX ho0, ylab a oa hoa, ylab b ob hob, le_rfl,
            by omega, hab, endIn_of_occ T hob hend⟩
        apply Finset.card_le_one.mpr
        intro a ha b hb
        by_contra hab
        rcases Nat.lt_or_gt_of_ne hab with h | h
        · exact key a b ha hb h
        · exact key b a hb ha h
    exfalso
    obtain ⟨x₁, x₂, x₃, -, hx₂, -, h1, h12, h23, v₃, S₃, hl₃, he₃⟩ := h2
    obtain ⟨v₂, ho₂⟩ := OccAt.of_label hC HX hx₂
    have hx₃len : ((L ++ R).take x₃).length = x₃ := by
      rw [List.length_take]; simp only [List.length_append]; omega
    have ho₃ : OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ R) x₃ v₃ := ⟨_, S₃, hl₃, hx₃len⟩
    have hPl' : Pp.length ∈ labsX T (L ++ R) := occAt_mem hC HX ho0
    obtain ⟨q, j, hq, hj, w', S', hlw, hwe⟩ := twoAfter_of hC HX hPl' ho₂ ho₃ (by omega) h23 he₃
    have hjX : EndIn (RankR.ctxR T) (5 * τ + 3) (L ++ R) L j := ⟨w', S', hlw, hwe⟩
    obtain ⟨S'', hl'⟩ := L519.longOcc_common_prefix (R' := R') hTu.1 hPu
    obtain ⟨h1', -, -⟩ := RankR.thr_ok (by omega : 4 ≤ τ) (by omega : 32 * τ + 14 ≤ n)
    have K := RankR.ctxR_std T (by omega) (by omega)
    have htie : RankR.tieCR T (L ++ R') Pp.length = RankR.tieCR T (L ++ R) Pp.length :=
      tieC_prefix K HX HA hq hj hjX
        (by rw [RankR.ctxR_n, RankR.ctxR_S, RankR.ctxR_τ]; exact h1') hR hTu.1 hl' rfl
    have key := canCfgW_prefix K HX HA hq hj hjX hR htie
    rw [hfix] at key
    exact List.not_mem_nil (key.mp hTu.2)
  push Not at hR
  obtain ⟨kind, seq, σ, hc, h0s, hnc⟩ := hR
  have hgap := FloorWide.W.N37.W.N37.S.GapMid.candGap1 T dec hT hodd hτ hn hκ hX hA hc hnc
  have hlen2 : 2 ≤ seq.length := hc.common.two
  have hseqs : seq.Pairwise (· < ·) :=
    (TState.ofWord_sorted hC HX).sublist hc.common.consecutive.sublist
  have hpt0 : pt seq 0 = Pp.length := by simp [pt, h0s]
  have le_last : ∀ x, x ∈ labsX T (L ++ R) →
      (∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ R) x o ∧ x + o.length < L.length) →
      x ≤ pt seq (seq.length - 1) := by
    intro x hx ⟨o, ho, hend⟩
    by_contra hc'
    push Not at hc'
    exact hgap ⟨x, hx, hc', endIn_of_occ T ho hend⟩
  by_cases hb : 2 < seq.length ∨ Lv (pt seq 1)
  swap
  ·
    push Not at hb
    have hallG : ∀ y, ((∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ R) y o ∧
        y + o.length < L.length) ∧ ∃ a, Lv a ∧ st < F a ∧ a ≤ y) →
        y = Pp.length ∨ y = pt seq 1 := by
      intro y hy
      have h1 := hge y hy
      obtain ⟨⟨o, ho, hend⟩, -⟩ := hy
      have h2' := le_last y (ylab y o ho) ⟨o, ho, hend⟩
      obtain ⟨l, hl, hlx'⟩ := cand_contig T hC HX hc (ylab y o ho) (i := 0) (j := seq.length - 1)
        (by omega) (by omega) (by rw [hpt0]; exact h1) h2'
      rcases Nat.lt_or_ge l 1 with h | h
      · left; rw [← hlx', show l = 0 by omega, hpt0]
      · right; rw [← hlx', show l = 1 by omega]
    have hall1G : ∀ y, ((∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ R) y o ∧
        y + o.length < L.length) ∧ ∃ a, Lv a ∧ st < F a ∧ a ≤ y) →
        (∃ j, j < (turnedX T (L ++ R)).length ∧ (turnedX T (L ++ R)).getD j 0 < y) →
        y = pt seq 1 := by
      intro y hy1 ⟨j, hj, hjy⟩
      have h1 := hge y hy1
      obtain ⟨⟨o, ho, hend⟩, -⟩ := hy1
      have h2' := le_last y (ylab y o ho) ⟨o, ho, hend⟩
      obtain ⟨l, hl, hlx'⟩ := cand_contig T hC HX hc (ylab y o ho) (i := 0) (j := seq.length - 1)
        (by omega) (by omega) (by rw [hpt0]; exact h1) h2'
      have hPjj := hPj j hj
      rcases Nat.lt_or_ge l 1 with h | h
      · exfalso
        have e0 : l = 0 := by omega
        rw [e0, hpt0] at hlx'
        omega
      · rw [← hlx', show l = 1 by omega]
    refine ⟨st, fun h => absurd h (by omega), fun s hs => ?_, fun s hs => ?_,
      Or.inl ⟨fun s hs => ?_, fun s hs => ?_⟩, fun h => absurd h (by omega)⟩
    · have hsub : s ⊆ {Pp.length, pt seq 1} := by
        intro y hy
        rcases hallG y (hs y hy) with h | h <;> simp [h]
      have := Finset.card_le_card hsub
      have h2c : ({Pp.length, pt seq 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
      omega
    · have hsub : s ⊆ {pt seq 1} := fun y hy => by
        rw [Finset.mem_singleton]; exact hall1G y (hs y hy).1 (hs y hy).2
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      exact this
    · have hsub : s ⊆ {Pp.length} := fun y hy => by
        rw [Finset.mem_singleton]
        rcases hallG y (hs y hy).1 with h | h
        · exact h
        · exact absurd (show Lv (pt seq 1) by rw [← h]; exact (hs y hy).2) hb.2
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      exact this
    · exact empty_of0 s fun y hy => hb.2 (by
        rw [← hall1G y (hs y hy).1.1 (hs y hy).2]; exact (hs y hy).1.2)
  have h0s' : seq[0]? = some ((turnedX T (L ++ R)).getD 0 0) := by rw [h0s, hPl]
  obtain ⟨kind', seq', σ', HC, hc', hM⟩ := hTr ht kind seq σ hc h0s' hb
  have hsort' : seq'.Pairwise (· < ·) :=
    (TState.ofWord_sorted hC HC).sublist hc'.common.consecutive.sublist
  set e := pt seq' (seq'.length - 1) with he
  have hfirst' : pt seq' 0 = F Pp.length := by
    rcases hM with ⟨hp, -⟩ | ⟨hp, -, h3, -⟩
    · exact CertM.pt_zero_of_prefix h0s hp
    · refine CertM.pt_zero_of_prefix ?_ hp
      rw [List.getElem?_dropLast]; simp [show 0 < seq.length - 1 by omega, h0s]
  have hzone : ZoneSide T (RankR.canRw T (RankR.tieCR T) (L ++ R)) st e := by
    obtain ⟨Rest, hW, hDs⟩ := canRw_GD T hC HX hX hAD ht
    have hpre' : (L ++ R).take q₀ <+: L := by
      rw [List.take_append_of_le_length (by omega)]; exact List.take_prefix _ _
    have hGst := hst _ hpre' hpreC
    have hrem : CertP.remPos (L ++ R) q₀ Bk 0 = q₀ + (Bk 0).D.length := by
      unfold CertP.remPos
      rw [GapMid.altLen_zero _ _ _ hq₀X]
    refine ⟨(L ++ R).take q₀, (Bk 0).D, Rest, kind', seq', σ', hW, hDs,
      by rw [htl] at hGst ⊢; exact hGst, HC, hc', ?_, le_rfl⟩
    rw [htl, ← hrem, hfirst', hPl]
    exact hstart ht
  have hflank : F ((turnedX T (L ++ R)).getD 0 0) ≤ e := by
    rw [← hPl, ← hfirst', he]
    exact S71c.pt_le hsort' (Nat.zero_le _) (by have := hc'.common.two; omega)
  suffices kill : ∀ y, ((∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ R) y o ∧
      y + o.length < L.length) ∧ ∃ a, Lv a ∧ e < F a ∧ a ≤ y) → False from
    ⟨e, fun _ => hzone, fun s hs => empty_of s fun y hy => kill y (hs y hy),
      fun s hs => empty_of1 s fun y hy => kill y (hs y hy).1,
      Or.inl ⟨fun s hs => empty_of1 s fun y hy => kill y (hs y hy).1,
        fun s hs => empty_of0 s fun y hy => kill y (hs y hy).1.1⟩, fun _ => ⟨kill, ht, hflank⟩⟩
  intro y hy
  obtain ⟨⟨o, ho, hend⟩, a, hla, hea, hay⟩ := hy
  have hyl := le_last y (ylab y o ho) ⟨o, ho, hend⟩
  have hal : a ≤ pt seq (seq.length - 1) := le_trans hay hyl
  have below : ∀ a', Lv a' → F a' ∈ seq' → a ≤ a' → False := by
    intro a' ha' hmem hxa
    have h1 : F a ≤ F a' := by
      rcases Nat.eq_or_lt_of_le hxa with h | h
      · rw [h]
      · exact (hmono a a' hla ha' h).le
    have := CertM.le_pt_last hsort' hmem
    omega
  rcases hM with ⟨hp, hlive⟩ | ⟨hp, hlive, h3, hdead⟩
  · have hmem : pt seq (seq.length - 1) ∈ seq := S71c.pt_mem (by omega)
    exact below _ (hlive _ hmem) (hp.subset (List.mem_map_of_mem hmem)) hal
  · have hidx : seq.length - 2 < seq.dropLast.length := by
      rw [List.length_dropLast]; omega
    have hdl : pt seq.dropLast (seq.length - 2) = pt seq (seq.length - 2) := by
      simp only [pt]
      rw [List.getElem?_dropLast]
      simp [show seq.length - 2 < seq.length - 1 by omega]
    have hmem : pt seq (seq.length - 2) ∈ seq.dropLast := by
      rw [← hdl]; exact S71c.pt_mem hidx
    rcases Nat.lt_or_ge (pt seq (seq.length - 2)) a with h | h
    · obtain ⟨l, hl, hlx'⟩ := cand_contig T hC HX hc (hlab a hla) (i := seq.length - 2)
        (j := seq.length - 1) (by omega) (by omega) h.le hal
      rcases Nat.lt_or_ge l (seq.length - 1) with hl1 | hl1
      · have := pt_le_pt hseqs (show l ≤ seq.length - 2 by omega) (by omega)
        omega
      · rw [show l = seq.length - 1 by omega] at hlx'
        rw [hlx'] at hdead
        exact hdead hla
    · exact below _ (hlive _ hmem) (hp.subset (List.mem_map_of_mem hmem)) h

theorem sideA1F (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1) (hτ : 5 ≤ τ)
    (hn : 36 * τ + 17 ≤ n) {L R R' : Wd m}
    (hX : L ++ R ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    (hA : L ++ R' ∈ (RankR.rankData T (RankR.tieCR T) dec).Can) {st p : ℕ} (hstp : st < p)
    (hst : ∀ Y : Wd m, Y <+: L → Y <+: RankR.canRw T (RankR.tieCR T) (L ++ R) →
      Y.length ≤ st)
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hAD : CertP.AltDecFull T (L ++ R) q₀ Bk)
    (F : ℕ ≃ ℕ) (Lv : ℕ → Prop) (hlab : ∀ x, Lv x → x ∈ labsX T (L ++ R))
    (hmono : ∀ x y, Lv x → Lv y → x < y → F x < F y)
    (hpre : ∀ x, Lv x → x < q₀ → F x = x)
    (hstart : 0 < (turnedX T (L ++ R)).length →
      F ((turnedX T (L ++ R)).getD 0 0) ≤ CertP.remPos (L ++ R) q₀ Bk 0)
    (hTr : TransportG T (L ++ R) F Lv) :
    ∃ e : ℕ, (p ≤ e → ZoneSide T (RankR.canRw T (RankR.tieCR T) (L ++ R)) st e) ∧
      (∀ s : Finset ℕ, (∀ y ∈ s, ((∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ R) y o ∧
          y + o.length < L.length) ∧ ∃ a, Lv a ∧ e < F a ∧ a ≤ y) ∧ Lv y) → s.card ≤ 1) ∧
      (∀ s : Finset ℕ, (∀ y ∈ s, (((∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ R) y o ∧
          y + o.length < L.length) ∧ ∃ a, Lv a ∧ e < F a ∧ a ≤ y) ∧ Lv y) ∧
          ∃ j, j < (turnedX T (L ++ R)).length ∧ (turnedX T (L ++ R)).getD j 0 < y) →
            s.card = 0) ∧
      (p ≤ e → (∀ y, ((∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ R) y o ∧
          y + o.length < L.length) ∧ ∃ a, Lv a ∧ e < F a ∧ a ≤ y) → False) ∧
        0 < (turnedX T (L ++ R)).length ∧ F ((turnedX T (L ++ R)).getD 0 0) ≤ e) := by
  classical
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hκ : ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ) := by
    push_cast; linarith
  have HX := wordHyp_Z T hτ hκ hX
  have hθ1 : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3 := by rw [RankR.ctxR_τ]; omega
  obtain ⟨e, hZ, -, -, hbr, hNT⟩ := sideG4F T dec hT hodd hτ hn hX hA hstp hst
    hAD F Lv hlab hmono hpre hstart hTr
  rcases hbr with ⟨h1, h0⟩ | ⟨he, ht, hu, hge, -, htr⟩
  · exact ⟨e, hZ, h1, h0, hNT⟩
  subst he
  have hsort := TState.ofWord_sorted hC HX
  have hu0L : (turnedX T (L ++ R)).getD 0 0 ∈ labsX T (L ++ R) :=
    turned_mem_labels T (CertP.getD_mem ht)
  have keyA : ∀ x, ((∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ R) x o ∧
      x + o.length < L.length) ∧ ∃ a, Lv a ∧ e < F a ∧ a ≤ x) →
      x = (turnedX T (L ++ R)).getD 0 0 := by
    intro x hx
    have h1 := hge x hx
    obtain ⟨⟨o, ho, hend⟩, -⟩ := hx
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · exact h.symm
    · exfalso
      have hxL : x ∈ labsX T (L ++ R) := occAt_mem hC HX ho
      obtain ⟨y, hy'⟩ := L510.exists_succOf_of_before _ (TC.before_of_lt _ hsort hu0L hxL h)
      have hyx := (CertM.succOf_lt_le _ hsort hy').2 x hxL h
      obtain ⟨oy, hoy⟩ := OccAt.of_label hC HX (succOf_mem _ hy')
      have hendy : y + oy.length < L.length := by
        rcases Nat.eq_or_lt_of_le hyx with e | e
        · subst e
          rw [OccAt.unique hoy ho]; exact hend
        · have := OccAt.lt_end hC hθ1 hoy ho e
          omega
      exact Cnt7.noY T dec hT hodd hτ hn hX hA ht hu htr hy' (endIn_of_occ T hoy hendy)
  have hσs : (turnedX T (L ++ R)).Pairwise (· < ·) := S71c.canCfgW_sorted hC HX _ _ _
  refine ⟨e, hZ, fun s hs => ?_, fun s hs => ?_, hNT⟩
  · apply Finset.card_le_one.mpr
    intro a ha b hb
    rw [keyA a (hs a ha).1, keyA b (hs b hb).1]
  · rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨⟨hc, -⟩, j, hj, hjx⟩ := hs x hx
    have e := keyA x hc
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; omega
    · have := CertP.getD_lt_getD hσs hpos hj
      omega

end SideF

end BurnsideOdd.Cnt3
