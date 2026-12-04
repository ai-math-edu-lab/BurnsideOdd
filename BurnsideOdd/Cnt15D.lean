import BurnsideOdd.Cnt15C

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Cnt15

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp Cnt11 Flank CntBaseF Cnt8 Seam3 Sh719 RunCls
open Cnt6 Cnt3 CntMid

section NTX

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def AllShiftNT4P : Prop :=
  ∀ (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {X : Wd m}
      (hXd : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
      {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
      (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
      (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
        (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
      {eA f BT : ℕ}
      (hQ : ∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T X x ∧ eA < E x ∧
        ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (E x) w ∧
          E x + w.length < f) → s.card ≤ 5)
      {Pre V Post u : Wd m} {Nw p s t : ℕ}
      (hCe : RankR.canRw T (RankR.tieCR T) X = Pre ++ (List.replicate Nw V).flatten ++ Post)
      (hVl : 0 < V.length) (hp : Pre.length < p)
      (hend : p + t * V.length + u.length < Pre.length + Nw * V.length) (hst3 : s + 3 ≤ t)
      (hshort : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
        Pre.length < c → c + w.length < Pre.length + Nw * V.length → w.length < 2 * V.length)
      (hocc : ∀ i, s ≤ i → i ≤ t →
        OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (p + i * V.length) u)
      (hall : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
        p + s * V.length ≤ c → c + w.length ≤ p + t * V.length + u.length →
          c % V.length = p % V.length)
      (hsA : eA < p + s * V.length) (htB : p + t * V.length + u.length < f)
      (hNT : ∀ s' : Finset ℕ, (∀ x ∈ s', (∃ w r : Wd m, OccAt (RankR.ctxR T) (5 * τ + 3) X x w ∧
        r ∈ (RankR.ctxR T).Root ∧ FracPower r w ∧
        n * r.length < w.length + (13 * τ + 6) * r.length) ∧
        ∃ i, i < (turnedX T X).length ∧ x = (turnedX T X).getD i 0 ∧
          OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (E x) u) →
        s'.card ≤ BT) (hBT : 1 ≤ BT) (hBT1 : BT ≤ 1)
      (hQL : ∀ j, j < (turnedX T X).length → E ((turnedX T X).getD j 0) ≤ eA →
        ∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T X x ∧ eA < E x ∧
          ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (E x) w ∧
            E x + w.length < f) → s.card + 1 ≤ 5)
      (hQR : ∀ j, j < (turnedX T X).length → ∀ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
          (RankR.canRw T (RankR.tieCR T) X) (E ((turnedX T X).getD j 0)) wj →
        f ≤ E ((turnedX T X).getD j 0) + wj.length →
        ∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T X x ∧ eA < E x ∧
          ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (E x) w ∧
            E x + w.length < f) → s.card + 1 ≤ 5)
      (hQLR : ∀ i, i < (turnedX T X).length → E ((turnedX T X).getD i 0) ≤ eA →
        ∀ j, j < (turnedX T X).length → ∀ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
          (RankR.canRw T (RankR.tieCR T) X) (E ((turnedX T X).getD j 0)) wj →
        f ≤ E ((turnedX T X).getD j 0) + wj.length →
        ∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T X x ∧ eA < E x ∧
          ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (E x) w ∧
            E x + w.length < f) → s.card + 2 ≤ 5)
      (hsm : ∃ ρ ∈ (RankR.ctxR T).Root, FracPower ρ u ∧ u.length < (9 * τ + 5) * ρ.length)
      (hloA : Pre.length ≤ eA) (hfB : f ≤ Pre.length + Nw * V.length)
      (hEarly : ¬ EarlyNew T X E Pre.length p V.length s t)
    (_hQ3 : ∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T X x ∧ eA < E x ∧
        ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (E x) w ∧
          E x + w.length < f) → s.card ≤ 3)
    (_hLF : (∃ j, j < (turnedX T X).length ∧ E ((turnedX T X).getD j 0) ≤ eA))
    (_hRF : (∃ j, j < (turnedX T X).length ∧ ∃ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
        (RankR.canRw T (RankR.tieCR T) X) (E ((turnedX T X).getD j 0)) wj ∧
        f ≤ E ((turnedX T X).getD j 0) + wj.length))
    (_hnx : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
      (p + (t + 1) * V.length) u)
    (_hnx2 : p + (t + 1) * V.length + u.length < Pre.length + Nw * V.length)
    (_hp0 : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) p u)
    (_hpA : p ≤ eA),
    t + 1 - s ≤ 4

set_option maxHeartbeats 16000000 in
theorem allShiftNT4P_holds : AllShiftNT4P T := by
  intro hτ hn X hXd q₀ Bk hA hS E HT eA f BT hQ Pre V Post u Nw p s t hCe hVl hp hend hst3 hshort
    hocc hall hsA htB hNT hBT hBT1 hQL hQR hQLR hsm hloA hfB hEarly hQ3 hLF hRF hnx hnx2 hp0 hpA
  classical
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) :=
    scan_mono (by push_cast; linarith) hXd
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have HCw : (RankR.ctxR T).WordHyp (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) := HR.canR
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hσs : (turnedX T X).Pairwise (· < ·) := S71c.canCfgW_sorted hC HX _ _ _
  have hlive : ∀ i, i < (turnedX T X).length → CertM.LiveT T X ((turnedX T X).getD i 0) :=
    fun i hi =>
      CertM.live_turned_tower T (by omega) (by omega) (RankR.tieCR T) hX (CertP.getD_mem hi) _
  have Tmono : ∀ i i', i ≤ i' → i' < (turnedX T X).length →
      E ((turnedX T X).getD i 0) ≤ E ((turnedX T X).getD i' 0) := by
    intro i i' h hi'
    rcases Nat.eq_or_lt_of_le h with h | h
    · rw [h]
    · exact (HT.1.mono _ _ (hlive i (by omega)) (hlive i' hi')
        (CertP.getD_lt_getD hσs h hi')).le
  have hpos : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
      c < (RankR.canRw T (RankR.tieCR T) X).length := by
    intro c w ho
    have he := ho.end_le
    obtain ⟨aE, haE, -, hθE⟩ := ho.root
    have := (hC.root_primitive aE haE).length_pos
    have : 0 < (5 * τ + 3) * aE.length := Nat.mul_pos (by omega) this
    omega
  have Tocc : ∀ i, i < (turnedX T X).length → ∃ w,
      OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
        (E ((turnedX T X).getD i 0)) w :=
    fun i hi => OccAt.of_label hC HCw (HT.1.mem _ (hlive i hi)).2
  have between : ∀ i₁ i₂ c w, s ≤ i₁ → i₂ ≤ t →
      OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
      p + i₁ * V.length < c → c < p + i₂ * V.length → ∃ i, i₁ < i ∧ i < i₂ ∧ c = p + i * V.length ∧ w = u := by
    intro i₁ i₂ c w hs1 ht2 hc hlt1 hlt2
    have h12 : i₁ < i₂ := Nat.lt_of_mul_lt_mul_right (a := V.length) (by omega)
    have ho2 := hocc i₂ (by omega) ht2
    obtain ⟨ρw, hρw, hfw, -⟩ := hc.root
    obtain ⟨ρu, hρu, hfu, hθu⟩ := ho2.root
    have ov := hc.overlap hC ho2 hlt2 hρw hfw hρu hfu
    have hm1 : ((RankR.ctxR T).τ + 1) * min ρw.length ρu.length ≤ (τ + 1) * ρu.length := by
      rw [hττ]; exact Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
    have hm2 : (τ + 1) * ρu.length ≤ (5 * τ + 3) * ρu.length := Nat.mul_le_mul_right _ (by omega)
    have hm3 : i₂ * V.length ≤ t * V.length := Nat.mul_le_mul_right _ ht2
    have hm4 : s * V.length ≤ i₁ * V.length := Nat.mul_le_mul_right _ hs1
    have hmod := hall c w hc (by omega) (by omega)
    have hdvd : V.length ∣ c - p := (Nat.modEq_iff_dvd' (by omega)).mp (show Nat.ModEq V.length p c from hmod.symm)
    have hce : c = p + (c - p) / V.length * V.length := by
      have := Nat.div_mul_cancel hdvd
      omega
    have hi1 : i₁ < (c - p) / V.length := Nat.lt_of_mul_lt_mul_right (a := V.length) (by omega)
    have hi2 : (c - p) / V.length < i₂ := Nat.lt_of_mul_lt_mul_right (a := V.length) (by omega)
    refine ⟨(c - p) / V.length, hi1, hi2, hce, ?_⟩
    have hoi := hocc ((c - p) / V.length) (by omega) (by omega)
    rw [← hce] at hoi
    exact OccAt.unique hc hoi
  have hex : ∀ N, ∃ i, i = (turnedX T X).length ∨
      (i < (turnedX T X).length ∧ N ≤ E ((turnedX T X).getD i 0)) :=
    fun N => ⟨_, Or.inl rfl⟩
  set G : ℕ → ℕ := fun N => Nat.find (hex N) with hG
  have G1 : ∀ N, G N ≤ (turnedX T X).length := fun N => Nat.find_min' (hex N) (Or.inl rfl)
  have G2 : ∀ N i, i < G N → i < (turnedX T X).length → E ((turnedX T X).getD i 0) < N := by
    intro N i hi hit
    have := Nat.find_min (hex N) hi
    push Not at this
    exact this.2 hit
  have G3 : ∀ N, G N < (turnedX T X).length → N ≤ E ((turnedX T X).getD (G N) 0) := by
    intro N h
    rcases Nat.find_spec (hex N) with h' | h'
    · exact absurd h' (by simp only [hG] at h; omega)
    · exact h'.2
  have Gmono : ∀ N N', N ≤ N' → G N ≤ G N' := by
    intro N N' h
    apply Nat.find_min' (hex N)
    rcases Nat.find_spec (hex N') with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h'.1, le_trans h h'.2⟩
  have gpos : ∀ N w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) N w →
      (¬ ∃ x, CertM.LiveT T X x ∧ E x = N) →
      (G N = 0 → N < q₀) ∧ (0 < G N → (CanAlt.altWord X q₀ Bk (G N - 1)).length ≤ N ∧
        N < (CanAlt.altWord X q₀ Bk (G N)).length) := by
    intro N w hN hnew
    have hNe : ∀ i, i < (turnedX T X).length → N ≠ E ((turnedX T X).getD i 0) :=
      fun i hi he => hnew ⟨_, hlive i hi, he.symm⟩
    have hNC := hpos N w hN
    have hq0 : (CanAlt.altWord X q₀ Bk 0).length ≤ q₀ := by simp [CanAlt.altWord]
    constructor
    · intro h0
      rcases Nat.eq_zero_or_pos (turnedX T X).length with ht0 | ht0
      · have hCw : RankR.canRw T (RankR.tieCR T) X = CanAlt.altWord X q₀ Bk 0 := by
          rw [hA.1, ht0]
        rw [hCw] at hNC
        omega
      · have hle := G3 N (by omega)
        rw [h0] at hle
        have hlt : N < E ((turnedX T X).getD 0 0) := lt_of_le_of_ne hle (hNe 0 ht0)
        by_contra hge
        exact CorrT.lab_before_img T (by omega) (by omega) hX hA hS HT ht0 hN (by omega) hlt
    · intro hg
      have hgt := G1 N
      have h1 := G2 N (G N - 1) (by omega) (by omega)
      constructor
      · by_contra hlt
        exact no_after T (by omega) (by omega) hX hA hS HT (i := G N - 1) (by omega) hN h1
          (by unfold CertP.remPos; omega)
      · rcases Nat.lt_or_ge (G N) (turnedX T X).length with hgl | hgl
        · have hle := G3 N hgl
          have hlt : N < E ((turnedX T X).getD (G N) 0) := lt_of_le_of_ne hle (hNe _ hgl)
          by_contra hge
          exact CorrT.lab_before_img T (by omega) (by omega) hX hA hS HT hgl hN (by omega) hlt
        · have e : G N = (turnedX T X).length := by omega
          rw [e, ← hA.1]
          exact hNC
  clear_value G
  have NL : ∀ y w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) y w →
      (¬ ∃ x, CertM.LiveT T X x ∧ E x = y) →
      CertM.NewLab (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) E
        (CertM.LiveT T X) y :=
    fun y w ho hn => ⟨OccAt.mem_labels hC HCw ho, hn⟩
  have gap2 : ∀ g (s' : Finset ℕ), (∀ c ∈ s', (∃ w, OccAt (RankR.ctxR T) (5 * τ + 3)
      (RankR.canRw T (RankR.tieCR T) X) c w) ∧ (¬ ∃ x, CertM.LiveT T X x ∧ E x = c) ∧
        G c = g) → s'.card ≤ 2 := by
    intro g s' hs'
    apply card_le_two_of
    intro a ha b hb c hc hab hbc
    obtain ⟨⟨wa, hoa⟩, na, ga⟩ := hs' a ha
    obtain ⟨⟨wb, hob⟩, nb, gb⟩ := hs' b hb
    obtain ⟨⟨wc, hoc⟩, nc, gc⟩ := hs' c hc
    rcases Nat.eq_zero_or_pos g with h0 | hg
    · have hb0 := (gpos b wb hob nb).1 (by rw [gb, h0])
      exact CorrT.newLab_prefix T (by omega) (by omega) hX hA hS HT
        ⟨a, b, hab, hb0, NL a wa hoa na, NL b wb hob nb⟩
    · have pa := (gpos a wa hoa na).2 (by omega)
      have pc := (gpos c wc hoc nc).2 (by omega)
      rw [ga] at pa
      rw [gc] at pc
      have hg1 := G1 a
      rw [ga] at hg1
      exact CorrT.newLab_block T (by omega) (by omega) hX hA hS HT (j := g - 1) (by omega)
        ⟨a, b, c, hab, hbc, pa.1, by rw [show g - 1 + 1 = g by omega]; exact pc.2,
          NL a wa hoa na, NL b wb hob nb, NL c wc hoc nc⟩
  obtain ⟨S₁, hS₁⟩ : ∃ S : Finset ℕ, S = (Finset.Icc s t).image (fun i => p + i * V.length) :=
    ⟨_, rfl⟩
  have hinj : Function.Injective (fun i => p + i * V.length) := by
    intro i j h
    simp only at h
    exact Nat.eq_of_mul_eq_mul_right hVl (by omega)
  have hcardS : S₁.card = t + 1 - s := by
    rw [hS₁, Finset.card_image_of_injective _ hinj, Nat.card_Icc]
  have memS : ∀ c, c ∈ S₁ ↔ ∃ i, s ≤ i ∧ i ≤ t ∧ p + i * V.length = c := by
    intro c
    rw [hS₁, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, e⟩
      rw [Finset.mem_Icc] at hi
      exact ⟨i, hi.1, hi.2, e⟩
    · rintro ⟨i, h1, h2, e⟩
      exact ⟨i, Finset.mem_Icc.mpr ⟨h1, h2⟩, e⟩
  obtain ⟨Si, hSi⟩ : ∃ S : Finset ℕ, S = S₁.filter (fun c => ∃ x, CertM.LiveT T X x ∧ E x = c) :=
    ⟨_, rfl⟩
  obtain ⟨Sn, hSn⟩ : ∃ S : Finset ℕ,
      S = S₁.filter (fun c => ¬ ∃ x, CertM.LiveT T X x ∧ E x = c) := ⟨_, rfl⟩
  have hsplit : Si.card + Sn.card = S₁.card := by
    rw [hSi, hSn]; exact Finset.card_filter_add_card_filter_not _
  have hcI : Si.card ≤ 5 := by
    rw [← Finset.card_image_of_injective Si E.symm.injective]
    apply hQ
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    rw [hSi, Finset.mem_filter, memS] at hc
    obtain ⟨⟨i, h1, h2, rfl⟩, y, hy, hey⟩ := hc
    rw [Equiv.apply_symm_apply]
    have hsy : E.symm (p + i * V.length) = y := by rw [← hey, Equiv.symm_apply_apply]
    have m1 : s * V.length ≤ i * V.length := Nat.mul_le_mul_right _ h1
    have m2 : i * V.length ≤ t * V.length := Nat.mul_le_mul_right _ h2
    exact ⟨by rw [hsy]; exact hy, by omega, u, hocc i h1 h2, by omega⟩
  have hgetinj : ∀ i i', i < (turnedX T X).length → i' < (turnedX T X).length →
      (turnedX T X).getD i 0 = (turnedX T X).getD i' 0 → i = i' := by
    intro i i' hi hi' he
    rcases Nat.lt_trichotomy i i' with h | h | h
    · exact absurd he (ne_of_lt (CertP.getD_lt_getD hσs h hi'))
    · exact h
    · exact absurd he (ne_of_gt (CertP.getD_lt_getD hσs h hi))
  have hθ : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3 := by rw [hττ]; omega
  have hwin : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
      Pre.length < c → c + w.length < Pre.length + Nw * V.length →
      c % V.length = p % V.length ∧ w = u :=
    fun c w hc h1 h2 => win_lab hCe hVl hp hend hst3 hocc hall hshort hc h1 h2
  have hSiZ : ∀ x ∈ Si.image E.symm, CertM.LiveT T X x ∧ eA < E x ∧
      ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (E x) w ∧
        E x + w.length < f := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    rw [hSi, Finset.mem_filter, memS] at hc
    obtain ⟨⟨i, h1, h2, rfl⟩, y, hy, hey⟩ := hc
    rw [Equiv.apply_symm_apply]
    have hsy : E.symm (p + i * V.length) = y := by rw [← hey, Equiv.symm_apply_apply]
    have m1 : s * V.length ≤ i * V.length := Nat.mul_le_mul_right _ h1
    have m2 : i * V.length ≤ t * V.length := Nat.mul_le_mul_right _ h2
    exact ⟨by rw [hsy]; exact hy, by omega, u, hocc i h1 h2, by omega⟩
  have hZ0 : (Si.image E.symm).card = Si.card := Finset.card_image_of_injective _ E.symm.injective
  have notin : ∀ x, (∀ i, s ≤ i → i ≤ t → E x ≠ p + i * V.length) → x ∉ Si.image E.symm := by
    intro x hns hm
    rw [Finset.mem_image] at hm
    obtain ⟨c, hc, hce⟩ := hm
    rw [hSi, Finset.mem_filter, memS] at hc
    obtain ⟨⟨i, h1, h2, rfl⟩, -⟩ := hc
    apply hns i h1 h2
    rw [← hce, Equiv.apply_symm_apply]
  have hQ0 := hQ (Si.image E.symm) hSiZ
  rw [hZ0] at hQ0
  have hSi3 := hQ3 (Si.image E.symm) hSiZ
  rw [hZ0] at hSi3
  have memN : ∀ c, c ∈ Sn → (∃ i, s ≤ i ∧ i ≤ t ∧ p + i * V.length = c) ∧
      ¬ ∃ x, CertM.LiveT T X x ∧ E x = c := by
    intro c hc
    rw [hSn, Finset.mem_filter, memS] at hc
    exact hc
  have occN : ∀ c, c ∈ Sn → OccAt (RankR.ctxR T) (5 * τ + 3)
      (RankR.canRw T (RankR.tieCR T) X) c u := by
    intro c hc
    obtain ⟨⟨i, hi1, hi2, e⟩, -⟩ := memN c hc
    rw [← e]; exact hocc i hi1 hi2
  have hSn1 : Sn.card ≤ 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a₁, ha₁, a₂, ha₂, hne12⟩ := Finset.one_lt_card.mp hcon
    obtain ⟨n1, hn1, n2, hn2, h12⟩ : ∃ a ∈ Sn, ∃ b ∈ Sn, a < b := by
      rcases Nat.lt_or_gt_of_ne hne12 with h | h
      · exact ⟨a₁, ha₁, a₂, ha₂, h⟩
      · exact ⟨a₂, ha₂, a₁, ha₁, h⟩
    obtain ⟨⟨i₁, hi₁1, hi₁2, e₁⟩, hn₁⟩ := memN n1 hn1
    obtain ⟨⟨i₂, hi₂1, hi₂2, e₂⟩, hn₂⟩ := memN n2 hn2
    have oN1 := occN n1 hn1
    have oN2 := occN n2 hn2
    have m1 : s * V.length ≤ i₁ * V.length := Nat.mul_le_mul_right _ hi₁1
    have m2 : i₂ * V.length ≤ t * V.length := Nat.mul_le_mul_right _ hi₂2
    have hGr : G n2 < (turnedX T X).length := by
      obtain ⟨j, hj, wj, hoj, hjf⟩ := hRF
      by_contra hge
      push Not at hge
      have hjn := G2 n2 j (by omega) hj
      have hle := OccAt.lt_end hC hθ hoj oN2 hjn
      omega
    obtain ⟨j, hj⟩ : ∃ j, G n2 = j + 1 := by
      rcases Nat.eq_zero_or_pos (G n2) with h0 | hpos
      · exfalso
        have g1 : G n1 = 0 := by have := Gmono _ _ h12.le; omega
        have q2 := (gpos n2 u oN2 hn₂).1 h0
        exact CorrT.newLab_prefix T (by omega) (by omega) hX hA hS HT
          ⟨n1, n2, h12, q2, NL n1 u oN1 hn₁, NL n2 u oN2 hn₂⟩
      · exact ⟨G n2 - 1, by omega⟩
    have hj1 : j + 1 < (turnedX T X).length := by omega
    have hjl : j < (turnedX T X).length := by omega
    have hDn2 : E ((turnedX T X).getD j 0) < n2 := G2 n2 j (by omega) hjl
    have hn2R : n2 < E ((turnedX T X).getD (j + 1) 0) := by
      have := G3 n2 hGr
      rw [hj] at this
      exact lt_of_le_of_ne this (fun he => hn₂ ⟨_, hlive _ hj1, he.symm⟩)
    obtain ⟨wD, hoD⟩ := Tocc j hjl
    obtain ⟨wR, hoR⟩ := Tocc (j + 1) hj1
    have hend2 := oN2.end_le
    by_cases hDin : Pre.length < E ((turnedX T X).getD j 0)
    ·
      have hDend := OccAt.lt_end hC hθ hoD oN2 hDn2
      have ewD := (hwin _ wD hoD hDin (by omega)).2
      rw [ewD] at hoD
      by_cases hRin : E ((turnedX T X).getD (j + 1) 0) + wR.length < Pre.length + Nw * V.length
      · have ewR := (hwin _ wR hoR (by omega) hRin).2
        rw [ewR] at hoR
        exact newLast_false T hτ hn hX hA hS HT hj1 hoD hoR oN2 hn₂ hDn2 hn2R
      · push Not at hRin
        have hcR : p + (t + 1) * V.length < E ((turnedX T X).getD (j + 1) 0) := by
          by_contra hge
          push Not at hge
          rcases Nat.eq_or_lt_of_le hge with h | h
          · rw [h] at hoR hRin
            have := OccAt.unique hoR hnx
            subst this
            omega
          · have := OccAt.lt_end hC hθ hoR hnx h
            omega
        have hn2F : n2 < p + (t + 1) * V.length := by
          have e : (t + 1) * V.length = t * V.length + V.length := by ring
          omega
        exact newBefore_false T hτ hn hX hA hS HT hj1 hoD oN2 hn₂ hnx hDn2 hn2F hcR
    ·
      push Not at hDin
      have hDp : E ((turnedX T X).getD j 0) < p := by omega
      have hpn1 : p < n1 := by omega
      have hGp : G p = j + 1 := by
        have a1 : G p ≤ G n2 := Gmono _ _ (by omega)
        by_contra hne
        have a2 : G p ≤ j := by omega
        have a3 := G3 p (by omega)
        have a4 := Tmono (G p) j a2 hjl
        omega
      have hGn1 : G n1 = j + 1 := by
        have a1 : G n1 ≤ G n2 := Gmono _ _ h12.le
        have a2 : G p ≤ G n1 := Gmono _ _ hpn1.le
        omega
      have himg : ∃ x, CertM.LiveT T X x ∧ E x = p := by
        by_contra hnc
        have h3 := gap2 (j + 1) {p, n1, n2} (by
          intro c hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl
          · exact ⟨⟨u, hp0⟩, hnc, hGp⟩
          · exact ⟨⟨u, oN1⟩, hn₁, hGn1⟩
          · exact ⟨⟨u, oN2⟩, hn₂, hj⟩)
        rw [Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton] at h3
        omega
      obtain ⟨x, hx, hxp⟩ := himg
      exact newAfterImage_false T hτ hn hX hA hS HT hj1 hoD hp0 hx hxp oN1 hn₁ oN2 hDp hpn1 h12 hn2R
  omega

set_option maxHeartbeats 4000000 in
theorem zoneCountNTX4P (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {d : ℕ} (hd : 11 * τ + 6 ≤ d)
    (hdn : 2 * (2 * τ + d) + 10 * τ + 4 ≤ n) (HZ : ZoneImgF2 T dec d)
    (HN : Cnt6.NewShift6 T) (HA : AllShiftNT4P T) (HS : NonshiftNT4 T dec d) :
    ZoneCountNTX T dec d 6 4 := by
  classical
  intro A B A'' E B'' hI V hV N L₁ R₁ hw X L₀ Mm R₀ hXd hanc hWX h78 hcZ hr p M u hM hF
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨Ef, eA, eB, HTT, hZA, hZB, hQ6, hQS, hloA, hrB, hNTz⟩ :=
    HZ A B A'' E B'' hI V hV N L₁ R₁ hw X L₀ Mm R₀ hXd hanc hcZ p M u hF
  have hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) :=
    scan_mono (by have : ((11 * τ + 6 : ℕ) : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
                  linarith) hXd
  obtain ⟨q₀, Bk, hAD, hS, hTP⟩ := FloorWide.W.N37.W.CertQ.altRunExistsQ T hτ (by omega) hX
  have hNT : ∀ s' : Finset ℕ, (∀ x ∈ s', ∃ w r : Wd m,
      OccAt (RankR.ctxR T) (5 * τ + 3) X x w ∧ r ∈ (RankR.ctxR T).Root ∧ FracPower r w ∧
      n * r.length < w.length + (13 * τ + 6) * r.length) → s'.card ≤ 2 := by
    intro s' hs'
    have H := N37.hyp_tieCRB T hτ (by omega) hodd hT
    have hsub : (RankR.rankData T (RankR.tieCR T) dec).Can ⊆
        S47.SCan (RankR.ctxR T) ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1) := by
      rw [N37.S.RankR.Can_eq_range T (RankR.tieCR T) dec H]
      rintro _ ⟨Y, rfl⟩
      obtain ⟨hY1, -⟩ := H.lamForm_spec Y
      exact H.lem519 _ (H.lam_mu hY1)
    obtain ⟨hXe, hL, hR, hbr⟩ := hanc
    obtain ⟨⟨hAc, hBc, hA''A, hB''B, hFree, -⟩, -, -⟩ := hI
    have hAb := (hsub hAc).2
    have hBb := (hsub hBc).2
    have hnq : (36 * (τ : ℚ) + 17) ≤ n := by exact_mod_cast hn
    have hτq : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
    have hκ0 : (0 : ℚ) ≤ (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 := by linarith
    have hκ : (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 + (((RankR.ctxR T).τ + 1 : ℕ) : ℚ) ≤
        (n : ℚ) - ((13 * τ + 6 : ℕ) : ℚ) := by
      rw [RankR.ctxR_τ]; push_cast; linarith
    have hdq : ((2 * τ + d : ℕ) : ℚ) ≤ (n : ℚ) - ((13 * τ + 6 : ℕ) : ℚ) := by
      have : 2 * τ + d + (13 * τ + 6) ≤ n := by omega
      have h' : ((2 * τ + d + (13 * τ + 6) : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast this
      push_cast at h' ⊢; linarith
    refine neartop_card hC (θ := 5 * τ + 3) hXe (hL.trans hA''A).isInfix (hR.trans hB''B).isInfix hAb hBb hκ0 hκ
      ?_ s' ?_
    · intro c w a ho ha hf hbig h1 h2
      have hin := occ_inside hXe ho h1 h2
      rcases hbr with ⟨-, -, hME, -⟩ | ⟨-, r, r', x', y', a', -, -, -, -, -, -, -, -, hsh, -⟩
      · obtain ⟨a1, ha1, hf1, hθa1⟩ := ho.root
        have hal := (hC.root_primitive a1 ha1).length_pos
        have hle : (τ + 1) * a1.length ≤ w.length := by
          have : (τ + 1) * a1.length ≤ (5 * τ + 3) * a1.length :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        exact E_noPow T hk (by omega) hC hFree ha1
          (by rw [← hME]; exact (pow_infix_of_frac hal hf1 hle).trans hin)
      · have hs1 := hsh a ha w hin hf
        have h3 : ((w.length : ℕ) : ℚ) < (((2 * τ + d) * a.length : ℕ) : ℚ) := by
          exact_mod_cast hs1
        have hap : (0 : ℚ) ≤ a.length := Nat.cast_nonneg _
        have hm := mul_le_mul_of_nonneg_right hdq hap
        push_cast at h3 hbig hm
        linarith
    · intro x hx
      obtain ⟨w, r, ho, hr', hf, hlt⟩ := hs' x hx
      refine ⟨w, r, ho, hr', hf, ?_⟩
      have h3 : ((n * r.length : ℕ) : ℚ) < ((w.length + (13 * τ + 6) * r.length : ℕ) : ℚ) := by
        exact_mod_cast hlt
      push_cast at h3 ⊢
      linarith
  obtain ⟨hp, hend, hocc⟩ := hF
  refine ⟨eA, eB, hZA, hZB, fun s₀ t₀ hst ht hsA htB => ?_,
    fun hpA hpB s₀ t₀ hst ht1 hsA htB => ?_⟩
  ·
    have e := P719.decomp (cZ T (RankR.tieCR T) dec A'' E B'') A'' B''
    have hm : P719.dM (cZ T (RankR.tieCR T) dec A'' E B'') A'' B'' =
        P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' := rfl
    rw [hm, hw] at e
    have e' : cZ T (RankR.tieCR T) dec A'' E B'' =
        (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁) ++
          (List.replicate N V).flatten ++
          (R₁ ++ P719.dQ (cZ T (RankR.tieCR T) dec A'' E B'') A'' B'') := by
      conv_lhs => rw [e]
      simp only [List.append_assoc]
    have hCe : RankR.canRw T (RankR.tieCR T) X =
        (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁) ++
          (List.replicate N V).flatten ++
          (R₁ ++ P719.dQ (cZ T (RankR.tieCR T) dec A'' E B'') A'' B'') := hcZ.symm.trans e'
    have hoff : off T (RankR.tieCR T) dec A'' E B'' =
        (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'').length := rfl
    have hPl : (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁).length =
        off T (RankR.tieCR T) dec A'' E B'' + L₁.length := by
      rw [List.length_append, hoff]
    have mt : t₀ * V.length ≤ (M - 1) * V.length := Nat.mul_le_mul_right _ (by omega)
    have hVl : 0 < V.length := hV.1.length_pos
    have hocc' : ∀ i, s₀ ≤ i → i ≤ t₀ → OccAt (RankR.ctxR T) (5 * τ + 3)
        (RankR.canRw T (RankR.tieCR T) X) (p + i * V.length) u :=
      fun i _ h2 => by rw [← hcZ]; exact hocc i (by omega)
    have htB' : p + t₀ * V.length + u.length < (RankR.canRw T (RankR.tieCR T) X).length - eB := by
      rw [← hcZ]; omega
    have hfB : (RankR.canRw T (RankR.tieCR T) X).length - eB ≤
        (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁).length + N * V.length := by
      rw [hPl, ← hcZ]; omega
    have hloA' : (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁).length ≤ eA := by
      rw [hPl]; exact hloA
    have HN' := HN X hX Ef HTT _ V _ N hCe hVl p s₀ t₀ u (by rw [hPl]; omega) hst
      (by rw [hPl]; omega) hocc'
    by_cases hbig : ∃ c w ρ, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w ∧
        p + s₀ * V.length ≤ c ∧ c + w.length ≤ p + t₀ * V.length + u.length ∧
        ρ ∈ (RankR.ctxR T).Root ∧ FracPower ρ w ∧ (9 * τ + 5) * ρ.length ≤ w.length
    ·
      have hQS5 : ∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T X x ∧ eA < Ef x ∧
          ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (Ef x) w ∧
            Ef x + w.length < (RankR.canRw T (RankR.tieCR T) X).length - eB) →
          ResW T (RankR.canRw T (RankR.tieCR T) X) Ef
            (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁).length
            ((P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁).length + N * V.length)
            V.length s → s.card ≤ 5 :=
        fun s hs hres => (hQS s hs (by rw [hPl] at hres; exact hres)).1
      have := span_big6 T hτ hn hX hAD hS hTP HTT (eA := eA)
        (f := (RankR.canRw T (RankR.tieCR T) X).length - eB) (KQ := 5) hQS5 hCe hVl
        (by rw [hPl]; omega) (by rw [hPl]; omega) hst hocc' hsA htB' hbig HN'.2
      omega
    push Not at hbig
    by_cases hex : ∃ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w ∧
        p + s₀ * V.length ≤ c ∧ c + w.length ≤ p + t₀ * V.length + u.length ∧
        c % V.length ≠ p % V.length
    ·
      obtain ⟨c, w, hc, hc1, hc2, hcm⟩ := hex
      have := FloorWide.W.N37.W.Cnt11.nonshift_small T hτ hn hX hAD hS HTT (eA := eA)
        (f := (RankR.canRw T (RankR.tieCR T) X).length - eB) (KQ := 6) hQ6 hNT hCe hVl
        (by rw [hPl]; omega) (by rw [hPl]; omega) hst hocc' hsA htB' hbig hc hc1 hc2 hcm
      omega
    ·
      push Not at hex
      by_cases h3 : s₀ + 3 ≤ t₀
      · have hshort : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
            (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁).length < c →
            c + w.length < (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁).length +
              N * V.length → w.length < 2 * V.length :=
          fun c w hc h1 h2 => win_short T (by omega) (by omega) (by omega) hV h78 hCe hc h1 h2
        have hwin : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
            off T (RankR.tieCR T) dec A'' E B'' + L₁.length < c →
            c + w.length < off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length →
            c % V.length = p % V.length ∧ w = u := by
          intro c w hc h1 h2
          exact win_lab hCe hVl (by rw [hPl]; omega) (by rw [hPl]; omega) h3 hocc' hex hshort hc
            (by rw [hPl]; exact h1) (by rw [hPl]; exact h2)
        have hres := resW_of_all T (E := Ef) hwin
        have hsm : ∃ ρ ∈ (RankR.ctxR T).Root, FracPower ρ u ∧ u.length < (9 * τ + 5) * ρ.length := by
          obtain ⟨ρu, hρu, hfρu, -⟩ := (hocc' s₀ le_rfl hst).root
          have hm := Nat.mul_le_mul_right V.length hst
          exact ⟨ρu, hρu, hfρu, hbig _ u ρu (hocc' s₀ le_rfl hst) le_rfl (by omega) hρu hfρu⟩
        have hwin' : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
            (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁).length < c →
            c + w.length < (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁).length +
              N * V.length → c % V.length = p % V.length ∧ w = u :=
          fun c w hc h1 h2 => hwin c w hc (by rw [← hPl]; exact h1) (by rw [← hPl]; exact h2)
        have hNT1 : ∀ s' : Finset ℕ, (∀ x ∈ s', (∃ w r : Wd m,
            OccAt (RankR.ctxR T) (5 * τ + 3) X x w ∧ r ∈ (RankR.ctxR T).Root ∧ FracPower r w ∧
            n * r.length < w.length + (13 * τ + 6) * r.length) ∧
            ∃ i, i < (turnedX T X).length ∧ x = (turnedX T X).getD i 0 ∧
              OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (Ef x) u) →
            s'.card ≤ 1 := by
          intro s' hs'
          obtain ⟨ρu, hρu, hfρu, -⟩ := (hocc' s₀ le_rfl (by omega)).root
          have key : ∀ x x', x ∈ s' → x' ∈ s' → x < x' → False := by
            intro x x' hx hx' hlt
            obtain ⟨⟨w, a, o, ha, hf, hb⟩, i, hi, hxi, hu⟩ := hs' x hx
            obtain ⟨⟨w', a', o', ha', hf', hb'⟩, i', hi', hxi', hu'⟩ := hs' x' hx'
            have l1 := turned_root_len T hτ (by omega) hX hAD hS HTT hi (by rw [← hxi]; exact hu)
              (by rw [← hxi]; exact o) ha hf hρu hfρu
            have l2 := turned_root_len T hτ (by omega) hX hAD hS HTT hi' (by rw [← hxi']; exact hu')
              (by rw [← hxi']; exact o') ha' hf' hρu hfρu
            exact neartop_eqlen T hk hτ (by omega) hodd hT dec hdn hI hanc hlt o ha hf hb o' ha' hf'
              hb' (by omega)
          apply Finset.card_le_one.mpr
          intro x hx x' hx'
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with h | h
          · exact key x x' hx hx' h
          · exact key x' x hx' hx h
        have := allshift_count6 T hτ hn hX hAD hS HTT (eA := eA)
          (f := (RankR.canRw T (RankR.tieCR T) X).length - eB) (KQ := 5)
          (fun s' hs' => (hQS s' hs' (hres s')).1) hCe hVl
          (by rw [hPl]; omega) (by rw [hPl]; omega) h3 hshort
          hocc' hex hsA htB' (BT := 1) hNT1 le_rfl le_rfl
          (fun j hj hle s' hs' => by have := (hQS s' hs' (hres s')).2.1 ⟨j, hj, hle⟩; omega)
          (fun j hj wj hwj hjf s' hs' => by
            have := (hQS s' hs' (hres s')).2.2.1 ⟨j, hj, wj, hwj, hjf⟩; omega)
          (fun i hi hile j hj wj hwj hjf s' hs' => by
            have := (hQS s' hs' (hres s')).2.2.2 ⟨i, hi, hile⟩ ⟨j, hj, wj, hwj, hjf⟩; omega)
          hsm hloA' hfB (HN'.1 hwin' h3 hsm)
        omega
      · omega
  ·
    have ht : t₀ < M := by omega
    obtain ⟨hQ4, hLF, hRF⟩ := hNTz hpA hpB
    clear hNTz
    have hnx : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
        (p + (t₀ + 1) * V.length) u := by rw [← hcZ]; exact hocc (t₀ + 1) ht1
    have hnx2 : p + (t₀ + 1) * V.length + u.length <
        (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁).length + N * V.length := by
      have : (t₀ + 1) * V.length ≤ (M - 1) * V.length := Nat.mul_le_mul_right _ (by omega)
      have hoff' : off T (RankR.tieCR T) dec A'' E B'' = (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'').length := rfl
      rw [List.length_append, ← hoff']
      omega
    have e := P719.decomp (cZ T (RankR.tieCR T) dec A'' E B'') A'' B''
    have hm : P719.dM (cZ T (RankR.tieCR T) dec A'' E B'') A'' B'' =
        P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' := rfl
    rw [hm, hw] at e
    have e' : cZ T (RankR.tieCR T) dec A'' E B'' =
        (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁) ++
          (List.replicate N V).flatten ++
          (R₁ ++ P719.dQ (cZ T (RankR.tieCR T) dec A'' E B'') A'' B'') := by
      conv_lhs => rw [e]
      simp only [List.append_assoc]
    have hCe : RankR.canRw T (RankR.tieCR T) X =
        (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁) ++
          (List.replicate N V).flatten ++
          (R₁ ++ P719.dQ (cZ T (RankR.tieCR T) dec A'' E B'') A'' B'') := hcZ.symm.trans e'
    have hoff : off T (RankR.tieCR T) dec A'' E B'' =
        (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'').length := rfl
    have hPl : (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁).length =
        off T (RankR.tieCR T) dec A'' E B'' + L₁.length := by
      rw [List.length_append, hoff]
    have mt : t₀ * V.length ≤ (M - 1) * V.length := Nat.mul_le_mul_right _ (by omega)
    have hVl : 0 < V.length := hV.1.length_pos
    have hocc' : ∀ i, s₀ ≤ i → i ≤ t₀ → OccAt (RankR.ctxR T) (5 * τ + 3)
        (RankR.canRw T (RankR.tieCR T) X) (p + i * V.length) u :=
      fun i _ h2 => by rw [← hcZ]; exact hocc i (by omega)
    have htB' : p + t₀ * V.length + u.length < (RankR.canRw T (RankR.tieCR T) X).length - eB := by
      rw [← hcZ]; omega
    have hfB : (RankR.canRw T (RankR.tieCR T) X).length - eB ≤
        (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁).length + N * V.length := by
      rw [hPl, ← hcZ]; omega
    have hloA' : (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁).length ≤ eA := by
      rw [hPl]; exact hloA
    have HN' := HN X hX Ef HTT _ V _ N hCe hVl p s₀ t₀ u (by rw [hPl]; omega) hst
      (by rw [hPl]; omega) hocc'
    by_cases hbig : ∃ c w ρ, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w ∧
        p + s₀ * V.length ≤ c ∧ c + w.length ≤ p + t₀ * V.length + u.length ∧
        ρ ∈ (RankR.ctxR T).Root ∧ FracPower ρ w ∧ (9 * τ + 5) * ρ.length ≤ w.length
    ·
      have hQS5 : ∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T X x ∧ eA < Ef x ∧
          ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (Ef x) w ∧
            Ef x + w.length < (RankR.canRw T (RankR.tieCR T) X).length - eB) →
          ResW T (RankR.canRw T (RankR.tieCR T) X) Ef
            (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁).length
            ((P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁).length + N * V.length)
            V.length s → s.card ≤ 3 :=
        fun s hs hres => (hQS s hs (by rw [hPl] at hres; exact hres)).2.2.2 hLF hRF
      have := span_big6 T hτ hn hX hAD hS hTP HTT (eA := eA)
        (f := (RankR.canRw T (RankR.tieCR T) X).length - eB) (KQ := 3) hQS5 hCe hVl
        (by rw [hPl]; omega) (by rw [hPl]; omega) hst hocc' hsA htB' hbig HN'.2
      omega
    push Not at hbig
    by_cases hex : ∃ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w ∧
        p + s₀ * V.length ≤ c ∧ c + w.length ≤ p + t₀ * V.length + u.length ∧
        c % V.length ≠ p % V.length
    ·
      obtain ⟨c, w, hc, hc1, hc2, hcm⟩ := hex
      have := HS hI hanc hX hAD hS hTP HTT (eA := eA)
        (f := (RankR.canRw T (RankR.tieCR T) X).length - eB) hQ4 hLF hRF hCe hVl
        (by rw [hPl]; omega) (by rw [hPl]; omega) hst hocc' hsA htB' hbig hc hc1 hc2 hcm
      omega
    ·
      push Not at hex
      by_cases h3 : s₀ + 3 ≤ t₀
      · have hshort : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
            (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁).length < c →
            c + w.length < (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁).length +
              N * V.length → w.length < 2 * V.length :=
          fun c w hc h1 h2 => win_short T (by omega) (by omega) (by omega) hV h78 hCe hc h1 h2
        have hwin : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
            off T (RankR.tieCR T) dec A'' E B'' + L₁.length < c →
            c + w.length < off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length →
            c % V.length = p % V.length ∧ w = u := by
          intro c w hc h1 h2
          exact win_lab hCe hVl (by rw [hPl]; omega) (by rw [hPl]; omega) h3 hocc' hex hshort hc
            (by rw [hPl]; exact h1) (by rw [hPl]; exact h2)
        have hres := resW_of_all T (E := Ef) hwin
        have hsm : ∃ ρ ∈ (RankR.ctxR T).Root, FracPower ρ u ∧ u.length < (9 * τ + 5) * ρ.length := by
          obtain ⟨ρu, hρu, hfρu, -⟩ := (hocc' s₀ le_rfl hst).root
          have hm := Nat.mul_le_mul_right V.length hst
          exact ⟨ρu, hρu, hfρu, hbig _ u ρu (hocc' s₀ le_rfl hst) le_rfl (by omega) hρu hfρu⟩
        have hwin' : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
            (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁).length < c →
            c + w.length < (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁).length +
              N * V.length → c % V.length = p % V.length ∧ w = u :=
          fun c w hc h1 h2 => hwin c w hc (by rw [← hPl]; exact h1) (by rw [← hPl]; exact h2)
        have hNT1 : ∀ s' : Finset ℕ, (∀ x ∈ s', (∃ w r : Wd m,
            OccAt (RankR.ctxR T) (5 * τ + 3) X x w ∧ r ∈ (RankR.ctxR T).Root ∧ FracPower r w ∧
            n * r.length < w.length + (13 * τ + 6) * r.length) ∧
            ∃ i, i < (turnedX T X).length ∧ x = (turnedX T X).getD i 0 ∧
              OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (Ef x) u) →
            s'.card ≤ 1 := by
          intro s' hs'
          obtain ⟨ρu, hρu, hfρu, -⟩ := (hocc' s₀ le_rfl (by omega)).root
          have key : ∀ x x', x ∈ s' → x' ∈ s' → x < x' → False := by
            intro x x' hx hx' hlt
            obtain ⟨⟨w, a, o, ha, hf, hb⟩, i, hi, hxi, hu⟩ := hs' x hx
            obtain ⟨⟨w', a', o', ha', hf', hb'⟩, i', hi', hxi', hu'⟩ := hs' x' hx'
            have l1 := turned_root_len T hτ (by omega) hX hAD hS HTT hi (by rw [← hxi]; exact hu)
              (by rw [← hxi]; exact o) ha hf hρu hfρu
            have l2 := turned_root_len T hτ (by omega) hX hAD hS HTT hi' (by rw [← hxi']; exact hu')
              (by rw [← hxi']; exact o') ha' hf' hρu hfρu
            exact neartop_eqlen T hk hτ (by omega) hodd hT dec hdn hI hanc hlt o ha hf hb o' ha' hf'
              hb' (by omega)
          apply Finset.card_le_one.mpr
          intro x hx x' hx'
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with h | h
          · exact key x x' hx hx' h
          · exact key x' x hx' hx h
        have := HA hτ hn hX hAD hS HTT (eA := eA)
          (f := (RankR.canRw T (RankR.tieCR T) X).length - eB)
          (fun s' hs' => (hQS s' hs' (hres s')).1) hCe hVl
          (by rw [hPl]; omega) (by rw [hPl]; omega) h3 hshort
          hocc' hex hsA htB' (BT := 1) hNT1 le_rfl le_rfl
          (fun j hj hle s' hs' => by have := (hQS s' hs' (hres s')).2.1 ⟨j, hj, hle⟩; omega)
          (fun j hj wj hwj hjf s' hs' => by
            have := (hQS s' hs' (hres s')).2.2.1 ⟨j, hj, wj, hwj, hjf⟩; omega)
          (fun i hi hile j hj wj hwj hjf s' hs' => by
            have := (hQS s' hs' (hres s')).2.2.2 ⟨i, hi, hile⟩ ⟨j, hj, wj, hwj, hjf⟩; omega)
          hsm hloA' hfB (HN'.1 hwin' h3 hsm)
          (fun s' hs' => (hQS s' hs' (hres s')).2.2.2 hLF hRF) hLF hRF hnx hnx2
          (by have h0 := hocc 0 (by omega); rw [Nat.zero_mul, Nat.add_zero, hcZ] at h0; exact h0) hpA
        omega
      · omega

end NTX

theorem shifts719_15_ofN {m n τ : ℕ} (h : 15 ≤ τ) (hodd : n % 2 = 1) (hn : 36 * τ + 17 ≤ n)
    (HS : NonshiftNT4At m n τ) : R557.Shifts719 m n τ := by
  intro k s A B A'' E B'' V L R
  dsimp only
  intro hI hNR h78 hw p M u hF
  have := fam_le_NTX s.val (s.val.dec (k + 1)) s.prop.1 hodd (by omega) hn
    (zoneCountNTX4P s.val (s.val.dec (k + 1)) (by omega) s.prop.1 hodd (by omega) hn le_rfl
      (by omega) (zoneImgF2_holds s.val (s.val.dec (k + 1)) (by omega) s.prop.1 hodd (by omega)
        hn le_rfl (by omega))
      (New6.newShift6_of s.val (by omega) hn (New6.earlyRes s.val (by omega) hn))
      (allShiftNT4P_holds s.val) (HS k s.val s.prop.1 s.prop.2 _)) hI hNR h78 hw hF
  omega

end BurnsideOdd.Cnt15
