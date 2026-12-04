import BurnsideOdd.Six

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.Cnt6

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp Cnt11 CntMid

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

def EarlyNew (X : Wd m) (E : ℕ ≃ ℕ) (lo p c s t : ℕ) : Prop :=
  ∃ N₁ N₁' N₂ j, N₁ ≤ N₁' ∧ N₁' < N₂ ∧
    ((∃ i, s ≤ i ∧ i ≤ t ∧ p + i * c = N₁) ∧ ¬ ∃ x, CertM.LiveT T X x ∧ E x = N₁) ∧
    ((∃ i, s ≤ i ∧ i ≤ t ∧ p + i * c = N₁') ∧ ¬ ∃ x, CertM.LiveT T X x ∧ E x = N₁') ∧
    ((∃ i, s ≤ i ∧ i ≤ t ∧ p + i * c = N₂) ∧ ¬ ∃ x, CertM.LiveT T X x ∧ E x = N₂) ∧
    j < (turnedX T X).length ∧ N₁' < E ((turnedX T X).getD j 0) ∧
    E ((turnedX T X).getD j 0) < N₂ ∧
    (∀ j', j' < (turnedX T X).length → E ((turnedX T X).getD j' 0) < N₁' →
      E ((turnedX T X).getD j' 0) ≤ lo) ∧
    (N₁ = N₁' → ∀ j', j' < (turnedX T X).length → N₁ ≤ E ((turnedX T X).getD j' 0))

set_option maxHeartbeats 16000000 in
theorem allshift_count6 (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {X : Wd m}
    (hXd : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {eA f KQ BT : ℕ}
    (hQ : ∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T X x ∧ eA < E x ∧
      ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (E x) w ∧
        E x + w.length < f) → s.card ≤ KQ)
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
          E x + w.length < f) → s.card + 1 ≤ KQ)
    (hQR : ∀ j, j < (turnedX T X).length → ∀ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
        (RankR.canRw T (RankR.tieCR T) X) (E ((turnedX T X).getD j 0)) wj →
      f ≤ E ((turnedX T X).getD j 0) + wj.length →
      ∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T X x ∧ eA < E x ∧
        ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (E x) w ∧
          E x + w.length < f) → s.card + 1 ≤ KQ)
    (hQLR : ∀ i, i < (turnedX T X).length → E ((turnedX T X).getD i 0) ≤ eA →
      ∀ j, j < (turnedX T X).length → ∀ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
        (RankR.canRw T (RankR.tieCR T) X) (E ((turnedX T X).getD j 0)) wj →
      f ≤ E ((turnedX T X).getD j 0) + wj.length →
      ∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T X x ∧ eA < E x ∧
        ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (E x) w ∧
          E x + w.length < f) → s.card + 2 ≤ KQ)
    (hsm : ∃ ρ ∈ (RankR.ctxR T).Root, FracPower ρ u ∧ u.length < (9 * τ + 5) * ρ.length)
    (hloA : Pre.length ≤ eA) (hfB : f ≤ Pre.length + Nw * V.length)
    (hEarly : ¬ EarlyNew T X E Pre.length p V.length s t) :
    t + 1 - s ≤ KQ + 1 := by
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
  have hcI : Si.card ≤ KQ := by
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
  by_cases hne : Sn.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty] at hsplit
    omega
  have hn1 := Finset.min'_mem Sn hne
  have hn2 := Finset.max'_mem Sn hne
  obtain ⟨n1, hn1e⟩ : ∃ v, v = Sn.min' hne := ⟨_, rfl⟩
  obtain ⟨n2, hn2e⟩ : ∃ v, v = Sn.max' hne := ⟨_, rfl⟩
  rw [← hn1e] at hn1
  rw [← hn2e] at hn2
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
  have hle1 : ∀ N ∈ Sn, n1 ≤ N := fun N hN => by rw [hn1e]; exact Finset.min'_le Sn N hN
  have hle2 : ∀ N ∈ Sn, N ≤ n2 := fun N hN => by rw [hn2e]; exact Finset.le_max' Sn N hN
  have c1 : (Sn.filter (fun c => G c = G n1)).card ≤ 2 := by
    apply gap2 (G n1)
    intro c hc
    rw [Finset.mem_filter] at hc
    obtain ⟨⟨i, hi1, hi2, e⟩, hn⟩ := memN c hc.1
    exact ⟨⟨u, by rw [← e]; exact hocc i hi1 hi2⟩, hn, hc.2⟩
  by_cases hg12 : G n1 = G n2
  ·
    have hsub1 : Sn ⊆ Sn.filter (fun c => G c = G n1) := by
      intro N hN
      rw [Finset.mem_filter]
      refine ⟨hN, ?_⟩
      have m1 := Gmono _ _ (hle1 N hN)
      have m2 := Gmono _ _ (hle2 N hN)
      omega
    have hSn2 := Finset.card_le_card hsub1
    rcases Nat.lt_or_ge Sn.card 2 with hlt2 | hge2
    · omega
    obtain ⟨N₁, hN₁, N₂, hN₂, h12⟩ : ∃ a ∈ Sn, ∃ b ∈ Sn, a < b := by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < Sn.card by omega)
      rcases Nat.lt_or_gt_of_ne hab with h | h
      · exact ⟨a, ha, b, hb, h⟩
      · exact ⟨b, hb, a, ha, h⟩
    obtain ⟨⟨i₁', hi₁1', hi₁2', eN₁⟩, nN₁⟩ := memN N₁ hN₁
    obtain ⟨⟨i₂', hi₂1', hi₂2', eN₂⟩, nN₂⟩ := memN N₂ hN₂
    have oN₁ := occN N₁ hN₁
    have oN₂ := occN N₂ hN₂
    have gN₁ : G N₁ = G n1 := by
      have m1 := Gmono _ _ (hle1 N₁ hN₁)
      have m2 := Gmono _ _ (hle2 N₁ hN₁)
      omega
    have gN₂ : G N₂ = G n1 := by
      have m1 := Gmono _ _ (hle1 N₂ hN₂)
      have m2 := Gmono _ _ (hle2 N₂ hN₂)
      omega
    have hg1pos : 0 < G n1 := by
      by_contra h0
      have h0' : G n1 = 0 := by omega
      have q2 := (gpos N₂ u oN₂ nN₂).1 (by rw [gN₂, h0'])
      exact CorrT.newLab_prefix T (by omega) (by omega) hX hA hS HT
        ⟨N₁, N₂, h12, q2, NL N₁ u oN₁ nN₁, NL N₂ u oN₂ nN₂⟩
    obtain ⟨j₁, hj₁e⟩ : ∃ j, G n1 = j + 1 := ⟨G n1 - 1, by omega⟩
    have hj₁ : j₁ < (turnedX T X).length := by have := G1 n1; omega
    have hT1N : E ((turnedX T X).getD j₁ 0) < N₁ := G2 N₁ j₁ (by rw [gN₁]; omega) hj₁
    have mi₁' : i₁' * V.length ≤ t * V.length := Nat.mul_le_mul_right _ hi₁2'
    have mi₂' : i₂' * V.length ≤ t * V.length := Nat.mul_le_mul_right _ hi₂2'
    suffices hc : (Si.image E.symm).card + 1 ≤ KQ by omega
    by_cases hIeA : E ((turnedX T X).getD j₁ 0) ≤ eA
    · exact hQL j₁ hj₁ hIeA _ hSiZ
    push Not at hIeA
    obtain ⟨wI, hoI⟩ := Tocc j₁ hj₁
    have hIend := OccAt.lt_end hC hθ hoI oN₁ hT1N
    have ewI := (hwin _ wI hoI (by omega) (by omega)).2
    rw [ewI] at hoI
    rcases Nat.lt_or_ge (j₁ + 1) (turnedX T X).length with hj1 | hj1
    · have hN2T : N₂ < E ((turnedX T X).getD (j₁ + 1) 0) := by
        have := G3 N₂ (by rw [gN₂, hj₁e]; exact hj1)
        rw [gN₂, hj₁e] at this
        exact lt_of_le_of_ne this (fun he => nN₂ ⟨_, hlive _ hj1, he.symm⟩)
      obtain ⟨wR, hoR⟩ := Tocc (j₁ + 1) hj1
      by_cases hout : f ≤ E ((turnedX T X).getD (j₁ + 1) 0) + wR.length
      · exact hQR (j₁ + 1) hj1 wR hoR hout _ hSiZ
      push Not at hout
      have ewR := (hwin _ wR hoR (by omega) (by omega)).2
      rw [ewR] at hoR hout
      have hall' : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
          E ((turnedX T X).getD j₁ 0) < c → c < E ((turnedX T X).getD (j₁ + 1) 0) → w = u := by
        intro c w hc h1 h2
        have he := OccAt.lt_end hC hθ hc hoR h2
        exact (hwin c w hc (by omega) (by omega)).2
      exfalso
      obtain ⟨x, hx, hxN⟩ := FloorWide.W.N37.W.GapMid.between_img3 T hτ hn hXd hA hS HT hj1 hoI hoR
        hall' oN₁ hT1N (by omega) oN₂ (by omega) hN2T (by omega)
      exact nN₁ ⟨x, hx, hxN⟩
    ·
      exfalso
      have hGe : G n1 = (turnedX T X).length := by have := G1 n1; omega
      have q3 := (gpos N₁ u oN₁ nN₁).2 (by rw [gN₁]; omega)
      rw [gN₁, hGe] at q3
      have hCl := congrArg List.length hCe
      simp only [List.length_append, length_flatten_replicate] at hCl
      exact CntMid.newLab_last T (by omega) (by omega) hX hA hS HT
        (j := (turnedX T X).length - 1) (by omega)
        ⟨N₁, N₂, u, h12, q3.1, NL N₁ u oN₁ nN₁, NL N₂ u oN₂ nN₂, oN₂, by omega⟩
  have hGn1 : G n1 < G n2 := by
    have := Gmono _ _ (hle1 n2 hn2)
    omega
  have hGt2 := G1 n2
  have hG21 : 1 ≤ G n2 := by omega
  obtain ⟨⟨i₁, hi₁1, hi₁2, e₁⟩, hn₁⟩ := memN n1 hn1
  obtain ⟨⟨i₂, hi₂1, hi₂2, e₂⟩, hn₂⟩ := memN n2 hn2
  have hjL : G n2 - 1 < (turnedX T X).length := by omega
  have hTL : E ((turnedX T X).getD (G n2 - 1) 0) < n2 := G2 n2 (G n2 - 1) (by omega) hjL
  have h1L : n1 < E ((turnedX T X).getD (G n2 - 1) 0) := by
    have a1 := G3 n1 (by omega)
    have a2 := Tmono (G n1) (G n2 - 1) (by omega) hjL
    exact lt_of_le_of_ne (le_trans a1 a2)
      (fun he => hn₁ ⟨_, hlive (G n2 - 1) hjL, he.symm⟩)
  obtain ⟨wL, hoL⟩ := Tocc (G n2 - 1) hjL
  obtain ⟨iL, hiL1, hiL2, hiLe, ewL⟩ :=
    between i₁ i₂ _ wL hi₁1 hi₂2 hoL (by omega) (by omega)
  rw [ewL] at hoL
  have hoN2 : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) n2 u := by
    rw [← e₂]; exact hocc i₂ hi₂1 hi₂2
  have inner : ∀ N ∈ Sn, G N ≠ G n1 → G N ≠ G n2 → ∃ j, j + 1 < (turnedX T X).length ∧
      G N = j + 1 ∧ E ((turnedX T X).getD j 0) < N ∧ N < E ((turnedX T X).getD (j + 1) 0) ∧
      OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
        (E ((turnedX T X).getD j 0)) u ∧
      OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
        (E ((turnedX T X).getD (j + 1) 0)) u ∧
      (∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
        E ((turnedX T X).getD j 0) < c → c < E ((turnedX T X).getD (j + 1) 0) → w = u) ∧
      OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) N u := by
    intro N hN g1 g2
    have m1 := Gmono _ _ (hle1 N hN)
    have m2 := Gmono _ _ (hle2 N hN)
    obtain ⟨⟨iN, hiN1, hiN2, eN⟩, hnN⟩ := memN N hN
    obtain ⟨j, hj⟩ : ∃ j, G N = j + 1 := ⟨G N - 1, by omega⟩
    have hj1 : j + 1 < (turnedX T X).length := by omega
    have hTj : E ((turnedX T X).getD j 0) < N := G2 N j (by omega) (by omega)
    have hTj1 : N < E ((turnedX T X).getD (j + 1) 0) := by
      have := G3 N (by omega)
      rw [hj] at this
      exact lt_of_le_of_ne this (fun he => hnN ⟨_, hlive _ hj1, he.symm⟩)
    have h1T : n1 < E ((turnedX T X).getD j 0) := by
      have a1 := G3 n1 (by omega)
      have a2 := Tmono (G n1) j (by omega) (by omega)
      exact lt_of_le_of_ne (le_trans a1 a2) (fun he => hn₁ ⟨_, hlive j (by omega), he.symm⟩)
    have hT2 : E ((turnedX T X).getD (j + 1) 0) < n2 := G2 n2 (j + 1) (by omega) hj1
    obtain ⟨w₁, ho₁⟩ := Tocc j (by omega)
    obtain ⟨w₂, ho₂⟩ := Tocc (j + 1) hj1
    obtain ⟨-, -, -, -, ew₁⟩ := between i₁ i₂ _ w₁ hi₁1 hi₂2 ho₁ (by omega) (by omega)
    obtain ⟨-, -, -, -, ew₂⟩ := between i₁ i₂ _ w₂ hi₁1 hi₂2 ho₂ (by omega) (by omega)
    rw [ew₁] at ho₁
    rw [ew₂] at ho₂
    refine ⟨j, hj1, hj, hTj, hTj1, ho₁, ho₂, fun c w hc h1 h2 =>
      (between i₁ i₂ c w hi₁1 hi₂2 hc (by omega) (by omega)).choose_spec.2.2.2, ?_⟩
    rw [← eN]; exact hocc iN hiN1 hiN2
  have hsub : Sn ⊆ (Sn.filter (fun c => G c = G n1) ∪ Sn.filter (fun c => G c = G n2)) ∪
      Sn.filter (fun c => G c ≠ G n1 ∧ G c ≠ G n2) := by
    intro N hN
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_filter]
    by_cases h1 : G N = G n1
    · exact Or.inl (Or.inl ⟨hN, h1⟩)
    · by_cases h2 : G N = G n2
      · exact Or.inl (Or.inr ⟨hN, h2⟩)
      · exact Or.inr ⟨hN, h1, h2⟩
  have c2 : (Sn.filter (fun c => G c = G n2)).card ≤ 2 := by
    apply gap2 (G n2)
    intro c hc
    rw [Finset.mem_filter] at hc
    obtain ⟨⟨i, hi1, hi2, e⟩, hn⟩ := memN c hc.1
    exact ⟨⟨u, by rw [← e]; exact hocc i hi1 hi2⟩, hn, hc.2⟩
  have memFi : ∀ N, N ∈ Sn.filter (fun c => G c ≠ G n1 ∧ G c ≠ G n2) →
      N ∈ Sn ∧ G N ≠ G n1 ∧ G N ≠ G n2 := by
    intro N hN
    rw [Finset.mem_filter] at hN
    exact ⟨hN.1, hN.2.1, hN.2.2⟩
  have hcard5 : Sn.card ≤ (Sn.filter (fun c => G c = G n1)).card +
      (Sn.filter (fun c => G c = G n2)).card +
        (Sn.filter (fun c => G c ≠ G n1 ∧ G c ≠ G n2)).card := by
    have := Finset.card_le_card hsub
    have := Finset.card_union_le (Sn.filter (fun c => G c = G n1) ∪
      Sn.filter (fun c => G c = G n2)) (Sn.filter (fun c => G c ≠ G n1 ∧ G c ≠ G n2))
    have := Finset.card_union_le (Sn.filter (fun c => G c = G n1))
      (Sn.filter (fun c => G c = G n2))
    omega
  have cI : (Sn.filter (fun c => G c ≠ G n1 ∧ G c ≠ G n2)).card ≤ BT - 1 := by
    by_cases hemp : Sn.filter (fun c => G c ≠ G n1 ∧ G c ≠ G n2) = ∅
    · rw [hemp, Finset.card_empty]; omega
    obtain ⟨N₀, hN₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    obtain ⟨hN₀s, g01, g02⟩ := memFi N₀ hN₀
    obtain ⟨j₀, hj₀1, hj₀, hTj₀, hTj₀1, ho₀1, ho₀2, hall₀, hoN₀⟩ := inner N₀ hN₀s g01 g02
    have hsmallu : ∃ ρ ∈ (RankR.ctxR T).Root, FracPower ρ u ∧ u.length < (9 * τ + 5) * ρ.length := by
      by_contra hbig
      push Not at hbig
      obtain ⟨x, hx, hxN⟩ :=
        FloorWide.W.N37.W.GapMid.between_img4 T hτ hn hXd hA hS HT hj₀1 ho₀1 ho₀2 hall₀ hoN₀ hTj₀ hTj₀1 hbig
      exact (memN N₀ hN₀s).2 ⟨x, hx, hxN⟩
    obtain ⟨ρ, hρ, hfρ, hlt⟩ := hsmallu
    have hlast : ∃ w r : Wd m, OccAt (RankR.ctxR T) (5 * τ + 3) X
        ((turnedX T X).getD (G n2 - 1) 0) w ∧ r ∈ (RankR.ctxR T).Root ∧ FracPower r w ∧
        n * r.length < w.length + (13 * τ + 6) * r.length := by
      have hunc : (Bk (G n2 - 1)).ℓ =
          ((Bk (G n2 - 1)).D ++ (Bk (G n2 - 1)).v ++ (Bk (G n2 - 1)).E).length := by
        rcases FloorWide.W.N37.W.GapMid.blk_cut_or_uncut T hτ hn hX hA hjL with hcut | hunc
        · exfalso
          refine FloorWide.W.N37.W.GapMid.cut_gap_empty T hτ hn hX hA hS HT hjL hcut hoN2 hTL (fun hj1 => ?_)
          rw [show G n2 - 1 + 1 = G n2 by omega] at hj1 ⊢
          exact lt_of_le_of_ne (G3 n2 hj1) (fun he => hn₂ ⟨_, hlive _ hj1, he.symm⟩)
        · exact hunc
      exact FloorWide.W.N37.W.N38.img_small_near_top T hτ hn hX hA hS HT hjL hunc hoL hρ hfρ hlt
    have hn2F : n2 ∉ Sn.filter (fun c => G c ≠ G n1 ∧ G c ≠ G n2) := by
      intro h
      exact (memFi n2 h).2.2 rfl
    have hinjI : Set.InjOn (fun N => (turnedX T X).getD (G N - 1) 0)
        (((insert n2 (Sn.filter (fun c => G c ≠ G n1 ∧ G c ≠ G n2)) : Finset ℕ)) : Set ℕ) := by
      intro N hN N' hN' he
      simp only at he
      rw [Finset.mem_coe, Finset.mem_insert] at hN hN'
      have gidx : ∀ M, M = n2 ∨ M ∈ Sn.filter (fun c => G c ≠ G n1 ∧ G c ≠ G n2) →
          1 ≤ G M ∧ G M - 1 < (turnedX T X).length := by
        intro M hM
        rcases hM with rfl | hM
        · exact ⟨hG21, by omega⟩
        · obtain ⟨hMs, g1, g2⟩ := memFi M hM
          obtain ⟨j, hj1, hj, -⟩ := inner M hMs g1 g2
          exact ⟨by omega, by omega⟩
      obtain ⟨gN1, gN2⟩ := gidx N hN
      obtain ⟨gN1', gN2'⟩ := gidx N' hN'
      have eG : G N = G N' := by
        have := hgetinj _ _ gN2 gN2' he
        omega
      rcases hN with rfl | hNi
      · rcases hN' with rfl | hNi'
        · rfl
        · exact absurd eG.symm (memFi N' hNi').2.2
      · rcases hN' with rfl | hNi'
        · exact absurd eG (memFi N hNi).2.2
        · obtain ⟨hNs, g1, g2⟩ := memFi N hNi
          obtain ⟨hNs', g1', g2'⟩ := memFi N' hNi'
          obtain ⟨j, hj1, hj, hTj, hTj1, ho₁, ho₂, hall', hoN⟩ := inner N hNs g1 g2
          obtain ⟨j', hj1', hj', hTj', hTj1', -, -, -, hoN'⟩ := inner N' hNs' g1' g2'
          have ejj : j = j' := by omega
          subst ejj
          by_contra hNN
          obtain ⟨x, hx, hxN⟩ := FloorWide.W.N37.W.GapMid.between_img3 T hτ hn hXd hA hS HT hj1 ho₁ ho₂ hall' hoN hTj
            hTj1 hoN' hTj' hTj1' hNN
          exact (memN N hNs).2 ⟨x, hx, hxN⟩
    have hcI2 := Finset.card_image_of_injOn hinjI
    have hle := hNT ((insert n2 (Sn.filter (fun c => G c ≠ G n1 ∧ G c ≠ G n2))).image
      (fun N => (turnedX T X).getD (G N - 1) 0)) (by
        intro z hz
        rw [Finset.mem_image] at hz
        obtain ⟨N, hN, rfl⟩ := hz
        rw [Finset.mem_insert] at hN
        rcases hN with rfl | hN
        · exact ⟨hlast, _, hjL, rfl, hoL⟩
        · obtain ⟨hNs, g1, g2⟩ := memFi N hN
          obtain ⟨j, hj1, hj, hTj, hTj1, ho₁, ho₂, hall', hoN⟩ := inner N hNs g1 g2
          have hbad := FloorWide.W.N37.W.GapMid.bad_near_top T hτ hn hXd hA hS HT hj1 ho₁ ho₂ hoN hTj hTj1 hρ hfρ hlt
          simp only [hj, Nat.add_sub_cancel]
          exact ⟨hbad, j, by omega, rfl, ho₁⟩)
    rw [hcI2, Finset.card_insert_of_notMem hn2F] at hle
    omega
  have hRgt : 2 ≤ (Sn.filter (fun c => G c = G n2)).card →
      (∃ j, j < (turnedX T X).length ∧ ∃ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
        (RankR.canRw T (RankR.tieCR T) X) (E ((turnedX T X).getD j 0)) wj ∧
        f ≤ E ((turnedX T X).getD j 0) + wj.length) ∨
      (∃ x, CertM.LiveT T X x ∧ eA < E x ∧
        (∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (E x) w ∧
          E x + w.length < f) ∧ n2 < E x ∧ ∀ i, s ≤ i → i ≤ t → E x ≠ p + i * V.length) := by
    intro hc2
    obtain ⟨N₃, N₄, hN₃, hN₄, h34⟩ : ∃ a b, a ∈ Sn.filter (fun c => G c = G n2) ∧
        b ∈ Sn.filter (fun c => G c = G n2) ∧ a < b := by
      obtain ⟨a, ha, b, hb, hab⟩ :=
        Finset.one_lt_card.mp (show 1 < (Sn.filter (fun c => G c = G n2)).card by omega)
      rcases Nat.lt_or_gt_of_ne hab with h | h
      · exact ⟨a, b, ha, hb, h⟩
      · exact ⟨b, a, hb, ha, h⟩
    rw [Finset.mem_filter] at hN₃ hN₄
    obtain ⟨⟨i₃, hi₃1, hi₃2, eN₃⟩, nN₃⟩ := memN N₃ hN₃.1
    obtain ⟨⟨i₄, hi₄1, hi₄2, eN₄⟩, nN₄⟩ := memN N₄ hN₄.1
    have oN₃ := occN N₃ hN₃.1
    have oN₄ := occN N₄ hN₄.1
    have hN₄n2 := hle2 N₄ hN₄.1
    have mi₄ : i₄ * V.length ≤ t * V.length := Nat.mul_le_mul_right _ hi₄2
    rcases Nat.lt_or_ge (G n2) (turnedX T X).length with hgl | hgl
    swap
    ·
      exfalso
      have hGe : G n2 = (turnedX T X).length := by omega
      have q3 := (gpos N₃ u oN₃ nN₃).2 (by rw [hN₃.2]; omega)
      rw [hN₃.2, hGe] at q3
      have hCl := congrArg List.length hCe
      simp only [List.length_append, length_flatten_replicate] at hCl
      exact CntMid.newLab_last T (by omega) (by omega) hX hA hS HT
        (j := (turnedX T X).length - 1) (by omega)
        ⟨N₃, N₄, u, h34, q3.1, NL N₃ u oN₃ nN₃, NL N₄ u oN₄ nN₄, oN₄, by omega⟩
    have hn2T : n2 < E ((turnedX T X).getD (G n2) 0) :=
      lt_of_le_of_ne (G3 n2 hgl) (fun he => hn₂ ⟨_, hlive _ hgl, he.symm⟩)
    obtain ⟨wR, hoR⟩ := Tocc (G n2) hgl
    by_cases hout : f ≤ E ((turnedX T X).getD (G n2) 0) + wR.length
    · exact Or.inl ⟨G n2, hgl, wR, hoR, hout⟩
    push Not at hout
    have m2 : s * V.length ≤ i₂ * V.length := Nat.mul_le_mul_right _ hi₂1
    refine Or.inr ⟨_, hlive _ hgl, by omega, ⟨wR, hoR, hout⟩, hn2T, ?_⟩
    intro i hi1 hi2 heq
    have hoi := hocc i hi1 hi2
    rw [← heq] at hoi
    have ewR := OccAt.unique hoR hoi
    rw [ewR] at hoR
    have e1 : G n2 - 1 + 1 = G n2 := Nat.sub_add_cancel hG21
    have hj1' : G n2 - 1 + 1 < (turnedX T X).length := by rw [e1]; exact hgl
    have hoR' : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
        (E ((turnedX T X).getD (G n2 - 1 + 1) 0)) u := by rw [e1]; exact hoR
    have hN3L : E ((turnedX T X).getD (G n2 - 1) 0) < N₃ :=
      G2 N₃ (G n2 - 1) (by rw [hN₃.2]; omega) hjL
    have hN4R : N₄ < E ((turnedX T X).getD (G n2 - 1 + 1) 0) := by rw [e1]; omega
    have hallR : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
        E ((turnedX T X).getD (G n2 - 1) 0) < c →
        c < E ((turnedX T X).getD (G n2 - 1 + 1) 0) → w = u := by
      intro c w hc h1 h2
      rw [e1] at h2
      exact (between i₁ i c w hi₁1 hi2 hc (by omega) (by omega)).choose_spec.2.2.2
    obtain ⟨x, hx, hxN⟩ := FloorWide.W.N37.W.GapMid.between_img3 T hτ hn hXd hA hS HT hj1' hoL hoR' hallR oN₃ hN3L
      (by omega) oN₄ (by omega) hN4R (by omega)
    exact nN₃ ⟨x, hx, hxN⟩
  have hpt : ∀ x, E x < p → ∀ i, s ≤ i → i ≤ t → E x ≠ p + i * V.length := by
    intro x hx i _ _ h
    have : p ≤ p + i * V.length := Nat.le_add_right _ _
    omega
  have hn2p : p ≤ n2 := by rw [← e₂]; exact Nat.le_add_right _ _
  have hSnc : Sn.card ≤ (Sn.filter (fun c => G c = G n1)).card +
      (Sn.filter (fun c => G c = G n2)).card + (BT - 1) := by omega
  obtain ⟨ρ, hρ, hfρ, hlt⟩ := hsm
  have hlast : ∃ w r : Wd m, OccAt (RankR.ctxR T) (5 * τ + 3) X
      ((turnedX T X).getD (G n2 - 1) 0) w ∧ r ∈ (RankR.ctxR T).Root ∧ FracPower r w ∧
      n * r.length < w.length + (13 * τ + 6) * r.length := by
    have hunc : (Bk (G n2 - 1)).ℓ =
        ((Bk (G n2 - 1)).D ++ (Bk (G n2 - 1)).v ++ (Bk (G n2 - 1)).E).length := by
      rcases FloorWide.W.N37.W.GapMid.blk_cut_or_uncut T hτ hn hX hA hjL with hcut | hunc
      · exfalso
        refine FloorWide.W.N37.W.GapMid.cut_gap_empty T hτ hn hX hA hS HT hjL hcut hoN2 hTL
          (fun hj1 => ?_)
        rw [Nat.sub_add_cancel hG21] at hj1 ⊢
        exact lt_of_le_of_ne (G3 n2 hj1) (fun he => hn₂ ⟨_, hlive _ hj1, he.symm⟩)
      · exact hunc
    exact FloorWide.W.N37.W.N38.img_small_near_top T hτ hn hX hA hS HT hjL hunc hoL hρ hfρ hlt
  have hn12 : n1 < n2 := lt_of_le_of_ne (hle1 n2 hn2) (fun h => hg12 (by rw [h]))
  rcases Nat.eq_zero_or_pos (G n1) with hg0 | hgpos
  ·
    exfalso
    have hfirst : ∀ j', j' < (turnedX T X).length → n1 ≤ E ((turnedX T X).getD j' 0) := by
      intro j' hj'
      have a1 := G3 n1 (by omega)
      rw [hg0] at a1
      exact le_trans a1 (Tmono 0 j' (Nat.zero_le _) hj')
    exact hEarly ⟨n1, n1, n2, G n2 - 1, le_rfl, hn12, ⟨⟨i₁, hi₁1, hi₁2, e₁⟩, hn₁⟩,
      ⟨⟨i₁, hi₁1, hi₁2, e₁⟩, hn₁⟩, ⟨⟨i₂, hi₂1, hi₂2, e₂⟩, hn₂⟩, hjL, h1L, hTL,
      fun j' hj' hlt' => absurd (hfirst j' hj') (by omega), fun _ => hfirst⟩
  obtain ⟨j₁, hj₁e⟩ : ∃ j, G n1 = j + 1 := ⟨G n1 - 1, by omega⟩
  have hj₁1 : j₁ + 1 < (turnedX T X).length := by omega
  have hj₁ : j₁ < (turnedX T X).length := by omega
  have hT1n : E ((turnedX T X).getD j₁ 0) < n1 := G2 n1 j₁ (by omega) hj₁
  have hn1T : n1 < E ((turnedX T X).getD (j₁ + 1) 0) := by
    have := G3 n1 (by omega)
    rw [hj₁e] at this
    exact lt_of_le_of_ne this (fun he => hn₁ ⟨_, hlive _ hj₁1, he.symm⟩)
  obtain ⟨wI, hoI⟩ := Tocc j₁ hj₁
  have on1 := occN n1 hn1
  by_cases hIP : E ((turnedX T X).getD j₁ 0) ≤ Pre.length
  swap
  ·
    exfalso
    push Not at hIP
    have mi₁ : i₁ * V.length ≤ t * V.length := Nat.mul_le_mul_right _ hi₁2
    have hIend := OccAt.lt_end hC hθ hoI on1 hT1n
    have ewI := (hwin _ wI hoI hIP (by omega)).2
    rw [ewI] at hoI
    rcases FloorWide.W.N37.W.GapMid.blk_cut_or_uncut T hτ hn hX hA hj₁ with hcut | hunc
    · exact FloorWide.W.N37.W.GapMid.cut_gap_empty T hτ hn hX hA hS HT hj₁ hcut on1 hT1n
        (fun _ => hn1T)
    · have htop := FloorWide.W.N37.W.N38.img_small_near_top T hτ hn hX hA hS HT hj₁ hunc hoI hρ
        hfρ hlt
      have hjj : j₁ < G n2 - 1 := Nat.lt_sub_of_add_lt (hj₁e ▸ hGn1)
      have hne : (turnedX T X).getD j₁ 0 ≠ (turnedX T X).getD (G n2 - 1) 0 :=
        ne_of_lt (CertP.getD_lt_getD hσs hjj hjL)
      have hcard := hNT {(turnedX T X).getD j₁ 0, (turnedX T X).getD (G n2 - 1) 0} (by
        intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact ⟨htop, j₁, hj₁, rfl, hoI⟩
        · exact ⟨hlast, _, hjL, rfl, hoL⟩)
      rw [Finset.card_pair hne] at hcard
      omega
  have hfl : E ((turnedX T X).getD j₁ 0) ≤ eA := le_trans hIP hloA
  have hQL' := hQL j₁ hj₁ hfl _ hSiZ
  rw [hZ0] at hQL'
  by_cases ha2 : 2 ≤ (Sn.filter (fun c => G c = G n1)).card
  ·
    exfalso
    obtain ⟨N₁, N₁', hN₁, hN₁', h12⟩ : ∃ a b, a ∈ Sn.filter (fun c => G c = G n1) ∧
        b ∈ Sn.filter (fun c => G c = G n1) ∧ a < b := by
      obtain ⟨a, ha, b, hb, hab⟩ :=
        Finset.one_lt_card.mp (show 1 < (Sn.filter (fun c => G c = G n1)).card by omega)
      rcases Nat.lt_or_gt_of_ne hab with h | h
      · exact ⟨a, b, ha, hb, h⟩
      · exact ⟨b, a, hb, ha, h⟩
    rw [Finset.mem_filter] at hN₁ hN₁'
    have nb := memN N₁' hN₁'.1
    have hN'T : N₁' < E ((turnedX T X).getD (j₁ + 1) 0) := by
      have := G3 N₁' (by rw [hN₁'.2]; omega)
      rw [hN₁'.2, hj₁e] at this
      exact lt_of_le_of_ne this (fun he => nb.2 ⟨_, hlive _ hj₁1, he.symm⟩)
    have hTT := Tmono (j₁ + 1) (G n2 - 1) (by omega) hjL
    refine hEarly ⟨N₁, N₁', n2, G n2 - 1, h12.le, by omega, memN N₁ hN₁.1, nb,
      ⟨⟨i₂, hi₂1, hi₂2, e₂⟩, hn₂⟩, hjL, by omega, hTL, fun j' hj' hlt' => ?_,
      fun h => absurd h (ne_of_lt h12)⟩
    rcases Nat.lt_or_ge j₁ j' with hjj | hjj
    · have := Tmono (j₁ + 1) j' (by omega) hj'
      omega
    · have := Tmono j' j₁ hjj hj₁
      omega
  have ha1 : (Sn.filter (fun c => G c = G n1)).card ≤ 1 := by omega
  by_cases hb2 : 2 ≤ (Sn.filter (fun c => G c = G n2)).card
  · have hc2 : Si.card + 2 ≤ KQ := by
      rcases hRgt hb2 with ⟨j, hj, wj, hwj, hjf⟩ | ⟨xR, hxR, heR, hwR, -, hnsR⟩
      · have := hQLR j₁ hj₁ hfl j hj wj hwj hjf _ hSiZ
        omega
      · have hbd := hQL j₁ hj₁ hfl (insert xR (Si.image E.symm)) (by
          intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact ⟨hxR, heR, hwR⟩
          · exact hSiZ x hx)
        rw [Finset.card_insert_of_notMem (notin xR hnsR), hZ0] at hbd
        omega
    omega
  · omega

end Tower

end BurnsideOdd.Cnt6
