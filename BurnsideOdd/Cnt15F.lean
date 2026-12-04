import BurnsideOdd.Cnt15E

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Cnt15

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp Cnt11 Flank CntBaseF Cnt8 Seam3 Sh719 RunCls
open Cnt6 Cnt3 CntMid

section NTX

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 32000000 in
theorem nonshiftNT4_holds (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {d : ℕ} (hd : 11 * τ + 6 ≤ d)
    (hdn : 2 * (2 * τ + d) + 10 * τ + 4 ≤ n) : NonshiftNT4 T dec d := by
  intro A B A'' E₀ B'' hI X L₀ Mm R₀ hanc hX q₀ Bk hA hS hTP E HT eA f hQ hLF hRF Pre V Post u Nw
    p s t hCe hVl hp hend hst hocc hsA htB hsmall c w hc hc1 hc2 hcm
  classical
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have HCw : (RankR.ctxR T).WordHyp (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) := HR.canR
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hθ : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3 := by rw [hττ]; omega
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
  have hgetinj : ∀ i i', i < (turnedX T X).length → i' < (turnedX T X).length →
      (turnedX T X).getD i 0 = (turnedX T X).getD i' 0 → i = i' := by
    intro i i' hi hi' he
    rcases Nat.lt_trichotomy i i' with h | h | h
    · exact absurd he (ne_of_lt (CertP.getD_lt_getD hσs h hi'))
    · exact h
    · exact absurd he (ne_of_gt (CertP.getD_lt_getD hσs h hi))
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
  by_contra hcon
  push Not at hcon
  have mst : s * V.length ≤ t * V.length := Nat.mul_le_mul_right _ hst
  have hwinEnd : p + t * V.length + u.length < Pre.length + Nw * V.length := hend
  obtain ⟨Sall, hSall⟩ : ∃ S : Finset ℕ, S =
      (Finset.range (RankR.canRw T (RankR.tieCR T) X).length).filter (fun a => ∃ w',
        OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) a w' ∧
          p + s * V.length ≤ a ∧ a + w'.length ≤ p + t * V.length + u.length) := ⟨_, rfl⟩
  have memA : ∀ a, a ∈ Sall ↔ ∃ w', OccAt (RankR.ctxR T) (5 * τ + 3)
      (RankR.canRw T (RankR.tieCR T) X) a w' ∧ p + s * V.length ≤ a ∧
        a + w'.length ≤ p + t * V.length + u.length := by
    intro a
    rw [hSall, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro h
      obtain ⟨w', hw', h1, h2⟩ := h
      exact ⟨hpos a w' hw', w', hw', h1, h2⟩
  have hMid : Sall.card ≤ 4 + 6 :=
    FloorWide.W.N37.W.Cnt11.span_small_count T hτ hn hX hA hS HT (KQ := 4) hQ
      (lo := p + s * V.length) (hi := p + t * V.length + u.length) hsA htB hsmall hNT Sall
      (fun a ha => (memA a).1 ha)
  obtain ⟨r, j₀, hr0, hrV, hsj, hjt, hcE, hkey, hcop⟩ :=
    nonshift_copies hC hθ hCe hVl hp hend hst hocc hc hc1 hc2 hcm
  have resP : ∀ i, (p + i * V.length) % V.length = p % V.length :=
    fun i => Nat.add_mul_mod_self_right _ _ _
  have resR : ∀ i, (p + i * V.length + r) % V.length = (p + r) % V.length := by
    intro i
    rw [show p + i * V.length + r = (p + r) + i * V.length by ring, Nat.add_mul_mod_self_right]
  have resG : ∀ r' i, (p + i * V.length + r') % V.length = (p + r') % V.length := by
    intro r' i
    rw [show p + i * V.length + r' = (p + r') + i * V.length by ring, Nat.add_mul_mod_self_right]
  have hcR : c % V.length = (p + r) % V.length := by rw [hcE, resR]
  have inS1 : ∀ i, s ≤ i → i ≤ t → p + i * V.length ∈ Sall := by
    intro i h1 h2
    have m1 : s * V.length ≤ i * V.length := Nat.mul_le_mul_right _ h1
    have m2 : i * V.length ≤ t * V.length := Nat.mul_le_mul_right _ h2
    exact (memA _).2 ⟨u, hocc i h1 h2, by omega, by omega⟩
  have inCopies : ∀ (r' : ℕ) (w' : Wd m), r' + w'.length < V.length + u.length →
      (∀ i, s ≤ i → i < t → OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
        (p + i * V.length + r') w') → ∀ i, s ≤ i → i < t → p + i * V.length + r' ∈ Sall := by
    intro r' w' hk' hc' i h1 h2
    have m1 : s * V.length ≤ i * V.length := Nat.mul_le_mul_right _ h1
    have m2 := Nat.mul_le_mul_right V.length (show i + 1 ≤ t by omega)
    rw [Nat.add_mul, Nat.one_mul] at m2
    exact (memA _).2 ⟨w', hc' i h1 h2, by omega, by omega⟩
  have hinj1 : Function.Injective (fun i => p + i * V.length) := by
    intro i i' h
    simp only at h
    exact Nat.eq_of_mul_eq_mul_right hVl (by omega)
  have hinj2 : ∀ r', Function.Injective (fun i => p + i * V.length + r') := by
    intro r' i i' h
    simp only at h
    exact Nat.eq_of_mul_eq_mul_right hVl (by omega)
  obtain ⟨S1, hS1⟩ : ∃ S : Finset ℕ, S = (Finset.Icc s t).image (fun i => p + i * V.length) :=
    ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S : Finset ℕ, S = (Finset.Ico s t).image (fun i => p + i * V.length + r) :=
    ⟨_, rfl⟩
  have hc1' : S1.card = t + 1 - s := by
    rw [hS1, Finset.card_image_of_injective _ hinj1, Nat.card_Icc]
  have hc2' : S2.card = t - s := by
    rw [hS2, Finset.card_image_of_injective _ (hinj2 r), Nat.card_Ico]
  have sub1 : S1 ⊆ Sall := by
    intro a ha
    rw [hS1, Finset.mem_image] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    rw [Finset.mem_Icc] at hi
    exact inS1 i hi.1 hi.2
  have sub2 : S2 ⊆ Sall := by
    intro a ha
    rw [hS2, Finset.mem_image] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    rw [Finset.mem_Ico] at hi
    exact inCopies r w hkey hcop i hi.1 hi.2
  have d12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [hS1, Finset.mem_image] at ha
    rw [hS2, Finset.mem_image] at hb
    obtain ⟨i, -, rfl⟩ := ha
    obtain ⟨i', -, hi'⟩ := hb
    apply hcm
    rw [hcR, ← resR i', hi', resP]
  have hcard12 : (S1 ∪ S2).card = (t + 1 - s) + (t - s) := by
    rw [Finset.card_union_of_disjoint d12, hc1', hc2']
  have h12le := Finset.card_le_card (Finset.union_subset sub1 sub2)
  have two : ∀ a w', OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) a w' →
      p + s * V.length ≤ a → a + w'.length ≤ p + t * V.length + u.length →
      a % V.length = p % V.length ∨ a % V.length = c % V.length := by
    intro a w' ha h1 h2
    by_contra hh
    push Not at hh
    obtain ⟨r', j', hr0', hrV', -, -, haE, hkey', hcop'⟩ :=
      nonshift_copies hC hθ hCe hVl hp hend hst hocc ha h1 h2 hh.1
    have haR : a % V.length = (p + r') % V.length := by rw [haE, resG]
    obtain ⟨S3, hS3⟩ : ∃ S : Finset ℕ, S = (Finset.Ico s t).image (fun i => p + i * V.length + r') :=
      ⟨_, rfl⟩
    have hc3' : S3.card = t - s := by
      rw [hS3, Finset.card_image_of_injective _ (hinj2 r'), Nat.card_Ico]
    have sub3 : S3 ⊆ Sall := by
      intro b hb
      rw [hS3, Finset.mem_image] at hb
      obtain ⟨i, hi, rfl⟩ := hb
      rw [Finset.mem_Ico] at hi
      exact inCopies r' w' hkey' hcop' i hi.1 hi.2
    have d3 : Disjoint (S1 ∪ S2) S3 := by
      rw [Finset.disjoint_left]
      intro b hb hb3
      rw [hS3, Finset.mem_image] at hb3
      obtain ⟨i', -, rfl⟩ := hb3
      rcases Finset.mem_union.mp hb with hb | hb
      · rw [hS1, Finset.mem_image] at hb
        obtain ⟨i, -, hi⟩ := hb
        apply hh.1
        rw [haR, ← resG r' i', ← hi, resP]
      · rw [hS2, Finset.mem_image] at hb
        obtain ⟨i, -, hi⟩ := hb
        apply hh.2
        rw [haR, ← resG r' i', ← hi, resR, hcR]
    have := Finset.card_le_card (Finset.union_subset (Finset.union_subset sub1 sub2) sub3)
    rw [Finset.card_union_of_disjoint d3, hcard12, hc3'] at this
    omega
  have wordP : ∀ a w', OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) a w' →
      p + s * V.length ≤ a → a + w'.length ≤ p + t * V.length + u.length →
      a % V.length = p % V.length → w' = u := by
    intro a w' ha h1 h2 hmod
    have hps : p ≤ p + s * V.length := Nat.le_add_right _ _
    have hdvd : V.length ∣ a - p :=
      (Nat.modEq_iff_dvd' (by omega)).mp (show Nat.ModEq V.length p a from hmod.symm)
    have hae : a = p + (a - p) / V.length * V.length := by
      have := Nat.div_mul_cancel hdvd
      omega
    have hsi : s ≤ (a - p) / V.length := by
      have hm1 : s * V.length ≤ (a - p) / V.length * V.length := by omega
      exact Nat.le_of_mul_le_mul_right hm1 hVl
    have hit : (a - p) / V.length ≤ t := by
      by_contra hgt
      push Not at hgt
      have m := Nat.mul_le_mul_right V.length (show t + 1 ≤ (a - p) / V.length by omega)
      rw [Nat.add_mul, Nat.one_mul] at m
      have := OccAt.lt_end hC hθ (hocc t hst le_rfl) ha (by omega)
      omega
    have hoa := hocc _ hsi hit
    rw [← hae] at hoa
    exact OccAt.unique ha hoa
  have wordC : ∀ a w', OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) a w' →
      p + s * V.length ≤ a → a + w'.length ≤ p + t * V.length + u.length →
      a % V.length = c % V.length → w' = w := by
    intro a w' ha h1 h2 hmod
    obtain ⟨ra, ja, hra0, hraV, hsja, hjat, haE, -, -⟩ :=
      nonshift_copies hC hθ hCe hVl hp hend hst hocc ha h1 h2 (by rw [hmod]; exact hcm)
    have hm : (p + ra) % V.length = (p + r) % V.length := by rw [← resG ra ja, ← haE, hmod, hcR]
    have hra : ra = r := by
      have h' : Nat.ModEq V.length ra r := Nat.ModEq.add_left_cancel' p hm
      unfold Nat.ModEq at h'
      rwa [Nat.mod_eq_of_lt hraV, Nat.mod_eq_of_lt hrV] at h'
    have hoa := hcop ja hsja hjat
    rw [← hra, ← haE] at hoa
    exact OccAt.unique ha hoa
  obtain ⟨Si, hSi⟩ : ∃ s' : Finset ℕ, s' = Sall.filter (fun a => ∃ x, CertM.LiveT T X x ∧ E x = a) :=
    ⟨_, rfl⟩
  obtain ⟨Sn, hSn⟩ : ∃ s' : Finset ℕ,
      s' = Sall.filter (fun a => ¬ ∃ x, CertM.LiveT T X x ∧ E x = a) := ⟨_, rfl⟩
  have hsplit : Si.card + Sn.card = Sall.card := by
    rw [hSi, hSn]; exact Finset.card_filter_add_card_filter_not _
  have hcI : Si.card ≤ 4 := by
    rw [← Finset.card_image_of_injective Si E.symm.injective]
    apply hQ
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    rw [hSi, Finset.mem_filter] at ha
    obtain ⟨haS, y, hy, hey⟩ := ha
    obtain ⟨w', hw', h1, h2⟩ := (memA a).1 haS
    rw [Equiv.apply_symm_apply]
    have hsy : E.symm a = y := by rw [← hey, Equiv.symm_apply_apply]
    exact ⟨by rw [hsy]; exact hy, by omega, w', hw', by omega⟩
  have hSn5 : 5 ≤ Sn.card := by omega
  have memN : ∀ a, a ∈ Sn → (∃ w', OccAt (RankR.ctxR T) (5 * τ + 3)
      (RankR.canRw T (RankR.tieCR T) X) a w' ∧ p + s * V.length ≤ a ∧
        a + w'.length ≤ p + t * V.length + u.length) ∧ ¬ ∃ x, CertM.LiveT T X x ∧ E x = a := by
    intro a ha
    rw [hSn, Finset.mem_filter] at ha
    exact ⟨(memA a).1 ha.1, ha.2⟩
  have pair : ∀ N N', N ∈ Sn → N' ∈ Sn → N < N' → G N = G N' →
      (∃ (wN ρ : Wd m), OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) N wN ∧
        ρ ∈ (RankR.ctxR T).Root ∧ FracPower ρ wN ∧ (7 * τ + 5) * ρ.length < wN.length) → False := by
    intro N N' hN hN' hlt hG ⟨wN, ρ, oN, hρ, hfρ, hL⟩
    obtain ⟨⟨wN', oN', h1', h2'⟩, hnN'⟩ := memN N' hN'
    obtain ⟨-, hnN⟩ := memN N hN
    rcases Nat.eq_zero_or_pos (G N) with h0 | hg
    · have q2 := (gpos N' wN' oN' hnN').1 (by rw [← hG, h0])
      exact CorrT.newLab_prefix T (by omega) (by omega) hX hA hS HT
        ⟨N, N', hlt, q2, NL N wN oN hnN, NL N' wN' oN' hnN'⟩
    obtain ⟨jR, hjR, wj, hoj, hjf⟩ := hRF
    have hGr : G N' < (turnedX T X).length := by
      by_contra hge
      push Not at hge
      have hjn := G2 N' jR (by omega) hjR
      have hle := OccAt.lt_end hC hθ hoj oN' hjn
      omega
    obtain ⟨g, hgN⟩ : ∃ g, G N = g + 1 := ⟨G N - 1, by omega⟩
    have hg1 : g + 1 < (turnedX T X).length := by omega
    have hDN : E ((turnedX T X).getD g 0) < N := G2 N g (by omega) (by omega)
    have hN'R : N' < E ((turnedX T X).getD (g + 1) 0) := by
      have := G3 N' hGr
      rw [← hG, hgN] at this
      exact lt_of_le_of_ne this (fun he => hnN' ⟨_, hlive _ hg1, he.symm⟩)
    obtain ⟨wD, hoD⟩ := Tocc g (by omega)
    exact mixedPair_false T hτ hn hX hA hS HT hg1 hoD oN hnN hρ hfρ hL oN' hDN hlt hN'R
  have hne : Sn.Nonempty := Finset.card_pos.mp (by omega)
  have ha1 := Finset.min'_mem Sn hne
  obtain ⟨a, hae⟩ : ∃ v, v = Sn.min' hne := ⟨_, rfl⟩
  rw [← hae] at ha1
  have hle1 : ∀ N ∈ Sn, a ≤ N := fun N hN => by rw [hae]; exact Finset.min'_le Sn N hN
  have later : ∀ c' ∈ Sn, G c' ≠ G a → 1 ≤ G c' ∧ G c' - 1 < (turnedX T X).length ∧
      (Bk (G c' - 1)).ℓ =
        ((Bk (G c' - 1)).D ++ (Bk (G c' - 1)).v ++ (Bk (G c' - 1)).E).length ∧
      (∃ wj, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
        (E ((turnedX T X).getD (G c' - 1) 0)) wj ∧
        p + s * V.length ≤ E ((turnedX T X).getD (G c' - 1) 0) ∧
        E ((turnedX T X).getD (G c' - 1) 0) + wj.length ≤ p + t * V.length + u.length) ∧
      ∃ w₁ r₁ : Wd m, OccAt (RankR.ctxR T) (5 * τ + 3) X ((turnedX T X).getD (G c' - 1) 0) w₁ ∧
        r₁ ∈ (RankR.ctxR T).Root ∧ FracPower r₁ w₁ ∧
        n * r₁.length < w₁.length + (13 * τ + 6) * r₁.length := by
    intro c' hc' hgc
    obtain ⟨⟨wc, hoc, hc1', hc2'⟩, hnc⟩ := memN c' hc'
    obtain ⟨⟨wa, hoa, ha1', ha2'⟩, hna⟩ := memN a ha1
    have hGa := Gmono _ _ (hle1 c' hc')
    have hGt := G1 c'
    have hj : G c' - 1 < (turnedX T X).length := by omega
    have hTj : E ((turnedX T X).getD (G c' - 1) 0) < c' := G2 c' (G c' - 1) (by omega) hj
    have haT : a < E ((turnedX T X).getD (G c' - 1) 0) := by
      have a1 := G3 a (by omega)
      have a2 := Tmono (G a) (G c' - 1) (by omega) hj
      exact lt_of_le_of_ne (le_trans a1 a2) (fun he => hna ⟨_, hlive _ hj, he.symm⟩)
    obtain ⟨wj, hoj⟩ := Tocc _ hj
    have hend' := OccAt.lt_end hC hθ hoj hoc hTj
    obtain ⟨ρ, hρ, hfρ, -⟩ := hoj.root
    have hsm := hsmall _ wj ρ hoj (by omega) (by omega) hρ hfρ
    have hunc : (Bk (G c' - 1)).ℓ =
        ((Bk (G c' - 1)).D ++ (Bk (G c' - 1)).v ++ (Bk (G c' - 1)).E).length := by
      rcases FloorWide.W.N37.W.GapMid.blk_cut_or_uncut T hτ hn hX hA hj with hcut | hunc
      · exfalso
        refine FloorWide.W.N37.W.GapMid.cut_gap_empty T hτ hn hX hA hS HT hj hcut hoc hTj
          (fun hj1 => ?_)
        rw [show G c' - 1 + 1 = G c' by omega] at hj1 ⊢
        exact lt_of_le_of_ne (G3 c' hj1) (fun he => hnc ⟨_, hlive _ hj1, he.symm⟩)
      · exact hunc
    exact ⟨by omega, hj, hunc, ⟨wj, hoj, by omega, by omega⟩,
      FloorWide.W.N37.W.N38.img_small_near_top T hτ hn hX hA hS HT hj hunc hoj hρ hfρ hsm⟩
  obtain ⟨Lt, hLt⟩ : ∃ s' : Finset ℕ, s' = Sn.filter (fun c' => G c' ≠ G a) := ⟨_, rfl⟩
  have memL : ∀ c', c' ∈ Lt → c' ∈ Sn ∧ G c' ≠ G a := by
    intro c' hc'
    rw [hLt, Finset.mem_filter] at hc'
    exact hc'
  have hinjG : Set.InjOn (fun g => (turnedX T X).getD (g - 1) 0) ((Lt.image G : Finset ℕ) : Set ℕ) := by
    intro g hg g' hg' he
    simp only at he
    rw [Finset.mem_coe, Finset.mem_image] at hg hg'
    obtain ⟨c', hc', rfl⟩ := hg
    obtain ⟨c'', hc'', rfl⟩ := hg'
    obtain ⟨hcS, hgc⟩ := memL c' hc'
    obtain ⟨hcS', hgc'⟩ := memL c'' hc''
    obtain ⟨g1, gj, -⟩ := later c' hcS hgc
    obtain ⟨g1', gj', -⟩ := later c'' hcS' hgc'
    have := hgetinj _ _ gj gj' he
    omega
  have hIc := Finset.card_image_of_injOn hinjG
  have hNT2 := hNT ((Lt.image G).image (fun g => (turnedX T X).getD (g - 1) 0)) (by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨g, hg, rfl⟩ := hz
    rw [Finset.mem_image] at hg
    obtain ⟨c', hc', rfl⟩ := hg
    obtain ⟨hcS, hgc⟩ := memL c' hc'
    exact (later c' hcS hgc).2.2.2.2)
  have hsubN : Sn ⊆ Sn.filter (fun c' => G c' = G a) ∪ Lt := by
    intro c' hc'
    rw [Finset.mem_union, Finset.mem_filter, hLt, Finset.mem_filter]
    by_cases h : G c' = G a
    · exact Or.inl ⟨hc', h⟩
    · exact Or.inr ⟨hc', h⟩
  have hcardN := Finset.card_le_card hsubN
  have hcardU := Finset.card_union_le (Sn.filter (fun c' => G c' = G a)) Lt
  have c1 : (Sn.filter (fun c' => G c' = G a)).card ≤ 2 := by
    apply gap2 (G a)
    intro c' hc'
    rw [Finset.mem_filter] at hc'
    obtain ⟨⟨w', hw', -⟩, hn'⟩ := memN c' hc'.1
    exact ⟨⟨w', hw'⟩, hn', hc'.2⟩
  have hfib : ∀ g ∈ Lt.image G, (Lt.filter (fun c' => G c' = g)).card ≤ 2 := by
    intro g _
    apply gap2 g
    intro c' hc'
    rw [Finset.mem_filter] at hc'
    obtain ⟨hcS, -⟩ := memL c' hc'.1
    obtain ⟨⟨w', hw', -⟩, hn'⟩ := memN c' hcS
    exact ⟨⟨w', hw'⟩, hn', hc'.2⟩
  have hLc := Finset.card_le_mul_card_image Lt 2 hfib
  have hL2 : 2 ≤ (Lt.image G).card := by omega
  obtain ⟨g₂, hg₂, g₃, hg₃, hg23⟩ := Finset.one_lt_card.mp (show 1 < (Lt.image G).card by omega)
  rw [Finset.mem_image] at hg₂ hg₃
  obtain ⟨c₂, hc₂, rfl⟩ := hg₂
  obtain ⟨c₃, hc₃, rfl⟩ := hg₃
  obtain ⟨hc₂S, hgc₂⟩ := memL c₂ hc₂
  obtain ⟨hc₃S, hgc₃⟩ := memL c₃ hc₃
  obtain ⟨-, hj₂, hunc₂, ⟨w₂, ho₂, h2a, h2b⟩, wo₂, ro₂, oo₂, hro₂, hfro₂, hbo₂⟩ := later c₂ hc₂S hgc₂
  obtain ⟨-, hj₃, hunc₃, ⟨w₃, ho₃, h3a, h3b⟩, wo₃, ro₃, oo₃, hro₃, hfro₃, hbo₃⟩ := later c₃ hc₃S hgc₃
  obtain ⟨a₂, ha₂, hfa₂, huq₂, hL₂, -⟩ :=
    New6.img_uncut_long T hτ hn hX hA hS HT hj₂ hunc₂ ho₂
  obtain ⟨a₃, ha₃, hfa₃, huq₃, hL₃, -⟩ :=
    New6.img_uncut_long T hτ hn hX hA hS HT hj₃ hunc₃ ho₃
  have hw23 : w₂ ≠ w₃ := by
    intro he
    subst he
    have l2 := turned_root_len T hτ (by omega) hX hA hS HT hj₂ ho₂ oo₂ hro₂ hfro₂ ha₂ hfa₂
    have l3 := turned_root_len T hτ (by omega) hX hA hS HT hj₃ ho₃ oo₃ hro₃ hfro₃ ha₃ hfa₃
    have l23 := huq₂ a₃ ha₃ hfa₃
    have hne' : (turnedX T X).getD (G c₂ - 1) 0 ≠ (turnedX T X).getD (G c₃ - 1) 0 := by
      intro he'
      have := hgetinj _ _ hj₂ hj₃ he'
      have g2 := (later c₂ hc₂S hgc₂).1
      have g3 := (later c₃ hc₃S hgc₃).1
      omega
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
    · exact neartop_eqlen T hk hτ (by omega) hodd hT dec hdn hI hanc hlt oo₂ hro₂ hfro₂ hbo₂
        oo₃ hro₃ hfro₃ hbo₃ (by omega)
    · exact neartop_eqlen T hk hτ (by omega) hodd hT dec hdn hI hanc hlt oo₃ hro₃ hfro₃ hbo₃
        oo₂ hro₂ hfro₂ hbo₂ (by omega)
  have wd : ∀ a' w', OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) a' w' →
      p + s * V.length ≤ a' → a' + w'.length ≤ p + t * V.length + u.length → w' = u ∨ w' = w := by
    intro a' w' ho h1 h2
    rcases two a' w' ho h1 h2 with hm | hm
    · exact Or.inl (wordP a' w' ho h1 h2 hm)
    · exact Or.inr (wordC a' w' ho h1 h2 hm)
  have longU : ∃ ρ : Wd m, ρ ∈ (RankR.ctxR T).Root ∧ FracPower ρ u ∧
      (7 * τ + 5) * ρ.length < u.length := by
    rcases wd _ w₂ ho₂ h2a h2b with e2 | e2
    · exact ⟨a₂, ha₂, e2 ▸ hfa₂, e2 ▸ hL₂⟩
    · rcases wd _ w₃ ho₃ h3a h3b with e3 | e3
      · exact ⟨a₃, ha₃, e3 ▸ hfa₃, e3 ▸ hL₃⟩
      · exact absurd (e2.trans e3.symm) hw23
  have longW : ∃ ρ : Wd m, ρ ∈ (RankR.ctxR T).Root ∧ FracPower ρ w ∧
      (7 * τ + 5) * ρ.length < w.length := by
    rcases wd _ w₂ ho₂ h2a h2b with e2 | e2
    · rcases wd _ w₃ ho₃ h3a h3b with e3 | e3
      · exact absurd (e2.trans e3.symm) hw23
      · exact ⟨a₃, ha₃, e3 ▸ hfa₃, e3 ▸ hL₃⟩
    · exact ⟨a₂, ha₂, e2 ▸ hfa₂, e2 ▸ hL₂⟩
  have longN : ∀ N ∈ Sn, ∃ (wN ρ : Wd m), OccAt (RankR.ctxR T) (5 * τ + 3)
      (RankR.canRw T (RankR.tieCR T) X) N wN ∧ ρ ∈ (RankR.ctxR T).Root ∧ FracPower ρ wN ∧
        (7 * τ + 5) * ρ.length < wN.length := by
    intro N hN
    obtain ⟨⟨wN, oN, h1, h2⟩, -⟩ := memN N hN
    rcases wd N wN oN h1 h2 with e | e
    · obtain ⟨ρ, hρ, hfρ, hL⟩ := longU
      exact ⟨wN, ρ, oN, hρ, e ▸ hfρ, e ▸ hL⟩
    · obtain ⟨ρ, hρ, hfρ, hL⟩ := longW
      exact ⟨wN, ρ, oN, hρ, e ▸ hfρ, e ▸ hL⟩
  have one : ∀ g (s' : Finset ℕ), s' ⊆ Sn → (∀ c' ∈ s', G c' = g) → s'.card ≤ 1 := by
    intro g s' hs' hg
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra hxy
    rcases Nat.lt_or_gt_of_ne hxy with h | h
    · exact pair x y (hs' hx) (hs' hy) h ((hg x hx).trans (hg y hy).symm) (longN x (hs' hx))
    · exact pair y x (hs' hy) (hs' hx) h ((hg y hy).trans (hg x hx).symm) (longN y (hs' hy))
  have c1' : (Sn.filter (fun c' => G c' = G a)).card ≤ 1 :=
    one (G a) _ (Finset.filter_subset _ _) (fun c' hc' => (Finset.mem_filter.mp hc').2)
  have hfib1 : ∀ g ∈ Lt.image G, (Lt.filter (fun c' => G c' = g)).card ≤ 1 := by
    intro g _
    exact one g _ (fun c' hc' => (memL c' (Finset.mem_filter.mp hc').1).1)
      (fun c' hc' => (Finset.mem_filter.mp hc').2)
  have hLc1 := Finset.card_le_mul_card_image Lt 1 hfib1
  omega

end NTX

theorem nonshiftNT4At_holds {m n τ : ℕ} (hτ : 5 ≤ τ) (hodd : n % 2 = 1) (hn : 36 * τ + 17 ≤ n) :
    NonshiftNT4At m n τ := by
  intro k T hT hI dec
  exact nonshiftNT4_holds T dec (by omega) hT hodd hτ hn le_rfl (by omega)

theorem shifts719_ge15 {m n τ : ℕ} (h : 15 ≤ τ) (hodd : n % 2 = 1) (hn : 36 * τ + 17 ≤ n) :
    R557.Shifts719 m n τ :=
  shifts719_15_ofN h hodd hn (nonshiftNT4At_holds (by omega) hodd hn)

theorem shifts719_15 {m n : ℕ} (hodd : n % 2 = 1) (hn : 557 ≤ n) : R557.Shifts719 m n 15 :=
  shifts719_ge15 le_rfl hodd (by omega)

end BurnsideOdd.Cnt15
