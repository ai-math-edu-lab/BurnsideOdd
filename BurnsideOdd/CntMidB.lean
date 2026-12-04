import BurnsideOdd.CntMid
import BurnsideOdd.FlankB

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace CntMid

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp Flank

section Data7FF

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 1000000 in
theorem zoneData7FF (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {d : ℕ} (hd : 11 * τ + 6 ≤ d)
    (hdn : 2 * (2 * τ + d) + 10 * τ + 4 ≤ n) {A B A'' E B'' : Wd m}
    (hI : Inst T (RankR.tieCR T) dec A B A'' E B'') {V : Wd m} (_hV : NonRoot T V) {N : ℕ}
    {L₁ R₁ : Wd m}
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L₁ ++ GapMid.pw V N ++ R₁)
    {X L₀ Mm R₀ : Wd m} (hXd : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - (d : ℚ)))
    (hanc : AnchorD T d A'' E B'' X L₀ Mm R₀)
    (hcZ : cZ T (RankR.tieCR T) dec A'' E B'' = RankR.canRw T (RankR.tieCR T) X)
    {p M : ℕ} {u : Wd m}
    (hF : Fam T (cZ T (RankR.tieCR T) dec A'' E B'') (off T (RankR.tieCR T) dec A'' E B'' + L₁.length)
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length) V.length p M u) :
    ∃ (q₀ : ℕ) (Bk : ℕ → CanAlt.Blk (Fin m × Bool)) (Ef : ℕ ≃ ℕ) (eA eB : ℕ),
      CertP.AltDecFull T X q₀ Bk ∧ CertP.AltStage' T X q₀ Bk ∧
      CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
        (RankR.canRw T (RankR.tieCR T) X) Ef (CertM.LiveT T X) ∧
      CertM.Corr (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (RankR.canRw T (RankR.tieCR T) X) Ef
        (CertM.LiveT T X) ∧
      (p ≤ eA → ZoneSide T (cZ T (RankR.tieCR T) dec A'' E B'')
        (off T (RankR.tieCR T) dec A'' E B'' + L₁.length) eA) ∧
      ((cZ T (RankR.tieCR T) dec A'' E B'').length - (p + (M - 1) * V.length + u.length) ≤ eB →
        ZoneSide T (winv (RankR.ctxR T).inv (cZ T (RankR.tieCR T) dec A'' E B''))
          ((cZ T (RankR.tieCR T) dec A'' E B'').length -
            (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length)) eB) ∧
      (∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T X x ∧ eA < Ef x ∧
        ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (Ef x) w ∧
          Ef x + w.length < (RankR.canRw T (RankR.tieCR T) X).length - eB) → s.card ≤ 7) ∧
      (∀ j, j < (turnedX T X).length → Ef ((turnedX T X).getD j 0) ≤ eA →
        ∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T X x ∧ eA < Ef x ∧
          ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (Ef x) w ∧
            Ef x + w.length < (RankR.canRw T (RankR.tieCR T) X).length - eB) → s.card ≤ 6) ∧
      (∀ j, j < (turnedX T X).length → ∀ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
          (RankR.canRw T (RankR.tieCR T) X) (Ef ((turnedX T X).getD j 0)) wj →
        (RankR.canRw T (RankR.tieCR T) X).length - eB ≤ Ef ((turnedX T X).getD j 0) + wj.length →
        ∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T X x ∧ eA < Ef x ∧
          ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (Ef x) w ∧
            Ef x + w.length < (RankR.canRw T (RankR.tieCR T) X).length - eB) → s.card ≤ 6) ∧
      (∀ i, i < (turnedX T X).length → Ef ((turnedX T X).getD i 0) ≤ eA →
        ∀ j, j < (turnedX T X).length → ∀ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
          (RankR.canRw T (RankR.tieCR T) X) (Ef ((turnedX T X).getD j 0)) wj →
        (RankR.canRw T (RankR.tieCR T) X).length - eB ≤ Ef ((turnedX T X).getD j 0) + wj.length →
        ∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T X x ∧ eA < Ef x ∧
          ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (Ef x) w ∧
            Ef x + w.length < (RankR.canRw T (RankR.tieCR T) X).length - eB) → s.card ≤ 5) := by
  classical
  have HM : MirrorExtraHypT T := CorrT.mirrorExtraT_holds T hT hodd hτ hn
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hX' : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) :=
    scan_mono (by have : ((11 * τ + 6 : ℕ) : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
                  linarith) hXd
  have hκ : ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ) := by
    push_cast; linarith
  have hκ0 : ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) ≤ (n : ℚ) - (9 * (τ : ℚ) + 5) := by
    push_cast; linarith
  have hθ : 2 * ((RankR.ctxR T).τ + 1) ≤ 5 * τ + 3 := by rw [RankR.ctxR_τ]; omega
  have hθ1 : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3 := by rw [RankR.ctxR_τ]; omega
  obtain ⟨hFp, hFend, hocc⟩ := hF
  obtain ⟨q₀, Bk, Ef, hAD, hS, -, HTT, hCorr, hPos, hTrE, -, hCi, hliveiff, Em, hCorr0, hEm,
    hTrB⟩ := CertM.transportE_mirror T hτ hn hT hodd X hX'
  obtain ⟨q₀', Bk', hAD', hpre', hstart'⟩ := HM X Ef Em hX' HTT hCorr0 hEm
  have hmonoB := hCorr0.mono
  have hdec := P719.decomp (cZ T (RankR.tieCR T) dec A'' E B'') A'' B''
  have hmid : P719.dM (cZ T (RankR.tieCR T) dec A'' E B'') A'' B'' = L₁ ++ GapMid.pw V N ++ R₁ := hw
  have hpwl : (GapMid.pw V N).length = N * V.length := length_pw _ _
  have hCl := congrArg List.length hdec
  rw [hmid] at hCl
  simp only [List.length_append, hpwl] at hCl
  have hoff : off T (RankR.tieCR T) dec A'' E B'' =
      (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'').length := rfl
  obtain ⟨hXe, hL, hR, hbr⟩ := hanc
  obtain ⟨⟨hAc, hBc, hA''A, hB''B, hFree, -⟩, -, -⟩ := hI
  obtain ⟨R', hR'⟩ := hL.trans hA''A
  have hAc' : L₀ ++ R' ∈ (RankR.rankData T (RankR.tieCR T) dec).Can := by rw [hR']; exact hAc
  have hXe' : X = L₀ ++ (Mm ++ R₀) := by rw [hXe, List.append_assoc]
  subst hXe'
  have hX3 : L₀ ++ (Mm ++ R₀) = L₀ ++ Mm ++ R₀ := (List.append_assoc _ _ _).symm
  have HX := wordHyp_Z T hτ hκ hX'
  have HC := (wordHyp_canRw T hT hodd hτ hn hκ0 hX').2
  have hXl : (L₀ ++ (Mm ++ R₀)).length = L₀.length + Mm.length + R₀.length := by
    simp only [List.length_append]; omega
  have hstA : ∀ Y : Wd m, Y <+: L₀ → Y <+: RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)) →
      Y.length ≤ off T (RankR.tieCR T) dec A'' E B'' + L₁.length := by
    intro Y hY hYC
    rw [← hcZ] at hYC
    have := le_off_of_prefix T dec hL hY hYC
    omega
  have liveT_of := fun x (h : CertM.LiveAT T (L₀ ++ (Mm ++ R₀)) x) => CorrT.liveAT_live T hC HX h
  obtain ⟨eA, hZA, hcutA, hcutA1⟩ := sideG2 T dec hT hodd hτ hn hX' hAc' hFp hstA hAD Ef
    (CertM.LiveT T (L₀ ++ (Mm ++ R₀))) (fun x h => (hCorr.mem x h).1)
    (fun x y hx hy h => hCorr.mono x y hx hy h)
    (fun x hx hxq => img_prefix_all T hC HX hAD hCorr hx hxq)
    (fun ht => by
      have hmem : (turnedX T (L₀ ++ (Mm ++ R₀))).getD 0 0 ∈ turnedX T (L₀ ++ (Mm ++ R₀)) := by
        rw [CanAlt.getD_lt _ ht]; exact List.getElem_mem ht
      obtain ⟨w, -, hle, -⟩ := hPos 0 ht
        (liveT_of _ (CorrT.liveAT_turned T (by omega) (by omega) hX' hmem))
      exact hle)
    (transportG_of_E T hTrE)
  obtain ⟨hpreB0, hBi⟩ := suffix_can_winv T dec hT hodd hτ hn hBc (hR.trans hB''B)
  obtain ⟨R'', hR''⟩ := hpreB0
  have hBi' : winv (RankR.ctxR T).inv R₀ ++ R'' ∈ (RankR.rankData T (RankR.tieCR T) dec).Can := by
    rw [hR'']; exact hBi
  have hYe : winv (RankR.ctxR T).inv (L₀ ++ (Mm ++ R₀)) =
      winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm) := by
    rw [← List.append_assoc, winv_append]
  have hXi := scan_winv_ctxR T (by omega) (by omega) (by omega) hX'
  have hinv := hC.inv_inv
  generalize hYg : winv (RankR.ctxR T).inv (L₀ ++ (Mm ++ R₀)) = Y at hXi hAD' hpre' hstart' hTrB hmonoB hliveiff hCi hEm
  have hYY : Y = winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm) := by
    rw [← hYg, hYe]
  subst hYY
  have hstB : ∀ Y' : Wd m, Y' <+: winv (RankR.ctxR T).inv R₀ →
      Y' <+: RankR.canRw T (RankR.tieCR T)
        (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm)) →
      Y'.length ≤ (cZ T (RankR.tieCR T) dec A'' E B'').length -
        (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length) := by
    intro Y' hY1 hY2
    rw [hCi, ← hcZ] at hY2
    obtain ⟨t, ht⟩ := hY2
    obtain ⟨t', ht'⟩ := hY1
    have s1 : winv (RankR.ctxR T).inv Y' <:+ cZ T (RankR.tieCR T) dec A'' E B'' := by
      refine ⟨winv (RankR.ctxR T).inv t, ?_⟩
      have := congrArg (winv (RankR.ctxR T).inv) ht
      rw [winv_append, winv_winv hinv] at this
      exact this
    have s2 : winv (RankR.ctxR T).inv Y' <:+ B'' := by
      refine List.IsSuffix.trans ⟨winv (RankR.ctxR T).inv t', ?_⟩ hR
      have := congrArg (winv (RankR.ctxR T).inv) ht'
      rw [winv_append, winv_winv hinv] at this
      exact this
    have hM0 : 0 < (P719.dM (cZ T (RankR.tieCR T) dec A'' E B'') A'' B'').length := by
      rw [hmid]; simp only [List.length_append, hpwl]; omega
    have := suffix_le_dQ s1 s2 hM0
    rw [winv_length] at this
    omega
  obtain ⟨eB, hZB, hcutB, hcutB1⟩ := sideH2 T dec hT hodd hτ hn hXi hBi'
    (st := (cZ T (RankR.tieCR T) dec A'' E B'').length -
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length))
    (p := (cZ T (RankR.tieCR T) dec A'' E B'').length - (p + (M - 1) * V.length + u.length))
    (by omega) hstB hAD' Em
    (CertM.LiveAT T (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm)))
    (fun x h => h.1) hmonoB hpre' hstart' (transportG_of_EA T hTrB)
  have hMeet3 : ∀ t : Finset ℕ, (∀ c ∈ t, ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) c w ∧
      L₀.length ≤ c + w.length ∧ c ≤ L₀.length + Mm.length) → t.card ≤ 3 := by
    intro t ht
    rcases hbr with ⟨-, -, hME, -⟩ | ⟨-, r, r', x', y', a', -, -, -, -, -, -, -, -, hsh, hForm⟩
    · exact P719C.meet3_free T hC hX3 (fun a ha h => E_noPow T hk (by omega) hC hFree ha
        (by rw [← hME]; exact h)) t ht
    · exact P719C.meet3_seam T hC (by omega) hX3 hForm t ht
  have mir_le : ∀ x z o oz, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x o →
      OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) z oz → x ≤ z →
      RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) z ≤
        RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x := by
    intro x z o oz ho hoz hxz
    have hend : x + o.length ≤ z + oz.length := by
      rcases Nat.eq_or_lt_of_le hxz with h | h
      · subst h; rw [OccAt.unique ho hoz]
      · exact (OccAt.lt_end hC hθ1 ho hoz h).le
    obtain ⟨P, S, hl, hP⟩ := ho
    obtain ⟨P', S', hl', hP'⟩ := hoz
    rw [← hP, ← hP', RankR.mirLab_eq hl, RankR.mirLab_eq hl']
    have e1 := congrArg List.length hl.1
    have e2 := congrArg List.length hl'.1
    simp only [List.length_append] at e1 e2
    omega
  have hQP : ∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T (L₀ ++ (Mm ++ R₀)) x ∧ eA < Ef x ∧
      ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)))
        (Ef x) w ∧ Ef x + w.length <
          (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length - eB) → s.card ≤ 7 ∧
        ((∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧
          Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) ≤ eA) → s.card ≤ 6) ∧
        ((∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧ ∃ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
          (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)))
            (Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0)) wj ∧
          (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length - eB ≤
            Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) + wj.length) → s.card ≤ 6) ∧
        ((∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧
          Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) ≤ eA) →
         (∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧ ∃ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
          (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)))
            (Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0)) wj ∧
          (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length - eB ≤
            Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) + wj.length) → s.card ≤ 5) := by
    intro s hs
    set sA := s.filter (fun x => ∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x o ∧
      x + o.length < L₀.length) with hsA
    set sB := s.filter (fun x => ∃ o, OccAt (RankR.ctxR T) (5 * τ + 3)
      (L₀ ++ (Mm ++ R₀)) x o ∧ L₀.length + Mm.length < x) with hsB
    set sM := s.filter (fun x => ∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x o ∧
      L₀.length ≤ x + o.length ∧ x ≤ L₀.length + Mm.length) with hsM
    have cA : sA.card ≤ 2 := by
      apply hcutA
      intro x hx
      rw [hsA, Finset.mem_filter] at hx
      exact ⟨hx.2, x, (hs x hx.1).1, (hs x hx.1).2.1, le_rfl⟩
    have cA1 : (∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧
        Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) ≤ eA) → sA.card ≤ 1 := by
      rintro ⟨j, hj, hjle⟩
      apply hcutA1
      intro x hx
      rw [hsA, Finset.mem_filter] at hx
      refine ⟨⟨hx.2, x, (hs x hx.1).1, (hs x hx.1).2.1, le_rfl⟩, j, hj, ?_⟩
      by_contra hle
      push Not at hle
      have hlj : CertM.LiveT T (L₀ ++ (Mm ++ R₀)) ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) :=
        liveT_of _ (CorrT.liveAT_turned T (by omega) (by omega) hX' (CertP.getD_mem hj))
      have hex := (hs x hx.1).2.1
      rcases Nat.eq_or_lt_of_le hle with h | h
      · rw [h] at hex
        omega
      · have := hCorr.mono x _ (hs x hx.1).1 hlj h
        omega
    have hinj : Set.InjOn (RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)))
        (sB : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.coe_filter, hsB, Set.mem_ofPred_eq] at ha hb
      rw [← CertM.mirLab_inv hC HX (hCorr.mem a (hs a ha.1).1).1, hab,
        CertM.mirLab_inv hC HX (hCorr.mem b (hs b hb.1).1).1]
    have counted : ∀ x ∈ sB,
        (∃ o, OccAt (RankR.ctxR T) (5 * τ + 3)
          (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm))
          (RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x) o ∧
          RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x + o.length <
            (winv (RankR.ctxR T).inv R₀).length) ∧
        ((∃ a, CertM.LiveAT T (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm)) a ∧
            eB < Em a ∧ a ≤ RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x) ∨
          (¬ CertM.LiveAT T (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm))
              (RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x) ∧
            ∃ q ∈ turnedX T (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm)),
              q ≤ RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x)) := by
      intro x hx
      rw [hsB, Finset.mem_filter] at hx
      obtain ⟨o, ho, hxo⟩ := hx.2
      obtain ⟨hlx, -, wx, hwx, hwxf⟩ := hs x hx.1
      have hxlab := (hCorr.mem x hlx).1
      refine ⟨?_, ?_⟩
      · obtain ⟨P, S, hl, hP⟩ := ho
        have hlw := RankR.longOcc_winv hC hl
        rw [hYe] at hlw
        refine ⟨winv (RankR.ctxR T).inv o, ⟨_, _, hlw, ?_⟩, ?_⟩
        · rw [winv_length, ← hP, RankR.mirLab_eq hl]
        · rw [← hP, RankR.mirLab_eq hl, winv_length, winv_length]
          have := congrArg List.length hl.1
          simp only [List.length_append] at this
          omega
      by_cases hz : ∃ z, CertM.LiveAT T (L₀ ++ (Mm ++ R₀)) z ∧ x ≤ z ∧
          ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3)
            (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))) (Ef z) w ∧ Ef z + w.length <
              (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length - eB
      · obtain ⟨z, hz, hxz, wz, hwz, hwzf⟩ := hz
        obtain ⟨oz, hoz⟩ := OccAt.of_label hC HX hz.1
        refine Or.inl ⟨RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) z,
          (hliveiff z hz.1).mpr hz, ?_, mir_le x z o oz ho hoz hxz⟩
        rw [hEm z hz]
        obtain ⟨P, S, hl, hP⟩ := hwz
        rw [← hP, RankR.mirLab_eq hl]
        have := congrArg List.length hl.1
        simp only [List.length_append] at this
        omega
      ·
        have hnA : ¬ CertM.LiveAT T (L₀ ++ (Mm ++ R₀)) x :=
          fun hA => hz ⟨x, hA, le_rfl, wx, hwx, hwxf⟩
        obtain ⟨-, -, q, hqσ, hsucc⟩ := CorrT.liveT_not_liveA T (by omega) (by omega) hX' hlx hnA
        have hsort := TState.ofWord_sorted hC HX
        have hxq := (CertM.succOf_lt_le _ hsort hsucc).1
        obtain ⟨oq, hoq⟩ := OccAt.of_label hC HX (turned_mem_labels T hqσ)
        refine Or.inr ⟨fun h => hnA ((hliveiff x hxlab).mp h),
          RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) q, ?_,
          mir_le x q o oq ho hoq hxq.le⟩
        obtain ⟨P, S, hl, hP⟩ := hoq
        have ht := (turned_winv T hτ (by omega) HX hl).mp (by rw [hP]; exact hqσ)
        rw [hYe] at ht
        rw [← hP, RankR.mirLab_eq hl]
        exact ht
    have cB : sB.card ≤ 2 := by
      rw [← Finset.card_image_of_injOn hinj]
      apply hcutB
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact counted x hx
    have cB1 : (∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧ ∃ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
          (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)))
            (Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0)) wj ∧
          (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length - eB ≤
            Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) + wj.length) → sB.card ≤ 1 := by
      rintro ⟨j, hj, wj, hwj, hjf⟩
      have hjσ : (turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0 ∈ turnedX T (L₀ ++ (Mm ++ R₀)) :=
        CertP.getD_mem hj
      have hlj : CertM.LiveT T (L₀ ++ (Mm ++ R₀)) ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) :=
        liveT_of _ (CorrT.liveAT_turned T (by omega) (by omega) hX' hjσ)
      have hjlab := (hCorr.mem _ hlj).1
      obtain ⟨oj, hoj⟩ := OccAt.of_label hC HX hjlab
      have hmT : RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀))
          ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) ∈
          turnedX T (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm)) := by
        obtain ⟨P, S, hl, hP⟩ := hoj
        have ht := (turned_winv T hτ (by omega) HX hl).mp (by rw [hP]; exact hjσ)
        rw [hYe] at ht
        rw [← hP, RankR.mirLab_eq hl]
        exact ht
      rw [← Finset.card_image_of_injOn hinj]
      apply hcutB1
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      refine ⟨counted x hx, _, hmT, ?_⟩
      have hx' := hx
      rw [hsB, Finset.mem_filter] at hx'
      obtain ⟨o, ho, -⟩ := hx'.2
      obtain ⟨hlx, -, wx, hwx, hwxf⟩ := hs x hx'.1
      have hE : Ef x < Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) := by
        by_contra hge
        push Not at hge
        rcases Nat.eq_or_lt_of_le hge with h | h
        · rw [h] at hwj
          have := OccAt.unique hwj hwx
          subst this
          omega
        · have := OccAt.lt_end hC hθ1 hwj hwx h
          omega
      have hxj : x < (turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0 := by
        by_contra hge
        push Not at hge
        rcases Nat.eq_or_lt_of_le hge with h | h
        · rw [h] at hE; omega
        · have := hCorr.mono _ x hlj hlx h
          omega
      have hle := mir_le x _ o oj ho hoj hxj.le
      rcases Nat.eq_or_lt_of_le hle with h | h
      · exfalso
        have := congrArg (RankR.mirLab (RankR.ctxR T) (5 * τ + 3)
          (winv (RankR.ctxR T).inv (L₀ ++ (Mm ++ R₀)))) h
        rw [CertM.mirLab_inv hC HX hjlab, CertM.mirLab_inv hC HX (hCorr.mem x hlx).1] at this
        omega
      · exact h
    have cM : sM.card ≤ 3 := by
      apply hMeet3 sM
      intro x hx
      rw [hsM, Finset.mem_filter] at hx
      exact hx.2
    have hsub : s ⊆ sA ∪ sB ∪ sM := by
      intro x hx
      obtain ⟨o, ho⟩ := OccAt.of_label hC HX (hCorr.mem x (hs x hx).1).1
      simp only [Finset.mem_union, hsA, hsB, hsM, Finset.mem_filter]
      rcases Nat.lt_or_ge (x + o.length) L₀.length with h1 | h1
      · exact Or.inl (Or.inl ⟨hx, o, ho, h1⟩)
      rcases Nat.lt_or_ge (L₀.length + Mm.length) x with h2 | h2
      · exact Or.inl (Or.inr ⟨hx, o, ho, h2⟩)
      · exact Or.inr ⟨hx, o, ho, h1, h2⟩
    have := Finset.card_le_card hsub
    have u2 := Finset.card_union_le (sA ∪ sB) sM
    have u3 := Finset.card_union_le sA sB
    exact ⟨by omega, fun hj => by have := cA1 hj; omega, fun hj => by have := cB1 hj; omega,
      fun hj hj' => by have := cA1 hj; have := cB1 hj'; omega⟩
  refine ⟨q₀, Bk, Ef, eA, eB, hAD, hS, HTT, hCorr, fun h => by rw [hcZ]; exact hZA h,
    fun h => ?_, fun s hs => (hQP s hs).1, fun j hj hle s hs => (hQP s hs).2.1 ⟨j, hj, hle⟩,
    fun j hj wj hwj hjf s hs => (hQP s hs).2.2.1 ⟨j, hj, wj, hwj, hjf⟩,
    fun i hi hile j hj wj hwj hjf s hs => (hQP s hs).2.2.2 ⟨i, hi, hile⟩ ⟨j, hj, wj, hwj, hjf⟩⟩
  have := hZB h
  rw [hCi, ← hcZ] at this
  exact this

end Data7FF

end CntMid

end BurnsideOdd
