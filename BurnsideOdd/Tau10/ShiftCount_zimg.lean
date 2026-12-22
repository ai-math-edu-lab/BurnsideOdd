import BurnsideOdd.Cnt3H

set_option linter.unusedSectionVars false

set_option linter.style.longLine false

namespace BurnsideOdd.ShiftZone

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp Cnt7 CntMid Flank Cnt8 Seam3 Six

open Cnt6

open Cnt3

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def ZoneImgF3 (d : ℕ) : Prop :=
  ∀ A B A'' E B'' : Wd m, Inst T (RankR.tieCR T) dec A B A'' E B'' →
    ∀ V : Wd m, NonRoot T V → ∀ (N : ℕ) (L₁ R₁ : Wd m),
      P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L₁ ++ GapMid.pw V N ++ R₁ →
      ∀ X L₀ Mm R₀ : Wd m, X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - (d : ℚ)) →
      AnchorD T d A'' E B'' X L₀ Mm R₀ →
      cZ T (RankR.tieCR T) dec A'' E B'' = RankR.canRw T (RankR.tieCR T) X →
      ∀ (p M : ℕ) (u : Wd m),
        Fam T (cZ T (RankR.tieCR T) dec A'' E B'') (off T (RankR.tieCR T) dec A'' E B'' + L₁.length)
          (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length) V.length p M u →
        ∃ (Ef : ℕ ≃ ℕ) (eA eB : ℕ),
          CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
            (RankR.canRw T (RankR.tieCR T) X) Ef (CertM.LiveT T X) ∧
          (p ≤ eA → ZoneSide T (cZ T (RankR.tieCR T) dec A'' E B'')
            (off T (RankR.tieCR T) dec A'' E B'' + L₁.length) eA) ∧
          ((cZ T (RankR.tieCR T) dec A'' E B'').length - (p + (M - 1) * V.length + u.length) ≤ eB →
            ZoneSide T (winv (RankR.ctxR T).inv (cZ T (RankR.tieCR T) dec A'' E B''))
              ((cZ T (RankR.tieCR T) dec A'' E B'').length -
                (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length)) eB) ∧
          (∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T X x ∧ eA < Ef x ∧
            ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (Ef x) w ∧
              Ef x + w.length < (RankR.canRw T (RankR.tieCR T) X).length - eB) → s.card ≤ 6) ∧
          (∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T X x ∧ eA < Ef x ∧
            ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (Ef x) w ∧
              Ef x + w.length < (RankR.canRw T (RankR.tieCR T) X).length - eB) →
            ResW T (RankR.canRw T (RankR.tieCR T) X) Ef (off T (RankR.tieCR T) dec A'' E B'' + L₁.length)
              (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length) V.length s →
            s.card ≤ 5 ∧
            ((∃ j, j < (turnedX T X).length ∧ Ef ((turnedX T X).getD j 0) ≤ eA) → s.card ≤ 4) ∧
            ((∃ j, j < (turnedX T X).length ∧ ∃ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
                (RankR.canRw T (RankR.tieCR T) X) (Ef ((turnedX T X).getD j 0)) wj ∧
                (RankR.canRw T (RankR.tieCR T) X).length - eB ≤
                  Ef ((turnedX T X).getD j 0) + wj.length) → s.card ≤ 4) ∧
            ((∃ j, j < (turnedX T X).length ∧ Ef ((turnedX T X).getD j 0) ≤ eA) →
              (∃ j, j < (turnedX T X).length ∧ ∃ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
                (RankR.canRw T (RankR.tieCR T) X) (Ef ((turnedX T X).getD j 0)) wj ∧
                (RankR.canRw T (RankR.tieCR T) X).length - eB ≤
                  Ef ((turnedX T X).getD j 0) + wj.length) → s.card ≤ 3)) ∧
          off T (RankR.tieCR T) dec A'' E B'' + L₁.length ≤ eA ∧
          (cZ T (RankR.tieCR T) dec A'' E B'').length -
            (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length) ≤ eB
          ∧
          (p ≤ eA → (cZ T (RankR.tieCR T) dec A'' E B'').length - (p + (M - 1) * V.length + u.length) ≤ eB →
            (∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T X x ∧ eA < Ef x ∧
              ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (Ef x) w ∧
                Ef x + w.length < (RankR.canRw T (RankR.tieCR T) X).length - eB) → s.card ≤ 4) ∧
            (∃ j, j < (turnedX T X).length ∧ Ef ((turnedX T X).getD j 0) ≤ eA) ∧
            (∃ j, j < (turnedX T X).length ∧ ∃ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
              (RankR.canRw T (RankR.tieCR T) X) (Ef ((turnedX T X).getD j 0)) wj ∧
              (RankR.canRw T (RankR.tieCR T) X).length - eB ≤ Ef ((turnedX T X).getD j 0) + wj.length))
          ∧
          (p ≤ eA → ∃ j, j < (turnedX T X).length ∧ Ef ((turnedX T X).getD j 0) ≤ eA) ∧
          ((cZ T (RankR.tieCR T) dec A'' E B'').length - (p + (M - 1) * V.length + u.length) ≤ eB →
            ∃ j, j < (turnedX T X).length ∧ ∃ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
              (RankR.canRw T (RankR.tieCR T) X) (Ef ((turnedX T X).getD j 0)) wj ∧
              (RankR.canRw T (RankR.tieCR T) X).length - eB ≤ Ef ((turnedX T X).getD j 0) + wj.length)

set_option maxHeartbeats 4000000 in
theorem zoneImgF3_holds (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {d : ℕ} (hd : 11 * τ + 6 ≤ d)
    (_hdn : 2 * (2 * τ + d) + 10 * τ + 4 ≤ n) :
    ZoneImgF3 T dec d := by
  classical
  intro A B A'' E B'' hI V hV N L₁ R₁ hw X L₀ Mm R₀ hXd hanc hcZ p M u hF
  have HM : MirrorExtraHypT T := FloorWide.W.N37.W.N37.S.CorrT.mirrorExtraT_holds T hT hodd hτ hn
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
    hTrB⟩ := FloorWide.W.N37.W.N37.S.CertM.transportE_mirror T hτ hn hT hodd X hX'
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
  have hXl : (L₀ ++ (Mm ++ R₀)).length = L₀.length + Mm.length + R₀.length := by
    simp only [List.length_append]; omega

  have hstA : ∀ Y : Wd m, Y <+: L₀ → Y <+: RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)) →
      Y.length ≤ off T (RankR.tieCR T) dec A'' E B'' + L₁.length := by
    intro Y hY hYC
    rw [← hcZ] at hYC
    have := le_off_of_prefix T dec hL hY hYC
    omega
  have liveT_of := fun x (h : CertM.LiveAT T (L₀ ++ (Mm ++ R₀)) x) => CorrT.liveAT_live T hC HX h
  obtain ⟨aEnd, za, hcutA1, hcutA0, hNTA⟩ := sideA1F T dec hT hodd hτ hn hX' hAc' hFp hstA hAD Ef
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

  obtain ⟨hpreB0, hBi⟩ := FloorWide.W.N37.W.N37.S.GapMid.suffix_can_winv T dec hT hodd hτ hn hBc (hR.trans hB''B)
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
  obtain ⟨bEnd, zbF, b5⟩ := sideH5F T dec hT hodd hτ hn hXi hBi'
    (st := (cZ T (RankR.tieCR T) dec A'' E B'').length -
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length))
    (p := (cZ T (RankR.tieCR T) dec A'' E B'').length - (p + (M - 1) * V.length + u.length))
    (by omega) hstB hAD' Em
    (CertM.LiveAT T (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm)))
    (fun x h => h.1) hmonoB hpre' hstart' (transportG_of_EA T hTrB)

  have zb := fun h => (zbF h).1

  let lo := off T (RankR.tieCR T) dec A'' E B'' + L₁.length
  let hi := lo + N * V.length
  let right := (cZ T (RankR.tieCR T) dec A'' E B'').length - hi
  have rlt : right < (cZ T (RankR.tieCR T) dec A'' E B'').length -
      (p + (M - 1) * V.length + u.length) := by dsimp [right,hi,lo]; omega
  let eA := max aEnd lo
  let eB := max bEnd right
  have loA : lo ≤ eA := le_max_right _ _
  have rightB : right ≤ eB := le_max_right _ _
  have aA : aEnd ≤ eA := le_max_left _ _
  have hZA := raise_zoneF T (st := lo) hFp za
  have hZB := raise_zoneF T (st := right) rlt zb
  have hB5 := sideB_monoF T (le_max_left bEnd right) b5
  obtain ⟨hcutB, hcutB1⟩ := sideH5_le T hτ hn hXi hB5
  have HY := wordHyp_Z T hτ hκ hXi
  have first_leY : ∀ q ∈ turnedX T (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm)),
      (turnedX T (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm))).getD 0 0 ≤ q := by
    have hsortT := canCfgW_sorted hC HY (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm)))
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; rw [CanAlt.getD_lt _ hi]
    · have := CertP.getD_lt_getD hsortT h hi
      rw [CanAlt.getD_lt _ hi] at this
      exact this.le
  have hZA' : p ≤ eA → ZoneSide T (cZ T (RankR.tieCR T) dec A'' E B'')
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length) eA := fun h => by rw [hcZ]; exact hZA h
  have hZB' : (cZ T (RankR.tieCR T) dec A'' E B'').length - (p + (M - 1) * V.length + u.length) ≤ eB →
      ZoneSide T (winv (RankR.ctxR T).inv (cZ T (RankR.tieCR T) dec A'' E B''))
        ((cZ T (RankR.tieCR T) dec A'' E B'').length -
          (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length)) eB := fun h => by
    have := hZB h
    rw [hCi, ← hcZ] at this
    exact this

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

  have aft : (∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧
      Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) ≤ eA) →
      ∀ x, CertM.LiveT T (L₀ ++ (Mm ++ R₀)) x → eA < Ef x →
        ∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧
          (turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0 < x := by
    rintro ⟨j, hj, hjle⟩ x hlx hex
    refine ⟨j, hj, ?_⟩
    by_contra hle
    push Not at hle
    have hlj : CertM.LiveT T (L₀ ++ (Mm ++ R₀)) ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) :=
      liveT_of _ (CorrT.liveAT_turned T (by omega) (by omega) hX' (CertP.getD_mem hj))
    rcases Nat.eq_or_lt_of_le hle with h | h
    · rw [h] at hex
      omega
    · have := hCorr.mono x _ hlx hlj h
      omega

  have hSA : ∀ t : Finset ℕ, (∀ x ∈ t, CertM.LiveT T (L₀ ++ (Mm ++ R₀)) x ∧ eA < Ef x ∧
      ∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x o ∧ x + o.length < L₀.length) →
      t.card ≤ 1 := by
    intro t ht
    exact hcutA1 t fun x hx =>
      ⟨⟨(ht x hx).2.2, x, (ht x hx).1, lt_of_le_of_lt aA (ht x hx).2.1, le_rfl⟩, (ht x hx).1⟩
  have hSA0 : (∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧
      Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) ≤ eA) →
      ∀ t : Finset ℕ, (∀ x ∈ t, CertM.LiveT T (L₀ ++ (Mm ++ R₀)) x ∧ eA < Ef x ∧
        ∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x o ∧ x + o.length < L₀.length) →
      t.card = 0 := by
    intro hj t ht
    exact hcutA0 t fun x hx =>
      ⟨⟨⟨(ht x hx).2.2, x, (ht x hx).1, lt_of_le_of_lt aA (ht x hx).2.1, le_rfl⟩, (ht x hx).1⟩,
        aft hj x (ht x hx).1 (ht x hx).2.1⟩
  have hinjT : ∀ t : Finset ℕ, (∀ x ∈ t, CertM.LiveT T (L₀ ++ (Mm ++ R₀)) x) →
      Set.InjOn (RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀))) (t : Set ℕ) := by
    intro t ht a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    rw [← CertM.mirLab_inv hC HX (hCorr.mem a (ht a ha)).1, hab,
      CertM.mirLab_inv hC HX (hCorr.mem b (ht b hb)).1]

  have counted : ∀ x, (CertM.LiveT T (L₀ ++ (Mm ++ R₀)) x ∧ eA < Ef x ∧
        (∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)))
          (Ef x) w ∧ Ef x + w.length <
            (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length - eB) ∧
        ∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x o ∧
          L₀.length + Mm.length < x) →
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
    obtain ⟨hlx, -, ⟨wx, hwx, hwxf⟩, o, ho, hxo⟩ := hx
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

  have hSB : ∀ t : Finset ℕ, (∀ x ∈ t, CertM.LiveT T (L₀ ++ (Mm ++ R₀)) x ∧ eA < Ef x ∧
      (∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)))
        (Ef x) w ∧ Ef x + w.length <
          (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length - eB) ∧
      ∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x o ∧
        L₀.length + Mm.length < x) → t.card ≤ 2 := by
    intro t ht
    rw [← Finset.card_image_of_injOn (hinjT t fun x hx => (ht x hx).1)]
    apply hcutB
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact counted x (ht x hx)
  have flankB : (∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧ ∃ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
        (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)))
          (Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0)) wj ∧
        (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length - eB ≤
          Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) + wj.length) →
      ∀ x, (CertM.LiveT T (L₀ ++ (Mm ++ R₀)) x ∧ eA < Ef x ∧
        (∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)))
          (Ef x) w ∧ Ef x + w.length <
            (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length - eB) ∧
        ∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x o ∧
          L₀.length + Mm.length < x) →
      ∃ q ∈ turnedX T (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm)),
        q < RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x := by
    rintro ⟨j, hj, wj, hwj, hjf⟩ x hxB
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
    refine ⟨_, hmT, ?_⟩
    obtain ⟨hlx, -, ⟨wx, hwx, hwxf⟩, o, ho, -⟩ := hxB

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
  have hSB1 : (∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧ ∃ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
        (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)))
          (Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0)) wj ∧
        (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length - eB ≤
          Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) + wj.length) →
      ∀ t : Finset ℕ, (∀ x ∈ t, CertM.LiveT T (L₀ ++ (Mm ++ R₀)) x ∧ eA < Ef x ∧
        (∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)))
          (Ef x) w ∧ Ef x + w.length <
            (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length - eB) ∧
        ∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x o ∧
          L₀.length + Mm.length < x) → t.card ≤ 1 := by
    intro hj t ht
    rw [← Finset.card_image_of_injOn (hinjT t fun x hx => (ht x hx).1)]
    apply hcutB1
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨counted x (ht x hx), flankB hj x (ht x hx)⟩

  have hQ4 : p ≤ eA → (cZ T (RankR.tieCR T) dec A'' E B'').length - (p + (M - 1) * V.length + u.length) ≤ eB →
      (∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T (L₀ ++ (Mm ++ R₀)) x ∧ eA < Ef x ∧
        ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)))
          (Ef x) w ∧ Ef x + w.length <
            (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length - eB) → s.card ≤ 4) ∧
      (∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧ Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) ≤ eA) ∧
      (∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧ ∃ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
        (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))) (Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0)) wj ∧
        (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length - eB ≤ Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) + wj.length) := by
    intro hpA hpB
    have eAd : eA = max aEnd lo := rfl
    have eBd : eB = max bEnd right := rfl
    have hlo : lo = off T (RankR.tieCR T) dec A'' E B'' + L₁.length := rfl
    have hrt : right = (cZ T (RankR.tieCR T) dec A'' E B'').length - (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length) := rfl
    have bB : bEnd ≤ eB := le_max_left _ _
    have hpa : p ≤ aEnd := by
      have := hFp
      by_contra hc
      have : eA = lo := by rw [eAd]; exact max_eq_right (by omega)
      omega
    have hpb : (cZ T (RankR.tieCR T) dec A'' E B'').length - (p + (M - 1) * V.length + u.length) ≤ bEnd := by
      have := rlt
      by_contra hc
      have : eB = right := by rw [eBd]; exact max_eq_right (by omega)
      omega
    obtain ⟨-, hlenA, hfA⟩ := hNTA hpa
    have LF : ∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧
        Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) ≤ eA := ⟨0, hlenA, le_trans hfA aA⟩
    obtain ⟨-, hlenY, hfB⟩ := zbF hpb
    have hu0Y : (turnedX T (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm))).getD 0 0 ∈ turnedX T (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm)) := CertP.getD_mem hlenY
    have hu0L : CertM.LiveAT T (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm)) ((turnedX T (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm))).getD 0 0) :=
      CorrT.liveAT_turned T (by omega) (by omega) hXi hu0Y

    have RF : (∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧ ∃ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
        (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))) (Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0)) wj ∧
        (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length - eB ≤ Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) + wj.length) := by
      have HRc : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
          (RankR.tieCR T (L₀ ++ (Mm ++ R₀))) (L₀ ++ (Mm ++ R₀)) :=
        TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX'
      have HCw := HRc.canR
      obtain ⟨oY, PY, SY, hlY, hPY⟩ := OccAt.of_label hC HY (turned_mem_labels T hu0Y)
      have hlX := RankR.longOcc_winv hC hlY
      have hYX : winv (RankR.ctxR T).inv (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm)) = (L₀ ++ (Mm ++ R₀)) := by
        rw [← hYe]; exact winv_winv hinv _
      rw [hYX] at hlX
      have hlPY : (winv (RankR.ctxR T).inv PY).length = PY.length := winv_length _ _
      have hzT : (winv (RankR.ctxR T).inv SY).length ∈ turnedX T (L₀ ++ (Mm ++ R₀)) :=
        (turned_winv T hτ (by omega) HX hlX).mpr (by rw [hYe, hlPY, hPY]; exact hu0Y)
      have hzA := CorrT.liveAT_turned T (by omega) (by omega) hX' hzT
      have hzL := liveT_of _ hzA
      have hm1 := RankR.mirLab_eq hlX
      rw [hlPY, hPY] at hm1
      have hEz := hEm _ hzA
      rw [hm1] at hEz
      obtain ⟨wz, Pz, Sz, hlz, hPz⟩ := OccAt.of_label hC HCw (hCorr.mem _ hzL).2
      have hm2 := RankR.mirLab_eq hlz
      rw [hPz] at hm2
      have hm2' : RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)))
          (Ef (winv (RankR.ctxR T).inv SY).length) = Sz.length := hm2
      rw [hm2'] at hEz
      have hCl := congrArg List.length hlz.1
      simp only [List.length_append] at hCl
      have hCl' : (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length = Pz.length + wz.length + Sz.length := hCl
      have hoz : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)))
          (Ef (winv (RankR.ctxR T).inv SY).length) wz := ⟨Pz, Sz, hlz, hPz⟩
      obtain ⟨j, hj, hjz⟩ := CertP.mem_getD hzT
      refine ⟨j, hj, wz, ?_, ?_⟩
      · rw [hjz]; exact hoz
      · rw [hjz, ← hPz]; omega
    refine ⟨fun s hs => ?_, LF, RF⟩
    set sA := s.filter (fun x => ∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x o ∧
      x + o.length < L₀.length) with hsA
    set sB := s.filter (fun x => ∃ o, OccAt (RankR.ctxR T) (5 * τ + 3)
      (L₀ ++ (Mm ++ R₀)) x o ∧ L₀.length + Mm.length < x) with hsB
    set sM := s.filter (fun x => ∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x o ∧
      L₀.length ≤ x + o.length ∧ x ≤ L₀.length + Mm.length) with hsM
    have memA : ∀ x ∈ sA, CertM.LiveT T (L₀ ++ (Mm ++ R₀)) x ∧ eA < Ef x ∧
        ∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x o ∧ x + o.length < L₀.length := by
      intro x hx
      rw [hsA, Finset.mem_filter] at hx
      exact ⟨(hs x hx.1).1, (hs x hx.1).2.1, hx.2⟩
    have memB : ∀ x ∈ sB, CertM.LiveT T (L₀ ++ (Mm ++ R₀)) x ∧ eA < Ef x ∧
        (∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)))
          (Ef x) w ∧ Ef x + w.length <
            (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length - eB) ∧
        ∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x o ∧
          L₀.length + Mm.length < x := by
      intro x hx
      rw [hsB, Finset.mem_filter] at hx
      exact ⟨(hs x hx.1).1, (hs x hx.1).2.1, (hs x hx.1).2.2, hx.2⟩
    have cA := hSA sA memA
    have cA0 := fun hj => hSA0 hj sA memA
    have cB := hSB sB memB
    have cB1 := fun hj => hSB1 hj sB memB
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

    have cM3 : sM.card ≤ 3 := by
      rcases hbr with ⟨-, -, hME, -⟩ | ⟨-, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hForm⟩
      · have := meet2_free T hC hX3 (fun a ha h => E_noPow T hk (by omega) hC hFree ha
          (by rw [← hME]; exact h)) sM (fun x hx => by rw [hsM, Finset.mem_filter] at hx; exact hx.2)
        omega
      · apply P719C.meet3_seam T hC (by omega) hX3 hForm
        intro x hx
        rw [hsM, Finset.mem_filter] at hx
        exact hx.2
    have cA0 := hSA0 LF sA memA
    have cB1 : sB.card ≤ 1 := by
      rw [← Finset.card_image_of_injOn (hinjT sB fun x hx => (memB x hx).1)]
      apply hcutB1
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      refine ⟨counted x (memB x hx), ?_⟩
      rcases (counted x (memB x hx)).2 with ⟨a, ha, hea, hax⟩ | ⟨hna, q, hq, hqx⟩
      · refine ⟨_, hu0Y, ?_⟩
        have : (turnedX T (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm))).getD 0 0 < a := by
          by_contra hle
          push Not at hle
          rcases Nat.eq_or_lt_of_le hle with h | h
          · rw [← h] at hfB; omega
          · have := hmonoB a _ ha hu0L h; omega
        omega
      · refine ⟨q, hq, lt_of_le_of_ne hqx ?_⟩
        intro e
        exact hna (e ▸ CorrT.liveAT_turned T (by omega) (by omega) hXi hq)
    omega

  have hLF1 : p ≤ eA → ∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧
      Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) ≤ eA := by
    intro hpA
    have eAd : eA = max aEnd lo := rfl
    have hpa : p ≤ aEnd := by
      have := hFp
      by_contra hc
      have : eA = lo := by rw [eAd]; exact max_eq_right (by omega)
      omega
    obtain ⟨-, hlenA, hfA⟩ := hNTA hpa
    exact ⟨0, hlenA, le_trans hfA aA⟩
  have hRF1 : (cZ T (RankR.tieCR T) dec A'' E B'').length - (p + (M - 1) * V.length + u.length) ≤ eB →
      ∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧ ∃ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
        (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))) (Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0)) wj ∧
        (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length - eB ≤ Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) + wj.length := by
    intro hpB
    clear hQ4 hLF1
    have eBd : eB = max bEnd right := rfl
    have bB : bEnd ≤ eB := le_max_left _ _
    have hpb : (cZ T (RankR.tieCR T) dec A'' E B'').length - (p + (M - 1) * V.length + u.length) ≤ bEnd := by
      have := rlt
      by_contra hc
      have : eB = right := by rw [eBd]; exact max_eq_right (by omega)
      omega
    obtain ⟨-, hlenY, hfB⟩ := zbF hpb
    have hu0Y : (turnedX T (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm))).getD 0 0 ∈ turnedX T (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm)) := CertP.getD_mem hlenY
    have hu0L : CertM.LiveAT T (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm)) ((turnedX T (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm))).getD 0 0) :=
      CorrT.liveAT_turned T (by omega) (by omega) hXi hu0Y

    have RF : (∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧ ∃ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
        (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))) (Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0)) wj ∧
        (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length - eB ≤ Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) + wj.length) := by
      have HRc : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
          (RankR.tieCR T (L₀ ++ (Mm ++ R₀))) (L₀ ++ (Mm ++ R₀)) :=
        TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX'
      have HCw := HRc.canR
      obtain ⟨oY, PY, SY, hlY, hPY⟩ := OccAt.of_label hC HY (turned_mem_labels T hu0Y)
      have hlX := RankR.longOcc_winv hC hlY
      have hYX : winv (RankR.ctxR T).inv (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm)) = (L₀ ++ (Mm ++ R₀)) := by
        rw [← hYe]; exact winv_winv hinv _
      rw [hYX] at hlX
      have hlPY : (winv (RankR.ctxR T).inv PY).length = PY.length := winv_length _ _
      have hzT : (winv (RankR.ctxR T).inv SY).length ∈ turnedX T (L₀ ++ (Mm ++ R₀)) :=
        (turned_winv T hτ (by omega) HX hlX).mpr (by rw [hYe, hlPY, hPY]; exact hu0Y)
      have hzA := CorrT.liveAT_turned T (by omega) (by omega) hX' hzT
      have hzL := liveT_of _ hzA
      have hm1 := RankR.mirLab_eq hlX
      rw [hlPY, hPY] at hm1
      have hEz := hEm _ hzA
      rw [hm1] at hEz
      obtain ⟨wz, Pz, Sz, hlz, hPz⟩ := OccAt.of_label hC HCw (hCorr.mem _ hzL).2
      have hm2 := RankR.mirLab_eq hlz
      rw [hPz] at hm2
      have hm2' : RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)))
          (Ef (winv (RankR.ctxR T).inv SY).length) = Sz.length := hm2
      rw [hm2'] at hEz
      have hCl := congrArg List.length hlz.1
      simp only [List.length_append] at hCl
      have hCl' : (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length = Pz.length + wz.length + Sz.length := hCl
      have hoz : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)))
          (Ef (winv (RankR.ctxR T).inv SY).length) wz := ⟨Pz, Sz, hlz, hPz⟩
      obtain ⟨j, hj, hjz⟩ := CertP.mem_getD hzT
      refine ⟨j, hj, wz, ?_, ?_⟩
      · rw [hjz]; exact hoz
      · rw [hjz, ← hPz]; omega
    exact RF

  have hQP : ∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T (L₀ ++ (Mm ++ R₀)) x ∧ eA < Ef x ∧
      ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)))
        (Ef x) w ∧ Ef x + w.length <
          (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length - eB) → s.card ≤ 6 ∧
        (ResW T (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))) Ef
          (off T (RankR.tieCR T) dec A'' E B'' + L₁.length)
          (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length) V.length s →
        s.card ≤ 5 ∧
        ((∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧
          Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) ≤ eA) → s.card ≤ 4) ∧
        ((∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧ ∃ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
          (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)))
            (Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0)) wj ∧
          (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length - eB ≤
            Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) + wj.length) → s.card ≤ 4) ∧
        ((∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧
          Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) ≤ eA) →
         (∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧ ∃ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
          (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)))
            (Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0)) wj ∧
          (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length - eB ≤
            Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) + wj.length) → s.card ≤ 3)) := by
    intro s hs
    set sA := s.filter (fun x => ∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x o ∧
      x + o.length < L₀.length) with hsA
    set sB := s.filter (fun x => ∃ o, OccAt (RankR.ctxR T) (5 * τ + 3)
      (L₀ ++ (Mm ++ R₀)) x o ∧ L₀.length + Mm.length < x) with hsB
    set sM := s.filter (fun x => ∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x o ∧
      L₀.length ≤ x + o.length ∧ x ≤ L₀.length + Mm.length) with hsM
    have memA : ∀ x ∈ sA, CertM.LiveT T (L₀ ++ (Mm ++ R₀)) x ∧ eA < Ef x ∧
        ∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x o ∧ x + o.length < L₀.length := by
      intro x hx
      rw [hsA, Finset.mem_filter] at hx
      exact ⟨(hs x hx.1).1, (hs x hx.1).2.1, hx.2⟩
    have memB : ∀ x ∈ sB, CertM.LiveT T (L₀ ++ (Mm ++ R₀)) x ∧ eA < Ef x ∧
        (∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)))
          (Ef x) w ∧ Ef x + w.length <
            (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length - eB) ∧
        ∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x o ∧
          L₀.length + Mm.length < x := by
      intro x hx
      rw [hsB, Finset.mem_filter] at hx
      exact ⟨(hs x hx.1).1, (hs x hx.1).2.1, (hs x hx.1).2.2, hx.2⟩
    have cA := hSA sA memA
    have cA0 := fun hj => hSA0 hj sA memA
    have cB := hSB sB memB
    have cB1 := fun hj => hSB1 hj sB memB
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

    have cM3 : sM.card ≤ 3 := by
      rcases hbr with ⟨-, -, hME, -⟩ | ⟨-, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hForm⟩
      · have := meet2_free T hC hX3 (fun a ha h => E_noPow T hk (by omega) hC hFree ha
          (by rw [← hME]; exact h)) sM (fun x hx => by rw [hsM, Finset.mem_filter] at hx; exact hx.2)
        omega
      · apply P719C.meet3_seam T hC (by omega) hX3 hForm
        intro x hx
        rw [hsM, Finset.mem_filter] at hx
        exact hx.2

    refine ⟨by omega, fun hres => ?_⟩
    by_cases h3 : ∃ c₁ ∈ s, ∃ c₂ ∈ s, ∃ c₃ ∈ s, c₁ < c₂ ∧ c₂ < c₃ ∧ ∃ w₁ w₃ : Wd m,
        OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) c₁ w₁ ∧
        OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) c₃ w₃ ∧
        L₀.length ≤ c₁ + w₁.length ∧ c₃ ≤ L₀.length + Mm.length
    swap
    ·
      have cM : sM.card ≤ 2 := by
        apply card_le_two_of
        intro a ha b hb c hc hab hbc
        rw [hsM, Finset.mem_filter] at ha hb hc
        obtain ⟨oa, hoa, ea, -⟩ := ha.2
        obtain ⟨oc, hoc, -, ec⟩ := hc.2
        exact h3 ⟨a, ha.1, b, hb.1, c, hc.1, hab, hbc, oa, oc, hoa, hoc, ea, ec⟩
      exact ⟨by omega, fun hj => by have := cA0 hj; omega, fun hj => by have := cB1 hj; omega,
        fun hj hj' => by have := cA0 hj; have := cB1 hj'; omega⟩
    obtain ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, h12, h23, w₁, w₃, o₁, o₃, e1, e3⟩ := h3
    obtain ⟨w₂, o₂⟩ := OccAt.of_label hC HX (hCorr.mem c₂ (hs c₂ hc₂).1).1
    rcases hbr with ⟨-, -, hME, -⟩ | ⟨hseam, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hForm⟩
    ·
      exfalso
      have l12 := OccAt.lt_end hC hθ1 o₁ o₂ h12
      have l23 := OccAt.lt_end hC hθ1 o₂ o₃ h23
      have := meet2_free T hC hX3 (fun a ha h => E_noPow T hk (by omega) hC hFree ha
          (by rw [← hME]; exact h)) {c₁, c₂, c₃} (by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl
        · exact ⟨w₁, o₁, e1, by omega⟩
        · exact ⟨w₂, o₂, by omega, by omega⟩
        · exact ⟨w₃, o₃, by omega, e3⟩)
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton] at this
      omega

    obtain ⟨fs₁, fs₂, fρ, fs₃, fr, hMe, h23m, b1, b2, b3, hfr, hfρ⟩ := hForm
    have hW' : L₀ ++ (Mm ++ R₀) = L₀ ++ (fs₁ ++ fs₂ ++ fρ ++ fs₃) ++ R₀ := by
      rw [hMe]; simp only [List.append_assoc]
    have hρ2 := seam_three_rho T hC (by omega) hW' h23m b1 b2 b3 hfr hfρ o₁ o₂ o₃ h12 h23 e1
      (by rw [← hMe]; exact e3)

    have fin1 : sB.card ≤ 1 → ((∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧ ∃ wj,
        OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)))
          (Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0)) wj ∧
        (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length - eB ≤
          Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) + wj.length) → sB.card = 0) →
        s.card ≤ 5 ∧
        ((∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧
          Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) ≤ eA) → s.card ≤ 4) ∧
        ((∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧ ∃ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
          (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)))
            (Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0)) wj ∧
          (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length - eB ≤
            Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) + wj.length) → s.card ≤ 4) ∧
        ((∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧
          Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) ≤ eA) →
         (∃ j, j < (turnedX T (L₀ ++ (Mm ++ R₀))).length ∧ ∃ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
          (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)))
            (Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0)) wj ∧
          (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length - eB ≤
            Ef ((turnedX T (L₀ ++ (Mm ++ R₀))).getD j 0) + wj.length) → s.card ≤ 3) :=
      fun c1 c0 => ⟨by omega, fun hj => by have := cA0 hj; omega, fun hj => by have := c0 hj; omega,
        fun hj hj' => by have := cA0 hj; have := c0 hj'; omega⟩
    rcases hB5 with ⟨hG1, hG0⟩ | ⟨-, yD, -, hnyD, -, hallD, hleD⟩
    ·
      refine fin1 ?_ fun hj => ?_
      · rw [← Finset.card_image_of_injOn (hinjT sB fun x hx => (memB x hx).1)]
        apply hG1
        intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact counted x (memB x hx)
      · rw [← Finset.card_image_of_injOn (hinjT sB fun x hx => (memB x hx).1)]
        apply hG0
        intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨counted x (memB x hx), flankB hj x (memB x hx)⟩
    by_cases hxD : ∃ x ∈ sB, RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x = yD
    swap
    ·
      have allU : ∀ x ∈ sB, RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x =
          (turnedX T (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm))).getD 0 0 := by
        intro x hx
        rcases hallD _ (counted x (memB x hx)) with h | h
        · exact h
        · exact absurd ⟨x, hx, h⟩ hxD
      refine fin1 ?_ fun hj => ?_
      · rw [← Finset.card_image_of_injOn (hinjT sB fun x hx => (memB x hx).1)]
        apply Finset.card_le_one.mpr
        intro a ha b hb
        rw [Finset.mem_image] at ha hb
        obtain ⟨x, hx, rfl⟩ := ha
        obtain ⟨x', hx', rfl⟩ := hb
        rw [allU x hx, allU x' hx']
      · rw [Finset.card_eq_zero]
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨q, hq, hqx⟩ := flankB hj x (memB x hx)
        rw [allU x hx] at hqx
        have := first_leY q hq
        omega

    obtain ⟨x, hxB, hxy⟩ := hxD
    obtain ⟨hlx, -, -, ox, hox, hxM⟩ := memB x hxB
    have hxlab := (hCorr.mem x hlx).1
    have hnA : ¬ CertM.LiveAT T (L₀ ++ (Mm ++ R₀)) x := fun hA =>
      hnyD (by rw [← hxy]; exact (hliveiff x hxlab).mpr hA)
    obtain ⟨-, ⟨pp, hpσ, hpsucc⟩, -⟩ := CorrT.liveT_not_liveA T (by omega) (by omega) hX' hlx hnA
    have hsort := TState.ofWord_sorted hC HX
    obtain ⟨hpx, hpmin⟩ := CertM.succOf_lt_le _ hsort hpsucc
    have hplab : pp ∈ labsX T (L₀ ++ (Mm ++ R₀)) := turned_mem_labels T hpσ
    obtain ⟨op, hop⟩ := OccAt.of_label hC HX hplab

    have hpM : pp ≤ L₀.length + Mm.length := by
      by_contra hgt
      push Not at hgt
      have hle := mir_le pp x op ox hop hox hpx.le
      have hmlt : RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) x <
          RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) pp := by
        rcases Nat.eq_or_lt_of_le hle with h | h
        · exfalso
          have := congrArg (RankR.mirLab (RankR.ctxR T) (5 * τ + 3)
            (winv (RankR.ctxR T).inv (L₀ ++ (Mm ++ R₀)))) h
          rw [CertM.mirLab_inv hC HX hplab, CertM.mirLab_inv hC HX hxlab] at this
          omega
        · exact h
      obtain ⟨P, S, hl, hP⟩ := hop
      have hlw := RankR.longOcc_winv hC hl
      rw [hYe] at hlw
      have hoY : OccAt (RankR.ctxR T) (5 * τ + 3)
          (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm))
          (RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) pp)
          (winv (RankR.ctxR T).inv op) :=
        ⟨_, _, hlw, by rw [winv_length, ← hP, RankR.mirLab_eq hl]⟩
      have hend : RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (L₀ ++ (Mm ++ R₀)) pp +
          (winv (RankR.ctxR T).inv op).length < (winv (RankR.ctxR T).inv R₀).length := by
        rw [← hP, RankR.mirLab_eq hl, winv_length, winv_length]
        have := congrArg List.length hl.1
        simp only [List.length_append] at this
        omega
      have := hleD _ (occAt_mem hC HY hoY) ⟨_, hoY, hend⟩
      omega
    have hc3lab : c₃ ∈ labsX T (L₀ ++ (Mm ++ R₀)) := occAt_mem hC HX o₃
    have hc3p : c₃ ≤ pp := by
      by_contra h
      push Not at h
      have := hpmin c₃ hc3lab h
      omega
    have hpc : pp = c₃ := by
      rcases Nat.eq_or_lt_of_le hc3p with h | h
      · exact h.symm
      · exfalso
        have l12 := OccAt.lt_end hC hθ1 o₁ o₂ h12
        have l23 := OccAt.lt_end hC hθ1 o₂ o₃ h23
        have l3p := OccAt.lt_end hC hθ1 o₃ hop h
        have := P719C.meet3_seam T hC (by omega) hX3
          ⟨fs₁, fs₂, fρ, fs₃, fr, hMe, h23m, b1, b2, b3, hfr, hfρ⟩ {c₁, c₂, c₃, pp} (by
          intro c hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl | rfl
          · exact ⟨w₁, o₁, e1, by omega⟩
          · exact ⟨w₂, o₂, by omega, by omega⟩
          · exact ⟨w₃, o₃, by omega, e3⟩
          · exact ⟨op, hop, by omega, hpM⟩)
        rw [Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton] at this
        omega
    subst hpc
    have hxs : x ∈ s := by rw [hsB, Finset.mem_filter] at hxB; exact hxB.1
    exfalso
    obtain ⟨u₃,ou₃,hu₃⟩ := (hs pp hc₃).2.2
    obtain ⟨ux,oux,hux⟩ := (hs x hxs).2.2
    obtain ⟨w',c',res⟩ := hres
    have upper : (RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀))).length - eB ≤ hi := by
      clear hQ4 zbF hNTA hLF1 hRF1
      rw [← hcZ]; dsimp [right] at rightB; omega
    have same := (res pp hc₃ u₃ ou₃ (lt_of_le_of_lt loA (hs pp hc₃).2.1)
      (lt_of_lt_of_le hu₃ upper)).1.trans ((res x hxs ux oux
      (lt_of_le_of_lt loA (hs x hxs).2.1) (lt_of_lt_of_le hux upper)).1.symm)
    apply distinct_images T hτ hn hodd hT dec (P := L₀ ++ fs₁ ++ fs₂ ++ fρ) (s := fs₃)
      (R := R₀) ?_ b3 hBc (hR.trans hB''B).isInfix o₂ h23 ?_ hX' HTT hpσ hpsucc hlx hnA ou₃ oux same
    · rw [hMe]; simp only [List.append_assoc]
    · simpa only [List.length_append] using hρ2.2
  exact ⟨Ef, eA, eB, HTT, hZA', hZB', fun s hs => (hQP s hs).1, fun s hs hres => (hQP s hs).2 hres,
    loA, rightB, hQ4, hLF1, hRF1⟩

end BurnsideOdd.ShiftZone
