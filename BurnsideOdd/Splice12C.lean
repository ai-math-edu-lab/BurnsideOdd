import BurnsideOdd.Splice12B

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.Splice12

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls
private theorem auditExclude {m n τ k : ℕ} (s : Final5.Stage3 m n τ (k+1))
    (hτ : 7 ≤ τ) (hn : τ ≤ n) (space : R557.Space718 m n τ) (shifts : R557.Shifts719 m n τ)
    {A B A'' E B'' V : Wd m} (hi : Inst s.val (tieCR s.val) (s.val.dec (k+1)) A B A'' E B'')
    (hNR : NonRoot s.val V) (h78 : R78 (ctxR s.val) V) :
    ¬ GapMid.pw V τ <:+: P719.mid (Final.DF s.val) A'' E B'' := by
  let T := s.val
  let dec := T.dec (k+1)
  rintro ⟨L₁,R₁,hw⟩
  have hw' := hw.symm
  obtain ⟨a₀,a₁,X₁,kr,mm,hR,hch⟩ :=
    r78_choice T (hyps T (by omega) (by omega) hn).1 h78
  by_cases hl : LongIn T (Cw T dec A'' E B'') (q0 T dec A'' E B'' L₁)
      (q0 T dec A'' E B'' L₁ + τ * V.length)
  · obtain ⟨p,u,hf⟩ := family_of_long T (tieCR T) dec (by omega) (by omega) hn hNR hR
      (by omega : 3 ≤ τ) hw' hl
    have := shifts k s A B A'' E B'' V L₁ R₁ hi hNR h78 hw' p (τ-2) u hf
    omega
  · obtain ⟨s₀,s₁,s₂,s₃,J₀,J₁,wL,f,wR,hB,hJ,hJ1,hJ3,hin,h0,hF,h1⟩ :=
      space k s A B A'' E B'' V a₀ a₁ X₁ L₁ R₁ kr mm ⟨hi,hNR,hR,hw',hl⟩ hch
    have hrot := hR.2.2.2.1
    have hVl := hNR.1.length_pos
    have hw'' : P719.mid (RankR.rankData T (tieCR T) dec) A'' E B'' =
        L₁ ++ GapMid.pw V (τ - 1 + 1) ++ R₁ := by rw [Nat.sub_add_cancel (by omega)]; exact hw'
    obtain ⟨U, W, hC, hU⟩ := block_of_mid T (tieCR T) dec kr hVl hw''
    change ∀ j, J₀ ≤ j → j < J₁ → s₀ ≤ off T (tieCR T) dec A'' E B'' + L₁.length +
      kr % V.length + j * V.length ∧ off T (tieCR T) dec A'' E B'' + L₁.length +
      kr % V.length + j * V.length + (GapMid.pw (a₀ ++ a₁) mm ++ a₀).length ≤ s₃ at hin
    change ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) _ <:+: _ at h0 hF h1
    generalize hp : off T (tieCR T) dec A'' E B'' + L₁.length + kr % V.length = p at hU hin
    generalize hw₀ : GapMid.pw (a₀ ++ a₁) mm ++ a₀ = w₀ at hrot hin h0 hF h1
    generalize hYg : V.rotate kr = Y at hrot hC h0 hF h1
    have hYl : Y.length = V.length := by rw [← hYg]; exact List.length_rotate _ _
    have hYw : Y.length = w₀.length + X₁.length := by rw [hrot, List.length_append]
    have hℓ : w₀.length ≤ V.length := by omega
    have key : ∀ j w s s', j + w < J₁ → s ≤ p + j * V.length →
        p + (j + w) * V.length + w₀.length ≤ s' →
          Pat Y w₀ w <:+: seg (cZ T (tieCR T) dec A'' E B'') s s' := by
      intro j w s s' hjw hs hs'
      have e1 : (j + w) * V.length = j * V.length + w * V.length := Nat.add_mul _ _ _
      refine pat_in_seg (K := τ - 1) (j := j) (w := w) hC hrot (by omega) ?_ ?_
      · rw [hU, hYl]; exact hs
      · rw [hU, hYl]; omega
    have hcount := count_core (st := fun j => p + j * V.length) (c := V.length)
      (ℓ := w₀.length) (fun j => by simp only [Nat.add_mul, Nat.one_mul]; omega) hℓ
      (J₀ := J₀) (J₁ := J₁) (wL := wL) (f := f) (wR := wR) hin
      (fun j hj hs hs' => h0 (key j wL s₀ s₁ hj hs hs'))
      (fun j hj hs hs' => hF (key j f s₁ s₂ hj hs hs'))
      (fun j hj hs hs' => h1 (key j wR s₂ s₃ hj hs hs'))
    omega

theorem audited449 {m n : ℕ} (hm : 2 ≤ m) (odd : n % 2 = 1) (hn : 449 ≤ n)
    (space : R557.Space718 m n 12) (shifts : R557.Shifts719 m n 12)
    (splice : ∀ k (s : Final5.Stage3 m n 12 (k+1)), BurnsideOdd.Final.IH11C s.val) :
    Infinite (Burnside m n) := by
  apply R557.Floor.N37.W.N37.S.Final5.infinite_of_remaining_act3 hm (by decide : 5 ≤ 12) (by omega) odd
  intro k T hT hI
  have h11 := splice k ⟨T,hT,hI⟩
  have hm' : P719a.GapMidAct T (BurnsideOdd.Final.DF T) (CyclFree T (BurnsideOdd.Final.DF T)) := by
    have ex := @auditExclude m n 12 k ⟨T,hT,hI⟩ (by decide) (by omega) space shifts
    cases k with
    | zero =>
      exact R557.Floor.N37.W.N37.S.LetterY6.gapMidAct_rank2_of_r78'' T hT hI odd (by omega) (by omega)
        (fun _ _ _ _ _ _ hi nr r => ex hi nr r)
    | succ k =>
      intro A B A'' E B'' hH hAct hne V hp hv hrel
      have low : ∀ j, 1 ≤ j → j ≤ k + 1 + 1 → (List.replicate n V).flatten ∉ T.Rel j := by
        intro j hj hk
        have h := hrel j hj (by omega)
        rwa [setData_rel_of_le T _ hk] at h
      have top := hrel _ (by omega) le_rfl
      rw [setData_rel_succ] at top
      exact ex ⟨hH,hAct,hne⟩ ⟨hp,hv,low,top⟩
        (r78_ctxR T (by omega) (hyps T (by omega) (by omega) (by omega)).1
          (by omega) (by omega) hv hp low top)

  have h719 := R557.Floor.N37.W.N37.S.P719a.prop719Act_of_gaps4 T (by decide) (by omega) odd hT
    (R557.Floor.N37.W.N37.S.P719a.gapSeamAtAct_of_prod T (by decide) (by omega) odd hT
      (R557.Floor.N37.W.N37.S.P719a.seamProd_holds38 T (by decide) (by omega) odd hT)) hm'
  refine ⟨h11, ?_, h719⟩
  cases k with
  | zero =>
    exact R557.Floor.N37.W.N37.S.Final.ih13Two_of_letter3 T (by decide) (by omega) odd hT hI.1 h11 h719
      (R557.Floor.N37.W.N37.S.Final7.cor714LetterAll_holds (by decide) (by omega) odd T hT (hI.2 rfl))
  | succ k =>
    exact R557.Floor.N37.W.N37.S.P719a.ih13_rankR_act3 T (by decide) (by omega) odd hT (by omega) h11 h719

theorem burnside_infinite_449_of {m n : ℕ} (hm : 2 ≤ m) (odd : n % 2 = 1) (hn : 449 ≤ n)
    (space : R557.Space718 m n 12) (shifts : R557.Shifts719 m n 12) :
    Infinite (Burnside m n) :=
  audited449 hm odd hn space shifts (splice12 hm odd hn)

end BurnsideOdd.Splice12
