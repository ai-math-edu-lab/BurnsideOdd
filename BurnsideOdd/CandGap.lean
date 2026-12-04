import BurnsideOdd.GapLongE
import BurnsideOdd.BlockD

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510

section CandGap

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem candGap1 (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1) (hτ : 5 ≤ τ)
    (hn : 38 * τ + 18 ≤ n) {κ : ℚ} (hκ : κ + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ))
    {L₀ R R' : Wd m} (hX : L₀ ++ R ∈ S47.SCan (RankR.ctxR T) κ)
    (hA : L₀ ++ R' ∈ (RankR.rankData T (RankR.tieCR T) dec).Can)
    {kind : Bool} {seq σ : List ℕ}
    (hc : (TState.ofWord (RankR.ctxR T) (5 * τ + 3) (L₀ ++ R)).Cand (RankR.ctxR T) (RankR.thr n τ)
      RankR.mSeq kind seq σ)
    (hnc : ¬ (TState.ofWord (RankR.ctxR T) (5 * τ + 3) (L₀ ++ R')).Cand (RankR.ctxR T)
      (RankR.thr n τ) RankR.mSeq kind seq σ) :
    ¬ ∃ x : ℕ, x ∈ labsX T (L₀ ++ R) ∧ pt seq (seq.length - 1) < x ∧
      EndIn (RankR.ctxR T) (5 * τ + 3) (L₀ ++ R) L₀ x := by
  rintro ⟨x, -, hlt, v₃, S₃, hl₃, he₃⟩
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hτC : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hSτ : (RankR.ctxR T).S ≤ (RankR.ctxR T).τ := by rw [RankR.ctxR_S, RankR.ctxR_τ]
  have HX := wordHyp_Z T hτ hκ hX
  obtain ⟨HA, -⟩ := canon_data T dec hT hodd hτ hn hA
  have hcm := hc.common
  have hsX := TState.ofWord_sorted hC HX
  have hseqs : seq.Pairwise (· < ·) := hsX.sublist hcm.consecutive.sublist
  have hseql : ∀ a ∈ seq, a ∈ (TState.ofWord (RankR.ctxR T) (5 * τ + 3) (L₀ ++ R)).labels :=
    fun a ha => hcm.consecutive.subset ha
  have h2 := hcm.two
  set ut := pt seq (seq.length - 1) with hutdef
  have hlast : seq.getLast? = some ut := by
    rw [List.getLast?_eq_getElem?]
    exact get_pt (by omega)
  have hutS : ut ∈ seq := List.mem_of_getLast? hlast
  have hutl := hseql ut hutS
  obtain ⟨vt, hot⟩ := OccAt.of_label hC HX hutl
  have hxlen : ((L₀ ++ R).take x).length = x := by
    rw [List.length_take]; simp only [List.length_append]; omega
  have ho₃ : OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ R) x v₃ := ⟨_, S₃, hl₃, hxlen⟩
  obtain ⟨a, ha, hf, -⟩ := hot.root
  obtain ⟨a₃, ha₃, hf₃, hθ₃⟩ := ho₃.root
  have hov := hot.overlap hC ho₃ hlt ha hf ha₃ hf₃
  rw [hτC] at hov
  have hmin : (τ + 1) * min a.length a₃.length ≤ (τ + 1) * a₃.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  have hθ : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3 := by rw [hτC]; omega
  have hend3 := hot.lt_end hC hθ ho₃ hlt
  set et := ut + vt.length with hetdef
  have hends : ∀ i ∈ seq, ∃ v, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ R) i v ∧ i + v.length ≤ et := by
    intro i hi
    obtain ⟨v, ho⟩ := OccAt.of_label hC HX (hseql i hi)
    refine ⟨v, ho, ?_⟩
    rcases Nat.lt_or_ge i ut with h | h
    · exact (ho.lt_end hC hθ hot h).le
    · have hiu : i = ut := le_antisymm (L510.le_of_getLast hseqs hlast hi) h
      subst hiu
      rw [ho.unique hot]
  have het : et ≤ L₀.length := by omega
  have hiso : (RankR.ctxR T).StrongIsoIn (win (L₀ ++ R) et (L₀.length - et)) := by
    by_contra hni
    set d := et - x with hd
    have hdl : d ≤ v₃.length := by omega
    have hW : L₀ ++ R = ((L₀ ++ R).take x ++ v₃.take d) ++ v₃.drop d ++ S₃ := by
      rw [List.append_assoc ((L₀ ++ R).take x), List.take_append_drop]
      exact hl₃.1
    have htl : (v₃.take d).length = d := by rw [List.length_take]; omega
    have hdropl : (v₃.drop d).length = v₃.length - d := List.length_drop
    have hinf : v₃.drop d <:+: win (L₀ ++ R) et (L₀.length - et) := by
      unfold win
      exact ofWord_infix_window hW (by rw [List.length_append, hxlen, htl]; omega)
        (by rw [List.length_append, hxlen, htl, hdropl]; omega)
    have hlen := hC.frac_lt_of_not_strongIso hni ha₃ (P719.frac_drop hf₃ d) hinf
    rw [hτC, hdropl] at hlen
    have e : (5 * τ + 3) * a₃.length = 3 * (τ * a₃.length) + (τ + 1) * a₃.length +
        (τ + 2) * a₃.length := by ring
    omega
  have hsucc : ∀ q', succOf ut (TState.ofWord (RankR.ctxR T) (5 * τ + 3) (L₀ ++ R')).labels = some q' →
      ¬ InX (RankR.ctxR T) (5 * τ + 3) (L₀ ++ R') L₀ q' → ∀ v,
        OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ R') ut v →
        (RankR.ctxR T).StrongIsoIn (win (L₀ ++ R') (ut + v.length) (q' - (ut + v.length))) := by
    intro q' hq' hnot _ _
    exfalso
    apply hnot
    obtain ⟨S'', hl'⟩ := L519.longOcc_common_prefix (R' := R') hl₃ (by rw [hxlen]; omega)
    have hoA : OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ R') x v₃ := ⟨_, S'', hl', hxlen⟩
    obtain ⟨Pt, St, hlt', hPt⟩ := hot
    obtain ⟨St', hlt''⟩ := L519.longOcc_common_prefix (R' := R') hlt' (by rw [hPt]; omega)
    have hotA : OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ R') ut vt := ⟨Pt, St', hlt'', hPt⟩
    have hxA := occAt_mem hC HA hoA
    have hutA := occAt_mem hC HA hotA
    obtain ⟨q, hq, hqx⟩ := sorted_succ_le (TState.ofWord_sorted hC HA) hutA hxA hlt
    rw [hq'] at hq
    cases hq
    refine ⟨succOf_mem _ hq', fun P x' kk y S b ho => ?_⟩
    obtain ⟨hPl, hlong⟩ := TState.ofWord_occ hC HA ho
    have hm := end_mono hlong hl' (by rw [hPl, hxlen]; exact hqx)
    rw [hxlen] at hm
    simp only [List.length_append] at hm ⊢
    omega
  exact hnc (Blk.cand_transfer_sep hC hSτ HX HA hc hlast hends het hiso hsucc)

end CandGap

end GapMid

end BurnsideOdd
