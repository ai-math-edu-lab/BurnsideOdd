import BurnsideOdd.RunClsHB

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

namespace BurnsideOdd

namespace Loc4

open RankCtx RankR S71 S71b S71c L510 Thin

variable {α : Type*}

section AbstractNR

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ}

theorem thinP_coreNR [LinearOrder α] (K₀ : TC.Std C) (hSτ : C.S ≤ C.τ)
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1))
    {L M u M' R R' : List α} {x E : ℕ}
    (H : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R))) (H' : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R')))
    (hl : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hl' : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R')) (L ++ M) u (M' ++ R'))
    (hR : ∀ kind seq σ, (TState.ofWord C θ (L ++ M ++ u ++ (M' ++ R))).Cand C lam m kind seq σ →
      seq[0]? = some (L ++ M).length →
      (TState.ofWord C θ (L ++ M ++ u ++ (M' ++ R'))).Cand C lam m kind seq σ)
    (hin1 : ∀ kind seq σ,
      (TState.ofWord C θ (L ++ M ++ u ++ (M' ++ R))).Cand C lam m kind seq σ →
      seq[0]? = some (L ++ M).length → ∀ i ∈ seq, ∃ v S',
        C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) ((L ++ M ++ u ++ (M' ++ R)).take i) v S' ∧
        i + v.length < (L ++ M ++ u ++ M').length)
    (hin2 : ∀ kind seq σ,
      (TState.ofWord C θ (L ++ M ++ u ++ (M' ++ R'))).Cand C lam m kind seq σ →
      seq[0]? = some (L ++ M).length → ∀ i ∈ seq, ∃ v S',
        C.LongOcc θ (L ++ M ++ u ++ (M' ++ R')) ((L ++ M ++ u ++ (M' ++ R')).take i) v S' ∧
        i + v.length < (L ++ M ++ u ++ M').length)
    (hpre : (L ++ M).length ≤ x) (hxP : x ≤ (L ++ M ++ u ++ M').length)
    (hE : E ≤ (L ++ M ++ u ++ M').length)
    (heltwo : ∀ (Q : List α) b v, OccAt C θ (L ++ M ++ u ++ M' ++ Q) b v → b ≤ x →
      b + v.length < E)
    (hafter : ∀ e₀, e₀ < E → ∃ N M₀ d Z₀ : List α, d ∈ C.Root ∧ C.Sep N ∧ ∀ Q : List α,
      (L ++ M ++ u ++ M' ++ Q).drop e₀ = (N ++ M₀) ++ (List.replicate C.τ d).flatten ++ (Z₀ ++ Q))
    (hinside : ∀ b v, OccAt C θ (L ++ M ++ u ++ (M' ++ R)) b v → x < b →
      b + v.length < (L ++ M ++ u ++ M').length → False) :
    ((L ++ M).length ∈ C.canCfgW θ lam m (C.tieC θ lam m (L ++ M ++ u ++ (M' ++ R)))
        (L ++ M ++ u ++ (M' ++ R)) ↔
      (L ++ M).length ∈ C.canCfgW θ lam m (C.tieC θ lam m (L ++ M ++ u ++ (M' ++ R')))
        (L ++ M ++ u ++ (M' ++ R'))) := by
  classical
  have hC := K₀.ax
  obtain ⟨P, hP⟩ : ∃ P, P = L ++ M ++ u ++ M' := ⟨_, rfl⟩
  have eA : ∀ Q : List α, L ++ M ++ u ++ (M' ++ Q) = P ++ Q := by
    intro Q; rw [hP]; simp [List.append_assoc]
  rw [eA R] at H hl hR hin1 hinside ⊢
  rw [eA R'] at H' hl' hR hin2 ⊢
  rw [← hP] at hin1 hin2 hE hxP heltwo hafter hinside
  set a := (L ++ M).length with ha_def
  have hTB : ∀ b v, OccAt C θ (P ++ R) b v → b + v.length < P.length → b ≤ x := by
    intro b v hov hend
    by_contra hb
    exact hinside b v hov (by omega) hend
  obtain ⟨W, T₁, T₂, l₁, l₂, hWmem, hT₁, hT₂⟩ := labels_splitP hC hxP hE heltwo H H'
  have ha₁ : a ∈ (TState.ofWord C θ (P ++ R)).labels := (TState.ofWord_occ_of_long hC H hl).1
  have ha₂ : a ∈ (TState.ofWord C θ (P ++ R')).labels := (TState.ofWord_occ_of_long hC H' hl').1
  have haW : a ∈ W := (hWmem a).mpr ⟨ha₁, hpre⟩
  have hs₁ := TState.ofWord_sorted hC H
  have hs₂ := TState.ofWord_sorted hC H'
  have hsW : W.Pairwise (· < ·) := by
    rw [l₁] at hs₁; exact (List.pairwise_append.mp hs₁).1
  have hW₂ : ∀ c ∈ W, c ∈ (TState.ofWord C θ (P ++ R')).labels := fun c hc => by
    rw [l₂]; exact List.mem_append_left _ hc
  set ℓ := Nat.findGreatest (fun i => i ∈ W) x with hℓdef
  have hℓW : ℓ ∈ W := Nat.findGreatest_spec (P := fun i => i ∈ W) hpre haW
  have hℓmax : ∀ c ∈ W, c ≤ ℓ := fun c hc => Nat.le_findGreatest ((hWmem c).mp hc).2 hc
  have haℓ : a ≤ ℓ := hℓmax a haW
  have hD₁ : ∀ c ∈ W, InX C θ (P ++ R) P c := fun c hc =>
    inX_of_endIn hC H (endIn_leP hC hE (heltwo R) H ((hWmem c).mp hc).1 ((hWmem c).mp hc).2)
  have hD₂ : ∀ c ∈ W, InX C θ (P ++ R') P c := fun c hc =>
    inX_of_endIn hC H' (endIn_leP hC hE (heltwo R') H' (hW₂ c hc) ((hWmem c).mp hc).2)
  have hbef₁ : ∀ c ∈ W, c ≠ ℓ → Before c ℓ (TState.ofWord C θ (P ++ R)).labels := by
    intro c hc hne
    have hcl := ((hWmem c).mp hc).1
    have hℓl := ((hWmem ℓ).mp hℓW).1
    exact (before_iff_lt _ hs₁ hcl hℓl).mpr (lt_of_le_of_ne (hℓmax c hc) hne)
  have hbef₂ : ∀ c ∈ W, c ≠ ℓ → Before c ℓ (TState.ofWord C θ (P ++ R')).labels := by
    intro c hc hne
    exact (before_iff_lt _ hs₂ (hW₂ c hc) (hW₂ ℓ hℓW)).mpr (lt_of_le_of_ne (hℓmax c hc) hne)
  have Hsim := psim_ofWord hC H H'
  have Hsim' := psim_ofWord hC H' H
  obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀, ho₀⟩ :=
    TState.occ_exists (TState.ofWord_invG hC H) ((hWmem ℓ).mp hℓW).1
  obtain ⟨-, x₀', k₀', y₀', S₀', b₀', ho₀', hu₀⟩ := Hsim.occ ℓ (hD₁ ℓ hℓW) P₀ x₀ k₀ y₀ S₀ b₀ ho₀
  obtain ⟨hP₀, hlong₀⟩ := TState.ofWord_occ hC H ho₀
  obtain ⟨-, hlong₀'⟩ := TState.ofWord_occ hC H' ho₀'
  have hend₀ := heltwo R ℓ (x₀ ++ k₀ ++ y₀) ⟨P₀, S₀, hlong₀, hP₀⟩ ((hWmem ℓ).mp hℓW).2
  obtain ⟨N, M₀, d, Z₀, hd, hsep, hblk⟩ := hafter (ℓ + (x₀ ++ k₀ ++ y₀).length) hend₀
  have hdrop : ∀ {A Q w S : List α}, A = Q ++ w ++ S → S = A.drop (Q ++ w).length := by
    intro A Q w S h; rw [h, List.drop_left]
  have hS₀ : S₀ = (N ++ M₀) ++ (List.replicate C.τ d).flatten ++ (Z₀ ++ R) := by
    rw [hdrop hlong₀.1, List.length_append, hP₀]; exact hblk R
  have hS₀' : S₀' = (N ++ M₀) ++ (List.replicate C.τ d).flatten ++ (Z₀ ++ R') := by
    rw [hdrop hlong₀'.1, List.length_append, hP₀, ← hu₀]; exact hblk R'
  have hside : SideEqOn ((TState.ofWord C θ (P ++ R)).sys C) ((TState.ofWord C θ (P ++ R')).sys C)
      (· ∈ W) := by
    intro ρ nρ hρ i hi z B
    constructor
    · exact side_dir K₀ hSτ (TState.ofWord_invG hC H) (TState.ofWord_nodup hC H)
        (TState.ofWord_invG hC H') (TState.ofWord_nodup hC H') (TState.ofWord_bounded hC H)
        (TState.ofWord_bounded hC H') Hsim hD₁ hℓW hbef₁ ho₀ ho₀' hd hsep hS₀ hS₀' nρ hρ hi
    · exact side_dir K₀ hSτ (TState.ofWord_invG hC H') (TState.ofWord_nodup hC H')
        (TState.ofWord_invG hC H) (TState.ofWord_nodup hC H) (TState.ofWord_bounded hC H')
        (TState.ofWord_bounded hC H) Hsim' hD₂ hℓW hbef₂ ho₀' ho₀ hd hsep hS₀' hS₀ nρ hρ hi
  have key : ∀ t : Prop, (((TState.ofWord C θ (P ++ R)).sys C).WinsV lam m t a ↔
      ((TState.ofWord C θ (P ++ R')).sys C).WinsV lam m t a) ∧
      C.tieC θ lam m (P ++ R') a = C.tieC θ lam m (P ++ R) a := by
    intro t
    rcases Nat.lt_or_ge a ℓ with hlt | hge
    · obtain ⟨q, hq, -⟩ := sorted_succ_le hsW haW hℓW hlt
      have hLoc : LocAt ((TState.ofWord C θ (P ++ R)).sys C) ((TState.ofWord C θ (P ++ R')).sys C)
          W T₁ T₂ a q := ⟨H.sysAx hC, H'.sysAx hC, l₁, l₂, hside, haW, hq⟩
      have hcert := hLoc.certR_iff (fun kind seq σ c h0 =>
        TState.cand_sys_iff.mp (hR kind seq σ (TState.cand_sys_iff.mpr c) h0))
      refine ⟨hLoc.winsV hcert t, ?_⟩
      unfold RankCtx.tieC
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨r, p, NU, NV, hd', hw⟩
        exact ⟨r, p, NU, NV,
          tieData_loc K₀.ax H' H hLoc.symm (fun f => (hcert f).symm) hlam hl' hl rfl hd', hw⟩
      · rintro ⟨r, p, NU, NV, hd', hw⟩
        exact ⟨r, p, NU, NV, tieData_loc K₀.ax H H' hLoc hcert hlam hl hl' rfl hd', hw⟩
    · have haℓ' : a = ℓ := le_antisymm haℓ hge
      have hlast : succOf a W = none := by
        cases hs : succOf a W with
        | none => rfl
        | some c =>
          exfalso
          have h1 := ofWord_succOf_lt W hsW hs
          have h2 := hℓmax c (succOf_mem _ hs)
          omega
      have iso₁ : ∀ c, succOf a ((TState.ofWord C θ (P ++ R)).sys C).labels = some c →
          ¬ ((TState.ofWord C θ (P ++ R)).sys C).EssNonIso a c := by
        intro c hc hE'
        obtain ⟨seq, σ, kind, hcand, h0, h1, -⟩ :=
          SideSys.exists_cand (H.sysAx hC) lam m hc hE' true
        obtain ⟨v, S', hv, hlt⟩ := hin1 kind seq σ (TState.cand_sys_iff.mpr hcand) h0 c
          (List.mem_of_getElem? h1)
        have hcA : c ≤ (P ++ R).length := by simp only [List.length_append]; omega
        have hcle := hTB c v ⟨_, _, hv, by rw [List.length_take]; omega⟩ hlt
        have hcW : c ∈ W := (hWmem c).mpr ⟨succOf_mem _ hc, hcle⟩
        have h2 := hℓmax c hcW
        have h3 := ofWord_succOf_lt _ hs₁ hc
        omega
      have iso₂ : ∀ c, succOf a ((TState.ofWord C θ (P ++ R')).sys C).labels = some c →
          ¬ ((TState.ofWord C θ (P ++ R')).sys C).EssNonIso a c := by
        intro c hc hE'
        obtain ⟨seq, σ, kind, hcand, h0, h1, -⟩ :=
          SideSys.exists_cand (H'.sysAx hC) lam m hc hE' true
        obtain ⟨v, S', hv, hlt⟩ := hin2 kind seq σ (TState.cand_sys_iff.mpr hcand) h0 c
          (List.mem_of_getElem? h1)
        have hE'' : EndIn C θ (P ++ R) P c :=
          (show EndIn C θ (P ++ R') P c from ⟨v, S', hv, hlt⟩).transfer
        have hcl : c ∈ (TState.ofWord C θ (P ++ R)).labels := by
          rw [TState.ofWord_labels hC H]; exact hE''.mem
        obtain ⟨v', S'', hv', hlt'⟩ := hE''
        have hcA : c ≤ (P ++ R).length := by simp only [List.length_append]; omega
        have hcle := hTB c v' ⟨_, _, hv', by rw [List.length_take]; omega⟩ hlt'
        have hcW : c ∈ W := (hWmem c).mpr ⟨hcl, hcle⟩
        have h2 := hℓmax c hcW
        have h3 := ofWord_succOf_lt _ hs₂ hc
        omega
      have hEnd : LocEnd ((TState.ofWord C θ (P ++ R)).sys C) ((TState.ofWord C θ (P ++ R')).sys C)
          W T₁ T₂ a := ⟨H.sysAx hC, H'.sysAx hC, l₁, l₂, hside, haW, hlast, iso₁, iso₂⟩
      refine ⟨hEnd.winsV t, ?_⟩
      unfold RankCtx.tieC
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨r, p, NU, NV, hd', hw⟩
        exact ⟨r, p, NU, NV, tieData_locEnd K₀.ax H' H hEnd.symm hlam hl' hl rfl hd', hw⟩
      · rintro ⟨r, p, NU, NV, hd', hw⟩
        exact ⟨r, p, NU, NV, tieData_locEnd K₀.ax H H' hEnd hlam hl hl' rfl hd', hw⟩
  rw [mem_canCfgW_iff hC H _ ha₁, mem_canCfgW_iff hC H' _ ha₂, (key True).2]
  exact (key _).1

end AbstractNR

section Words5

variable {C : RankCtx α} {θ : ℕ} {Y w₀ X₁ a : List α}

theorem occ_leftK (hC : C.Axioms) (D : PatD C Y w₀ X₁ a) {K : ℕ} (hK : 1 ≤ K) {W Pre R : List α}
    (hW : W = Pre ++ GapMid.Pat Y w₀ K ++ R) {b : ℕ} {v : List α} (ho : OccAt C θ W b v)
    (hb : b ≤ Pre.length) : b + v.length < Pre.length + Y.length + C.τ * a.length := by
  by_contra hcon
  have ht := D.t_le
  have hwy := D.w_le
  have hKY : Y.length ≤ K * Y.length := Nat.le_mul_of_pos_left _ hK
  obtain ⟨c, hc, hfc, -⟩ := ho.root
  have hWl : Pre.length + (K * Y.length + w₀.length) ≤ W.length := by
    rw [hW]; simp only [List.length_append, GapMid.length_pat]; omega
  have hpY := Loc4H.frac_winK D hW (s := Pre.length) (L := Y.length + C.τ * a.length) le_rfl
    (by omega)
  have hpc : FracPower c (win W Pre.length (Y.length + C.τ * a.length)) := by
    apply S71.fracPower_infix hfc
    rw [← ho.win]
    exact win_sub W hb (by omega) ho.end_le
  have hak : (List.replicate C.τ a).flatten <:+: Y.rotate 0 := by
    rw [List.rotate_zero]; exact D.powY
  have hlt := S71b.frac_window_lt hC D.prim D.notRoot D.root hak hc hpY hpc
  rw [win_length (by omega)] at hlt
  omega

theorem strongIso_gap5 (D : PatD C Y w₀ X₁ a) {W Pre R : List α}
    (hW : W = Pre ++ GapMid.Pat Y w₀ 5 ++ R) {i j : ℕ} (hi : i ≤ Pre.length + 2 * Y.length)
    (hj : Pre.length + (4 * Y.length + w₀.length) ≤ j) (hjW : j ≤ W.length) :
    C.StrongIsoIn (win W i (j - i)) := by
  obtain ⟨R₂, hR₂⟩ := GapMid.pat_split (i := 2) (j := 2) (K := 5) D.eq (by omega)
  have hW2 : W = (Pre ++ GapMid.pw Y 2) ++ GapMid.Pat Y w₀ 2 ++ (R₂ ++ R) := by
    rw [hW, hR₂]; simp only [List.append_assoc]
  have h2 := win_of_eq hW2
  simp only [List.length_append, GapMid.length_pw, GapMid.length_pat] at h2
  apply strongIso_mono (strongIso_pat2 D)
  rw [← h2]
  exact win_sub W hi (by omega) (by omega)

theorem pat5_eq (D : PatD C Y w₀ X₁ a) : GapMid.Pat Y w₀ 5 = GapMid.Pat Y w₀ 4 ++ (X₁ ++ w₀) := by
  have hY := D.eq
  simp only [GapMid.Pat, GapMid.pw_succ', hY, List.append_assoc]

theorem block_after5 (hSτ : C.S ≤ C.τ) (D : PatD C Y w₀ X₁ a) {Q Pre : List α}
    (hQ : Q = Pre ++ GapMid.Pat Y w₀ 5) {e₀ : ℕ} (he : e₀ ≤ Pre.length + 2 * Y.length) :
    ∃ N M₀ d Z₀ : List α, d ∈ C.Root ∧ C.Sep N ∧ ∀ Q' : List α,
      (Q ++ Q').drop e₀ = (N ++ M₀) ++ (List.replicate C.τ d).flatten ++ (Z₀ ++ Q') := by
  obtain ⟨N, M₀, d, Z₀, hd, hN, h⟩ :=
    Loc4H.block_after4 hSτ D (Q := Pre ++ GapMid.Pat Y w₀ 4) (Pre := Pre) rfl he
  refine ⟨N, M₀, d, Z₀ ++ (X₁ ++ w₀), hd, hN, fun Q' => ?_⟩
  have := h (X₁ ++ w₀ ++ Q')
  rw [hQ, pat5_eq D]
  simp only [List.append_assoc] at this ⊢
  exact this

theorem rightCtx5 (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {lam m : ℕ → ℕ}
    (D : PatD C Y w₀ X₁ a) {P u M R Pre : List α}
    (H : C.WordHyp θ (P ++ u ++ (M ++ R)))
    (hreg : Pre ++ GapMid.Pat Y w₀ 5 = P ++ u ++ M) (hpre : P.length ≤ Pre.length)
    (hno : ∀ b v, OccAt C θ (P ++ u ++ (M ++ R)) b v → Pre.length < b →
      b + v.length < (P ++ u ++ M).length → False)
    (hre : ∀ b v, OccAt C θ (P ++ u ++ (M ++ R)) b v → Pre.length < b →
      b < Pre.length + (4 * Y.length + w₀.length) → (P ++ u ++ M).length ≤ b + v.length → False)
    (kind : Bool) (seq σ : List ℕ)
    (hc : (TState.ofWord C θ (P ++ u ++ (M ++ R))).Cand C lam m kind seq σ)
    (h0 : seq[0]? = some P.length) :
    (∀ i ∈ seq, ∃ v S', C.LongOcc θ (P ++ u ++ (M ++ R)) ((P ++ u ++ (M ++ R)).take i) v S' ∧
      i + v.length < (P ++ u ++ M).length) ∧
    ∀ R' : List α, C.WordHyp θ (P ++ u ++ (M ++ R')) →
      (∀ b v, OccAt C θ (P ++ u ++ (M ++ R')) b v → Pre.length < b →
        b < Pre.length + (4 * Y.length + w₀.length) → (P ++ u ++ M).length ≤ b + v.length →
          False) →
      (TState.ofWord C θ (P ++ u ++ (M ++ R'))).Cand C lam m kind seq σ := by
  have eA : ∀ R₀ : List α, P ++ u ++ (M ++ R₀) = (P ++ u ++ M) ++ R₀ := fun R₀ => by
    simp [List.append_assoc]
  have hW : P ++ u ++ (M ++ R) = Pre ++ GapMid.Pat Y w₀ 5 ++ R := by rw [eA, hreg]
  have hQl : (P ++ u ++ M).length = Pre.length + (5 * Y.length + w₀.length) := by
    rw [← hreg, List.length_append, GapMid.length_pat]
  have ht := D.t_le
  have hwy := D.w_le
  have hy := D.ypos
  have hiso := Blk.noIso_holds hC H hSτ hc
  have hpt0 : pt seq 0 = P.length := pt_of_get h0
  have hpos : 0 < seq.length := by have := hc.common.two; omega
  have hstart : ∀ j, j < seq.length → pt seq j ≤ Pre.length := by
    intro j
    induction j with
    | zero => intro _; rw [hpt0]; exact hpre
    | succ j ih =>
      intro hj
      have hj' := ih (by omega)
      by_contra hgt
      obtain ⟨v₀, ho₀⟩ := OccAt.of_label hC H
        (hc.common.consecutive.subset (pt_mem (show j < seq.length by omega)))
      obtain ⟨v₁, ho₁⟩ := OccAt.of_label hC H (hc.common.consecutive.subset (pt_mem hj))
      have e₀ := occ_leftK hC D (by omega) hW ho₀ hj'
      have hs₁ : Pre.length + (4 * Y.length + w₀.length) ≤ pt seq (j + 1) := by
        by_cases hin : pt seq (j + 1) + v₁.length < (P ++ u ++ M).length
        · exact (hno _ _ ho₁ (by omega) hin).elim
        · by_contra hlt
          exact hre _ _ ho₁ (by omega) (by omega) (by omega)
      apply hiso j (by omega) v₀ ho₀
      have hend₁ := ho₁.end_le
      exact strongIso_gap5 D hW (by omega) hs₁ (by omega)
  obtain ⟨et, het⟩ : ∃ et, et = Pre.length + Y.length + C.τ * a.length := ⟨_, rfl⟩
  have hends : ∀ i ∈ seq, ∃ v, OccAt C θ (P ++ u ++ (M ++ R)) i v ∧ i + v.length ≤ et := by
    intro i hi
    obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp hi
    have hpj : pt seq j = i := by rw [pt_eq hj, hji]
    obtain ⟨v, hov⟩ := OccAt.of_label hC H (hc.common.consecutive.subset hi)
    refine ⟨v, hov, ?_⟩
    have := occ_leftK hC D (by omega) hW hov (by rw [← hpj]; exact hstart j hj)
    omega
  refine ⟨fun i hi => ?_, fun R' H' hre' => ?_⟩
  · obtain ⟨v, hov, hend⟩ := hends i hi
    obtain ⟨P', S', hl', hP'⟩ := hov
    refine ⟨v, S', ?_, by omega⟩
    rw [← hP', hl'.prefix_eq]
    exact hl'
  · have H₀ : C.WordHyp θ ((P ++ u ++ M) ++ R) := by rw [← eA]; exact H
    have H₀' : C.WordHyp θ ((P ++ u ++ M) ++ R') := by rw [← eA]; exact H'
    have hc₀ : (TState.ofWord C θ ((P ++ u ++ M) ++ R)).Cand C lam m kind seq σ := by
      rw [← eA]; exact hc
    have hre'' : ∀ b v, OccAt C θ ((P ++ u ++ M) ++ R') b v → Pre.length < b →
        b < Pre.length + (4 * Y.length + w₀.length) → (P ++ u ++ M).length ≤ b + v.length →
          False := by
      rw [← eA]; exact hre'
    have hlast : seq.getLast? = some (pt seq (seq.length - 1)) := by
      rw [List.getLast?_eq_getElem?]
      exact get_pt (by omega)
    have hul := hstart (seq.length - 1) (by omega)
    have hW₀ : (P ++ u ++ M) ++ R = Pre ++ GapMid.Pat Y w₀ 5 ++ R := by rw [← hreg]
    have hW₀' : (P ++ u ++ M) ++ R' = Pre ++ GapMid.Pat Y w₀ 5 ++ R' := by rw [← hreg]
    have hlenR : ((P ++ u ++ M) ++ R).length ≥ (P ++ u ++ M).length := by
      simp only [List.length_append]; omega
    rw [eA]
    refine Blk.cand_transfer_sep hC hSτ H₀ H₀' hc₀ hlast (et := et)
      (by rw [← eA]; exact hends) (by omega) ?_ ?_
    · exact strongIso_gap5 D hW₀ (by omega) (by omega) (by omega)
    · intro q' hq' hqX v hv
      obtain ⟨w', how'⟩ := OccAt.of_label hC H₀' (succOf_mem _ hq')
      have hend' : (P ++ u ++ M).length ≤ q' + w'.length := by
        by_contra hcon
        exact hqX (Blk.inX_of_occAt hC H₀' how' (by omega))
      have h1 : Pre.length + (4 * Y.length + w₀.length) ≤ q' := by
        by_contra hlt
        by_cases hq'P : q' ≤ Pre.length
        · have := occ_leftK hC D (K := 5) (by omega) hW₀' how' hq'P
          omega
        · exact hre'' _ _ how' (by omega) (by omega) hend'
      have h2 := occ_leftK hC D (by omega) hW₀' hv hul
      have h3 := how'.end_le
      exact strongIso_gap5 D hW₀' (by omega) (by omega) (by omega)

theorem decTransfer5_word [LinearOrder α] (K₀ : TC.Std C) (hSτ : C.S ≤ C.τ)
    (D : PatD C Y w₀ X₁ a) {lam m : ℕ → ℕ}
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1))
    {L M u M' R R' Pre : List α}
    (H : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R))) (H' : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R')))
    (hl : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hl' : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R')) (L ++ M) u (M' ++ R'))
    (hreg : Pre ++ GapMid.Pat Y w₀ 5 = L ++ M ++ u ++ M')
    (hpre : (L ++ M).length ≤ Pre.length)
    (hno : ∀ b v, OccAt C θ (L ++ M ++ u ++ (M' ++ R)) b v → Pre.length < b →
      b + v.length < (L ++ M ++ u ++ M').length → False)
    (hre : ∀ b v, OccAt C θ (L ++ M ++ u ++ (M' ++ R)) b v → Pre.length < b →
      b < Pre.length + (4 * Y.length + w₀.length) → (L ++ M ++ u ++ M').length ≤ b + v.length →
        False)
    (hre' : ∀ b v, OccAt C θ (L ++ M ++ u ++ (M' ++ R')) b v → Pre.length < b →
      b < Pre.length + (4 * Y.length + w₀.length) → (L ++ M ++ u ++ M').length ≤ b + v.length →
        False) :
    ((L ++ M).length ∈ C.canCfgW θ lam m (C.tieC θ lam m (L ++ M ++ u ++ (M' ++ R)))
        (L ++ M ++ u ++ (M' ++ R)) ↔
      (L ++ M).length ∈ C.canCfgW θ lam m (C.tieC θ lam m (L ++ M ++ u ++ (M' ++ R')))
        (L ++ M ++ u ++ (M' ++ R'))) := by
  have hC := K₀.ax
  have eA : ∀ Q : List α, L ++ M ++ u ++ (M' ++ Q) = (L ++ M ++ u ++ M') ++ Q := fun Q => by
    simp [List.append_assoc]
  have hno' : ∀ b v, OccAt C θ (L ++ M ++ u ++ (M' ++ R')) b v → Pre.length < b →
      b + v.length < (L ++ M ++ u ++ M').length → False := by
    rw [eA R'] at *
    rw [eA R] at hno
    exact noInside_transfer hno
  have hQl : (L ++ M ++ u ++ M').length = Pre.length + (5 * Y.length + w₀.length) := by
    rw [← hreg, List.length_append, GapMid.length_pat]
  have ht := D.t_le
  have hwy := D.w_le
  have hy := D.ypos
  have r1 := rightCtx5 (lam := lam) (m := m) hC hSτ D H hreg hpre hno hre
  have r2 := rightCtx5 (lam := lam) (m := m) hC hSτ D H' hreg hpre hno' hre'
  refine thinP_coreNR K₀ hSτ hlam (x := Pre.length) (E := Pre.length + Y.length + C.τ * a.length)
    H H' hl hl' (fun kind seq σ c h0 => (r1 kind seq σ c h0).2 R' H' hre')
    (fun kind seq σ c h0 => (r1 kind seq σ c h0).1) (fun kind seq σ c h0 => (r2 kind seq σ c h0).1)
    hpre (by omega) (by omega) ?_ ?_ hno
  · intro Q b v hov hb
    exact occ_leftK hC D (K := 5) (by omega) (by rw [← hreg]) hov hb
  · intro e₀ he₀
    exact block_after5 hSτ D hreg.symm (by omega)

theorem decTransfer5R_word [LinearOrder α] (K₀ : TC.Std C) (hSτ : C.S ≤ C.τ)
    (Di : PatD C Y w₀ X₁ a) {lam m : ℕ → ℕ}
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1))
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    (h2n : 2 ≤ C.n) {L L' M u R Suf₀ : List α}
    (H : C.WordHyp θ (L ++ M ++ u ++ R)) (H' : C.WordHyp θ (L' ++ M ++ u ++ R))
    (hl : C.LongOcc θ (L ++ M ++ u ++ R) (L ++ M) u R)
    (hl' : C.LongOcc θ (L' ++ M ++ u ++ R) (L' ++ M) u R)
    (hreg : winv C.inv (GapMid.Pat Y w₀ 5) ++ Suf₀ = M ++ u ++ R)
    (hsuf : R.length ≤ Suf₀.length)
    (hno : ∀ b v, OccAt C θ (L ++ M ++ u ++ R) b v → L.length < b →
      b + v.length < L.length + (5 * Y.length + w₀.length) → False)
    (hle : ∀ b v, OccAt C θ (L ++ M ++ u ++ R) b v → b ≤ L.length →
      L.length + Y.length < b + v.length → b + v.length < L.length + (5 * Y.length + w₀.length) →
        False)
    (hle' : ∀ b v, OccAt C θ (L' ++ M ++ u ++ R) b v → b ≤ L'.length →
      L'.length + Y.length < b + v.length → b + v.length < L'.length + (5 * Y.length + w₀.length) →
        False) :
    ((L ++ M).length ∈ C.canCfgW θ lam m (C.tieC θ lam m (L ++ M ++ u ++ R)) (L ++ M ++ u ++ R) ↔
      (L' ++ M).length ∈ C.canCfgW θ lam m (C.tieC θ lam m (L' ++ M ++ u ++ R))
        (L' ++ M ++ u ++ R)) := by
  have hC := K₀.ax
  have eA : ∀ L₀ : List α, winv C.inv (L₀ ++ M ++ u ++ R) =
      [] ++ winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L₀) := by
    intro L₀; simp [winv_append, List.append_assoc]
  have H₄ : ∀ L₀ : List α, C.WordHyp θ (L₀ ++ M ++ u ++ R) →
      C.WordHyp θ ([] ++ winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L₀)) := by
    intro L₀ HL; rw [← eA]; exact wordHyp_winv hC hcan HL
  have hl₄ : ∀ L₀ : List α, C.LongOcc θ (L₀ ++ M ++ u ++ R) (L₀ ++ M) u R →
      C.LongOcc θ ([] ++ winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L₀))
        ([] ++ winv C.inv R) (winv C.inv u) (winv C.inv M ++ winv C.inv L₀) := by
    intro L₀ hL
    have := RankR.longOcc_winv hC hL
    rw [eA, winv_append] at this
    simpa using this
  have hGl : (winv C.inv (GapMid.Pat Y w₀ 5)).length = 5 * Y.length + w₀.length := by
    rw [winv_length, GapMid.length_pat]
  have hlreg := congrArg List.length hreg
  simp only [List.length_append, hGl] at hlreg
  have hregi : winv C.inv Suf₀ ++ GapMid.Pat Y w₀ 5 =
      [] ++ winv C.inv R ++ winv C.inv u ++ winv C.inv M := by
    have := congrArg (winv C.inv) hreg
    rw [winv_append, winv_winv hC.inv_inv] at this
    rw [this]
    simp [winv_append, List.append_assoc]
  have hnoi : ∀ b v, OccAt C θ ([] ++ winv C.inv R ++ winv C.inv u ++
      (winv C.inv M ++ winv C.inv L)) b v → (winv C.inv Suf₀).length < b →
      b + v.length < ([] ++ winv C.inv R ++ winv C.inv u ++ winv C.inv M).length → False := by
    intro b v hov hb hend
    rw [← eA] at hov
    have h1 := occAt_of_winv hC hov
    simp only [winv_length, List.length_append, List.nil_append] at hb hend h1
    have hAl : (L ++ M ++ u ++ R).length = L.length + M.length + u.length + R.length := by
      simp only [List.length_append]
    exact hno _ _ h1 (by omega) (by simp only [winv_length]; omega)
  have hrei : ∀ L₀ : List α, (∀ b v, OccAt C θ (L₀ ++ M ++ u ++ R) b v → b ≤ L₀.length →
      L₀.length + Y.length < b + v.length →
        b + v.length < L₀.length + (5 * Y.length + w₀.length) → False) →
      ∀ b v, OccAt C θ ([] ++ winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L₀)) b v →
        (winv C.inv Suf₀).length < b →
        b < (winv C.inv Suf₀).length + (4 * Y.length + w₀.length) →
        ([] ++ winv C.inv R ++ winv C.inv u ++ winv C.inv M).length ≤ b + v.length → False := by
    intro L₀ hle₀ b v hov hb1 hb2 hend
    have hvl := hov.end_le
    rw [← eA] at hov
    have h1 := occAt_of_winv hC hov
    simp only [winv_length, List.length_append, List.nil_append] at hb1 hb2 hend h1 hvl
    exact hle₀ _ _ h1 (by omega) (by simp only [winv_length]; omega)
      (by simp only [winv_length]; omega)
  have core := decTransfer5_word K₀ hSτ Di hlam (H₄ L H) (H₄ L' H') (hl₄ L hl) (hl₄ L' hl')
    hregi (by simp only [List.nil_append, winv_length]; omega) hnoi (hrei L hle) (hrei L' hle')
  have m₁ := Thin.canCfgW_winv (lam := lam) (m := m) K₀ hcan htri h2n H hl
  have m₂ := Thin.canCfgW_winv (lam := lam) (m := m) K₀ hcan htri h2n H' hl'
  rw [eA] at m₁ m₂
  have e : R.length = ([] ++ winv C.inv R).length := by simp [winv_length]
  rw [e] at m₁ m₂
  rw [m₁, m₂]
  exact core

end Words5

end Loc4

end BurnsideOdd
