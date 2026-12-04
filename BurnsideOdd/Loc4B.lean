import BurnsideOdd.Loc4

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

namespace BurnsideOdd

namespace Loc4

open RankCtx RankR S71 S71b S71c L510 Thin

variable {α : Type*}

section Abstract

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ}

theorem endIn_leP (hC : C.Axioms) {P Q : List α} {x E : ℕ} (hE : E ≤ P.length)
    (heltwo : ∀ b v, OccAt C θ (P ++ Q) b v → b ≤ x → b + v.length < E)
    (HQ : C.WordHyp θ (P ++ Q)) {c : ℕ} (hc : c ∈ (TState.ofWord C θ (P ++ Q)).labels)
    (hcle : c ≤ x) : EndIn C θ (P ++ Q) P c := by
  obtain ⟨Pc, uc, Sc, h, hPc⟩ := ofWord_label_occ hC HQ hc
  have ho : OccAt C θ (P ++ Q) c uc := ⟨Pc, Sc, h, hPc⟩
  have h2 := heltwo c uc ho hcle
  refine ⟨uc, Sc, ?_, by omega⟩
  rw [← hPc, h.prefix_eq]; exact h

theorem labels_splitP (hC : C.Axioms) {P R R' : List α} {x E : ℕ} (hxP : x ≤ P.length)
    (hE : E ≤ P.length)
    (heltwo : ∀ (Q : List α) b v, OccAt C θ (P ++ Q) b v → b ≤ x → b + v.length < E)
    (H : C.WordHyp θ (P ++ R)) (H' : C.WordHyp θ (P ++ R')) :
    ∃ W T₁ T₂ : List ℕ, (TState.ofWord C θ (P ++ R)).labels = W ++ T₁ ∧
      (TState.ofWord C θ (P ++ R')).labels = W ++ T₂ ∧
      (∀ i, i ∈ W ↔ i ∈ (TState.ofWord C θ (P ++ R)).labels ∧ i ≤ x) ∧
      (∀ i ∈ T₁, x < i) ∧ (∀ i ∈ T₂, x < i) := by
  classical
  set p : List α → ℕ → Bool := fun A i => decide (∃ u S, C.LongOcc θ A (A.take i) u S) with hp
  have hsplit : ∀ A : List α, x ≤ A.length → C.longStarts θ A =
      (List.range (x + 1)).filter (p A) ++
        ((List.range (A.length - x)).map (x + 1 + ·)).filter (p A) := by
    intro A hle
    unfold RankCtx.longStarts
    rw [show A.length + 1 = (x + 1) + (A.length - x) by omega, List.range_add,
      List.filter_append]
  have hin : ∀ (Q : List α), C.WordHyp θ (P ++ Q) → ∀ i, i ≤ x →
      (∃ u S, C.LongOcc θ (P ++ Q) ((P ++ Q).take i) u S) → EndIn C θ (P ++ Q) P i := by
    intro Q HQ i hi hex
    obtain ⟨u, S, h⟩ := hex
    have hiA : i ≤ (P ++ Q).length := by simp only [List.length_append]; omega
    have hm : i ∈ (TState.ofWord C θ (P ++ Q)).labels := by
      rw [TState.ofWord_labels hC HQ, RankCtx.mem_longStarts]
      exact ⟨hiA, u, S, h⟩
    exact endIn_leP hC hE (heltwo Q) HQ hm hi
  have hagree : (List.range (x + 1)).filter (p (P ++ R)) =
      (List.range (x + 1)).filter (p (P ++ R')) := by
    apply List.filter_congr
    intro i hi
    rw [List.mem_range] at hi
    rw [hp]
    simp only
    rw [decide_eq_decide]
    constructor
    · intro h
      obtain ⟨u, S, h', -⟩ := (hin R H i (by omega) h).transfer (R' := R')
      exact ⟨u, S, h'⟩
    · intro h
      obtain ⟨u, S, h', -⟩ := (hin R' H' i (by omega) h).transfer (R' := R)
      exact ⟨u, S, h'⟩
  have hle₁ : x ≤ (P ++ R).length := by simp only [List.length_append]; omega
  have hle₂ : x ≤ (P ++ R').length := by simp only [List.length_append]; omega
  refine ⟨(List.range (x + 1)).filter (p (P ++ R)),
    ((List.range ((P ++ R).length - x)).map (x + 1 + ·)).filter (p (P ++ R)),
    ((List.range ((P ++ R').length - x)).map (x + 1 + ·)).filter (p (P ++ R')),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [TState.ofWord_labels hC H, hsplit _ hle₁]
  · rw [TState.ofWord_labels hC H', hsplit _ hle₂, ← hagree]
  · intro i
    rw [TState.ofWord_labels hC H, RankCtx.mem_longStarts, List.mem_filter, List.mem_range, hp]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by omega, h2⟩, by omega⟩
    · rintro ⟨⟨-, h2⟩, h3⟩
      exact ⟨by omega, h2⟩
  · intro i hi
    rw [List.mem_filter, List.mem_map] at hi
    obtain ⟨⟨j, -, rfl⟩, -⟩ := hi
    omega
  · intro i hi
    rw [List.mem_filter, List.mem_map] at hi
    obtain ⟨⟨j, -, rfl⟩, -⟩ := hi
    omega

theorem thinP_core [LinearOrder α] (K₀ : TC.Std C) (hSτ : C.S ≤ C.τ)
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1)) {lo hi : ℕ}
    {L M u M' R R' : List α} {x E : ℕ}
    (H : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R))) (H' : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R')))
    (hl : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hl' : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R')) (L ++ M) u (M' ++ R'))
    (r1 : C.RightContext θ lam m lo hi (L ++ M) u M' R)
    (r2 : C.RightContext θ lam m lo hi (L ++ M) u M' R')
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
  have hR : ∀ kind seq σ, (TState.ofWord C θ (L ++ M ++ u ++ (M' ++ R))).Cand C lam m kind seq σ →
      seq[0]? = some (L ++ M).length →
      (TState.ofWord C θ (L ++ M ++ u ++ (M' ++ R'))).Cand C lam m kind seq σ :=
    fun kind seq σ c h0 => (r1.2.2 kind seq σ c h0).2 R' H'
  have hin1 : ∀ kind seq σ,
      (TState.ofWord C θ (L ++ M ++ u ++ (M' ++ R))).Cand C lam m kind seq σ →
      seq[0]? = some (L ++ M).length → ∀ i ∈ seq, ∃ v S',
        C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) ((L ++ M ++ u ++ (M' ++ R)).take i) v S' ∧
        i + v.length < (L ++ M ++ u ++ M').length :=
    fun kind seq σ c h0 => (r1.2.2 kind seq σ c h0).1
  have hin2 : ∀ kind seq σ,
      (TState.ofWord C θ (L ++ M ++ u ++ (M' ++ R'))).Cand C lam m kind seq σ →
      seq[0]? = some (L ++ M).length → ∀ i ∈ seq, ∃ v S',
        C.LongOcc θ (L ++ M ++ u ++ (M' ++ R')) ((L ++ M ++ u ++ (M' ++ R')).take i) v S' ∧
        i + v.length < (L ++ M ++ u ++ M').length :=
    fun kind seq σ c h0 => (r2.2.2 kind seq σ c h0).1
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

end Abstract

section Transfer

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {Y w₀ X₁ a : List α}

theorem noInside_transfer {X R R' : List α} {x : ℕ}
    (hno : ∀ b v, OccAt C θ (X ++ R) b v → x < b → b + v.length < X.length → False) :
    ∀ b v, OccAt C θ (X ++ R') b v → x < b → b + v.length < X.length → False := by
  intro b v hov hxb hend
  obtain ⟨P', S', hl', hP'⟩ := hov
  have hE : EndIn C θ (X ++ R') X b := ⟨v, S', by rw [← hP', hl'.prefix_eq]; exact hl', hend⟩
  obtain ⟨v', S'', hv', hlt'⟩ := hE.transfer (R' := R)
  have hbA : b ≤ (X ++ R).length := by simp only [List.length_append]; omega
  exact hno b v' ⟨_, _, hv', by rw [List.length_take]; omega⟩ hxb hlt'

theorem decTransfer6_word [LinearOrder α] (K₀ : TC.Std C) (hSτ : C.S ≤ C.τ)
    (D : PatD C Y w₀ X₁ a)
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1))
    {L M u M' R R' Pre : List α}
    (H : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R))) (H' : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R')))
    (hl : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hl' : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R')) (L ++ M) u (M' ++ R'))
    (hreg : Pre ++ GapMid.Pat Y w₀ 6 = L ++ M ++ u ++ M')
    (hpre : (L ++ M).length ≤ Pre.length)
    (hno : ∀ b v, OccAt C θ (L ++ M ++ u ++ (M' ++ R)) b v → Pre.length < b →
      b + v.length < (L ++ M ++ u ++ M').length → False) :
    ((L ++ M).length ∈ C.canCfgW θ lam m (C.tieC θ lam m (L ++ M ++ u ++ (M' ++ R)))
        (L ++ M ++ u ++ (M' ++ R)) ↔
      (L ++ M).length ∈ C.canCfgW θ lam m (C.tieC θ lam m (L ++ M ++ u ++ (M' ++ R')))
        (L ++ M ++ u ++ (M' ++ R'))) := by
  have hC := K₀.ax
  have hmeas := meas_all hC H ⟨L ++ M, M' ++ R, hl, rfl⟩
  have hmeas' := meas_all hC H' ⟨L ++ M, M' ++ R', hl', rfl⟩
  have eA : ∀ Q : List α, L ++ M ++ u ++ (M' ++ Q) = (L ++ M ++ u ++ M') ++ Q := fun Q => by
    simp [List.append_assoc]
  have hno' : ∀ b v, OccAt C θ (L ++ M ++ u ++ (M' ++ R')) b v → Pre.length < b →
      b + v.length < (L ++ M ++ u ++ M').length → False := by
    rw [eA R'] at *
    rw [eA R] at hno
    exact noInside_transfer hno
  have r1 : C.RightContext θ lam m 0 (2 * C.n + 1) (L ++ M) u M' R :=
    rightCtx_pat hC hSτ D H hl hmeas hreg hpre hno
  have r2 : C.RightContext θ lam m 0 (2 * C.n + 1) (L ++ M) u M' R' :=
    rightCtx_pat hC hSτ D H' hl' hmeas' hreg hpre hno'
  have hQl : (L ++ M ++ u ++ M').length = Pre.length + (6 * Y.length + w₀.length) := by
    rw [← hreg, List.length_append, length_pat6]
  have ht := D.t_le
  have hwy := D.w_le
  have hy := D.ypos
  refine thinP_core K₀ hSτ hlam (x := Pre.length) (E := Pre.length + Y.length + C.τ * a.length)
    H H' hl hl' r1 r2 hpre (by omega) (by omega) ?_ ?_ hno
  · intro Q b v hov hb
    exact occ_left hC D (by rw [← hreg]) hov hb
  · intro e₀ he₀
    exact block_after_pat hSτ D hreg.symm (by omega)

theorem occAt_of_winv (hC : C.Axioms) {A : List α} {b : ℕ} {v : List α}
    (h : OccAt C θ (winv C.inv A) b v) :
    OccAt C θ A (A.length - b - v.length) (winv C.inv v) := by
  obtain ⟨P, S, hl, hP⟩ := h
  have h2 := RankR.longOcc_winv hC hl
  rw [winv_winv hC.inv_inv] at h2
  refine ⟨_, _, h2, ?_⟩
  have := congrArg List.length hl.1
  simp only [winv_length, List.length_append] at this ⊢
  omega

theorem pat_swap (A B : List α) (K : ℕ) :
    GapMid.Pat (A ++ B) A K = A ++ GapMid.pw (B ++ A) K := by
  induction K with
  | zero => simp [GapMid.Pat, GapMid.pw]
  | succ K ih =>
    unfold GapMid.Pat at ih ⊢
    rw [GapMid.pw_succ, GapMid.pw_succ, List.append_assoc, ih]
    simp only [List.append_assoc]

theorem winv_pat (inv : α → α) (hinv : ∀ x, inv (inv x) = x) (w₀ X₁ : List α) (K : ℕ) :
    winv inv (GapMid.Pat (winv inv (X₁ ++ w₀)) (winv inv w₀) K) =
      GapMid.Pat (w₀ ++ X₁) w₀ K := by
  rw [winv_append inv X₁ w₀, pat_swap, winv_append, ← winv_append inv w₀ X₁, GapMid.pw,
    winv_pow, winv_winv hinv, winv_winv hinv]
  rfl

theorem decTransfer6R_word [LinearOrder α] (K₀ : TC.Std C) (hSτ : C.S ≤ C.τ)
    (Di : PatD C Y w₀ X₁ a)
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1))
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    (h2n : 2 ≤ C.n) {L L' M u R Suf₀ : List α}
    (H : C.WordHyp θ (L ++ M ++ u ++ R)) (H' : C.WordHyp θ (L' ++ M ++ u ++ R))
    (hl : C.LongOcc θ (L ++ M ++ u ++ R) (L ++ M) u R)
    (hl' : C.LongOcc θ (L' ++ M ++ u ++ R) (L' ++ M) u R)
    (hreg : winv C.inv (GapMid.Pat Y w₀ 6) ++ Suf₀ = M ++ u ++ R)
    (hsuf : R.length ≤ Suf₀.length)
    (hno : ∀ b v, OccAt C θ (L ++ M ++ u ++ R) b v → L.length < b →
      b + v.length < L.length + (6 * Y.length + w₀.length) → False) :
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
  have hGl : (winv C.inv (GapMid.Pat Y w₀ 6)).length = 6 * Y.length + w₀.length := by
    rw [winv_length, length_pat6]
  have hlreg := congrArg List.length hreg
  simp only [List.length_append, hGl] at hlreg
  have hregi : winv C.inv Suf₀ ++ GapMid.Pat Y w₀ 6 =
      [] ++ winv C.inv R ++ winv C.inv u ++ winv C.inv M := by
    have := congrArg (winv C.inv) hreg
    rw [winv_append, winv_winv hC.inv_inv] at this
    rw [this]
    simp [winv_append, List.append_assoc]
  have hprei : ([] ++ winv C.inv R ++ winv C.inv u).length ≤ (winv C.inv Suf₀).length +
      0 + (winv C.inv u).length := by
    simp only [List.nil_append, winv_length, List.length_append]; omega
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
  have core := decTransfer6_word K₀ hSτ Di hlam (H₄ L H) (H₄ L' H') (hl₄ L hl) (hl₄ L' hl')
    hregi (by simp only [List.nil_append, winv_length]; omega) hnoi
  have m₁ := Thin.canCfgW_winv (lam := lam) (m := m) K₀ hcan htri h2n H hl
  have m₂ := Thin.canCfgW_winv (lam := lam) (m := m) K₀ hcan htri h2n H' hl'
  rw [eA] at m₁ m₂
  have e : R.length = ([] ++ winv C.inv R).length := by simp [winv_length]
  rw [e] at m₁ m₂
  rw [m₁, m₂]
  exact core

end Transfer

end Loc4

end BurnsideOdd
