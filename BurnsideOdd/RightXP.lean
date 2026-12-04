import BurnsideOdd.RightXC

namespace BurnsideOdd.RightX

open RankCtx RankR Ind S71 S71b S71c L510 Thin Loc4 GapMid

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ}

theorem decision_of_isolated_successorP [LinearOrder α] (K₀ : TC.Std C) (hSτ : C.S ≤ C.τ)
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
    (hfar2 : ∀ b, succOf (L ++ M).length (TState.ofWord C θ (L ++ M ++ u ++ (M' ++ R'))).labels = some b →
      x < b → ¬ (TState.ofWord C θ (L ++ M ++ u ++ (M' ++ R'))).EssNonIso C (L ++ M).length b)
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
  rw [eA R'] at H' hl' hR hfar2 ⊢
  rw [← hP] at hin1 hE hxP heltwo hafter hinside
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
        have hcl : c ∈ (TState.ofWord C θ (P ++ R')).labels := succOf_mem _ hc
        have hac : a < c := ofWord_succOf_lt _ hs₂ hc
        have hxc : x < c := by
          by_contra hcx
          have hcx' : c ≤ x := by omega
          have hEc : EndIn C θ (P ++ R') P c := endIn_leP hC hE (heltwo R') H' hcl hcx'
          have hE'' : EndIn C θ (P ++ R) P c := hEc.transfer
          have hcl1 : c ∈ (TState.ofWord C θ (P ++ R)).labels := by
            rw [TState.ofWord_labels hC H]; exact hE''.mem
          have hcW : c ∈ W := (hWmem c).mpr ⟨hcl1, hcx'⟩
          have h2 := hℓmax c hcW
          omega
        exact hfar2 c hc hxc hE'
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

end BurnsideOdd.RightX
