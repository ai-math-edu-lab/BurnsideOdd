import BurnsideOdd.InertC

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

namespace BurnsideOdd

namespace Dying

open RankCtx RankR S71 S71b S71c L510 Thin Loc4

variable {α : Type*}

section Core

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ}

theorem thinP_coreD [LinearOrder α] (K₀ : TC.Std C) (hSτ : C.S ≤ C.τ)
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
    (hfar2 : ∀ b v, OccAt C θ (L ++ M ++ u ++ (M' ++ R')) b v → x < b →
      C.StrongIsoIn (win (L ++ M ++ u ++ (M' ++ R')) ((L ++ M).length + u.length)
        (b - ((L ++ M).length + u.length))))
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
        obtain ⟨seq, σ, kind, hcand, h0, h1, -⟩ :=
          SideSys.exists_cand (H'.sysAx hC) lam m hc hE' true
        have hiso := Blk.noIso_holds hC H' hSτ (TState.cand_sys_iff.mpr hcand)
        have hcl : c ∈ (TState.ofWord C θ (P ++ R')).labels := succOf_mem _ hc
        obtain ⟨vc, hvc⟩ := OccAt.of_label hC H' hcl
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
        have hs := hfar2 c vc hvc hxc
        have hpt0 : pt seq 0 = a := pt_of_get h0
        have hpt1 : pt seq 1 = c := pt_of_get h1
        have hlen : 1 < seq.length := lt_length_of_getElem? h1
        have hoa : OccAt C θ (P ++ R') (pt seq 0) u := by
          rw [hpt0]; exact ⟨L ++ M, M' ++ R', hl', rfl⟩
        apply hiso 0 (by omega) u hoa
        rw [hpt0, show (0 : ℕ) + 1 = 1 from rfl, hpt1]
        exact hs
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

end Core

section Words5D

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {Y w₀ X₁ a : List α}

theorem membersD (hC : C.Axioms) (hSτ : C.S ≤ C.τ) (D : PatD C Y w₀ X₁ a) {Q R Pre : List α}
    (hreg : Pre ++ GapMid.Pat Y w₀ 5 = Q) (H : C.WordHyp θ (Q ++ R))
    (hno : ∀ b v, OccAt C θ (Q ++ R) b v → Pre.length < b → b + v.length < Q.length → False)
    (hre : ∀ b v, OccAt C θ (Q ++ R) b v → Pre.length < b →
      b < Pre.length + (4 * Y.length + w₀.length) → Q.length ≤ b + v.length → False)
    {kind : Bool} {seq σ : List ℕ} (hc : (TState.ofWord C θ (Q ++ R)).Cand C lam m kind seq σ)
    {a₀ : ℕ} (h0 : seq[0]? = some a₀) (ha₀ : a₀ ≤ Pre.length) :
    ∀ i ∈ seq, ∃ v, OccAt C θ (Q ++ R) i v ∧ i ≤ Pre.length ∧
      i + v.length < Pre.length + Y.length + C.τ * a.length := by
  have hW : Q ++ R = Pre ++ GapMid.Pat Y w₀ 5 ++ R := by rw [hreg]
  have hQl : Q.length = Pre.length + (5 * Y.length + w₀.length) := by
    rw [← hreg, List.length_append, GapMid.length_pat]
  have ht := D.t_le
  have hwy := D.w_le
  have hy := D.ypos
  have hiso := Blk.noIso_holds hC H hSτ hc
  have hpt0 : pt seq 0 = a₀ := pt_of_get h0
  have hstart : ∀ j, j < seq.length → pt seq j ≤ Pre.length := by
    intro j
    induction j with
    | zero => intro _; rw [hpt0]; exact ha₀
    | succ j ih =>
      intro hj
      have hj' := ih (by omega)
      by_contra hgt
      obtain ⟨v₀, ho₀⟩ := OccAt.of_label hC H
        (hc.common.consecutive.subset (pt_mem (show j < seq.length by omega)))
      obtain ⟨v₁, ho₁⟩ := OccAt.of_label hC H (hc.common.consecutive.subset (pt_mem hj))
      have e₀ := occ_leftK hC D (by omega) hW ho₀ hj'
      have hs₁ : Pre.length + (4 * Y.length + w₀.length) ≤ pt seq (j + 1) := by
        by_cases hin : pt seq (j + 1) + v₁.length < Q.length
        · exact (hno _ _ ho₁ (by omega) hin).elim
        · by_contra hlt
          exact hre _ _ ho₁ (by omega) (by omega) (by omega)
      apply hiso j (by omega) v₀ ho₀
      have hend₁ := ho₁.end_le
      exact strongIso_gap5 D hW (by omega) hs₁ (by omega)
  intro i hi
  obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp hi
  have hpj : pt seq j = i := by rw [pt_eq hj, hji]
  obtain ⟨v, hov⟩ := OccAt.of_label hC H (hc.common.consecutive.subset hi)
  have hs := hstart j hj
  rw [hpj] at hs
  exact ⟨v, hov, hs, occ_leftK hC D (by omega) hW hov hs⟩

def InertAt (C : RankCtx α) (lam m : ℕ → ℕ) (j : ℕ) (v : List α) : Prop :=
  ∀ c ∈ C.Root, FracPower c v → lam (m j) * c.length + 2 * v.length +
    2 * ((3 * C.S + C.τ + 1) * c.length) ≤ 2 * (C.n * c.length)

theorem inertAt_of_inertOcc {C : RankCtx α} {lam m : ℕ → ℕ} {v : List α}
    (h : Inert.InertOcc C lam m v) (j : ℕ) : InertAt C lam m j v :=
  fun c hc hf => h c hc hf j

def ResD (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (Q R R' : List α) (a₀ x : ℕ) : Prop :=
  ∀ kind seq σ, (TState.ofWord C θ (Q ++ R)).Cand C lam m kind seq σ → seq[0]? = some a₀ →
    ∀ ut v, seq.getLast? = some ut → ut ∈ σ → OccAt C θ (Q ++ R) ut v → ut ≤ x →
      x < ut + v.length → ¬ InertAt C lam m (seq.length - 1) v →
      (TState.ofWord C θ (Q ++ R')).Cand C lam m kind seq σ

theorem candTransferD (hC : C.Axioms) (hSτ : C.S ≤ C.τ) (D : PatD C Y w₀ X₁ a)
    {Q R R' Pre : List α} (hreg : Pre ++ GapMid.Pat Y w₀ 5 = Q)
    (H : C.WordHyp θ (Q ++ R)) (H' : C.WordHyp θ (Q ++ R'))
    (hno : ∀ b v, OccAt C θ (Q ++ R) b v → Pre.length < b → b + v.length < Q.length → False)
    (hre : ∀ b v, OccAt C θ (Q ++ R) b v → Pre.length < b →
      b < Pre.length + (4 * Y.length + w₀.length) → Q.length ≤ b + v.length → False)
    {a₀ : ℕ} (ha₀ : a₀ ≤ Pre.length) (hres : ResD C θ lam m Q R R' a₀ Pre.length)
    {kind : Bool} {seq σ : List ℕ} (hc : (TState.ofWord C θ (Q ++ R)).Cand C lam m kind seq σ)
    (h0 : seq[0]? = some a₀) : (TState.ofWord C θ (Q ++ R')).Cand C lam m kind seq σ := by
  have hW : Q ++ R = Pre ++ GapMid.Pat Y w₀ 5 ++ R := by rw [hreg]
  have hW' : Q ++ R' = Pre ++ GapMid.Pat Y w₀ 5 ++ R' := by rw [hreg]
  have hQl : Q.length = Pre.length + (5 * Y.length + w₀.length) := by
    rw [← hreg, List.length_append, GapMid.length_pat]
  have ht := D.t_le
  have hwy := D.w_le
  have hy := D.ypos
  have hends := membersD hC hSτ D hreg H hno hre hc h0 ha₀
  have h2 := hc.common.two
  have hlast : seq.getLast? = some (pt seq (seq.length - 1)) := by
    rw [List.getLast?_eq_getElem?]
    exact get_pt (by omega)
  obtain ⟨vt, hot, hutP, hvte⟩ := hends _ (List.mem_of_getLast? hlast)
  by_cases hcase : pt seq (seq.length - 1) ∈ σ ∧ Pre.length < pt seq (seq.length - 1) + vt.length ∧
      ¬ InertAt C lam m (seq.length - 1) vt
  · exact hres kind seq σ hc h0 _ vt hlast hcase.1 hot hutP hcase.2.1 hcase.2.2
  have hRl : (Q ++ R).length = Q.length + R.length := List.length_append
  refine Inert.cand_transfer_inert hC hSτ H H' hc hlast
    (et := Pre.length + Y.length + C.τ * a.length)
    (fun i hi => by
      obtain ⟨v, hov, -, hlt⟩ := hends i hi
      exact ⟨v, hov, by omega⟩)
    (by omega)
    (Inert.strongIso_win D (K := 5) (i := 2) (by omega) hW (by omega) (by omega) (by omega)) ?_
  intro q' hq' hqX v hov
  have hql : q' ∈ (TState.ofWord C θ (Q ++ R')).labels := succOf_mem _ hq'
  obtain ⟨vq, hovq⟩ := OccAt.of_label hC H' hql
  have hut' := occ_leftK hC D (by omega : 1 ≤ 5) hW' hov hutP
  have hvv : v = vt := (Inert.occAt_back hov (by omega)).unique hot
  subst hvv
  have hq'end : Q.length ≤ q' + vq.length := by
    by_contra hcon
    exact hqX (Blk.inX_of_occAt hC H' hovq (by omega))
  have hq'P : Pre.length < q' := by
    by_contra hcon
    have := occ_leftK hC D (by omega : 1 ≤ 5) hW' hovq (by omega)
    omega
  have hfar := Inert.occ_rightK hC D hW' hovq (by omega) (by omega)
  have hqW := hovq.end_le
  by_cases hlow : pt seq (seq.length - 1) + v.length ≤ Pre.length
  · left
    exact Inert.strongIso_win D (K := 5) (i := 0) (by omega) hW' (by omega) (by omega) (by omega)
  · right
    refine ⟨Inert.sep_win hSτ D (K := 5) (i := 2) (by omega) hW' (by omega) (by omega) (by omega),
      fun hσ c hc' hfc => ?_⟩
    have hin : InertAt C lam m (seq.length - 1) v := by
      by_contra hni
      exact hcase ⟨hσ, by omega, hni⟩
    exact hin c hc' hfc

theorem decTransfer5D_word [LinearOrder α] (K₀ : TC.Std C) (hSτ : C.S ≤ C.τ)
    (D : PatD C Y w₀ X₁ a)
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1))
    {L M u M' R R' Pre : List α}
    (H : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R))) (H' : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R')))
    (hl : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hl' : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R')) (L ++ M) u (M' ++ R'))
    (hreg : Pre ++ GapMid.Pat Y w₀ 5 = L ++ M ++ u ++ M')
    (hpu : (L ++ M ++ u).length ≤ Pre.length)
    (hno : ∀ b v, OccAt C θ (L ++ M ++ u ++ (M' ++ R)) b v → Pre.length < b →
      b + v.length < (L ++ M ++ u ++ M').length → False)
    (hre : ∀ b v, OccAt C θ (L ++ M ++ u ++ (M' ++ R)) b v → Pre.length < b →
      b < Pre.length + (4 * Y.length + w₀.length) → (L ++ M ++ u ++ M').length ≤ b + v.length →
        False)
    (hres : ResD C θ lam m (L ++ M ++ u ++ M') R R' (L ++ M).length Pre.length) :
    ((L ++ M).length ∈ C.canCfgW θ lam m (C.tieC θ lam m (L ++ M ++ u ++ (M' ++ R)))
        (L ++ M ++ u ++ (M' ++ R)) ↔
      (L ++ M).length ∈ C.canCfgW θ lam m (C.tieC θ lam m (L ++ M ++ u ++ (M' ++ R')))
        (L ++ M ++ u ++ (M' ++ R'))) := by
  have hC := K₀.ax
  have ht := D.t_le
  have hwy := D.w_le
  have hy := D.ypos
  have eA : ∀ Q : List α, L ++ M ++ u ++ (M' ++ Q) = (L ++ M ++ u ++ M') ++ Q := fun Q => by
    simp [List.append_assoc]
  have hQl : (L ++ M ++ u ++ M').length = Pre.length + (5 * Y.length + w₀.length) := by
    rw [← hreg, List.length_append, GapMid.length_pat]
  have hpu' : (L ++ M).length + u.length ≤ Pre.length := by
    simp only [List.length_append] at hpu ⊢; omega
  have hpre : (L ++ M).length ≤ Pre.length := by omega
  have HX : C.WordHyp θ ((L ++ M ++ u ++ M') ++ R) := by rw [← eA]; exact H
  have HX' : C.WordHyp θ ((L ++ M ++ u ++ M') ++ R') := by rw [← eA]; exact H'
  have hnoX : ∀ b v, OccAt C θ ((L ++ M ++ u ++ M') ++ R) b v → Pre.length < b →
      b + v.length < (L ++ M ++ u ++ M').length → False := by
    rw [← eA]; exact hno
  have hreX : ∀ b v, OccAt C θ ((L ++ M ++ u ++ M') ++ R) b v → Pre.length < b →
      b < Pre.length + (4 * Y.length + w₀.length) → (L ++ M ++ u ++ M').length ≤ b + v.length →
        False := by
    rw [← eA]; exact hre
  have hnoX' : ∀ b v, OccAt C θ ((L ++ M ++ u ++ M') ++ R') b v → Pre.length < b →
      b + v.length < (L ++ M ++ u ++ M').length → False := noInside_transfer hnoX
  have hW' : (L ++ M ++ u ++ M') ++ R' = Pre ++ GapMid.Pat Y w₀ 5 ++ R' := by rw [hreg]
  refine thinP_coreD K₀ hSτ hlam (x := Pre.length)
    (E := Pre.length + Y.length + C.τ * a.length) H H' hl hl' ?_ ?_ ?_ hpre (by omega) (by omega)
    ?_ ?_ hno
  · intro kind seq σ hc h0
    rw [eA R] at hc
    rw [eA R']
    exact candTransferD hC hSτ D hreg HX HX' hnoX hreX hpre hres hc h0
  · intro kind seq σ hc h0 i hi
    rw [eA R] at hc ⊢
    obtain ⟨v, hov, -, hlt⟩ := membersD hC hSτ D hreg HX hnoX hreX hc h0 hpre i hi
    obtain ⟨P', S', hl'', hP'⟩ := hov
    refine ⟨v, S', ?_, by omega⟩
    rw [← hP', hl''.prefix_eq]
    exact hl''
  · intro b v hov hb
    rw [eA R'] at hov ⊢
    have hvW := hov.end_le
    by_cases hin : b + v.length < (L ++ M ++ u ++ M').length
    · exact (hnoX' b v hov hb hin).elim
    · have hfar := Inert.occ_rightK hC D hW' hov (by omega) (by omega)
      exact Inert.strongIso_win D (K := 5) (i := 0) (by omega) hW' (by omega) (by omega) (by omega)
  · intro Q b v hov hb
    exact occ_leftK hC D (K := 5) (by omega) (by rw [← hreg]) hov hb
  · intro e₀ he₀
    exact block_after5 hSτ D hreg.symm (by omega)

end Words5D

end Dying

end BurnsideOdd
