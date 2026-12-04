import BurnsideOdd.RightXB
import BurnsideOdd.FarPreE

namespace BurnsideOdd.RightX

open RankCtx RankR Ind S71 S71b S71c L510 Thin Loc4 GapMid

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ}

private theorem decision_of_isolated_successor [LinearOrder α] (K₀ : TC.Std C) (hSτ : C.S ≤ C.τ)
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

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

private theorem transfer (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {Y w₀ X₁ a : Wd m}
    (D : Loc4.PatD (RankR.ctxR T) Y w₀ X₁ a) {L M u M' R R' Pre : Wd m}
    (H : (RankR.ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)))
    (H' : (RankR.ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R')))
    (hl : (RankR.ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hl' : (RankR.ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R')) (L ++ M) u (M' ++ R'))
    (hreg : Pre ++ GapMid.Pat Y w₀ 5 = L ++ M ++ u ++ M')
    (hpu : (L ++ M).length ≤ Pre.length)
    (hno : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)) b v →
      Pre.length < b → b + v.length < (L ++ M ++ u ++ M').length → False)
    (hre : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)) b v → Pre.length < b →
      b < Pre.length + (4 * Y.length + w₀.length) → (L ++ M ++ u ++ M').length ≤ b + v.length →
        False) :
    ((L ++ M).length ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L ++ M ++ u ++ (M' ++ R))) (L ++ M ++ u ++ (M' ++ R)) ↔
      (L ++ M).length ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L ++ M ++ u ++ (M' ++ R'))) (L ++ M ++ u ++ (M' ++ R'))) := by
  let := RankR.fbOrd m
  let C := RankR.ctxR T
  let θ := 5*τ+3
  have K := RankR.ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have hC := K.ax
  have hSτ : C.S ≤ C.τ := by simp [C, RankR.ctxR_S,RankR.ctxR_τ]
  have hθ : 4*C.S+C.τ+2 ≤ θ := by dsimp [C,θ]; rw [RankR.ctxR_S, RankR.ctxR_τ]; omega
  obtain ⟨htop,_,_⟩ := RankR.thr_ok (by omega : 4 ≤ τ) (by omega : 32*τ+14 ≤ n)
  have eqW : ∀ Z : Wd m, (L ++ M ++ u ++ M') ++ Z = L ++ M ++ u ++ (M' ++ Z) :=
    fun _ => by simp only [List.append_assoc]
  rw [← eqW] at hno hre
  have HX := (eqW R).symm ▸ H
  have HX' := (eqW R').symm ▸ H'
  have hres := TwoPow.resD_of_resT hC hSτ D hreg HX HX' hno hre hpu
    (TwoPowY.resT_of_resTH hC HX HX' (FarPre.pattern_hat T hC (by omega) D hreg.symm HX HX' hno))
  have hlen : (L ++ M ++ u ++ M').length = Pre.length + (5*Y.length + w₀.length) := by
    rw [← hreg, List.length_append, length_pat]
  have ht := D.t_le
  have hw := D.w_le
  have hy := D.ypos
  have hW : (L ++ M ++ u ++ M') ++ R' = Pre ++ Pat Y w₀ 5 ++ R' := by rw [hreg]
  refine decision_of_isolated_successor K hSτ (by rw [RankR.ctxR_n,RankR.ctxR_S,RankR.ctxR_τ]; exact htop)
    (x := Pre.length) (E := Pre.length + Y.length + (RankR.ctxR T).τ*a.length)
    H H' hl hl' ?_ ?_ ?_ hpu (by omega) (by omega) ?_ ?_ (by rwa [← eqW])
  · intro kind seq σ hc h0
    rw [← eqW] at hc ⊢
    exact Dying.candTransferD hC hSτ D hreg HX HX' hno hre hpu hres hc h0
  · intro kind seq σ hc h0 i hi
    rw [← eqW] at hc ⊢
    obtain ⟨v,hov,_,hend⟩ := Dying.membersD hC hSτ D hreg HX hno hre hc h0 hpu i hi
    obtain ⟨P, S, hv, ei⟩ := hov
    exact ⟨v,S,by rwa [← ei,hv.prefix_eq],by omega⟩
  · intro q hq hqlo
    rw [← eqW] at hq ⊢
    let A := (L ++ M ++ u ++ M') ++ R'
    obtain ⟨v,hv⟩ := OccAt.of_label hC HX' (succOf_mem _ hq)
    have qend : (L ++ M ++ u ++ M').length ≤ q + v.length := by
      by_contra! he
      exact hno q v (Inert.occAt_back (R := R) hv he) hqlo he
    have qpos := Inert.occ_rightK hC D hW hv hqlo.le (hlen ▸ qend)
    have hu := (eqW R').symm ▸ hl'
    have hend := occ_leftK hC D (by decide : 1 ≤ 5) hW (show OccAt C θ A (L ++ M).length u from
      ⟨_,_,hu,rfl⟩) hpu
    let p := (L ++ M).length + u.length
    let j := Pre.length + 3*Y.length
    have pj : p ≤ j := by dsimp [p,j]; omega
    have jq : j ≤ q := by dsimp [j]; omega
    have G := Inert.sep_win hSτ D (i := 2) (by decide : 2 ≤ 5) hW (by dsimp [p]; omega : p ≤ _)
      (by dsimp [j]; omega : _ ≤ j) (by have := hv.end_le; omega)
    have J := Inert.sep_win hSτ D (i := 3) (by decide : 3 ≤ 5) hW (by dsimp [j]; omega : j ≤ _)
      (by omega : _ ≤ q) (by have := hv.end_le; omega)
    obtain ⟨Q,S,hv,eq⟩ := hv
    obtain ⟨_,x,k,y,b,eu,ou⟩ := TState.ofWord_occ_of_long hC HX' hu
    obtain ⟨_,x',k',y',b',ev,ov⟩ := TState.ofWord_occ_of_long hC HX' hv
    subst q
    have gap := h71_gap_split hC HX' ou ov (by rw [← eu]; exact pj.trans jq)
    rw [← eu, ← ev] at gap
    have eg : win A p (Q.length-p) = win A p (j-p) ++ win A j (Q.length-j) := by
      rw [show Q.length-p = (j-p)+(Q.length-j) by omega, win_add, show p+(j-p)=j by omega]
    exact isolated_pair K hθ (RankR.ctxR_can_winv T) (RankR.ctxR_tri_winv T) HX' hu hv hq G J
      (eg ▸ gap)
  · intro Z b v hov hb
    exact occ_leftK hC D (by decide : 1 ≤ 5) (by rw [hreg]) hov hb
  · intro e he
    exact block_after5 hSτ D hreg.symm (by omega)

private theorem transfer_inverse (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {Y w₀ X₁ a : Wd m}
    (Di : Loc4.PatD (RankR.ctxR T) Y w₀ X₁ a) {L L' M u R Suf₀ : Wd m}
    (H : (RankR.ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ R))
    (H' : (RankR.ctxR T).WordHyp (5 * τ + 3) (L' ++ M ++ u ++ R))
    (hl : (RankR.ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ R) (L ++ M) u R)
    (hl' : (RankR.ctxR T).LongOcc (5 * τ + 3) (L' ++ M ++ u ++ R) (L' ++ M) u R)
    (hreg : winv (RankR.ctxR T).inv (GapMid.Pat Y w₀ 5) ++ Suf₀ = M ++ u ++ R)
    (hsuf : R.length ≤ Suf₀.length)
    (hno : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ M ++ u ++ R) b v → L.length < b →
      b + v.length < L.length + (5 * Y.length + w₀.length) → False)
    (hle : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ M ++ u ++ R) b v → b ≤ L.length →
      L.length + Y.length < b + v.length → b + v.length < L.length + (5 * Y.length + w₀.length) →
        False) :
    ((L ++ M).length ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L ++ M ++ u ++ R)) (L ++ M ++ u ++ R) ↔
      (L' ++ M).length ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L' ++ M ++ u ++ R)) (L' ++ M ++ u ++ R)) := by
  let := RankR.fbOrd m
  let C := RankR.ctxR T
  let θ := 5*τ+3
  let K₀ := RankR.ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have hC := K₀.ax
  change winv C.inv (Pat Y w₀ 5) ++ Suf₀ = M ++ u ++ R at hreg
  have eA : ∀ L₀ : Wd m, winv C.inv (L₀ ++ M ++ u ++ R) =
      [] ++ winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L₀) := by
    intro L₀; simp [winv_append, List.append_assoc]
  have H₄ : ∀ L₀ : Wd m, C.WordHyp θ (L₀ ++ M ++ u ++ R) →
      C.WordHyp θ ([] ++ winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L₀)) := by
    intro L₀ HL; rw [← eA]; exact wordHyp_winv hC (RankR.ctxR_can_winv T) HL
  have hl₄ : ∀ L₀ : Wd m, C.LongOcc θ (L₀ ++ M ++ u ++ R) (L₀ ++ M) u R →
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
  have hrei : ∀ L₀ : Wd m, (∀ b v, OccAt C θ (L₀ ++ M ++ u ++ R) b v → b ≤ L₀.length →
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
  have core := transfer T hτ hn Di (H₄ L H) (H₄ L' H') (hl₄ L hl) (hl₄ L' hl')
    hregi (by simp only [List.nil_append, winv_length]; omega) hnoi (hrei L hle)
  have h2n : 2 ≤ C.n := by change 2 ≤ (RankR.ctxR T).n; rw [RankR.ctxR_n]; omega
  have m₁ := Thin.canCfgW_winv (lam := RankR.thr n τ) (m := RankR.mSeq) K₀ (RankR.ctxR_can_winv T)
    (RankR.ctxR_tri_winv T) h2n H hl
  have m₂ := Thin.canCfgW_winv (lam := RankR.thr n τ) (m := RankR.mSeq) K₀ (RankR.ctxR_can_winv T)
    (RankR.ctxR_tri_winv T) h2n H' hl'
  rw [eA] at m₁ m₂
  have e : R.length = ([] ++ winv C.inv R).length := by simp [winv_length]
  rw [e] at m₁ m₂
  exact m₁.trans (core.trans m₂.symm)

theorem rightCrossingAgreement : FarPre.RightCrossingAgreement T := by
  dsimp only [FarPre.RightCrossingAgreement]
  intro Y w X₁ a L L' M u R Suf hτ hn D H H' hu hu' hreg hsuf _ hno hfar _
  exact transfer_inverse T hτ hn D H H' hu hu' hreg hsuf hno hfar

end BurnsideOdd.RightX
