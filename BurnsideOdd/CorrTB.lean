import BurnsideOdd.CorrT
import BurnsideOdd.CertJ

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.dupNamespace false

namespace BurnsideOdd

namespace CorrT

variable {α : Type*} {C : RankCtx α}

open TC CertM

theorem lt_of_getElem?_pairwise {σ : List ℕ} (hs : σ.Pairwise (· < ·)) {i j a b : ℕ}
    (hij : i < j) (ha : σ[i]? = some a) (hb : σ[j]? = some b) : a < b := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  exact List.pairwise_iff_getElem.mp hs i j hi hj hij

def TPos (C : RankCtx α) (θ : ℕ) (X : List α) (σ : List ℕ) (j : ℕ) (E : ℕ ≃ ℕ)
    (L : ℕ → Prop) : Prop :=
  ∀ i c, σ[i]? = some c → i < j → L c →
    ∃ (P x k y S b a vv Pg g Sg : List α),
      ((TState.ofWord C θ X).run C (σ.take i)).Occ C c P x k y S b ∧
      a ∈ C.Root ∧ C.IsCompl a (x ++ k ++ y) vv ∧
      θ * a.length ≤ (x ++ k ++ y).length ∧
      (x ++ k ++ y).length + (θ + 2 * C.S) * a.length ≤ C.n * a.length ∧
      C.HatOcc P (x ++ k ++ y) S Pg g Sg ∧
      C.LongOcc θ ((TState.ofWord C θ X).run C (σ.take (i + 1))).word Pg g Sg ∧
      E c = Pg.length

def CorrT (C : RankCtx α) (θ : ℕ) (X : List α) (σ : List ℕ) (j : ℕ) (W : List α) (E : ℕ ≃ ℕ)
    (L : ℕ → Prop) : Prop :=
  Corr C θ X (σ.take j) W E L ∧ TPos C θ X σ j E L

theorem corrT_zero (hC : C.Axioms) {θ : ℕ} {X : List α} (HX : C.WordHyp θ X) (σ : List ℕ) :
    CorrT C θ X σ 0 ((TState.ofWord C θ X).run C (σ.take 0)).word (Equiv.refl ℕ)
      (Live C θ X σ 0) :=
  ⟨corr_zero hC HX σ, fun _ _ _ hi => absurd hi (Nat.not_lt_zero _)⟩

theorem corrT_succ (hC : C.Axioms) {θ : ℕ} {X : List α} {σ : List ℕ}
    (hθ : θ ≤ 3 * C.S + 3 * C.τ + 5) (hn : 2 * θ + 2 * C.S ≤ C.n)
    (HX : C.WordHyp θ X) (hσ : σ.Nodup) (hσs : σ.Pairwise (· < ·))
    (hσX : ∀ c ∈ σ, c ∈ (TState.ofWord C θ X).labels)
    {j : ℕ} (HA : C.WordHyp θ ((TState.ofWord C θ X).run C (σ.take j)).word)
    (HB : C.WordHyp θ ((TState.ofWord C θ X).run C (σ.take (j + 1))).word)
    {c : ℕ} (hc : σ[j]? = some c) (hlc : Live C θ X σ j c) {E : ℕ ≃ ℕ}
    (HT : CorrT C θ X σ j ((TState.ofWord C θ X).run C (σ.take j)).word E (Live C θ X σ j)) :
    ∃ E' : ℕ ≃ ℕ, CorrT C θ X σ (j + 1)
      ((TState.ofWord C θ X).run C (σ.take (j + 1))).word E' (Live C θ X σ (j + 1)) := by
  classical
  have H := HT.1
  have K : Std C := ⟨hC, HX.S_pos, HX.S_le, HX.τ_le⟩
  have htake : σ.take (j + 1) = σ.take j ++ [c] := by
    rw [List.take_add_one, hc]
    rfl
  have hnd1 : (σ.take j ++ [c]).Nodup := by
    rw [← htake]
    exact hσ.sublist (List.take_sublist _ _)
  have hcγ0 : c ∉ σ.take j := not_mem_of_nodup_append_single hnd1
  have hγ0nd : (σ.take j).Nodup := hσ.sublist (List.take_sublist _ _)
  have hs : (TState.ofWord C θ X).InvG C := TState.ofWord_invG hC HX
  have hsj : ((TState.ofWord C θ X).run C (σ.take j)).InvG C :=
    TState.invG_run hC HX.S_pos HX.S_le HX.τ_le (σ.take j) _ hs
  have hcX : c ∈ (TState.ofWord C θ X).labels := hσX c (List.mem_of_getElem? hc)
  have hcs : c ∈ ((TState.ofWord C θ X).run C (σ.take j)).labels :=
    TState.mem_labels_run C (σ.take j) _ hcγ0 hcX
  obtain ⟨P, x, k, y, S, b, ho⟩ := TState.occ_exists hsj hcs
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ ho
  have hsj' := hsj
  obtain ⟨-, yp, cl, hi⟩ := hsj'
  obtain ⟨a, ha, v, hv⟩ := ofWord_occAux_compl hC _ _ _ _ _ hi ho
  have hal : a.length = b.length := hC.root_length_eq hb ha (RankCtx.fracPower_core hfb)
    (RankCtx.fracPower_core (RankCtx.IsCompl.fracPower hv)) hkb
  have hw := TState.step_word_of_occ hC HX.S_pos HX.S_le HX.τ_le _ hsj ho ha hv
  have hA := TState.occ_word ho
  have hla : (C.τ + 1) * a.length ≤ (x ++ k ++ y).length := by
    rw [hal]
    simp only [List.length_append]
    omega
  have hrun1 : (TState.ofWord C θ X).run C (σ.take (j + 1)) =
      ((TState.ofWord C θ X).run C (σ.take j)).step C c := by
    rw [htake, TState.run_append_singleton]
  rw [hrun1] at HB ⊢
  obtain ⟨e, Down, Up, TCr, hpos, hlongw, hsemiw, Pg, g, Sg, hhat, hLg, heu⟩ :=
    turnCorr_atT hC HA HB hθ hn hA hM ha hv hla hw
  have hEc : E c = P.length := H.pos c hlc hcγ0 P x k y S b ho
  have hmapmem : ∀ d ∈ (TState.ofWord C θ ((TState.ofWord C θ X).run C (σ.take j)).word).labels,
      d ∉ Down → e d ∈ (TState.ofWord C θ
        (((TState.ofWord C θ X).run C (σ.take j)).step C c).word).labels := by
    intro d hd hdD
    have h1 : e d ∈ ((TState.ofWord C θ ((TState.ofWord C θ X).run C (σ.take j)).word).labels.filter
        (fun x => decide (x ∉ Down))).map e :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hd, by simpa using hdD⟩)
    rw [TCr.labels] at h1
    exact (List.mem_filter.mp h1).1
  have hside1 : ∀ x', Live C θ X σ j x' → ∀ (z : List α) (bb : ℕ),
      ((TState.ofWord C θ X).Side C (σ.take (j + 1)) x' z bb ↔
        (TState.ofWord C θ ((TState.ofWord C θ X).run C (σ.take j)).word).Side C [P.length]
          (E x') z bb) := by
    intro x' hx' z bb
    rw [htake, ← TState.side_perm hC HX.S_pos HX.S_le HX.τ_le hs (sdiff_single_perm hγ0nd hcγ0)
      (sdiff_nodup hγ0nd (List.nodup_singleton c))]
    rw [H.side [c] (List.nodup_singleton c) (by simpa using hlc) x' hx' z bb]
    simp [hEc]
  have hL : ∀ x', Live C θ X σ (j + 1) x' ↔ Live C θ X σ j x' ∧ E x' ∉ Down := by
    intro x'
    rw [live_succ]
    constructor
    · rintro ⟨hx', hlong⟩
      refine ⟨hx', fun hD => ?_⟩
      obtain ⟨-, z, bb, hz, hsm⟩ := TCr.down_small (E x') hD
      have := hlong z bb ((hside1 x' hx' z bb).mpr hz)
      omega
    · rintro ⟨hx', hD⟩
      refine ⟨hx', fun z bb hz => ?_⟩
      have h1 := (hside1 x' hx' z bb).mp hz
      have h2 : (TState.ofWord C θ ((TState.ofWord C θ X).run C (σ.take j)).word).Side C
          (toggle P.length []) (E x') z bb := by
        simpa [toggle] using h1
      have h3 := (TCr.side [] List.nodup_nil (by simp) (E x') (H.mem x' hx').2 hD z bb).mp h2
      exact side_nil_long hC HB h3
  refine ⟨E.trans e, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  ·
    intro x' hx'
    obtain ⟨hx'', hD⟩ := (hL x').mp hx'
    exact ⟨(H.mem x' hx'').1, hmapmem _ (H.mem x' hx'').2 hD⟩
  ·
    intro x' y' hx' hy' hxy
    obtain ⟨hx'', hDx⟩ := (hL x').mp hx'
    obtain ⟨hy'', hDy⟩ := (hL y').mp hy'
    have h1 := H.mono x' y' hx'' hy'' hxy
    show e (E x') < e (E y')
    exact mono_of_filter_map (TState.ofWord_sorted hC HA) (TState.ofWord_sorted hC HB) TCr.labels
      (List.mem_filter.mpr ⟨(H.mem x' hx'').2, by simpa using hDx⟩)
      (List.mem_filter.mpr ⟨(H.mem y' hy'').2, by simpa using hDy⟩) h1
  ·
    intro γ hγ hγL a' haL z bb
    have hγL' : ∀ x' ∈ γ, Live C θ X σ j x' ∧ E x' ∉ Down := fun x' hx' => (hL x').mp (hγL x' hx')
    have haL' := (hL a').mp haL
    have p1 : (CertM.sdiff (σ.take (j + 1)) γ).Perm (CertM.sdiff (σ.take j) (toggle c γ)) := by
      rw [htake]
      exact sdiff_step_perm hγ0nd hγ hcγ0
    rw [TState.side_perm hC HX.S_pos HX.S_le HX.τ_le hs p1
      (sdiff_nodup (hσ.sublist (List.take_sublist _ _)) hγ)]
    have hT : ∀ x' ∈ toggle c γ, Live C θ X σ j x' := by
      intro x' hx'
      by_cases hxc : x' = c
      · rw [hxc]
        exact hlc
      · exact (hγL' x' ((mem_toggle_of_ne hxc).mp hx')).1
    rw [H.side (toggle c γ) (toggle_nodup hγ) hT a' haL'.1 z bb, map_toggle, hEc]
    have hγE : ∀ x' ∈ γ.map E,
        x' ∈ (TState.ofWord C θ ((TState.ofWord C θ X).run C (σ.take j)).word).labels ∧
          x' ∉ Down := by
      intro x' hx'
      obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx'
      exact ⟨(H.mem x0 (hγL' x0 hx0).1).2, (hγL' x0 hx0).2⟩
    rw [TCr.side (γ.map E) (hγ.map E.injective) hγE (E a') (H.mem a' haL'.1).2 haL'.2 z bb,
      List.map_map]
    rfl
  ·
    intro γ hγ hγL
    have hγL' : ∀ x' ∈ γ, Live C θ X σ j x' ∧ E x' ∉ Down := fun x' hx' => (hL x').mp (hγL x' hx')
    have p1 : (CertM.sdiff (σ.take (j + 1)) γ).Perm (CertM.sdiff (σ.take j) (toggle c γ)) := by
      rw [htake]
      exact sdiff_step_perm hγ0nd hγ hcγ0
    rw [TState.run_perm_of_invG hC HX.S_pos HX.S_le HX.τ_le p1
      (sdiff_nodup (hσ.sublist (List.take_sublist _ _)) hγ) _ hs]
    have hT : ∀ x' ∈ toggle c γ, Live C θ X σ j x' := by
      intro x' hx'
      by_cases hxc : x' = c
      · rw [hxc]
        exact hlc
      · exact (hγL' x' ((mem_toggle_of_ne hxc).mp hx')).1
    rw [H.word (toggle c γ) (toggle_nodup hγ) hT, map_toggle, hEc]
    have hγE : ∀ x' ∈ γ.map E,
        x' ∈ (TState.ofWord C θ ((TState.ofWord C θ X).run C (σ.take j)).word).labels ∧
          x' ∉ Down := by
      intro x' hx'
      obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx'
      exact ⟨(H.mem x0 (hγL' x0 hx0).1).2, (hγL' x0 hx0).2⟩
    rw [TCr.word (γ.map E) (hγ.map E.injective) hγE, List.map_map]
    rfl
  ·
    intro a' haL haγ P₁ x₁ k₁ y₁ S₁ b₁ ho₁
    have haL' := (hL a').mp haL
    have hac : a' ≠ c := fun h => haγ (by rw [htake, h]; simp)
    have haγ0 : a' ∉ σ.take j := fun h => haγ (by rw [htake]; exact List.mem_append_left _ h)
    rw [hrun1] at ho₁
    have HAt : (TState.ofWord C θ ((TState.ofWord C θ X).run C (σ.take j)).word).InvG C :=
      TState.ofWord_invG hC HA
    have hsim : Sim C ((TState.ofWord C θ X).run C (σ.take j))
        (TState.ofWord C θ ((TState.ofWord C θ X).run C (σ.take j)).word)
        (fun x' => Live C θ X σ j x' ∧ x' ∉ σ.take j) E := by
      refine ⟨(TState.ofWord_word C θ _).symm, fun x' hx' =>
        ⟨TState.mem_labels_run C (σ.take j) _ hx'.2 hx'.1.1, (H.mem x' hx'.1).2⟩, ?_⟩
      intro x' hx' P' xa ka ya S' c' ho'
      have hEx := H.pos x' hx'.1 hx'.2 P' xa ka ya S' c' ho'
      obtain ⟨P2, x2, k2, y2, S2, c2, ho2⟩ := TState.occ_exists HAt (H.mem x' hx'.1).2
      obtain ⟨hl2, -⟩ := TState.ofWord_occ hC HA ho2
      have hw1 := TState.occ_word ho'
      have hw2 := TState.occ_word ho2
      rw [TState.ofWord_word] at hw2
      obtain ⟨e1, e2, e3⟩ := RankCtx.maxOcc_eq_of_start hw1 hw2 (occAux_data _ _ _ ho').1
        (occAux_data _ _ _ ho2).1 (by omega)
      rw [← e1, ← e3] at ho2
      exact ⟨x2, k2, y2, c2, ho2, e2⟩
    have hstop : ((TState.ofWord C θ X).run C (σ.take j)).labels.Nodup :=
      TState.labels_run_nodup C (σ.take j) _ (TState.ofWord_nodup hC HX)
    have hS2 := sim_step K hsj hstop HAt (TState.ofWord_nodup hC HA) hsim (a₀ := c) ⟨hlc, hcγ0⟩
    obtain ⟨x₂, k₂, y₂, c₂, ho₂, -⟩ := hS2.occ a' ⟨⟨haL'.1, haγ0⟩, hac⟩ P₁ x₁ k₁ y₁ S₁ b₁ ho₁
    rw [hEc] at ho₂
    have hEa : E a' ≠ P.length := by
      rw [← hEc]
      exact fun h => hac (E.injective h)
    show e (E a') = P₁.length
    rw [hpos (E a') (H.mem a' haL'.1).2 haL'.2 hEa]
    exact startOf_eq hC ho₂
  ·
    intro i c' hci hi hlc'
    obtain ⟨hlc'j, hc'D⟩ := (hL c').mp hlc'
    have HAt : (TState.ofWord C θ ((TState.ofWord C θ X).run C (σ.take j)).word).InvG C :=
      TState.ofWord_invG hC HA
    rcases Nat.lt_or_ge i j with hij | hij
    · obtain ⟨P0, x0, k0, y0, S0, b0, a0, vv0, Pg0, g0, Sg0, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        HT.2 i c' hci hij hlc'j
      refine ⟨P0, x0, k0, y0, S0, b0, a0, vv0, Pg0, g0, Sg0, h1, h2, h3, h4, h5, h6, h7, ?_⟩
      show e (E c') = Pg0.length
      rw [← h8]
      have hc'c : c' < c := lt_of_getElem?_pairwise hσs hij hci hc
      have hlt : E c' < P.length := hEc ▸ H.mono c' c hlc'j hlc hc'c
      have hne : E c' ≠ P.length := by omega
      rw [hpos (E c') (H.mem c' hlc'j).2 hc'D hne]
      obtain ⟨Pq, xq, kq, yq, Sq, cq, hoq⟩ := TState.occ_exists HAt (H.mem c' hlc'j).2
      obtain ⟨hPq, -⟩ := TState.ofWord_occ hC HA hoq
      have hPmem : P.length ∈
          (TState.ofWord C θ ((TState.ofWord C θ X).run C (σ.take j)).word).labels := by
        rw [← hEc]; exact (H.mem c hlc).2
      have hbef := before_of_lt _ (TState.ofWord_sorted hC HA) (H.mem c' hlc'j).2 hPmem hlt
      obtain ⟨yq', Sq', cq', hoq', -⟩ :=
        occ_step_keep_left K HAt (TState.ofWord_nodup hC HA) hbef hoq
      rw [startOf_eq hC hoq', hPq]
    · have hij' : i = j := by omega
      subst hij'
      have hcc : c' = c := by rw [hc] at hci; exact (Option.some.inj hci).symm
      subst hcc
      refine ⟨P, x, k, y, S, b, a, v, Pg, g, Sg, ho, ha, hv, hlongw, hsemiw, hhat, ?_, ?_⟩
      · rw [hrun1]; exact hLg
      · show e (E c') = Pg.length
        rw [hEc]; exact heu

theorem corrT_iter (hC : C.Axioms) {θ : ℕ} {X : List α} {σ : List ℕ}
    (hθ : θ ≤ 3 * C.S + 3 * C.τ + 5) (hn : 2 * θ + 2 * C.S ≤ C.n)
    (HX : C.WordHyp θ X) (hσ : σ.Nodup) (hσs : σ.Pairwise (· < ·))
    (hσX : ∀ c ∈ σ, c ∈ (TState.ofWord C θ X).labels)
    (HW : ∀ j ≤ σ.length, C.WordHyp θ ((TState.ofWord C θ X).run C (σ.take j)).word)
    (hlive : ∀ j c, σ[j]? = some c → Live C θ X σ j c) :
    ∀ j ≤ σ.length, ∃ E : ℕ ≃ ℕ, CorrT C θ X σ j
      ((TState.ofWord C θ X).run C (σ.take j)).word E (Live C θ X σ j) := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨Equiv.refl ℕ, corrT_zero hC HX σ⟩
  | succ j ih =>
    intro hj
    obtain ⟨E, H⟩ := ih (by omega)
    obtain ⟨c, hc⟩ : ∃ c, σ[j]? = some c := ⟨σ[j], List.getElem?_eq_getElem (by omega)⟩
    exact corrT_succ hC hθ hn HX hσ hσs hσX (HW j (by omega)) (HW (j + 1) hj) hc (hlive j c hc) H

theorem certD_T (hC : C.Axioms) {θ : ℕ} {lam m : ℕ → ℕ} {tie : ℕ → Bool} {X : List α}
    (hθ : θ ≤ 3 * C.S + 3 * C.τ + 5)
    (hlo : ∀ p, 2 * θ + 4 * (C.S + C.τ + 1) ≤ lam (m p))
    (hhi : ∀ p, lam (m p) + 2 * (2 * C.S) + 4 * (C.S + C.τ + 1) + 2 * θ ≤ 2 * C.n)
    (HR : RunWordHyp C θ lam m tie X) :
    ∃ E : ℕ ≃ ℕ, CorrT C θ X (C.canCfgW θ lam m tie X) (C.canCfgW θ lam m tie X).length
      (C.canR θ lam m tie X) E
      (Live C θ X (C.canCfgW θ lam m tie X) (C.canCfgW θ lam m tie X).length) := by
  have hn : 2 * θ + 2 * C.S ≤ C.n := by
    have h1 := hlo 0
    have h2 := hhi 0
    omega
  have HX : C.WordHyp θ X := HR.self
  have hY := HX.sysAx hC
  have hcfg := SideSys.canCfg_cfg hY lam m tie
  obtain ⟨E, H⟩ := corrT_iter hC hθ hn HX hcfg.1 (S71c.canCfgW_sorted hC HX lam m tie) hcfg.2 HR
    (fun j c hc => live_canCfg hC HX hlo hhi hc) _ le_rfl
  rw [List.take_length] at H
  exact ⟨E, H⟩

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem certD_T_tower (hτ : 4 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ))) :
    ∃ E : ℕ ≃ ℕ, CorrT (RankR.ctxR T) (5 * τ + 3) X (GapMid.turnedX T X)
      (GapMid.turnedX T X).length (RankR.canRw T (RankR.tieCR T) X) E (LiveT T X) := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) hn (RankR.tieCR T) hX
  obtain ⟨-, hlo, hhi⟩ := RankR.thr_ok (n := n) (τ := τ) hτ (by omega)
  exact certD_T hC (by rw [RankR.ctxR_S, RankR.ctxR_τ]; omega)
    (by rw [RankR.ctxR_S, RankR.ctxR_τ]; exact hlo)
    (by rw [RankR.ctxR_S, RankR.ctxR_τ, RankR.ctxR_n]; exact hhi) HR

end Tower

end CorrT

end BurnsideOdd
