import BurnsideOdd.TieBreak3

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace BurnsideOdd

section PosOnlyDef

variable {α : Type*}

def RankCtx.PosOnly (C : RankCtx α) (θ : ℕ) (A B : List α) (u : ℕ) (e : ℕ ≃ ℕ)
    (Down : List ℕ) : Prop :=
  ∀ a ∈ (TState.ofWord C θ A).labels, a ∉ Down →
    (a = u → ∃ P w S Pg g Sg : List α, C.LongOcc θ A P w S ∧ P.length = a ∧
      C.HatOcc P w S Pg g Sg ∧ B = Pg ++ g ++ Sg ∧ Pg.length = e a) ∧
    (a < u → ∃ (P w S w₂ S₂ y z z₂ b : List α), C.LongOcc θ A P w S ∧ P.length = a ∧
      C.LongOcc θ B P w₂ S₂ ∧ P.length = e a ∧ w = y ++ z ∧ w₂ = y ++ z₂ ∧ b ∈ C.Root ∧
      FracPower b w ∧ (C.τ + 1) * b.length ≤ y.length) ∧
    (u < a → ∃ (P w S P₂ w₂ y z z₂ b : List α), C.LongOcc θ A P w S ∧ P.length = a ∧
      C.LongOcc θ B P₂ w₂ S ∧ P₂.length = e a ∧ w = z ++ y ∧ w₂ = z₂ ++ y ∧ b ∈ C.Root ∧
      FracPower b w ∧ (C.τ + 1) * b.length ≤ y.length)

end PosOnlyDef

section Main4

variable {α : Type*} {C : RankCtx α}

open TC

theorem RankCtx.turnCorr_pos (hC : C.Axioms) {θ : ℕ} {A B : List α} (HA : C.WordHyp θ A)
    (HB : C.WordHyp θ B) (hθ : θ ≤ 3 * C.S + 3 * C.τ + 5) (hn : 2 * θ + 2 * C.S ≤ C.n)
    (ht : C.TurnStep A B) :
    ∃ u e Down Up, C.TurnCorr θ A B u e Down Up ∧ C.PosOnly θ A B u e Down := by
  classical
  have K : Std C := ⟨hC, HA.S_pos, HA.S_le, HA.τ_le⟩
  obtain ⟨P, w, S, a, v, hAw, hM, ha, hv, hla, hBv⟩ := ht
  have hθ0 := HA.θ_low
  have hal := (hC.root_primitive a ha).length_pos
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, -, -, -⟩ := lin_S C.S C.τ a.length
  have hτc := tauS_mul K.τS a.length
  have hτ1 := hC.tau_pos ha
  have e21 : (2 * C.S + C.τ + 1) * a.length = 2 * (C.S * a.length) + C.τ * a.length +
      a.length := by ring
  have hfa := RankCtx.IsCompl.fracPower hv
  have hA' : P ++ w ++ S ∈ C.Can := by rw [← hAw]; exact HA.can
  have hlong : θ * a.length ≤ w.length := by
    by_contra hcon
    have hnθ : (2 * θ + 2 * C.S) * a.length ≤ C.n * a.length := Nat.mul_le_mul_right _ hn
    have e1 : (2 * θ + 2 * C.S) * a.length = 2 * (θ * a.length) + 2 * (C.S * a.length) := by
      ring
    have hθτ : (C.τ + 2) * a.length ≤ θ * a.length := Nat.mul_le_mul_right _ (by omega)
    have e2 : (C.τ + 2) * a.length = C.τ * a.length + 2 * a.length := by ring
    have hθa : (C.S + 1) * a.length ≤ θ * a.length := Nat.mul_le_mul_right _ (by omega)
    have e3 : (C.S + 1) * a.length = C.S * a.length + a.length := by ring
    obtain ⟨Pg, g, Sg, hh⟩ := hC.hatOcc_exists hA' hM ha hfa hla (by omega)
    obtain ⟨hgl, -⟩ := hC.hatOcc_length hA' hM ha hfa hla (by omega) hh
    obtain ⟨X, Kk, Y, d, hgXY, hd, hfd, hKd, hMg⟩ := hatOcc_core hC ha hfa hla (by omega) hh
    obtain ⟨cg, hcg, hfcg⟩ := hMg.1
    have hcgl := hatOcc_root_len hC ha hfa hla (by omega) hh hcg hfcg
    have hBg : B = Pg ++ g ++ Sg := by rw [hBv]; exact hatOcc_word_eq hC ha hv hla hh
    have hθg : θ * cg.length ≤ g.length := by rw [hcgl]; omega
    have hgb := HB.semi Pg g Sg cg hBg hMg hcg hfcg hθg
    have hgbθ := budget_le (C.semiDepth_ge_θ hθ) hgb
    replace hgb := budget_le (C.semiDepth_ge θ) hgb
    have := (by ring : (4 * C.S + 3 * C.τ + 4) * a.length =
        4 * (C.S * a.length) + 3 * (C.τ * a.length) + 4 * a.length)
    have := (by ring : (θ + 2 * C.S) * a.length = θ * a.length + 2 * (C.S * a.length))
    rw [hcgl] at hgb hgbθ
    have hθ5 : θ * a.length ≤ (3 * C.S + 3 * C.τ + 5) * a.length := Nat.mul_le_mul_right _ hθ
    have e4 : (3 * C.S + 3 * C.τ + 5) * a.length =
        3 * (C.S * a.length) + 3 * (C.τ * a.length) + 5 * a.length := by ring
    omega
  have hsemiA := HA.semi P w S a hAw hM ha hfa hlong
  have hsemiAθ := budget_le (C.semiDepth_ge_θ hθ) hsemiA
  replace hsemiA := budget_le (C.semiDepth_ge θ) hsemiA
  have := (by ring : (4 * C.S + 3 * C.τ + 4) * a.length =
      4 * (C.S * a.length) + 3 * (C.τ * a.length) + 4 * a.length)
  obtain ⟨Pg, g, Sg, hh, hlongB, Hf⟩ := half_of_turn K HA HB hθ hAw hM ha hv hlong hBv
  obtain ⟨hBg, hMg, cg, hcg, hfcg, hθg⟩ := hlongB
  have hgb := HB.semi Pg g Sg cg hBg hMg hcg hfcg hθg
  have hgbθ := budget_le (C.semiDepth_ge_θ hθ) hgb
  replace hgb := budget_le (C.semiDepth_ge θ) hgb
  have := (by ring : (4 * C.S + 3 * C.τ + 4) * a.length =
      4 * (C.S * a.length) + 3 * (C.τ * a.length) + 4 * a.length)
  have := (by ring : (θ + 2 * C.S) * a.length = θ * a.length + 2 * (C.S * a.length))
  have hcgl := hatOcc_root_len hC ha hfa hla (by omega) hh hcg hfcg
  rw [hcgl] at hgb hgbθ
  obtain ⟨c', hc', hc'l, ŵ, hŵ⟩ := hC.exists_compl hcg hfcg (by rw [hcgl]; omega)
  have hAinv : A = C.can (Pg ++ ŵ ++ Sg) := by
    rw [hatOcc_inverse hC hA' ha hfa hla (by omega) hh hc' hŵ, hAw]
  have hlongg : θ * c'.length ≤ g.length := by rw [hc'l]; exact hθg
  obtain ⟨Pr, gr, Sr, hhr, -, Hr⟩ := half_of_turn K HB HA hθ hBg hMg hc' hŵ hlongg hAinv
  have e32 : (3 * C.S + C.τ + 2) * a.length = 3 * (C.S * a.length) + C.τ * a.length +
      2 * a.length := by ring
  have hθ2 : (2 * C.S + 3 * C.τ + 3) * a.length ≤ θ * a.length := Nat.mul_le_mul_right _ hθ0
  have e233 : (2 * C.S + 3 * C.τ + 3) * a.length =
      2 * (C.S * a.length) + 3 * (C.τ * a.length) + 3 * a.length := by ring
  obtain ⟨hPr, -, -⟩ := double_hat K hA' hM ha hfa (by omega) (by omega) (by omega) hh hhr
  rw [hPr] at Hr
  set s := TState.ofWord C θ A with hsdef
  set t := TState.ofWord C θ B with htdef
  set u := P.length with hudef
  set gl := Pg.length with hgldef
  set Df := Dom C θ A u with hDfdef
  set ff := emap C θ A u with hffdef
  set Dr := Dom C θ B gl with hDrdef
  set fr := emap C θ B gl with hfrdef
  have hws : s.word = A := TState.ofWord_word C θ A
  have hwt : t.word = B := TState.ofWord_word C θ B
  have sortA : s.labels.Pairwise (· < ·) := TState.ofWord_sorted hC HA
  have sortB : t.labels.Pairwise (· < ·) := TState.ofWord_sorted hC HB
  have hθτ : C.τ + 1 ≤ θ := by omega
  have K1 : ∀ x, Df x → Dr (ff x) ∧ fr (ff x) = x := by
    intro x hD
    obtain ⟨-, hxt⟩ := Hf.sim1.mem x hD
    obtain ⟨Pa, xa, ka, ya, Sa, ca, hoa⟩ := TState.occ_exists Hf.hs hD.1
    obtain ⟨x', k', y', c', ho', hw'⟩ := Hf.sim2.occ x hD Pa xa ka ya Sa ca hoa
    obtain ⟨hPa, hlA⟩ := TState.ofWord_occ hC HA hoa
    refine ⟨⟨hxt, Hf.hDg x hD, ?_⟩, ?_⟩
    · rw [longIn_iff K hθτ (Hf.sim2.word.symm.trans hws) ho', ← hw']
      exact hlA
    · show startOf C (t.step C gl) (ff x) = x
      rw [startOf_eq hC ho', hPa]
  have K2 : ∀ d, Dr d → Df (fr d) ∧ ff (fr d) = d := by
    intro d hD
    obtain ⟨-, hds⟩ := Hr.sim1.mem d hD
    obtain ⟨Pa, xa, ka, ya, Sa, ca, hoa⟩ := TState.occ_exists Hr.hs hD.1
    obtain ⟨x', k', y', c', ho', hw'⟩ := Hr.sim2.occ d hD Pa xa ka ya Sa ca hoa
    obtain ⟨hPa, hlB⟩ := TState.ofWord_occ hC HB hoa
    refine ⟨⟨hds, Hr.hDg d hD, ?_⟩, ?_⟩
    · rw [longIn_iff K hθτ (Hr.sim2.word.symm.trans hwt) ho', ← hw']
      exact hlB
    · show startOf C (s.step C u) (fr d) = d
      rw [startOf_eq hC ho', hPa]
  let φ : ℕ → ℕ := fun x => if x = u then gl else ff x
  have φinj : ∀ x y, (x = u ∨ Df x) → (y = u ∨ Df y) → φ x = φ y → x = y := by
    intro x y hx hy hxy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exfalso
      have h1 : φ y = ff y := ite_eq_right hy.2.1
      have h2 : φ u = gl := ite_eq_left rfl
      exact Hf.hDg y hy (by rw [← h1, ← h2, hxy])
    · exfalso
      have h1 : φ x = ff x := ite_eq_right hx.2.1
      have h2 : φ u = gl := ite_eq_left rfl
      exact Hf.hDg x hx (by rw [← h1, ← h2, hxy])
    · have h1 : φ x = ff x := ite_eq_right hx.2.1
      have h2 : φ y = ff y := ite_eq_right hy.2.1
      rw [h1, h2] at hxy
      rw [← (K1 x hx).2, ← (K1 y hy).2, hxy]
  let Dset : Set ℕ := {x | x = u ∨ Df x}
  have hfin : Dset.Finite := (List.finite_toSet s.labels).subset (by
    intro x hx
    rcases hx with e | e
    · rw [e]
      exact Hf.hu
    · exact e.1)
  let F : Dset ↪ ℕ := ⟨fun x => φ x.1, fun x y hxy => Subtype.ext (φinj _ _ x.2 y.2 hxy)⟩
  have hlt : Cardinal.mk Dset < Cardinal.mk ℕ := by
    rw [Cardinal.mk_nat]
    exact Cardinal.lt_aleph0_iff_set_finite.mpr hfin
  obtain ⟨e, he⟩ := Cardinal.extend_function_of_lt F hlt ⟨Equiv.refl ℕ⟩
  have heu : e u = gl := by
    have h1 := he ⟨u, Or.inl rfl⟩
    change e u = (if u = u then gl else ff u) at h1
    rw [ite_eq_left rfl] at h1
    exact h1
  have hef : ∀ x, Df x → e x = ff x := by
    intro x hx
    have h1 := he ⟨x, Or.inr hx⟩
    change e x = (if x = u then gl else ff x) at h1
    rw [ite_eq_right hx.2.1] at h1
    exact h1
  set s' := s.step C u with hs'def
  set t' := t.step C gl with ht'def
  have hs' : s'.InvG C := TState.invG_step K.ax K.S1 K.Sle K.τS u s Hf.hs
  have hnd' : s'.labels.Nodup := labels_nodup_step C Hf.hnd u
  let Down := s.labels.filter (fun x => decide (x ≠ u ∧ ¬ LongIn C θ s' x))
  let Up := t.labels.filter (fun d => decide (d ≠ gl ∧ ¬ LongIn C θ t' d))
  have memDown : ∀ x, x ∈ Down ↔ x ∈ s.labels ∧ x ≠ u ∧ ¬ LongIn C θ s' x := by
    intro x
    simp only [Down, List.mem_filter, decide_eq_true_eq]
  have memUp : ∀ d, d ∈ Up ↔ d ∈ t.labels ∧ d ≠ gl ∧ ¬ LongIn C θ t' d := by
    intro d
    simp only [Up, List.mem_filter, decide_eq_true_eq]
  have notDown : ∀ x, x ∈ s.labels → (x ∉ Down ↔ x = u ∨ Df x) := by
    intro x hx
    rw [memDown]
    constructor
    · intro h
      by_cases hxu : x = u
      · exact Or.inl hxu
      · exact Or.inr ⟨hx, hxu, by by_contra hl; exact h ⟨hx, hxu, hl⟩⟩
    · rintro (h | h) ⟨-, h2, h3⟩
      · exact h2 h
      · exact h3 h.2.2
  have notUp : ∀ d, d ∈ t.labels → (d ∉ Up ↔ d = gl ∨ Dr d) := by
    intro d hd
    rw [memUp]
    constructor
    · intro h
      by_cases hdg : d = gl
      · exact Or.inl hdg
      · exact Or.inr ⟨hd, hdg, by by_contra hl; exact h ⟨hd, hdg, hl⟩⟩
    · rintro (h | h) ⟨-, h2, h3⟩
      · exact h2 h
      · exact h3 h.2.2
  have hgt : gl ∈ t.labels := Hf.hg
  have hndA := Hf.hnd
  have ht' : t'.InvG C := TState.invG_step K.ax K.S1 K.Sle K.τS gl t Hf.ht
  have cfgs : ∀ γ : List ℕ, γ.Nodup → (∀ x ∈ γ, x ∈ s.labels ∧ x ∉ Down) →
      (∀ x ∈ γ, x = u ∨ Df x) := fun γ _ hγ x hx => (notDown x (hγ x hx).1).mp (hγ x hx).2
  refine ⟨u, e, Down, Up, ⟨Hf.hu, fun h => ((memDown u).mp h).2.1 rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  ·
    apply sorted_ext
    · rw [List.pairwise_map]
      refine (sortA.filter _).imp_of_mem ?_
      intro x y hx hy hxy
      rw [List.mem_filter, decide_eq_true_eq] at hx hy
      have hbef : Before x y s.labels := before_of_lt _ sortA hx.1 hy.1 hxy
      rcases (notDown x hx.1).mp hx.2 with hxu | hDx <;>
        rcases (notDown y hy.1).mp hy.2 with hyu | hDy
      · omega
      · rw [hxu] at hbef ⊢
        rw [heu, hef y hDy]
        exact lt_of_before _ sortB ((Hf.ord y hDy).mp hbef)
      · rw [hyu] at hbef ⊢
        rw [heu, hef x hDx]
        rcases TC.before_total _ (Hf.sim1.mem x hDx).2 hgt (Hf.hDg x hDx) with e2 | e2
        · exact lt_of_before _ sortB e2
        · exact absurd ((Hf.ord x hDx).mpr e2) (fun h => before_asymm _ hndA h hbef)
      · rw [hef x hDx, hef y hDy]
        have hxs' : x ∈ s'.labels := TState.mem_labels_step C hDx.1 hDx.2.1
        have hys' : y ∈ s'.labels := TState.mem_labels_step C hDy.1 hDy.2.1
        obtain ⟨Px, xx, kx, yx, Sx, cx, hox⟩ := TState.occ_exists hs' hxs'
        obtain ⟨Py, xy, ky, yy, Sy, cy, hoy⟩ := TState.occ_exists hs' hys'
        have hb' : Before x y s'.labels := by
          rw [hs'def, TState.labels_step, TC.before_erase (Ne.symm hDx.2.1) (Ne.symm hDy.2.1) s.labels]
          exact hbef
        have h1 := occ_start_lt K hs' hnd' hb' hox hoy
        rw [show ff x = Px.length from startOf_eq hC hox,
          show ff y = Py.length from startOf_eq hC hoy]
        exact h1
    · exact sortB.filter _
    · intro y
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
        rcases (notDown x hx1).mp hx2 with hxu | hDx
        · rw [hxu, heu]
          exact ⟨hgt, (notUp gl hgt).mpr (Or.inl rfl)⟩
        · rw [hef x hDx]
          have h1 := (K1 x hDx).1
          exact ⟨h1.1, (notUp _ h1.1).mpr (Or.inr h1)⟩
      · rintro ⟨hyt, hyU⟩
        rcases (notUp y hyt).mp hyU with hyg | hDy
        · exact ⟨u, ⟨Hf.hu, (notDown u Hf.hu).mpr (Or.inl rfl)⟩, by rw [heu, hyg]⟩
        · obtain ⟨hD', hff⟩ := K2 y hDy
          exact ⟨fr y, ⟨hD'.1, (notDown _ hD'.1).mpr (Or.inr hD')⟩, by rw [hef _ hD', hff]⟩
  ·
    intro γ hγnd hγ a haL haD z b
    have hγD := cfgs γ hγnd hγ
    have haD' : a = u ∨ Df a := (notDown a haL).mp haD
    have hγend : (γ.map e).Nodup := hγnd.map e.injective
    by_cases huγ : u ∈ γ
    · have htog : toggle u γ = γ.erase u := by simp [toggle, huγ]
      have hγ'nd : (γ.erase u).Nodup := hγnd.erase u
      have hγ'D : ∀ x ∈ γ.erase u, Df x := by
        intro x hx
        rcases hγD x (List.mem_of_mem_erase hx) with h | h
        · exact absurd h (hγnd.mem_erase_iff.mp hx).1
        · exact h
      have hmap' : (γ.erase u).map e = (γ.erase u).map ff :=
        List.map_congr_left (fun x hx => hef x (hγ'D x hx))
      rw [htog]
      rcases haD' with hau | hDa
      ·
        rw [hau, heu]
        have hgγ : gl ∈ γ.map e := by rw [← heu]; exact List.mem_map_of_mem huγ
        have hu' : u ∉ γ.erase u := fun h => (hγnd.mem_erase_iff.mp h).1 rfl
        rw [TState.side_of_not_mem hu', TState.side_of_mem hgγ]
        have herase : (γ.map e).erase gl = (γ.erase u).map ff := by
          rw [← heu, ← List.map_erase e.injective, hmap']
        rw [herase]
        have hδD : ∀ d ∈ (γ.erase u).map ff, Dr d := by
          intro d hd
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
          exact (K1 x (hγ'D x hx)).1
        have hδnd : ((γ.erase u).map ff).Nodup := by
          refine List.Nodup.map_on ?_ hγ'nd
          intro x hx y hy hxy
          rw [← (K1 x (hγ'D x hx)).2, ← (K1 y (hγ'D y hy)).2, hxy]
        have Hrr := Half.run K ((γ.erase u).map ff) Dr t s Hr hδnd hδD
        have hback : ((γ.erase u).map ff).map fr = γ.erase u := by
          rw [List.map_map]
          conv_rhs => rw [← List.map_id (γ.erase u)]
          exact List.map_congr_left (fun x hx => (K1 x (hγ'D x hx)).2)
        rw [hback] at Hrr
        exact (Hrr.hat_iff K z b).symm
      · have hau : a ≠ u := hDa.2.1
        by_cases haγ : a ∈ γ
        · have haγ' : a ∈ γ.erase u := (List.mem_erase_of_ne hau).mpr haγ
          have heaγ : e a ∈ γ.map e := List.mem_map_of_mem haγ
          have hm : ((γ.erase u).erase a).map e = ((γ.erase u).erase a).map ff :=
            List.map_congr_left (fun x hx => hef x (hγ'D x (List.mem_of_mem_erase hx)))
          have hperm : ((γ.map e).erase (e a)).Perm
              (((γ.erase u).erase a).map ff ++ [gl]) := by
            rw [← List.map_erase e.injective]
            have huγa : u ∈ γ.erase a := (List.mem_erase_of_ne (Ne.symm hau)).mpr huγ
            have p1 := (perm_erase_append huγa).map e
            rw [List.map_append, List.map_singleton, heu, List.erase_comm, hm] at p1
            exact p1
          have hrunt : t.run C ((γ.map e).erase (e a)) =
              (t.run C (((γ.erase u).erase a).map ff)).step C gl := by
            rw [TState.run_perm_of_invG K.ax K.S1 K.Sle K.τS hperm (hγend.erase _) t Hf.ht,
              TState.run_append_singleton]
          have hna : a ∉ (γ.erase u).erase a := fun h => (hγ'nd.mem_erase_iff.mp h).1 rfl
          have H2 := Half.run K ((γ.erase u).erase a) Df s t Hf (hγ'nd.erase a)
            (fun x hx => hγ'D x (List.mem_of_mem_erase hx))
          have hsame := H2.sim2.occ a ⟨hDa, hna⟩
          rw [← hrunt, ← hef a hDa] at hsame
          exact side_iff_mem K haγ' heaγ H2.hs (H2.sim2.mem a ⟨hDa, hna⟩).1 hsame z b
        · have haγ' : a ∉ γ.erase u := fun h => haγ (List.mem_of_mem_erase h)
          have heaγ : e a ∉ γ.map e := by
            intro h
            obtain ⟨x, hx, hxa⟩ := List.mem_map.mp h
            exact haγ (e.injective hxa ▸ hx)
          have hperm : (γ.map e).Perm ((γ.erase u).map ff ++ [gl]) := by
            have p1 := (perm_erase_append huγ).map e
            rw [List.map_append, List.map_singleton, heu, hmap'] at p1
            exact p1
          have hrunt : t.run C (γ.map e) = (t.run C ((γ.erase u).map ff)).step C gl := by
            rw [TState.run_perm_of_invG K.ax K.S1 K.Sle K.τS hperm hγend t Hf.ht,
              TState.run_append_singleton]
          have H1 := Half.run K (γ.erase u) Df s t Hf hγ'nd hγ'D
          have hsame := H1.sim2.occ a ⟨hDa, haγ'⟩
          rw [← hrunt, ← hef a hDa] at hsame
          exact side_iff_not_mem K haγ' heaγ H1.hs (H1.sim2.mem a ⟨hDa, haγ'⟩).1 hsame z b
    · have htog : toggle u γ = u :: γ := by simp [toggle, huγ]
      have hγD' : ∀ x ∈ γ, Df x := by
        intro x hx
        rcases hγD x hx with h | h
        · exact absurd (h ▸ hx) huγ
        · exact h
      have hmap : γ.map e = γ.map ff := List.map_congr_left (fun x hx => hef x (hγD' x hx))
      rw [htog]
      rcases haD' with hau | hDa
      ·
        rw [hau, heu]
        have hgγ : gl ∉ γ.map e := by
          intro h
          obtain ⟨x, hx, hxg⟩ := List.mem_map.mp h
          rw [hef x (hγD' x hx)] at hxg
          exact Hf.hDg x (hγD' x hx) hxg
        rw [TState.side_of_mem (by simp), TState.side_of_not_mem hgγ, List.erase_cons_head, hmap]
        exact (Half.run K γ Df s t Hf hγnd hγD').hat_iff K z b
      · have hau : a ≠ u := hDa.2.1
        by_cases haγ : a ∈ γ
        · have haσ : a ∈ u :: γ := List.mem_cons_of_mem _ haγ
          have heaγ : e a ∈ γ.map e := List.mem_map_of_mem haγ
          have herase : (u :: γ).erase a = u :: γ.erase a :=
            List.erase_cons_tail (by simpa using (Ne.symm hau))
          have herase' : (γ.map e).erase (e a) = (γ.erase a).map ff := by
            rw [← List.map_erase e.injective]
            exact List.map_congr_left (fun x hx => hef x (hγD' x (List.mem_of_mem_erase hx)))
          have hna : a ∉ γ.erase a := fun h => (hγnd.mem_erase_iff.mp h).1 rfl
          have S2 := sim_run K (γ.erase a) Df s' t hs' hnd' Hf.ht Hf.hndt Hf.sim1 (hγnd.erase a)
            (fun x hx => hγD' x (List.mem_of_mem_erase hx))
          have hsame := S2.occ a ⟨hDa, hna⟩
          rw [← herase', ← hef a hDa] at hsame
          have hsr : s.run C ((u :: γ).erase a) = s'.run C (γ.erase a) := by rw [herase]; rfl
          rw [← hsr] at hsame
          have hinv : (s.run C ((u :: γ).erase a)).InvG C := by
            rw [hsr]
            exact TState.invG_run K.ax K.S1 K.Sle K.τS _ s' hs'
          have hmem : a ∈ (s.run C ((u :: γ).erase a)).labels := by
            rw [hsr]
            exact (S2.mem a ⟨hDa, hna⟩).1
          exact side_iff_mem K haσ heaγ hinv hmem hsame z b
        · have haσ : a ∉ u :: γ := by simp [hau, haγ]
          have heaγ : e a ∉ γ.map e := by
            intro h
            obtain ⟨x, hx, hxa⟩ := List.mem_map.mp h
            exact haγ (e.injective hxa ▸ hx)
          have S1 := sim_run K γ Df s' t hs' hnd' Hf.ht Hf.hndt Hf.sim1 hγnd hγD'
          have hsame := S1.occ a ⟨hDa, haγ⟩
          rw [← hmap, ← hef a hDa] at hsame
          exact side_iff_not_mem (s := s) (σ := u :: γ) K haσ heaγ
            (TState.invG_run K.ax K.S1 K.Sle K.τS γ s' hs') (S1.mem a ⟨hDa, haγ⟩).1 hsame z b
  ·
    intro γ hγnd hγ
    have hγD := cfgs γ hγnd hγ
    have hγend : (γ.map e).Nodup := hγnd.map e.injective
    by_cases huγ : u ∈ γ
    · have htog : toggle u γ = γ.erase u := by simp [toggle, huγ]
      have hγ'nd : (γ.erase u).Nodup := hγnd.erase u
      have hγ'D : ∀ x ∈ γ.erase u, Df x := by
        intro x hx
        rcases hγD x (List.mem_of_mem_erase hx) with h | h
        · exact absurd h (hγnd.mem_erase_iff.mp hx).1
        · exact h
      have hmap' : (γ.erase u).map e = (γ.erase u).map ff :=
        List.map_congr_left (fun x hx => hef x (hγ'D x hx))
      have hperm : (γ.map e).Perm ((γ.erase u).map ff ++ [gl]) := by
        have p1 := (perm_erase_append huγ).map e
        rw [List.map_append, List.map_singleton, heu, hmap'] at p1
        exact p1
      have hrunt : t.run C (γ.map e) = (t.run C ((γ.erase u).map ff)).step C gl := by
        rw [TState.run_perm_of_invG K.ax K.S1 K.Sle K.τS hperm hγend t Hf.ht,
          TState.run_append_singleton]
      rw [htog, hrunt]
      exact (Half.run K (γ.erase u) Df s t Hf hγ'nd hγ'D).sim2.word
    · have htog : toggle u γ = u :: γ := by simp [toggle, huγ]
      have hγD' : ∀ x ∈ γ, Df x := by
        intro x hx
        rcases hγD x hx with h | h
        · exact absurd (h ▸ hx) huγ
        · exact h
      have hmap : γ.map e = γ.map ff := List.map_congr_left (fun x hx => hef x (hγD' x hx))
      rw [htog, hmap]
      exact (sim_run K γ Df s' t hs' hnd' Hf.ht Hf.hndt Hf.sim1 hγnd hγD').word
  ·
    intro d hd
    obtain ⟨hdL, hdu, hdl⟩ := (memDown d).mp hd
    refine ⟨hdL, ?_⟩
    obtain ⟨P₁, x₁, k₁, y₁, S₁, c₁, h₁⟩ := TState.occ_exists hs' (TState.mem_labels_step C hdL hdu)
    refine ⟨x₁ ++ k₁ ++ y₁, c₁.length, ?_, ?_⟩
    · rw [TState.side_of_not_mem (by simpa using hdu)]
      exact ⟨P₁, x₁, k₁, y₁, S₁, c₁, h₁, rfl, rfl⟩
    · by_contra hcon
      exact hdl ⟨P₁, x₁, k₁, y₁, S₁, c₁, h₁, by omega⟩
  ·
    intro d hd
    obtain ⟨hdL, hdg, hdl⟩ := (memUp d).mp hd
    refine ⟨hdL, ?_⟩
    obtain ⟨P₁, x₁, k₁, y₁, S₁, c₁, h₁⟩ := TState.occ_exists ht' (TState.mem_labels_step C hdL hdg)
    refine ⟨x₁ ++ k₁ ++ y₁, c₁.length, ?_, ?_⟩
    · rw [heu, TState.side_of_not_mem (by simpa using hdg)]
      exact ⟨P₁, x₁, k₁, y₁, S₁, c₁, h₁, rfl, rfl⟩
    · by_contra hcon
      exact hdl ⟨P₁, x₁, k₁, y₁, S₁, c₁, h₁, by omega⟩
  ·
    intro l0 hl0 hl0D
    have hl0' : l0 = u ∨ Df l0 := (notDown l0 hl0).mp hl0D
    refine ⟨fun hlu => ?_, fun hlu => ?_, fun hlu => ?_⟩
    · subst hlu
      exact ⟨P, w, S, Pg, g, Sg, ⟨hAw, hM, a, ha, hfa, hlong⟩, rfl, hh, hBg, heu.symm⟩
    · have hD0 : Df l0 := hl0'.resolve_left (by omega)
      have hbef : Before l0 u s.labels := before_of_lt _ sortA hl0 Hf.hu hlu
      obtain ⟨Pq, xq, kq, yq, Sq, cq, hoq⟩ := TState.occ_exists Hf.hs hl0
      obtain ⟨hPq, hlq⟩ := TState.ofWord_occ hC HA hoq
      obtain ⟨yq', Sq', cq', hoq', -⟩ := occ_step_keep_left K Hf.hs Hf.hnd hbef hoq
      obtain ⟨xr, kr, yr, cr, hor, hwr⟩ := Hf.sim1.occ l0 hD0 Pq xq kq yq' Sq' cq' hoq'
      obtain ⟨hPr', hlr⟩ := TState.ofWord_occ hC HB hor
      obtain ⟨-, hcq, hfcq, hkcq⟩ := occAux_data _ _ _ hoq
      refine ⟨Pq, xq ++ kq ++ yq, Sq, xr ++ kr ++ yr, Sq', xq ++ kq, yq, yq', cq, hlq, hPq, hlr,
        by rw [hef l0 hD0, hPr'], rfl, hwr.symm, hcq, hfcq, ?_⟩
      simp only [List.length_append]
      omega
    · have hD0 : Df l0 := hl0'.resolve_left (by omega)
      have hbef : Before u l0 s.labels := before_of_lt _ sortA Hf.hu hl0 hlu
      obtain ⟨Pq, xq, kq, yq, Sq, cq, hoq⟩ := TState.occ_exists Hf.hs hl0
      obtain ⟨hPq, hlq⟩ := TState.ofWord_occ hC HA hoq
      obtain ⟨Pq', xq', cq', hoq', -⟩ := occ_step_keep_right K Hf.hs Hf.hnd hbef hoq
      obtain ⟨xr, kr, yr, cr, hor, hwr⟩ := Hf.sim1.occ l0 hD0 Pq' xq' kq yq Sq cq' hoq'
      obtain ⟨hPr', hlr⟩ := TState.ofWord_occ hC HB hor
      obtain ⟨-, hcq, hfcq, hkcq⟩ := occAux_data _ _ _ hoq
      refine ⟨Pq, xq ++ kq ++ yq, Sq, Pq', xr ++ kr ++ yr, kq ++ yq, xq, xq', cq, hlq, hPq, hlr,
        by rw [hef l0 hD0, hPr'], by simp [List.append_assoc],
        by rw [← hwr]; simp [List.append_assoc], hcq, hfcq, ?_⟩
      simp only [List.length_append]
      omega

end Main4

section NdAgreeSec

variable {ι : Type*} [DecidableEq ι] {α : Type*}

structure SideSys.NdAgree (Y Y' : SideSys ι α) : Prop where
  labels : Y'.labels = Y.labels
  side : ∀ γ : List ι, γ.Nodup → ∀ a z B, Y.Side γ a z B ↔ Y'.Side γ a z B

namespace SideSys.NdAgree

variable {Y Y' : SideSys ι α}

theorem symm (h : Y.NdAgree Y') : Y'.NdAgree Y :=
  ⟨h.labels.symm, fun γ hγ a z B => (h.side γ hγ a z B).symm⟩

theorem rev (h : Y.NdAgree Y') : Y.rev.NdAgree Y'.rev :=
  ⟨by show Y'.labels.reverse = Y.labels.reverse; rw [h.labels], h.side⟩

theorem essNonIso (h : Y.NdAgree Y') {a₀ a₁ : ι} (H : Y.EssNonIso a₀ a₁) :
    Y'.EssNonIso a₀ a₁ := by
  obtain ⟨ρ, nρ, sρ, hc⟩ := H
  refine ⟨ρ, nρ, sρ, ?_⟩
  rcases hc with ⟨z, z', B, B', h1, h2, h3⟩ | ⟨z, z', B, B', h1, h2, h3⟩
  · exact Or.inl ⟨z, z', B, B', (h.side ρ nρ _ _ _).mp h1,
      (h.side _ (toggle_nodup nρ) _ _ _).mp h2, h3⟩
  · exact Or.inr ⟨z, z', B, B', (h.side ρ nρ _ _ _).mp h1,
      (h.side _ (toggle_nodup nρ) _ _ _).mp h2, h3⟩

theorem certCommon (h : Y.NdAgree Y') {lam m : ℕ → ℕ} {seq σ : List ι}
    (c : Y.CertCommon lam m seq σ) : Y'.CertCommon lam m seq σ where
  consecutive := by rw [h.labels]; exact c.consecutive
  two := c.two
  sub := c.sub
  nodup := c.nodup
  c1 := fun a₀ a₁ h0 h1 => by
    obtain ⟨ρ, nρ, sρ, hc⟩ := c.c1 a₀ a₁ h0 h1
    refine ⟨ρ, nρ, sρ, ?_⟩
    rcases hc with ⟨z, z', B, B', s1, s2, s3⟩ | ⟨z, z', B, B', s1, s2, s3⟩
    · exact Or.inl ⟨z, z', B, B', (h.side ρ nρ _ _ _).mp s1,
        (h.side _ (toggle_nodup nρ) _ _ _).mp s2, s3⟩
    · exact Or.inr ⟨z, z', B, B', (h.side ρ nρ _ _ _).mp s1,
        (h.side _ (toggle_nodup nρ) _ _ _).mp s2, s3⟩
  c3 := fun a₀ a₁ h0 h1 => by
    obtain ⟨z, z', B, B', s1, s2, l1, l2⟩ := c.c3 a₀ a₁ h0 h1
    exact ⟨z, z', B, B', (h.side σ c.nodup _ _ _).mp s1,
      (h.side _ (toggle_nodup c.nodup) _ _ _).mp s2, l1, l2⟩
  c4 := fun p a a' hp h1 h2 => by
    obtain ⟨z, B, s, l⟩ := c.c4 p a a' hp h1 h2
    exact ⟨z, B, (h.side _ (toggle_nodup c.nodup) _ _ _).mp s, l⟩

theorem before_split {x y : ι} : ∀ (l₁ l₂ : List ι), y ∈ l₂ → Before x y (l₁ ++ x :: l₂) := by
  intro l₁ l₂ hy
  induction l₁ with
  | nil => simp [Before, hy]
  | cons c l₁ ih =>
    show Before x y (c :: (l₁ ++ x :: l₂))
    unfold Before
    split_ifs with hc
    · simp [hy]
    · exact ih

theorem not_mem_of_rightOf {L seq : List ι} (hnd : L.Nodup) (hc : seq <:+: L) {a ℓ : ι}
    (ha : seq.getLast? = some a) (hr : RightOf L a ℓ) : ℓ ∉ seq := by
  intro hℓ
  obtain ⟨l₁, l₂, l₃, hL⟩ := hr
  have h1 : Before a ℓ L := by
    rw [hL, show l₁ ++ a :: l₂ ++ ℓ :: l₃ = l₁ ++ a :: (l₂ ++ ℓ :: l₃) by simp]
    exact before_split l₁ _ (by simp)
  obtain ⟨s₁, s₂, hs⟩ := hc
  obtain ⟨seq', rfl⟩ : ∃ seq', seq = seq' ++ [a] := by
    rcases List.eq_nil_or_concat seq with e | ⟨L', b, e⟩
    · rw [e] at ha; simp at ha
    · rw [e] at ha ⊢
      simp at ha
      exact ⟨L', by rw [← ha]; simp⟩
  rcases List.mem_append.mp hℓ with hℓ' | hℓ'
  · obtain ⟨t₁, t₂, rfl⟩ := List.append_of_mem hℓ'
    have h2 : Before ℓ a L := by
      rw [← hs, show s₁ ++ (t₁ ++ ℓ :: t₂ ++ [a]) ++ s₂ = (s₁ ++ t₁) ++ ℓ :: (t₂ ++ a :: s₂) by
        simp]
      exact before_split _ _ (by simp)
    exact before_asymm L hnd h1 h2
  · rw [List.mem_singleton] at hℓ'
    subst hℓ'
    exact before_asymm L hnd h1 h1

theorem cand (h : Y.NdAgree Y') (hnd : Y.labels.Nodup) {lam m : ℕ → ℕ} {kind : Bool}
    {seq σ : List ι} (c : Y.Cand lam m kind seq σ) : Y'.Cand lam m kind seq σ where
  common := h.certCommon c.common
  c2 := fun p a h1 h2 h3 => by
    obtain ⟨z, B, s, l⟩ := c.c2 p a h1 h2 h3
    exact ⟨z, B, (h.side σ c.common.nodup _ _ _).mp s, l⟩
  last := fun a ha => by
    obtain ⟨z, B, s, l⟩ := c.last a ha
    exact ⟨z, B, (h.side σ c.common.nodup _ _ _).mp s, l⟩
  c5 := fun a ℓ ha hr => by
    rw [h.labels] at hr
    obtain ⟨z, B, s, l⟩ := c.c5 a ℓ ha hr
    have hℓ : ℓ ∉ σ := fun hm =>
      not_mem_of_rightOf hnd c.common.consecutive ha hr (c.common.sub ℓ hm)
    exact ⟨z, B, (h.side _ (List.nodup_cons.mpr ⟨hℓ, c.common.nodup⟩) _ _ _).mp s, l⟩

theorem hasSeq (h : Y.NdAgree Y') (hnd : Y.labels.Nodup) {lam m : ℕ → ℕ} {kind : Bool}
    {a q : ι} {f : Bool} (H : Y.HasSeq lam m kind a q f) : Y'.HasSeq lam m kind a q f := by
  obtain ⟨seq, σ, c, h0, h1, h2⟩ := H
  exact ⟨seq, σ, h.cand hnd c, h0, h1, h2⟩

theorem admSide (h : Y.NdAgree Y') (hnd : Y.labels.Nodup) {lam m : ℕ → ℕ} {a : ι}
    {γ : List ι} (H : Y.AdmSide lam m a γ) : Y'.AdmSide lam m a γ := by
  intro q hq
  rw [h.labels] at hq
  obtain ⟨h1, h2⟩ := H q hq
  refine ⟨fun hm => ?_, fun hm hE => ?_⟩
  · obtain ⟨e1, e2⟩ := h1 hm
    exact ⟨h.essNonIso e1, h.hasSeq hnd e2⟩
  · exact h.hasSeq hnd (h2 hm (h.symm.essNonIso hE))

theorem adm (h : Y.NdAgree Y') (hnd : Y.labels.Nodup) {lam m : ℕ → ℕ} {a : ι}
    {γ : List ι} (H : Y.Adm lam m a γ) : Y'.Adm lam m a γ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  refine ⟨h1, fun c hc => by rw [h.labels]; exact h2 c hc, h3, h.admSide hnd h4, ?_⟩
  exact h.rev.admSide (List.nodup_reverse.mpr hnd) h5

theorem lenU (h : Y.NdAgree Y') (hnd : Y.labels.Nodup) {lam m : ℕ → ℕ} {a : ι} {N : ℕ}
    (H : Y.LenU lam m a N) : Y'.LenU lam m a N := by
  obtain ⟨γ, z, B, hA, hs, hl⟩ := H
  exact ⟨γ, z, B, h.adm hnd hA, (h.side γ hA.1 _ _ _).mp hs, hl⟩

theorem lenV (h : Y.NdAgree Y') (hnd : Y.labels.Nodup) {lam m : ℕ → ℕ} {a : ι} {N : ℕ}
    (H : Y.LenV lam m a N) : Y'.LenV lam m a N := by
  obtain ⟨γ, z, B, hA, hs, hl⟩ := H
  exact ⟨γ, z, B, h.adm hnd hA,
    (h.side _ (List.nodup_cons.mpr ⟨hA.2.2.1, hA.1⟩) _ _ _).mp hs, hl⟩

theorem lenU_eq (h : Y.NdAgree Y') (hnd : Y.labels.Nodup) (lam m : ℕ → ℕ) (a : ι) :
    Y'.LenU lam m a = Y.LenU lam m a := by
  have hnd' : Y'.labels.Nodup := by rw [h.labels]; exact hnd
  funext N
  exact propext ⟨h.symm.lenU hnd', h.lenU hnd⟩

theorem lenV_eq (h : Y.NdAgree Y') (hnd : Y.labels.Nodup) (lam m : ℕ → ℕ) (a : ι) :
    Y'.LenV lam m a = Y.LenV lam m a := by
  have hnd' : Y'.labels.Nodup := by rw [h.labels]; exact hnd
  funext N
  exact propext ⟨h.symm.lenV hnd', h.lenV hnd⟩

theorem resetL (h : Y.NdAgree Y') {a : ι} {γ γ' : List ι} (H : Y.ResetL a γ γ') :
    Y'.ResetL a γ γ' := by
  unfold SideSys.ResetL at H ⊢
  rw [h.labels]
  exact H

theorem notMem_reset (hnd : Y.labels.Nodup) {a : ι} {γ γ' : List ι} (ha : a ∉ γ)
    (h4 : ∀ c, succOf c Y.labels ≠ some a → (c ∈ γ' ↔ c ∈ γ)) : a ∉ γ' := fun hm =>
  ha ((h4 a (fun e => succOf_ne _ hnd e rfl)).mp hm)

end SideSys.NdAgree

end NdAgreeSec

theorem TState.ndAgree_shift_nil {α : Type*} {C : RankCtx α} {θ : ℕ} {X : List α}
    (hC : C.Axioms) (H : C.WordHyp θ X) :
    ((TState.ofWord C θ X).sys C).NdAgree (((TState.ofWord C θ X).sys C).shift []) := by
  refine ⟨rfl, fun γ hγ a z B => ⟨fun hs => ⟨γ, hγ, fun x => by simp, hs⟩, ?_⟩⟩
  rintro ⟨δ, nδ, mδ, hs⟩
  have hp : δ.Perm γ := (List.perm_ext_iff_of_nodup nδ hγ).mpr (fun x => by rw [mδ x]; simp)
  exact (TState.side_perm hC H.S_pos H.S_le H.τ_le (TState.ofWord_invG hC H) hp nδ).mp hs

section LenCorr

variable {α : Type*} {C : RankCtx α}

theorem RankCtx.TurnCorr.lenUV (hC : C.Axioms) {θ : ℕ} {A B : List α} (HA : C.WordHyp θ A)
    (HB : C.WordHyp θ B)
    {lam m : ℕ → ℕ} (hlo : ∀ p, 2 * θ + 4 * (C.S + C.τ + 1) ≤ lam (m p))
    (hhi : ∀ p, lam (m p) + 2 * (2 * C.S) + 4 * (C.S + C.τ + 1) + 2 * θ ≤ 2 * C.n)
    {u : ℕ} {e : ℕ ≃ ℕ} {Down Up : List ℕ} (corr : C.TurnCorr θ A B u e Down Up)
    {a : ℕ} (ha : a ∈ (TState.ofWord C θ A).labels) (haD : a ∉ Down) :
    (a = u → ((TState.ofWord C θ B).sys C).LenU lam m (e a) =
        ((TState.ofWord C θ A).sys C).LenV lam m a ∧
      ((TState.ofWord C θ B).sys C).LenV lam m (e a) =
        ((TState.ofWord C θ A).sys C).LenU lam m a) ∧
    (a ≠ u → ((TState.ofWord C θ B).sys C).LenU lam m (e a) =
        ((TState.ofWord C θ A).sys C).LenU lam m a ∧
      ((TState.ofWord C θ B).sys C).LenV lam m (e a) =
        ((TState.ofWord C θ A).sys C).LenV lam m a) := by
  set Y₁ := (TState.ofWord C θ A).sys C with hY₁
  set Y₂ := (TState.ofWord C θ B).sys C with hY₂
  have h₁ := HA.sysAx hC
  have h₂ := HB.sysAx hC
  have d₁ := HA.sysDetect hC
  have d₂ := HB.sysDetect hC
  have q₁ := HA.sysQuant hC
  have q₂ := HB.sysQuant hC
  have huL : u ∈ (TState.ofWord C θ A).labels := corr.u_mem
  have heu : e u ∈ (TState.ofWord C θ B).labels ∧ e u ∉ Up := by
    have h1 : e u ∈ ((TState.ofWord C θ A).labels.filter (fun x => decide (x ∉ Down))).map e :=
      List.mem_map_of_mem (by rw [List.mem_filter, decide_eq_true_eq]; exact ⟨huL, corr.u_down⟩)
    rw [corr.labels, List.mem_filter, decide_eq_true_eq] at h1
    exact h1
  have sD : ∀ d ∈ Down, Y₁.Short lam m d := by
    intro d hd
    obtain ⟨hdL, z, b, hz, hsm⟩ := corr.down_small d hd
    have hdu : d ∉ [u] := by
      intro hm
      rw [List.mem_singleton.mp hm] at hd
      exact corr.u_down hd
    exact SideSys.short_of_small h₁ q₁ hlo hhi hdL
      ⟨by simp, fun x hx => by rw [List.mem_singleton.mp hx]; exact huL⟩ hdu hz hsm
  have sU : ∀ d ∈ Up, Y₂.Short lam m d := by
    intro d hd
    obtain ⟨hdL, z, b, hz, hsm⟩ := corr.up_small d hd
    have hdu : d ∉ [e u] := by
      intro hm
      rw [List.mem_singleton.mp hm] at hd
      exact heu.2 hd
    exact SideSys.short_of_small h₂ q₂ hlo hhi hdL
      ⟨by simp, fun x hx => by rw [List.mem_singleton.mp hx]; exact heu.1⟩ hdu hz hsm
  have hcfg : Y₁.Cfg [u] := ⟨by simp, fun x hx => by rw [List.mem_singleton.mp hx]; exact huL⟩
  have hZ := h₁.shift hcfg
  have dZ := d₁.shift hcfg
  have hW := h₂.shift (SideSys.cfg_nil Y₂)
  have dW := d₂.shift (SideSys.cfg_nil Y₂)
  have sDZ : ∀ d ∈ Down, (Y₁.shift [u]).Short lam m d := by
    intro d hd
    refine (sD d hd).shift hcfg ?_
    intro hm
    rw [List.mem_singleton.mp hm] at hd
    exact corr.u_down hd
  have sUW : ∀ d ∈ Up, (Y₂.shift []).Short lam m d :=
    fun d hd => (sU d hd).shift (SideSys.cfg_nil Y₂) (by simp)
  have LZ := SideSys.lenUV_withoutAll hZ dZ Down sDZ
  have LW := SideSys.lenUV_withoutAll hW dW Up sUW
  have R := corr.rel hC HA HB
  have ha' : a ∈ ((Y₁.shift [u]).withoutAll Down).labels := by
    rw [SideSys.withoutAll_labels hZ Down, List.mem_filter, decide_eq_true_eq]
    exact ⟨ha, haD⟩
  have hea : e a ∈ ((Y₂.shift []).withoutAll Up).labels := R.mem.mpr ha'
  obtain ⟨z1, z2⟩ := LZ a ha'
  obtain ⟨w1, w2⟩ := LW (e a) hea
  obtain ⟨r1, r2⟩ := R.lenUV_eq ha'
  have eU : (Y₂.shift []).LenU lam m (e a) = (Y₁.shift [u]).LenU lam m a := by
    rw [w1, r1, ← z1]
  have eV : (Y₂.shift []).LenV lam m (e a) = (Y₁.shift [u]).LenV lam m a := by
    rw [w2, r2, ← z2]
  have nA := TState.ndAgree_shift_nil hC HA
  have nB := TState.ndAgree_shift_nil hC HB
  have aU₁ := nA.lenU_eq h₁.nodup lam m a
  have aV₁ := nA.lenV_eq h₁.nodup lam m a
  have aU₂ := nB.lenU_eq h₂.nodup lam m (e a)
  have aV₂ := nB.lenV_eq h₂.nodup lam m (e a)
  have htog : toggle u ([] : List ℕ) = [u] := by simp [toggle]
  have hE := SideSys.essStable_of_detect h₁ d₁ (SideSys.cfg_nil Y₁) huL ha
  refine ⟨fun hau => ?_, fun hau => ?_⟩
  · subst hau
    obtain ⟨f1, f2⟩ := SideSys.lenUV_shift_toggle_self h₁ (SideSys.cfg_nil Y₁) huL hE
      (lam := lam) (m := m)
    rw [htog] at f1 f2
    rw [← aU₂, ← aV₂, eU, eV, f1, f2, aU₁, aV₁]
    exact ⟨rfl, rfl⟩
  · have hiso' : (succOf a Y₁.labels = some u ∨ succOf u Y₁.labels = some a) →
        ¬ (Y₁.shift []).EssNonIso a u → ∀ γ, Y₁.Cfg γ → Y₁.slen a (toggle u γ) = Y₁.slen a γ := by
      intro hadj hne γ hγ
      obtain ⟨z, B, hz⟩ := h₁.exists_side ha hγ.1
      obtain ⟨z', B', hz'⟩ := h₁.exists_side ha (toggle_nodup hγ.1)
      rw [SideSys.slen_eq h₁ ha (hγ.tog huL) hz', SideSys.slen_eq h₁ ha hγ hz]
      exact (SideSys.isoInert h₁ (SideSys.cfg_nil Y₁) u a hadj hne γ z z' B B' hγ hz hz').symm
    obtain ⟨f1, f2⟩ := SideSys.lenUV_shift_toggle h₁ (SideSys.cfg_nil Y₁) huL ha (Ne.symm hau)
      hE hiso' (lam := lam) (m := m)
    rw [htog] at f1 f2
    rw [← aU₂, ← aV₂, eU, eV, f1, f2, aU₁, aV₁]
    exact ⟨rfl, rfl⟩

end LenCorr

namespace RankR

variable {m n τ k : ℕ}

section Assembly4

variable (T : TowerFull m n τ 0 (k : ℕ∞))

def SideDataAt (A B : Wd m) (u : ℕ) (e : ℕ ≃ ℕ) (Down : List ℕ) : Prop :=
  ∀ a ∈ (TState.ofWord (ctxR T) (5 * τ + 3) A).labels, a ∉ Down →
    (a = u → ∀ NU NV LU LV NU' NV' LU' LV' : ℕ,
      ((TState.ofWord (ctxR T) (5 * τ + 3) A).sys (ctxR T)).MarkL (thr n τ) mSeq a NU NV LU LV →
      ((TState.ofWord (ctxR T) (5 * τ + 3) B).sys (ctxR T)).MarkL (thr n τ) mSeq (e a)
        NU' NV' LU' LV' →
      NU' = NV ∧ NV' = NU ∧ LU' = LV ∧ LV' = LU) ∧
    (a < u → ∀ NU NV LU LV NU' NV' LU' LV' : ℕ,
      ((TState.ofWord (ctxR T) (5 * τ + 3) A).sys (ctxR T)).MarkL (thr n τ) mSeq a NU NV LU LV →
      ((TState.ofWord (ctxR T) (5 * τ + 3) B).sys (ctxR T)).MarkL (thr n τ) mSeq (e a)
        NU' NV' LU' LV' →
      NU' = NU ∧ NV' = NV ∧ LU' = LU ∧ LV' = LV) ∧
    (u < a → ∀ NU NV RU RV NU' NV' RU' RV' : ℕ,
      ((TState.ofWord (ctxR T) (5 * τ + 3) A).sys (ctxR T)).MarkR (thr n τ) mSeq a NU NV RU RV →
      ((TState.ofWord (ctxR T) (5 * τ + 3) B).sys (ctxR T)).MarkR (thr n τ) mSeq (e a)
        NU' NV' RU' RV' →
      NU' = NU ∧ NV' = NV ∧ RU' = RU ∧ RV' = RV)

theorem posDataAt_of (A B : Wd m) (u : ℕ) (e : ℕ ≃ ℕ) (Down : List ℕ)
    (hp : (ctxR T).PosOnly (5 * τ + 3) A B u e Down) (hs : SideDataAt T A B u e Down) :
    PosDataAt T A B u e Down := by
  intro a ha haD
  obtain ⟨p1, p2, p3⟩ := hp a ha haD
  obtain ⟨s1, s2, s3⟩ := hs a ha haD
  by_cases hau : a = u
  · rw [ite_eq_left hau]
    exact ⟨p1 hau, s1 hau⟩
  · rw [ite_eq_right hau]
    rcases Nat.lt_or_gt_of_ne hau with h | h
    · exact Or.inl ⟨p2 h, s2 h⟩
    · exact Or.inr ⟨p3 h, s3 h⟩

def TieCorrSideWH : Prop :=
  ∀ (A B : Wd m) u e Down Up, (ctxR T).WordHyp (5 * τ + 3) A →
    (ctxR T).WordHyp (5 * τ + 3) B → (ctxR T).TurnCorr (5 * τ + 3) A B u e Down Up →
      (ctxR T).PosOnly (5 * τ + 3) A B u e Down → SideDataAt T A B u e Down

theorem tieCorrDataEx_of_side (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) (h : TieCorrSideWH T) :
    TieCorrDataEx T := by
  intro A B HA HB hst
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨u, e, Down, Up, corr, hpos⟩ := (ctxR T).turnCorr_pos hC HA HB
    (by show 5 * τ + 3 ≤ 3 * τ + 3 * τ + 5; omega) (by show 2 * (5 * τ + 3) + 2 * τ ≤ n; omega)
    hst
  exact ⟨u, e, Down, Up, corr, posDataAt_of T A B u e Down hpos (h A B u e Down Up HA HB corr hpos)⟩

def Rank1Sides : Prop :=
  ∀ X : Wd m, (ctxR T).WordHyp (5 * τ + 3) X → ∀ P w S : Wd m,
    (ctxR T).LongOcc (5 * τ + 3) X P w S → ∀ (γ : List ℕ) (z : Wd m) (B : ℕ), γ.Nodup →
      ((TState.ofWord (ctxR T) (5 * τ + 3) X).sys (ctxR T)).Side γ P.length z B →
      (P.length ∉ γ → z.length = w.length) ∧ (P.length ∈ γ → z.length + w.length = n)

theorem noTie_of_rank1 (hodd : n % 2 = 1) (h : Rank1Sides T) : NoTie T := by
  intro X HX ℓ r p N hd
  obtain ⟨P, w, S, _, _, _, _, _, _, _, _, _, _, _, _, _, _, LU, LV, hlong, hP, _, _, _, _, _, _,
    hmark, _⟩ := hd
  obtain ⟨γU, -, γV, -, zU, -, zV, -, b₁, -, b₃, -, hA, hs1, hl1, -, -, -, -, hA', hs3, hl3, -, -,
    -, -⟩ := hmark
  subst hP
  have e1 := (h X HX P w S hlong γU zU b₁ hA.1 hs1).1 hA.2.2.1
  have e2 := (h X HX P w S hlong (P.length :: γV) zV b₃
    (List.nodup_cons.mpr ⟨hA'.2.2.1, hA'.1⟩) hs3).2 List.mem_cons_self
  omega

theorem tieCorrEx_tieCR_side (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) (hodd : n % 2 = 1)
    (hT : T.toTower.RelSpecUpTo k) (h1 : k = 0 → Rank1Sides T) (hS : TieCorrSideWH T) :
    TieCorrEx T (tieCR T) :=
  tieCorrEx_tieCR T hτ hn hodd hT (fun hk => noTie_of_rank1 T hodd (h1 hk))
    (tieCorrDataEx_of_side T hτ hn hS)

theorem f_prop520_tieCR_side (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) (hodd : n % 2 = 1)
    (hT : T.toTower.RelSpecUpTo k) (h1 : k = 0 → Rank1Sides T) (hS : TieCorrSideWH T) :
    ∀ A B q, A ∈ (ctx6 T (tieCR T)).SCan (ctx6 T (tieCR T)).mu →
      B ∈ (ctx6 T (tieCR T)).SCan (ctx6 T (tieCR T)).mu → (ctx6 T (tieCR T)).turn A B q →
      ((ctx6 T (tieCR T)).τ : ℚ) + 1 ≤ q →
      (ctx6 T (tieCR T)).canR A = (ctx6 T (tieCR T)).canR B :=
  fun _ _ _ hA hB ht hq => prop520_mu2_ex T (tieCR T) (by omega) (by omega)
    (tieCorrEx_tieCR_side T hτ hn hodd hT h1 hS) hA hB ht hq

theorem markL_minUV {Y : SideSys ℕ (Fin m × Bool)} {lam m' : ℕ → ℕ} {a NU NV LU LV : ℕ}
    (h : Y.MarkL lam m' a NU NV LU LV) : Y.MinU lam m' a NU ∧ Y.MinV lam m' a NV := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmU, _, _, _, _, _, _, hmV, _⟩ := h
  exact ⟨hmU, hmV⟩

theorem markR_minUV {Y : SideSys ℕ (Fin m × Bool)} {lam m' : ℕ → ℕ} {a NU NV RU RV : ℕ}
    (h : Y.MarkR lam m' a NU NV RU RV) : Y.MinU lam m' a NU ∧ Y.MinV lam m' a NV := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmU, _, _, _, _, _, _, hmV, _⟩ := h
  exact ⟨hmU, hmV⟩

def OverhangAt (A B : Wd m) (u : ℕ) (e : ℕ ≃ ℕ) (Down : List ℕ) : Prop :=
  ∀ a ∈ (TState.ofWord (ctxR T) (5 * τ + 3) A).labels, a ∉ Down →
    (a = u → ∀ NU NV LU LV NU' NV' LU' LV' : ℕ,
      ((TState.ofWord (ctxR T) (5 * τ + 3) A).sys (ctxR T)).MarkL (thr n τ) mSeq a NU NV LU LV →
      ((TState.ofWord (ctxR T) (5 * τ + 3) B).sys (ctxR T)).MarkL (thr n τ) mSeq (e a)
        NU' NV' LU' LV' → LU' = LV ∧ LV' = LU) ∧
    (a < u → ∀ NU NV LU LV NU' NV' LU' LV' : ℕ,
      ((TState.ofWord (ctxR T) (5 * τ + 3) A).sys (ctxR T)).MarkL (thr n τ) mSeq a NU NV LU LV →
      ((TState.ofWord (ctxR T) (5 * τ + 3) B).sys (ctxR T)).MarkL (thr n τ) mSeq (e a)
        NU' NV' LU' LV' → LU' = LU ∧ LV' = LV) ∧
    (u < a → ∀ NU NV RU RV NU' NV' RU' RV' : ℕ,
      ((TState.ofWord (ctxR T) (5 * τ + 3) A).sys (ctxR T)).MarkR (thr n τ) mSeq a NU NV RU RV →
      ((TState.ofWord (ctxR T) (5 * τ + 3) B).sys (ctxR T)).MarkR (thr n τ) mSeq (e a)
        NU' NV' RU' RV' → RU' = RU ∧ RV' = RV)

theorem sideDataAt_of_overhang (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {A B : Wd m} {u : ℕ}
    {e : ℕ ≃ ℕ} {Down Up : List ℕ} (HA : (ctxR T).WordHyp (5 * τ + 3) A)
    (HB : (ctxR T).WordHyp (5 * τ + 3) B)
    (corr : (ctxR T).TurnCorr (5 * τ + 3) A B u e Down Up) (h : OverhangAt T A B u e Down) :
    SideDataAt T A B u e Down := by
  intro a ha haD
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨-, h2, h3⟩ := thr_ok (by omega : 4 ≤ τ) (by omega : 32 * τ + 14 ≤ n)
  have L := corr.lenUV hC HA HB h2 h3 ha haD
  obtain ⟨o1, o2, o3⟩ := h a ha haD
  refine ⟨fun hau => ?_, fun hau => ?_, fun hau => ?_⟩
  · intro NU NV LU LV NU' NV' LU' LV' hm hm'
    obtain ⟨eU, eV⟩ := L.1 hau
    obtain ⟨mU, mV⟩ := markL_minUV hm
    obtain ⟨mU', mV'⟩ := markL_minUV hm'
    unfold SideSys.MinU at mU'
    unfold SideSys.MinV at mV'
    rw [eU] at mU'
    rw [eV] at mV'
    obtain ⟨f1, f2⟩ := o1 hau NU NV LU LV NU' NV' LU' LV' hm hm'
    exact ⟨LeastOf.unique mU' mV, LeastOf.unique mV' mU, f1, f2⟩
  · intro NU NV LU LV NU' NV' LU' LV' hm hm'
    obtain ⟨eU, eV⟩ := L.2 (by omega)
    obtain ⟨mU, mV⟩ := markL_minUV hm
    obtain ⟨mU', mV'⟩ := markL_minUV hm'
    unfold SideSys.MinU at mU'
    unfold SideSys.MinV at mV'
    rw [eU] at mU'
    rw [eV] at mV'
    obtain ⟨f1, f2⟩ := o2 hau NU NV LU LV NU' NV' LU' LV' hm hm'
    exact ⟨LeastOf.unique mU' mU, LeastOf.unique mV' mV, f1, f2⟩
  · intro NU NV RU RV NU' NV' RU' RV' hm hm'
    obtain ⟨eU, eV⟩ := L.2 (by omega)
    obtain ⟨mU, mV⟩ := markR_minUV hm
    obtain ⟨mU', mV'⟩ := markR_minUV hm'
    unfold SideSys.MinU at mU'
    unfold SideSys.MinV at mV'
    rw [eU] at mU'
    rw [eV] at mV'
    obtain ⟨f1, f2⟩ := o3 hau NU NV RU RV NU' NV' RU' RV' hm hm'
    exact ⟨LeastOf.unique mU' mU, LeastOf.unique mV' mV, f1, f2⟩

def TieCorrOverWH : Prop :=
  ∀ (A B : Wd m) u e Down Up, (ctxR T).WordHyp (5 * τ + 3) A →
    (ctxR T).WordHyp (5 * τ + 3) B → (ctxR T).TurnCorr (5 * τ + 3) A B u e Down Up →
      (ctxR T).PosOnly (5 * τ + 3) A B u e Down → OverhangAt T A B u e Down

theorem tieCorrSideWH_of_over (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) (h : TieCorrOverWH T) :
    TieCorrSideWH T :=
  fun A B u e Down Up HA HB corr hp =>
    sideDataAt_of_overhang T hτ hn HA HB corr (h A B u e Down Up HA HB corr hp)

theorem tieCorrEx_tieCR_over (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) (hodd : n % 2 = 1)
    (hT : T.toTower.RelSpecUpTo k) (h1 : k = 0 → Rank1Sides T) (hO : TieCorrOverWH T) :
    TieCorrEx T (tieCR T) :=
  tieCorrEx_tieCR_side T hτ hn hodd hT h1 (tieCorrSideWH_of_over T hτ hn hO)

theorem f_prop520_tieCR_over (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) (hodd : n % 2 = 1)
    (hT : T.toTower.RelSpecUpTo k) (h1 : k = 0 → Rank1Sides T) (hO : TieCorrOverWH T) :
    ∀ A B q, A ∈ (ctx6 T (tieCR T)).SCan (ctx6 T (tieCR T)).mu →
      B ∈ (ctx6 T (tieCR T)).SCan (ctx6 T (tieCR T)).mu → (ctx6 T (tieCR T)).turn A B q →
      ((ctx6 T (tieCR T)).τ : ℚ) + 1 ≤ q →
      (ctx6 T (tieCR T)).canR A = (ctx6 T (tieCR T)).canR B :=
  f_prop520_tieCR_side T hτ hn hodd hT h1 (tieCorrSideWH_of_over T hτ hn hO)

end Assembly4

end RankR

end BurnsideOdd
