import BurnsideOdd.CertD

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace CorrT

variable {α : Type*} {C : RankCtx α}

open TC

theorem turnCorr_atT (hC : C.Axioms) {θ : ℕ} {A B : List α} (HA : C.WordHyp θ A)
    (HB : C.WordHyp θ B) (hθ : θ ≤ 3 * C.S + 3 * C.τ + 5) (hn : 2 * θ + 2 * C.S ≤ C.n)
    {P w S a v : List α} (hAw : A = P ++ w ++ S) (hM : C.MaxOcc P w S) (ha : a ∈ C.Root)
    (hv : C.IsCompl a w v) (hla : (C.τ + 1) * a.length ≤ w.length)
    (hBv : B = C.can (P ++ v ++ S)) :
    ∃ e Down Up, C.TurnCorr θ A B P.length e Down Up ∧
      (∀ d ∈ (TState.ofWord C θ A).labels, d ∉ Down → d ≠ P.length →
        e d = startOf C ((TState.ofWord C θ A).step C P.length) d) ∧
      θ * a.length ≤ w.length ∧ w.length + (θ + 2 * C.S) * a.length ≤ C.n * a.length ∧
      ∃ Pg g Sg, C.HatOcc P w S Pg g Sg ∧ C.LongOcc θ B Pg g Sg ∧ e P.length = Pg.length := by
  classical
  have K : Std C := ⟨hC, HA.S_pos, HA.S_le, HA.τ_le⟩
  have hθ0 := HA.θ_low
  have hal := (hC.root_primitive a ha).length_pos
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ a.length
  have hτc := tauS_mul K.τS a.length
  have hτ1 := hC.tau_pos ha
  have e21 : (2 * C.S + C.τ + 1) * a.length = 2 * (C.S * a.length) + C.τ * a.length +
      a.length := by ring
  have eθ2 : (θ + 2 * C.S) * a.length = θ * a.length + 2 * (C.S * a.length) := by ring
  have hθa' : (2 * C.S + 3 * C.τ + 3) * a.length ≤ θ * a.length :=
    Nat.mul_le_mul_right _ HA.θ_low
  have e233 : (2 * C.S + 3 * C.τ + 3) * a.length =
      2 * (C.S * a.length) + 3 * (C.τ * a.length) + 3 * a.length := by ring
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
    have hgb := HB.semiθ hθ Pg g Sg cg hBg hMg hcg hfcg hθg
    rw [hcgl] at hgb
    have hθ5 : θ * a.length ≤ (3 * C.S + 3 * C.τ + 5) * a.length := Nat.mul_le_mul_right _ hθ
    have e4 : (3 * C.S + 3 * C.τ + 5) * a.length =
        3 * (C.S * a.length) + 3 * (C.τ * a.length) + 5 * a.length := by ring
    omega
  have hsemiA := HA.semiθ hθ P w S a hAw hM ha hfa hlong
  obtain ⟨Pg, g, Sg, hh, hlongB, Hf⟩ := half_of_turn K HA HB hθ hAw hM ha hv hlong hBv
  obtain ⟨hBg, hMg, cg, hcg, hfcg, hθg⟩ := hlongB
  have hgb := HB.semiθ hθ Pg g Sg cg hBg hMg hcg hfcg hθg
  have hcgl := hatOcc_root_len hC ha hfa hla (by omega) hh hcg hfcg
  rw [hcgl] at hgb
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
  refine ⟨e, Down, Up, ⟨Hf.hu, fun h => ((memDown u).mp h).2.1 rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_,
    hlong, hsemiA, Pg, g, Sg, hh, ⟨hBg, hMg, cg, hcg, hfcg, hθg⟩, heu⟩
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
    intro d hd hdD hdu
    have hDd : Df d := by
      rcases (notDown d hd).mp hdD with h | h
      · exact absurd h hdu
      · exact h
    exact hef d hDd

end CorrT

end BurnsideOdd
