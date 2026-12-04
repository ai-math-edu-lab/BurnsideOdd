import BurnsideOdd.TurnProp
import BurnsideOdd.Prop719ActD

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace TurnProp

open S71 S71b S71c L510 CanAlt

variable {α : Type*}

section Step

variable {C : RankCtx α} {θ : ℕ}

theorem step_full (hC : C.Axioms) {W : List α} (H : C.WordHyp θ W) {γ : List ℕ} {c : ℕ}
    (hγnd : γ.Nodup) (hγc : ∀ a ∈ γ, a < c)
    {P0 x0 k y S b0 : List α} (h0 : (TState.ofWord C θ W).Occ C c P0 x0 k y S b0) :
    ∃ (a P x vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' qj cj b' : List α),
      ((TState.ofWord C θ W).run C γ).Occ C c P x k y S b' ∧
      P ++ (x ++ k ++ y) ++ S ∈ C.Can ∧ C.MaxOcc P (x ++ k ++ y) S ∧
      a ∈ C.Root ∧ C.IsCompl a (x ++ k ++ y) vv ∧
      C.τ * a.length ≤ (x ++ k ++ y).length ∧ (x ++ k ++ y).length < C.n * a.length ∧
      C.Type2 P S vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' ∧
      (((TState.ofWord C θ W).run C γ).step C c).word = L' ++ D₃ ++ v' ++ E₃ ++ R' ∧
      R' <:+ W ∧ a.length = b0.length ∧
      x0.length < x.length + (C.S + C.τ + 1) * a.length ∧
      (C.S + 2 * C.τ + 2) * a.length < v'.length ∧
      FracPower (winv C.inv a) v' ∧
      v' = qj ++ cj ∧ cj.length < (C.τ + 1) * a.length ∧ C.S * a.length ≤ qj.length ∧
      ∀ c' ∈ (((TState.ofWord C θ W).run C γ).step C c).labels, c < c' →
        ∀ {Pc xc kc yc Sc bc : List α},
          (((TState.ofWord C θ W).run C γ).step C c).Occ C c' Pc xc kc yc Sc bc →
          (L' ++ D₃ ++ qj).length ≤ Pc.length := by
  have K : TC.Std C := ⟨hC, H.S_pos, H.S_le, H.τ_le⟩
  set s := TState.ofWord C θ W with hsdef
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hsort := TState.ofWord_sorted hC H
  have hcγ : c ∉ γ := fun h => absurd (hγc c h) (lt_irrefl c)
  set t := s.run C γ with htdef
  have ht := TState.invG_run K.ax K.S1 K.Sle K.τS γ s hs
  have hndt := TState.labels_run_nodup C γ s hnd
  have hsortt := sorted_run (C := C) γ s hsort
  obtain ⟨P, x, b', ho, -⟩ := run_keep_right_occ K γ s hs hnd hsort hγc h0
  have nb := near_ends K hs hγnd hcγ h0 ho
  have nb' := near_ends_rev K hs hγnd hcγ h0 ho
  obtain ⟨a, vv, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ha, hv, h1, h2, T, hv'len⟩ :=
    TState.turn_data K.ax K.τS ht ho
  obtain ⟨-, hb0r, hfb0, hkb0⟩ := occAux_data _ _ _ h0
  obtain ⟨hMo, -, -, -⟩ := occAux_data _ _ _ ho
  have hab : a.length = b0.length := hC.root_length_eq hb0r ha (RankCtx.fracPower_core hfb0)
    (RankCtx.fracPower_core (RankCtx.IsCompl.fracPower hv)) hkb0
  rw [← hab] at nb nb'
  have hal := (hC.root_primitive a ha).length_pos
  have hAc : P ++ (x ++ k ++ y) ++ S ∈ C.Can := by
    rw [← TState.occ_word ho]; exact ht.1
  have hword : (t.step C c).word = L' ++ D₃ ++ v' ++ E₃ ++ R' := by
    rw [TState.step_word_of_occ K.ax K.S1 K.Sle K.τS t ht ho ha hv, T.hres]
  have hfv : FracPower (winv C.inv a) vv := by
    obtain ⟨w, hw, hvw⟩ := id hv
    refine ⟨C.n, ?_⟩
    rw [hvw, ← winv_pow, ← hw, winv_append]
    exact (List.prefix_append _ _).isInfix
  have hia := hC.root_inv a ha
  have hD := side_short hC ⟨D₁, D₂, D₃, T.triD, Or.inr (Or.inl rfl)⟩ hia hfv
    ⟨[], v' ++ E₁, by rw [T.hv]; simp only [List.nil_append, List.append_assoc]⟩
  have hE := side_short hC ⟨E₁, E₂, E₃, T.triE, Or.inl rfl⟩ hia hfv
    ⟨D₂ ++ v', [], by rw [T.hv]; simp only [List.append_nil]⟩
  rw [winv_length] at hD hE
  have hfv' : FracPower (winv C.inv a) v' :=
    S71.fracPower_infix hfv ⟨D₂, E₁, by rw [T.hv]⟩
  obtain ⟨w, hw, hvw⟩ := id hv
  have hlw := congrArg List.length hw
  rw [List.length_append, length_flatten_replicate] at hlw
  have hvl : vv.length = w.length := by rw [hvw, winv_length]
  have hvv := congrArg List.length T.hv
  obtain ⟨hl0, hlong⟩ := TState.ofWord_occ hC H h0
  obtain ⟨a₀, ha₀, hfa₀, hθa₀⟩ := hlong.2.2
  have ea₀ : a₀.length = b0.length := hC.root_length_eq hb0r ha₀ hfb0 hfa₀
    (by simp only [List.length_append]; omega)
  rw [ea₀] at hθa₀
  have hsemi := H.semi' P0 (x0 ++ k ++ y) S b0 hlong.1 hlong.2.1 hb0r hfb0 hθa₀
  rw [← hab] at hsemi
  have e2 : (4 * C.S + 3 * C.τ + 4) * a.length =
      4 * (C.S * a.length) + 3 * (C.τ * a.length) + 4 * a.length := by ring
  have e4 : (C.τ + 1) * a.length = C.τ * a.length + a.length := by ring
  have e5 : (C.S + C.τ + 1) * a.length = C.S * a.length + C.τ * a.length + a.length := by ring
  have e6 : (C.S + 2 * C.τ + 2) * a.length =
      C.S * a.length + 2 * (C.τ * a.length) + 2 * a.length := by ring
  simp only [List.length_append] at nb nb' hsemi hlw hvv
  rw [e2] at hsemi
  rw [e4] at nb nb'
  have hv'big : C.S * a.length + 2 * (C.τ * a.length) + 2 * a.length < v'.length := by omega
  have hSW : S <:+ W := by
    have hw0 := TState.occ_word h0
    rw [TState.ofWord_word] at hw0
    exact ⟨P0 ++ (x0 ++ k ++ y), hw0.symm⟩
  have hRS : R' <:+ S := ⟨E₂, T.hR.symm⟩
  have hct : c ∈ t.labels := occAux_mem _ _ _ ho
  have hst := TState.invG_step K.ax K.S1 K.Sle K.τS c t ht
  have hndst := TC.labels_nodup_step C hndt c
  have hsortst := sorted_step (C := C) t c hsortt
  have common : ∀ qj cj : List α, v' = qj ++ cj → cj.length < (C.τ + 1) * a.length →
      (∀ c' ∈ (t.step C c).labels, c < c' → ∀ {Pc xc kc yc Sc bc : List α},
        (t.step C c).Occ C c' Pc xc kc yc Sc bc → (L' ++ D₃ ++ qj).length ≤ Pc.length) →
      ∃ (a P x vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' qj cj b' : List α),
        t.Occ C c P x k y S b' ∧
        P ++ (x ++ k ++ y) ++ S ∈ C.Can ∧ C.MaxOcc P (x ++ k ++ y) S ∧
        a ∈ C.Root ∧ C.IsCompl a (x ++ k ++ y) vv ∧
        C.τ * a.length ≤ (x ++ k ++ y).length ∧ (x ++ k ++ y).length < C.n * a.length ∧
        C.Type2 P S vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' ∧
        (t.step C c).word = L' ++ D₃ ++ v' ++ E₃ ++ R' ∧
        R' <:+ W ∧ a.length = b0.length ∧
        x0.length < x.length + (C.S + C.τ + 1) * a.length ∧
        (C.S + 2 * C.τ + 2) * a.length < v'.length ∧
        FracPower (winv C.inv a) v' ∧
        v' = qj ++ cj ∧ cj.length < (C.τ + 1) * a.length ∧ C.S * a.length ≤ qj.length ∧
        ∀ c' ∈ (t.step C c).labels, c < c' →
          ∀ {Pc xc kc yc Sc bc : List α},
            (t.step C c).Occ C c' Pc xc kc yc Sc bc → (L' ++ D₃ ++ qj).length ≤ Pc.length := by
    intro qj cj hvq hcj hnx
    have hql := congrArg List.length hvq
    rw [List.length_append] at hql
    rw [e4] at hcj
    exact ⟨a, P, x, vv, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', qj, cj, b', ho, hAc, hMo, ha, hv, h1,
      h2, T, hword, hRS.trans hSW, hab, by rw [e5]; omega, by rw [e6]; omega, hfv', hvq,
      by rw [e4]; exact hcj, by omega, hnx⟩
  by_cases hex : ∃ c' ∈ t.labels, c < c'
  · obtain ⟨c', hc't, hcc'⟩ := hex
    obtain ⟨q, hq⟩ := TC.exists_succ_of_before _ (TC.before_of_lt _ hsortt hct hc't hcc')
    have hcq : c < q := TC.lt_of_before _ hsortt (before_of_succOf _ hq)
    obtain ⟨qj, cj, hvq, hcj, hnext⟩ := after_turn_next K ht hndt hq ho ha hv h1 h2 T hv'len
    apply common qj cj hvq hcj
    intro c'' hc'' hcc'' Pc xc kc yc Sc bc hoc
    have hc''t : c'' ∈ t.labels := by
      rw [TState.labels_step] at hc''
      exact List.mem_of_mem_erase hc''
    have hqle : q ≤ c'' := succOf_sorted_le _ hsortt hq c'' hc''t hcc''
    rcases Nat.eq_or_lt_of_le hqle with e | e
    · subst e
      exact (hnext hoc).1
    · have hqs : q ∈ (t.step C c).labels := by
        rw [TState.labels_step]
        exact (List.mem_erase_of_ne (by omega)).mpr (succOf_mem _ hq)
      obtain ⟨Pq, xq, kq, yq, Sq, bq, hoq⟩ := TState.occ_exists hst hqs
      obtain ⟨n1, -⟩ := hnext hoq
      have hbef : Before q c'' (t.step C c).labels := TC.before_of_lt _ hsortst hqs hc'' e
      have l1 := TC.occ_start_lt K hst hndst hbef hoq hoc
      simp only [List.length_append] at l1 n1 ⊢
      omega
  · push Not at hex
    apply common v' [] (List.append_nil _).symm
      (by rw [List.length_nil]; exact Nat.mul_pos (by omega) hal)
    intro c'' hc'' hcc'' Pc xc kc yc Sc bc _
    have hc''t : c'' ∈ t.labels := by
      rw [TState.labels_step] at hc''
      exact List.mem_of_mem_erase hc''
    exact absurd (hex c'' hc''t) (by omega)

end Step

section Run

variable {C : RankCtx α} {θ : ℕ}

def RunInv (C : RankCtx α) (θ : ℕ) (W : List α) (σ : List ℕ) (M i : ℕ) : Prop :=
  (∀ c ∈ C.Root, ∀ z, z <:+: ((TState.ofWord C θ W).run C (σ.take i)).word → FracPower c z →
      2 * z.length < (M + 2 * (C.S + C.τ + 1)) * c.length) ∧
  ∃ g : ℕ, (∀ c ∈ C.Root, ∀ U z V, ((TState.ofWord C θ W).run C (σ.take i)).word = U ++ z ++ V →
      FracPower c z → g ≤ U.length + z.length → 2 * z.length < M * c.length) ∧
    (∀ c' ∈ ((TState.ofWord C θ W).run C (σ.take i)).labels, (∀ b ∈ σ.take i, b < c') →
      ∀ {Pc xc kc yc Sc bc : List α},
      ((TState.ofWord C θ W).run C (σ.take i)).Occ C c' Pc xc kc yc Sc bc →
      ∀ L'' D'', Pc = L'' ++ D'' → C.Side D'' → g ≤ L''.length)

theorem runInv_zero (hC : C.Axioms) {W : List α} {σ : List ℕ} {N M : ℕ}
    (hW : ∀ c ∈ C.Root, ∀ z, z <:+: W → FracPower c z → z.length ≤ N * c.length)
    (hM1 : 2 * N + 2 * (C.S + C.τ + 1) ≤ M) : RunInv C θ W σ M 0 := by
  have hw : ((TState.ofWord C θ W).run C (σ.take 0)).word = W := by
    simp [TState.run, TState.ofWord_word]
  have key : ∀ c ∈ C.Root, ∀ z, z <:+: W → FracPower c z → 2 * z.length < M * c.length := by
    intro c hc z hz hf
    have h1 := hW c hc z hz hf
    have hcl := (hC.root_primitive c hc).length_pos
    have h2 : (2 * N + 1) * c.length ≤ M * c.length := Nat.mul_le_mul_right _ (by omega)
    have e : (2 * N + 1) * c.length = 2 * (N * c.length) + c.length := by ring
    omega
  refine ⟨fun c hc z hz hf => ?_, 0, fun c hc U z V h hf _ => ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _⟩
  · rw [hw] at hz
    have h1 := key c hc z hz hf
    have : M * c.length ≤ (M + 2 * (C.S + C.τ + 1)) * c.length := Nat.mul_le_mul_right _ (by omega)
    omega
  · rw [hw] at h
    exact key c hc z ⟨U, V, h.symm⟩ hf

theorem runInv_succ (hC : C.Axioms) {W : List α} (H : C.WordHyp θ W) {σ : List ℕ}
    (hσs : σ.Pairwise (· < ·)) (hσl : ∀ c ∈ σ, c ∈ (TState.ofWord C θ W).labels) {N M : ℕ}
    (hW : ∀ c ∈ C.Root, ∀ z, z <:+: W → FracPower c z → z.length ≤ N * c.length)
    (hμ : ∀ c ∈ σ, ∀ {P0 x0 k y S b0 : List α}, (TState.ofWord C θ W).Occ C c P0 x0 k y S b0 →
      C.n * b0.length < 2 * (x0 ++ k ++ y).length + 2 * C.S * b0.length +
        4 * ((C.S + C.τ + 1) * b0.length))
    (hM1 : 2 * N + 2 * (C.S + C.τ + 1) ≤ M) (hM2 : C.n + 12 * C.S + 6 * C.τ + 6 ≤ M)
    {i : ℕ} (hi : i < σ.length) (hI : RunInv C θ W σ M i) : RunInv C θ W σ M (i + 1) := by
  have hs := TState.ofWord_invG hC H
  set c := σ.getD i 0 with hcdef
  have hcσ : c ∈ σ := by rw [hcdef, getD_lt σ hi]; exact List.getElem_mem hi
  have hγc := lt_of_take_sorted hσs hi
  have hγnd : (σ.take i).Nodup :=
    ((hσs.imp (fun h => Nat.ne_of_lt h)).sublist (List.take_sublist i σ))
  obtain ⟨P0, x0, k, y, S, b0, h0⟩ := TState.occ_exists hs (hσl c hcσ)
  obtain ⟨a, P, x, vv, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', qj, cj, b', ho, hAc, hMo, ha, hv, h1,
    h2, T, hword, hRW, hab, hx0, hvbig, hfv', hvq, hcj, hqj, hnext⟩ := step_full hC H hγnd hγc h0
  have hrun : (TState.ofWord C θ W).run C (σ.take (i + 1)) =
      ((TState.ofWord C θ W).run C (σ.take i)).step C c := by
    rw [take_succ_getD σ hi, TC.run_append]
    rfl
  have hwB := TState.occ_word ho
  obtain ⟨hI1, g, hI2, hI3⟩ := hI
  have sD₁ : C.Side D₁ := ⟨D₁, D₂, D₃, T.triD, Or.inl rfl⟩
  have hgL : g ≤ L'.length := hI3 c (occAux_mem _ _ _ ho) hγc ho L' D₁ T.hL sD₁
  have hal := (hC.root_primitive a ha).length_pos
  have hia := hC.root_inv a ha
  have hμ' := hμ c hcσ h0
  rw [← hab] at hμ'
  obtain ⟨w, hw, hvw⟩ := id hv
  have hlw := congrArg List.length hw
  rw [List.length_append, length_flatten_replicate] at hlw
  have hvl : vv.length = w.length := by rw [hvw, winv_length]
  have hvv := congrArg List.length T.hv
  have h1' := h1
  have h2' := h2
  simp only [List.length_append] at hvv hlw hμ' hx0 h1' h2'
  have eA : (C.S + C.τ + 1) * a.length = C.S * a.length + (C.τ + 1) * a.length := by ring
  have eA2 : (C.S + 2 * C.τ + 2) * a.length = C.S * a.length + 2 * ((C.τ + 1) * a.length) := by
    ring
  have eA3 : (C.n + 12 * C.S + 6 * C.τ + 6) * a.length =
      C.n * a.length + 6 * (C.S * a.length) + 6 * ((C.S + C.τ + 1) * a.length) := by ring
  have eA4 : 2 * C.S * a.length = 2 * (C.S * a.length) := by ring
  rw [eA4] at hμ'
  have hrem : 2 * v'.length + 4 * (C.S * a.length) < M * a.length := by
    have : (C.n + 12 * C.S + 6 * C.τ + 6) * a.length ≤ M * a.length := Nat.mul_le_mul_right _ hM2
    omega
  have hvlen : (C.τ + 1) * a.length ≤ v'.length := by omega
  have hPw : P <+: ((TState.ofWord C θ W).run C (σ.take i)).word :=
    ⟨(x ++ k ++ y) ++ S, by rw [hwB]; simp only [List.append_assoc]⟩
  have hL'P : L' <+: P := ⟨D₁, T.hL.symm⟩
  have bnd : ∀ c ∈ C.Root, ∀ z, z <:+: W → FracPower c z → 2 * z.length ≤ 2 * (N * c.length) :=
    fun c hc z hz hf => by have := hW c hc z hz hf; omega
  have cases : ∀ c ∈ C.Root, ∀ U z V, L' ++ D₃ ++ v' ++ E₃ ++ R' = U ++ z ++ V → FracPower c z →
      (2 * z.length < (M + 2 * (C.S + C.τ + 1)) * c.length) ∧
      (L'.length + D₃.length + v'.length - (C.S + C.τ + 1) * a.length ≤ U.length + z.length →
        2 * z.length < M * c.length) := by
    intro c hc U z V hUV hf
    have hcl := (hC.root_primitive c hc).length_pos
    have eC : (M + 2 * (C.S + C.τ + 1)) * c.length = M * c.length + 2 * ((C.S + C.τ + 1) * c.length) := by ring
    have hMN : (2 * N + 2 * (C.S + C.τ + 1)) * c.length ≤ M * c.length := Nat.mul_le_mul_right _ hM1
    have eN : (2 * N + 2 * (C.S + C.τ + 1)) * c.length = 2 * (N * c.length) + 2 * ((C.S + C.τ + 1) * c.length) := by ring
    rcases turn_frac hC H.S_pos hAc hMo ha hv h1 h2 T hvlen hc hf hUV with
      ⟨hpos, hzL⟩ | ⟨-, hzR⟩ | ⟨z₁, e, rfl, hz₁, he, hpos⟩ | ⟨e, z₂, rfl, hz₂, he, -⟩ | ⟨hca, hzl, -⟩
    · refine ⟨hI1 c hc z (hzL.trans (hL'P.trans hPw).isInfix) hf, fun hg' => ?_⟩
      exfalso
      omega
    · have := bnd c hc z (hzR.trans hRW.isInfix) hf
      have hpc : 0 < (C.S + C.τ + 1) * c.length := Nat.mul_pos (by omega) hcl
      exact ⟨by omega, fun _ => by omega⟩
    · obtain ⟨t₀, ht₀⟩ := hz₁
      have heq : ((TState.ofWord C θ W).run C (σ.take i)).word = t₀ ++ z₁ ++ (D₁ ++ (x ++ k ++ y) ++ S) := by
        rw [hwB, T.hL, ← ht₀]; simp only [List.append_assoc]
      have hf₁ : FracPower c z₁ := S71.fracPower_infix hf (List.prefix_append _ _).isInfix
      have hl₀ := congrArg List.length ht₀
      simp only [List.length_append] at hl₀ he hpos ⊢
      have := hI2 c hc t₀ z₁ _ heq hf₁ (by omega)
      refine ⟨by omega, fun hg' => ?_⟩
      exfalso
      omega
    · have := bnd c hc z₂ (hz₂.isInfix.trans hRW.isInfix) (S71.fracPower_infix hf (List.suffix_append _ _).isInfix)
      simp only [List.length_append] at he ⊢
      exact ⟨by omega, fun _ => by omega⟩
    · rw [hca] at eC ⊢
      have : M * a.length ≤ (M + 2 * (C.S + C.τ + 1)) * a.length := Nat.mul_le_mul_right _ (by omega)
      exact ⟨by omega, fun _ => by omega⟩
  refine ⟨fun c hc z hz hf => ?_, L'.length + D₃.length + v'.length - (C.S + C.τ + 1) * a.length,
    fun c hc U z V heq hf hg' => ?_, ?_⟩
  · rw [hrun, hword] at hz
    obtain ⟨U, V, hUV⟩ := hz
    exact (cases c hc U z V hUV.symm hf).1
  · rw [hrun, hword] at heq
    exact (cases c hc U z V heq hf).2 hg'
  · intro c' hc' hall Pc xc kc yc Sc bc hoc L'' D'' hPc hside
    rw [hrun] at hc' hoc
    have hcc' : c < c' := hall c (by rw [take_succ_getD σ hi]; exact List.mem_append_right _ (List.mem_singleton_self _))
    have n1 := hnext c' hc' hcc' hoc
    have hwc := TState.occ_word hoc
    rw [hword] at hwc
    by_contra hlt
    push Not at hlt
    have hql := congrArg List.length hvq
    simp only [List.length_append] at n1 hql
    set B' := L' ++ D₃ ++ v' ++ E₃ ++ R' with hB'
    have e1 : B' = L'' ++ D'' ++ ((xc ++ kc ++ yc) ++ Sc) := by
      rw [hwc, hPc]; simp only [List.append_assoc]
    have e2 : B' = (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
      rw [hB']; simp only [List.append_assoc]
    have hPcl := congrArg List.length hPc
    have hBl := congrArg List.length e1
    simp only [List.length_append] at hPcl hBl
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ = max L''.length (L'.length + D₃.length) := ⟨_, rfl⟩
    obtain ⟨lam, hlam⟩ : ∃ lam, lam = L'.length + D₃.length + qj.length - i₀ := ⟨_, rfl⟩
    have hlamS : C.S * a.length ≤ lam := by omega
    have hin1 : win B' i₀ lam <:+: D'' :=
      win_in e1 (by omega) (by omega)
    have hin2 : win B' i₀ lam <:+: v' :=
      win_in e2 (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
    have := CanAlt.frac_in_side hC hside hia (S71.fracPower_infix hfv' hin2) hin1
    rw [win_length (by omega), winv_length] at this
    omega

theorem runInv_all (hC : C.Axioms) {W : List α} (H : C.WordHyp θ W) {σ : List ℕ}
    (hσs : σ.Pairwise (· < ·)) (hσl : ∀ c ∈ σ, c ∈ (TState.ofWord C θ W).labels) {N M : ℕ}
    (hW : ∀ c ∈ C.Root, ∀ z, z <:+: W → FracPower c z → z.length ≤ N * c.length)
    (hμ : ∀ c ∈ σ, ∀ {P0 x0 k y S b0 : List α}, (TState.ofWord C θ W).Occ C c P0 x0 k y S b0 →
      C.n * b0.length < 2 * (x0 ++ k ++ y).length + 2 * C.S * b0.length +
        4 * ((C.S + C.τ + 1) * b0.length))
    (hM1 : 2 * N + 2 * (C.S + C.τ + 1) ≤ M) (hM2 : C.n + 12 * C.S + 6 * C.τ + 6 ≤ M) :
    ∀ i, i ≤ σ.length → RunInv C θ W σ M i := by
  intro i
  induction i with
  | zero => intro _; exact runInv_zero hC hW hM1
  | succ i ih =>
    intro hi
    exact runInv_succ hC H hσs hσl hW hμ hM1 hM2 (by omega) (ih (by omega))

theorem run_bound (hC : C.Axioms) {W : List α} (H : C.WordHyp θ W) {σ : List ℕ}
    (hσs : σ.Pairwise (· < ·)) (hσl : ∀ c ∈ σ, c ∈ (TState.ofWord C θ W).labels) {N M : ℕ}
    (hW : ∀ c ∈ C.Root, ∀ z, z <:+: W → FracPower c z → z.length ≤ N * c.length)
    (hμ : ∀ c ∈ σ, ∀ {P0 x0 k y S b0 : List α}, (TState.ofWord C θ W).Occ C c P0 x0 k y S b0 →
      C.n * b0.length < 2 * (x0 ++ k ++ y).length + 2 * C.S * b0.length +
        4 * ((C.S + C.τ + 1) * b0.length))
    (hM1 : 2 * N + 2 * (C.S + C.τ + 1) ≤ M) (hM2 : C.n + 12 * C.S + 6 * C.τ + 6 ≤ M)
    (j : ℕ) (hj : j ≤ σ.length) :
    ∀ c ∈ C.Root, ∀ z, z <:+: ((TState.ofWord C θ W).run C (σ.take j)).word → FracPower c z →
      2 * z.length < (M + 2 * (C.S + C.τ + 1)) * c.length :=
  (runInv_all hC H hσs hσl hW hμ hM1 hM2 j hj).1

theorem runWordHyp_of (hC : C.Axioms) {X : List α} (H : C.WordHyp θ X) (lam m : ℕ → ℕ)
    (tie : ℕ → Bool) {N M : ℕ}
    (hW : ∀ c ∈ C.Root, ∀ z, z <:+: X → FracPower c z → z.length ≤ N * c.length)
    (hM1 : 2 * N + 2 * (C.S + C.τ + 1) ≤ M) (hM2 : C.n + 12 * C.S + 6 * C.τ + 6 ≤ M)
    (hMn : M + 2 * (C.S + C.τ + 1) + 2 * C.semiDepth θ ≤ 2 * C.n) :
    RunWordHyp C θ lam m tie X := by
  intro j hj
  have hσs := canCfgW_sorted hC H lam m tie
  have hσl : ∀ c ∈ C.canCfgW θ lam m tie X, c ∈ (TState.ofWord C θ X).labels :=
    fun c hc => mem_labels_of_canCfg hc
  have hb := run_bound hC H hσs hσl hW
    (fun c hc P0 x0 k y S b0 ho => P719a.turned_big hC H tie hc ho) hM1 hM2 j hj
  have K : TC.Std C := ⟨hC, H.S_pos, H.S_le, H.τ_le⟩
  refine ⟨(TState.invG_run K.ax K.S1 K.Sle K.τS _ _ (TState.ofWord_invG hC H)).1, H.θ_low,
    fun P u S a hA hM ha hf _ => ?_, H.S_pos, H.S_le, H.τ_le⟩
  have h1 := hb a ha u (by rw [hA]; exact ⟨P, S, rfl⟩) hf
  have h2 : (M + 2 * (C.S + C.τ + 1) + 2 * C.semiDepth θ) * a.length ≤ 2 * C.n * a.length :=
    Nat.mul_le_mul_right _ hMn
  have e1 : (M + 2 * (C.S + C.τ + 1) + 2 * C.semiDepth θ) * a.length =
      (M + 2 * (C.S + C.τ + 1)) * a.length + 2 * (C.semiDepth θ * a.length) := by ring
  have e2 : 2 * C.n * a.length = 2 * (C.n * a.length) := by ring
  omega

end Run

section Tower

variable {m n τ k : ℕ}

theorem runWordHypR_of_scan (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 2 ≤ τ)
    (hn : 36 * τ + 16 ≤ n) (tieW : Wd m → ℕ → Bool) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ))) :
    RunWordHypR T tieW X := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) hτ (by omega)).1
  have hSτ : (RankR.ctxR T).S = (RankR.ctxR T).τ := by rw [RankR.ctxR_S, RankR.ctxR_τ]
  have H : (RankR.ctxR T).WordHyp (5 * τ + 3) X :=
    S71c.wordHyp_of_scan hSτ (by rw [RankR.ctxR_τ]; omega) (by
      rw [RankR.ctxR_τ, RankR.ctxR_n]; push_cast; linarith) hX
  have hNc : (((n - (11 * τ + 6) : ℕ)) : ℚ) = (n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega)]
  have hW : ∀ c ∈ (RankR.ctxR T).Root, ∀ z, z <:+: X → FracPower c z →
      z.length ≤ (n - (11 * τ + 6)) * c.length := by
    intro c hc z hz hf
    have h := hX.2 c hc z hz hf
    rw [← hNc] at h
    exact_mod_cast h
  refine runWordHyp_of hC H _ _ _ hW (M := 2 * (n - (11 * τ + 6)) + 2 * ((RankR.ctxR T).S +
    (RankR.ctxR T).τ + 1)) le_rfl ?_ ?_
  · rw [RankR.ctxR_n, RankR.ctxR_S, RankR.ctxR_τ]; omega
  · rw [RankCtx.semiDepth_eq _ (by rw [RankR.ctxR_S, RankR.ctxR_τ]; omega), RankR.ctxR_n,
      RankR.ctxR_S, RankR.ctxR_τ]
    omega

end Tower

end TurnProp

end BurnsideOdd
