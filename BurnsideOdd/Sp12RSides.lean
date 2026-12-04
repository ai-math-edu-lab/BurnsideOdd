import BurnsideOdd.Sp12RHat
import BurnsideOdd.Rank2L
import BurnsideOdd.Rank2P
import BurnsideOdd.Sp12XTwoSep

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12R

open Low RankR Ind RankCtx S71 S71b S71c L510

variable {m n : ℕ}

theorem syll_split : ∀ {w : Wd m}, FreeGroup.IsReduced w → ¬ P719a.Lr w →
    ∃ g x0 y0 N, 1 ≤ g ∧ y0.1 ≠ x0.1 ∧ w = List.replicate g x0 ++ y0 :: N := by
  intro w
  induction w with
  | nil => intro _ h; exact absurd (fun a ha => by simp at ha) h
  | cons c w ih =>
    intro hr h
    cases w with
    | nil => exact absurd (fun a ha b hb => by simp at ha hb; rw [ha, hb]) h
    | cons c' w' =>
      by_cases e : c' = c
      · subst e
        have hr' : FreeGroup.IsReduced (c' :: w') := FreeGroup.IsReduced.infix hr ⟨[c'], [], by simp⟩
        have h' : ¬ P719a.Lr (c' :: w') := by
          intro hl
          apply h
          intro a ha b hb
          have ha' : a ∈ c' :: w' := by
            rcases List.mem_cons.mp ha with rfl | ha
            · simp
            · exact ha
          have hb' : b ∈ c' :: w' := by
            rcases List.mem_cons.mp hb with rfl | hb
            · simp
            · exact hb
          exact hl a ha' b hb'
        obtain ⟨g, x0, y0, N, hg, hxy, he⟩ := ih hr' h'
        have hx : x0 = c' := by
          obtain ⟨g0, rfl⟩ : ∃ g0, g = g0 + 1 := ⟨g - 1, by omega⟩
          simp [List.replicate_succ] at he
          exact he.1.symm
        subst hx
        exact ⟨g + 1, x0, y0, N, by omega, hxy, by rw [List.replicate_succ, List.cons_append, he]⟩
      · refine ⟨1, c, c', w', le_rfl, ?_, by simp⟩
        intro hg
        have h2 := FreeGroup.IsReduced.infix hr (show [c, c'] <:+: c :: c' :: w' from ⟨[], w', by simp⟩)
        simp [FreeGroup.IsReduced] at h2
        exact e (Prod.ext hg (h2 hg.symm).symm)

section Transfer

open Blk

variable (T : TowerFull m n 12 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = can1 n X)

variable {ι : Type*} [DecidableEq ι]

include hT hcan1 in
theorem hat_transfer_syll (odd : n % 2 = 1) (hn : 449 ≤ n)
    {s t : TState ι (Fin m × Bool)} (hs : s.InvG (ctxR T))
    (hnd : s.labels.Nodup) (ht : t.InvG (ctxR T)) (hndt : t.labels.Nodup) (hBs : s.Bounded (ctxR T))
    {D : ι → Prop} {Z : Wd m} (h : PSim (ctxR T) s t D Z) {γ : List ι} (hγ : γ.Nodup)
    (hγD : ∀ a ∈ γ, D a) {mL : ι} (hm : D mL) (hmγ : mL ∉ γ)
    (hbefγ : ∀ ℓ ∈ γ, Before ℓ mL s.labels)
    {P₀ x₀ k₀ y₀ S₀ b₀ x₀' k₀' y₀' S₀' b₀' : Wd m} (ho₀ : s.Occ (ctxR T) mL P₀ x₀ k₀ y₀ S₀ b₀)
    (ho₀' : t.Occ (ctxR T) mL P₀ x₀' k₀' y₀' S₀' b₀')
    {Z₁ Z₂ : Wd m} {x0 y0 : Fin m × Bool} {g : ℕ} (hg : 1 ≤ g) (hxy : y0.1 ≠ x0.1)
    (hS₀ : S₀ = List.replicate g x0 ++ y0 :: Z₁)
    (hS₀' : S₀' = List.replicate g x0 ++ y0 :: Z₂)
    {P x k y S b x' k' y' S' b' : Wd m} (ho : (s.run (ctxR T) γ).Occ (ctxR T) mL P x k y S b)
    (ho' : (t.run (ctxR T) γ).Occ (ctxR T) mL P x' k' y' S' b') (hu : x ++ k ++ y = x' ++ k' ++ y')
    {P₁ w₁ S₁ P₂ w₂ S₂ : Wd m}
    (H₁ : (ctxR T).HatOcc P (x ++ k ++ y) S P₁ w₁ S₁) (H₂ : (ctxR T).HatOcc P (x' ++ k' ++ y') S' P₂ w₂ S₂) :
    w₂ = w₁ := by
  have K : TC.Std (ctxR T) := ctxR_std T (by omega) (by omega)
  have hms : mL ∈ s.labels := (h.mem mL hm).1
  have hmt : mL ∈ t.labels := (h.mem mL hm).2
  have hnosucc : ∀ ℓ ∈ γ, succOf mL s.labels ≠ some ℓ := fun ℓ hℓ e =>
    before_asymm _ hnd (before_of_succOf _ e) (hbefγ ℓ hℓ)
  obtain ⟨ek, eyS⟩ := run_keep_right K γ s hs hnd hγ hmγ hbefγ ho₀ ho
  obtain ⟨Pr, xr, yr, Sr, br, hor, -, -, -, -, hyr⟩ :=
    TState.occ_run K.ax K.S1 K.Sle K.τS hγ hmγ s hs ho₀
  obtain ⟨-, -, -, hyy, -, -⟩ := TState.occ_unique K.ax ho hor
  have hyl : y.length = y₀.length := by rw [hyy]; exact hyr hnosucc
  obtain ⟨-, hSS⟩ := List.append_inj eyS hyl
  have hbefγt : ∀ ℓ ∈ γ, Before ℓ mL t.labels := by
    intro ℓ hℓ
    obtain ⟨Pℓ, xℓ, kℓ, yℓ, Sℓ, bℓ, hoℓ⟩ := TState.occ_exists hs (h.mem ℓ (hγD ℓ hℓ)).1
    obtain ⟨-, xℓ', kℓ', yℓ', Sℓ', bℓ', hoℓ', -⟩ := h.occ ℓ (hγD ℓ hℓ) Pℓ xℓ kℓ yℓ Sℓ bℓ hoℓ
    have hne : ℓ ≠ mL := fun e => hmγ (e ▸ hℓ)
    exact TC.before_transfer K hs hnd ht hndt (hbefγ ℓ hℓ) (h.mem ℓ (hγD ℓ hℓ)).2 hmt hne hoℓ
      ho₀ hoℓ' ho₀'
  have hnosucct : ∀ ℓ ∈ γ, succOf mL t.labels ≠ some ℓ := fun ℓ hℓ e =>
    before_asymm _ hndt (before_of_succOf _ e) (hbefγt ℓ hℓ)
  obtain ⟨ek', eyS'⟩ := run_keep_right K γ t ht hndt hγ hmγ hbefγt ho₀' ho'
  obtain ⟨Pr', xr', yr', Sr', br', hor', -, -, -, -, hyr'⟩ :=
    TState.occ_run K.ax K.S1 K.Sle K.τS hγ hmγ t ht ho₀'
  obtain ⟨-, -, -, hyy', -, -⟩ := TState.occ_unique K.ax ho' hor'
  have hyl' : y'.length = y₀'.length := by rw [hyy']; exact hyr' hnosucct
  obtain ⟨-, hSS'⟩ := List.append_inj eyS' hyl'
  obtain ⟨hM, hcr, hfc, hkc⟩ := occAux_data _ _ _ ho
  have hA : P ++ (x ++ k ++ y) ++ S ∈ (ctxR T).Can := by
    rw [← TState.occ_word ho]
    exact (TState.invG_run K.ax K.S1 K.Sle K.τS γ s hs).1
  have h1 : ((ctxR T).τ + 1) * b.length ≤ (x ++ k ++ y).length := by
    simp only [List.length_append]
    omega
  have hμ := mu_run K.ax K.S1 K.Sle K.τS hs hnd hBs ho₀ hγ hmγ ho
  have hA₂ : P ++ (x' ++ k' ++ y') ++ S' ∈ (ctxR T).Can := by
    rw [← TState.occ_word ho']
    exact (TState.invG_run K.ax K.S1 K.Sle K.τS γ t ht).1
  rw [hSS, hS₀] at hA hM H₁
  rw [hSS', hS₀', ← hu] at H₂ hA₂
  exact hat_local_right_syll T hT hcan1 odd hn hg hxy hA hA₂ hM hcr hfc h1 hμ H₁ H₂

end Transfer

section Sides

open Thin

variable (T : TowerFull m n 12 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = can1 n X)

include hT hcan1 in
theorem side_dir_syll (odd : n % 2 = 1) (hn : 449 ≤ n) {s t : TState ℕ (Fin m × Bool)}
    (hs : s.InvG (ctxR T)) (hnd : s.labels.Nodup) (ht : t.InvG (ctxR T)) (hndt : t.labels.Nodup)
    (hBs : s.Bounded (ctxR T)) (hBt : t.Bounded (ctxR T)) {D : ℕ → Prop} {Z : Wd m}
    (h : PSim (ctxR T) s t D Z) {W : List ℕ}
    (hWD : ∀ c ∈ W, D c) {ℓ : ℕ} (hℓ : ℓ ∈ W) (hbef : ∀ c ∈ W, c ≠ ℓ → Before c ℓ s.labels)
    {P₀ x₀ k₀ y₀ S₀ b₀ x₀' k₀' y₀' S₀' b₀' : Wd m} (ho₀ : s.Occ (ctxR T) ℓ P₀ x₀ k₀ y₀ S₀ b₀)
    (ho₀' : t.Occ (ctxR T) ℓ P₀ x₀' k₀' y₀' S₀' b₀')
    {Z₁ Z₂ : Wd m} {x0 y0 : Fin m × Bool} {g : ℕ} (hg : 1 ≤ g) (hxy : y0.1 ≠ x0.1)
    (hS₀ : S₀ = List.replicate g x0 ++ y0 :: Z₁) (hS₀' : S₀' = List.replicate g x0 ++ y0 :: Z₂)
    {ρ : List ℕ} (nρ : ρ.Nodup) (hρ : ∀ c ∈ ρ, c ∈ W) {i : ℕ} (hi : i ∈ W) {z : Wd m}
    {B : ℕ} (hz : s.Side (ctxR T) ρ i z B) : t.Side (ctxR T) ρ i z B := by
  have K : TC.Std (ctxR T) := ctxR_std T (by omega) (by omega)
  have hSτ : (ctxR T).S ≤ (ctxR T).τ := by rw [ctxR_S, ctxR_τ]
  have hρD : ∀ c ∈ ρ, D c := fun c hc => hWD c (hρ c hc)
  by_cases hℓρ : ℓ ∈ ρ
  · by_cases hiℓ : i = ℓ
    · subst hiℓ
      rw [TState.side_of_mem hℓρ] at hz
      obtain ⟨P, x, k, y, S, b, P', S', ho, hH, hB⟩ := hz
      have hγ := nρ.erase i
      have hiγ : i ∉ ρ.erase i := not_mem_erase_self nρ i
      have hγD : ∀ c ∈ ρ.erase i, D c := fun c hc => hρD c (List.mem_of_mem_erase hc)
      have hbefγ : ∀ c ∈ ρ.erase i, Before c i s.labels := fun c hc =>
        hbef c (hρ c (List.mem_of_mem_erase hc)) (fun e => hiγ (e ▸ hc))
      obtain ⟨Z', h'⟩ := psim_run K (ρ.erase i) hs hnd ht hndt h hγ hγD
        (fun c hc => ⟨i, hWD i hℓ, hiγ, hbefγ c hc⟩)
      obtain ⟨-, x', k', y', S₂, b', ho', hu⟩ := h'.occ i ⟨hWD i hℓ, hiγ⟩ P x k y S b ho
      obtain ⟨z', B', hz'⟩ := TState.side_exists K.ax K.S1 K.Sle K.τS ht hndt hBt
        (h.mem i (hWD i hℓ)).2 nρ
      rw [TState.side_of_mem hℓρ] at hz'
      obtain ⟨Q, x₂, k₂, y₂, S₃, b₂, Q', T', ho₂, hH₂, -⟩ := hz'
      obtain ⟨eQ, ex, ek, ey, eS, -⟩ := TState.occ_unique K.ax ho' ho₂
      subst eQ ex ek ey eS
      have hzz := hat_transfer_syll T hT hcan1 odd hn hs hnd ht hndt hBs h hγ hγD (hWD i hℓ) hiγ
        hbefγ ho₀ ho₀' hg hxy hS₀ hS₀' ho ho' hu hH hH₂
      subst hzz
      obtain ⟨-, hbr, hfb, hkb⟩ := occAux_data _ _ _ ho
      obtain ⟨-, hbr', hfb', -⟩ := occAux_data _ _ _ ho'
      have hbb : b'.length = b.length := K.ax.root_length_eq hbr hbr' hfb
        (by rw [hu]; exact hfb') (by simp only [List.length_append]; omega)
      rw [TState.side_of_mem hℓρ]
      exact ⟨P, x', k', y', S₂, b', Q', T', ho', hH₂, by rw [hB, hbb]⟩
    · exact side_transfer_last K hSτ hs hnd ht hndt hBs hBt h nρ hρD hℓρ
        (fun b hb hbne => hbef b (hρ b hb) hbne) (hWD i hi) (hbef i hi hiℓ) hz
  · by_cases hiℓ : i = ℓ
    · subst hiℓ
      exact side_transfer_unturned K hs hnd ht hndt h nρ hρD
        (fun c hc => ⟨i, hWD i hℓ, hℓρ, hbef c (hρ c hc) (fun e => hℓρ (e ▸ hc))⟩)
        (hWD i hℓ) hℓρ hz
    · exact L510.side_transfer K hs hnd ht hndt hBs hBt h nρ hρD (hWD ℓ hℓ) hℓρ
        (fun c hc => hbef c (hρ c hc) (fun e => hℓρ (e ▸ hc))) (hWD i hi) (hbef i hi hiℓ) hz

private theorem drop_after {X R P w S : Wd m} (h : X ++ R = P ++ w ++ S)
    (lt : P.length + w.length ≤ X.length) : S = X.drop (P.length + w.length) ++ R := by
  have e1 : S = (P ++ w ++ S).drop (P ++ w).length := by rw [List.drop_left]
  rw [e1, ← h, List.drop_append_of_le_length (by simp only [List.length_append]; omega),
    List.length_append]

include hT hcan1 in
theorem prefix_sides (odd : n % 2 = 1) (hn : 449 ≤ n) {X R R' : Wd m}
    (H : (ctxR T).WordHyp 63 (X ++ R)) (H' : (ctxR T).WordHyp 63 (X ++ R'))
    {W T₁ T₂ : List ℕ}
    (e₁ : (TState.ofWord (ctxR T) 63 (X ++ R)).labels = W ++ T₁)
    (e₂ : (TState.ofWord (ctxR T) 63 (X ++ R')).labels = W ++ T₂)
    (en : ∀ i ∈ W, EndIn (ctxR T) 63 (X ++ R) X i)
    {z : ℕ} (zW : z ∈ W) (zmax : ∀ i ∈ W, i ≤ z) {v : Wd m}
    (ov : OccAt (ctxR T) 63 (X ++ R) z v)
    (two : ¬ P719a.Lr (X.drop (z + v.length))) :
    SideEqOn ((TState.ofWord (ctxR T) 63 (X ++ R)).sys (ctxR T))
      ((TState.ofWord (ctxR T) 63 (X ++ R')).sys (ctxR T)) (· ∈ W) := by
  classical
  have K : TC.Std (ctxR T) := ctxR_std T (by omega) (by omega)
  have sim := psim_ofWord K.ax H H'
  have sim' := psim_ofWord K.ax H' H
  have D₁ : ∀ i ∈ W, InX (ctxR T) 63 (X ++ R) X i := fun i hi => inX_of_endIn K.ax H (en i hi)
  have D₂ : ∀ i ∈ W, InX (ctxR T) 63 (X ++ R') X i := fun i hi =>
    inX_of_endIn K.ax H' (en i hi).transfer
  have zm : z ∈ (TState.ofWord (ctxR T) 63 (X ++ R)).labels := by
    rw [e₁]; exact List.mem_append_left _ zW
  obtain ⟨P₀, x, k₀, y, S₀, b₀, o⟩ := TState.occ_exists (TState.ofWord_invG K.ax H) zm
  obtain ⟨-, x', k', y', S₁, b', o', eu⟩ := sim.occ z (D₁ _ zW) P₀ x k₀ y S₀ b₀ o
  obtain ⟨pz, long⟩ := TState.ofWord_occ K.ax H o
  obtain ⟨-, long'⟩ := TState.ofWord_occ K.ax H' o'
  have hv : v = x ++ k₀ ++ y := OccAt.unique ov ⟨P₀, S₀, long, pz⟩
  have hlt : z + v.length < X.length := by
    obtain ⟨u', S', hl, hlt⟩ := en z zW
    have hu' : u' = v := OccAt.unique ⟨_, S', hl, by rw [List.length_take]; have := ov.end_le; omega⟩ ov
    rw [← hu']; exact hlt
  have nX : FreeGroup.IsReduced (X.drop (z + v.length)) :=
    FreeGroup.IsReduced.infix ((Rank2.mem_Can_ctxR1 T hcan1 odd (by omega)).mp H.can).1
      ((List.drop_suffix _ _).isInfix.trans (List.prefix_append X R).isInfix)
  obtain ⟨g, x0, y0, N, hg, hxy, hN⟩ := syll_split nX two
  have hS₀ : S₀ = List.replicate g x0 ++ y0 :: (N ++ R) := by
    rw [drop_after long.1 (by rw [pz, ← hv]; omega), pz, ← hv, hN]; simp
  have hS₁ : S₁ = List.replicate g x0 ++ y0 :: (N ++ R') := by
    rw [drop_after long'.1 (by rw [pz, ← eu, ← hv]; omega), pz, ← eu, ← hv, hN]; simp
  have ord₁ := TState.ofWord_sorted K.ax H
  have ord₂ := TState.ofWord_sorted K.ax H'
  have bef {J : Wd m} {tail : List ℕ} (ord : (TState.ofWord (ctxR T) 63 (X ++ J)).labels.Pairwise (· < ·))
      (l : (TState.ofWord (ctxR T) 63 (X ++ J)).labels = W ++ tail) (i) (hi : i ∈ W) (ne : i ≠ z) :
      Before i z (TState.ofWord (ctxR T) 63 (X ++ J)).labels :=
    (before_iff_lt _ ord (l ▸ List.mem_append_left _ hi) (l ▸ List.mem_append_left _ zW)).mpr
      (lt_of_le_of_ne (zmax i hi) ne)
  intro ρ nd sub i hi v₀ B
  constructor
  · exact side_dir_syll T hT hcan1 odd hn (TState.ofWord_invG K.ax H) (TState.ofWord_nodup K.ax H)
      (TState.ofWord_invG K.ax H') (TState.ofWord_nodup K.ax H') (TState.ofWord_bounded K.ax H)
      (TState.ofWord_bounded K.ax H') sim D₁ zW (bef ord₁ e₁) o o' hg hxy hS₀ hS₁ nd sub hi
  · exact side_dir_syll T hT hcan1 odd hn (TState.ofWord_invG K.ax H') (TState.ofWord_nodup K.ax H')
      (TState.ofWord_invG K.ax H) (TState.ofWord_nodup K.ax H) (TState.ofWord_bounded K.ax H')
      (TState.ofWord_bounded K.ax H) sim' D₂ zW (bef ord₂ e₂) o' o hg hxy hS₁ hS₀ nd sub hi

end Sides

end BurnsideOdd.Sp12R
