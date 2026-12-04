import BurnsideOdd.Sp12AHLoc
import BurnsideOdd.Sp12VMatched
import BurnsideOdd.Sp12WFinal2

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AH

open RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C Sp12D Sp12X Sp12Y Sp12Z Sp12R L510 Low Blk

variable {m n : ℕ}

def HatSplitW (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 12 1) {P₀ P₁ x₀ x₁ K R₀ R₁ b₀ b₁ : Wd m},
    P₀ ++ (x₀ ++ K) ++ R₀ ∈ (ctxR s.val).Can → P₀ ++ (x₀ ++ K) ++ R₁ ∈ (ctxR s.val).Can →
    P₁ ++ (x₁ ++ K) ++ R₀ ∈ (ctxR s.val).Can → P₁ ++ (x₁ ++ K) ++ R₁ ∈ (ctxR s.val).Can →
    (ctxR s.val).MaxOcc P₀ (x₀ ++ K) R₀ → (ctxR s.val).MaxOcc P₀ (x₀ ++ K) R₁ →
    (ctxR s.val).MaxOcc P₁ (x₁ ++ K) R₀ → (ctxR s.val).MaxOcc P₁ (x₁ ++ K) R₁ →
    b₀ ∈ (ctxR s.val).Root → FracPower b₀ (x₀ ++ K) → ((ctxR s.val).τ + 1) * b₀.length ≤ K.length →
    (x₀ ++ K).length + (2 * (ctxR s.val).S + (ctxR s.val).τ + 1) * b₀.length ≤ (ctxR s.val).n * b₀.length →
    b₁ ∈ (ctxR s.val).Root → FracPower b₁ (x₁ ++ K) → ((ctxR s.val).τ + 1) * b₁.length ≤ K.length →
    (x₁ ++ K).length + (2 * (ctxR s.val).S + (ctxR s.val).τ + 1) * b₁.length ≤ (ctxR s.val).n * b₁.length →
    ∀ {Q₀₀ w₀₀ U₀₀ Q₀₁ w₀₁ U₀₁ Q₁₀ w₁₀ U₁₀ Q₁₁ w₁₁ U₁₁ : Wd m},
      (ctxR s.val).HatOcc P₀ (x₀ ++ K) R₀ Q₀₀ w₀₀ U₀₀ → (ctxR s.val).HatOcc P₀ (x₀ ++ K) R₁ Q₀₁ w₀₁ U₀₁ →
      (ctxR s.val).HatOcc P₁ (x₁ ++ K) R₀ Q₁₀ w₁₀ U₁₀ → (ctxR s.val).HatOcc P₁ (x₁ ++ K) R₁ Q₁₁ w₁₁ U₁₁ →
      (w₀₀ = w₁₀ ↔ w₀₁ = w₁₁) ∧ w₀₀.length + w₁₁.length = w₁₀.length + w₀₁.length

section Sides

variable (T : TowerFull m n 12 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = can1 n X)

variable {ι : Type*} [DecidableEq ι]

theorem side_hat_data (hn : 449 ≤ n)
    {s t : TState ι (Fin m × Bool)} (hs : s.InvG (ctxR T))
    (hnd : s.labels.Nodup) (ht : t.InvG (ctxR T)) (hndt : t.labels.Nodup) (hBs : s.Bounded (ctxR T))
    {D : ι → Prop} {Z : Wd m} (h : PSim (ctxR T) s t D Z) {mL : ι} (hm : D mL)
    {P₀ x₀ k₀ y₀ S₀ b₀ x₀' k₀' y₀' S₀' b₀' : Wd m} (ho₀ : s.Occ (ctxR T) mL P₀ x₀ k₀ y₀ S₀ b₀)
    (ho₀' : t.Occ (ctxR T) mL P₀ x₀' k₀' y₀' S₀' b₀')
    {ρ : List ι} (nρ : ρ.Nodup) (hρD : ∀ c ∈ ρ, D c) (hmρ : mL ∈ ρ)
    (bef : ∀ c ∈ ρ, c ≠ mL → Before c mL s.labels)
    {w w' : Wd m} {B B' : ℕ} (hz : s.Side (ctxR T) ρ mL w B) (hz' : t.Side (ctxR T) ρ mL w' B') :
    ∃ (P x b Q₁ U₁ Q₂ U₂ : Wd m),
      P ++ (x ++ (k₀ ++ y₀)) ++ S₀ ∈ (ctxR T).Can ∧ P ++ (x ++ (k₀ ++ y₀)) ++ S₀' ∈ (ctxR T).Can ∧
      (ctxR T).MaxOcc P (x ++ (k₀ ++ y₀)) S₀ ∧ (ctxR T).MaxOcc P (x ++ (k₀ ++ y₀)) S₀' ∧
      b ∈ (ctxR T).Root ∧ FracPower b (x ++ (k₀ ++ y₀)) ∧
      ((ctxR T).τ + 1) * b.length ≤ (k₀ ++ y₀).length ∧
      (x ++ (k₀ ++ y₀)).length + (2 * (ctxR T).S + (ctxR T).τ + 1) * b.length ≤ (ctxR T).n * b.length ∧
      (ctxR T).HatOcc P (x ++ (k₀ ++ y₀)) S₀ Q₁ w U₁ ∧ (ctxR T).HatOcc P (x ++ (k₀ ++ y₀)) S₀' Q₂ w' U₂ := by
  have K : TC.Std (ctxR T) := ctxR_std T (by omega) (by omega)
  rw [TState.side_of_mem hmρ] at hz hz'
  obtain ⟨P, x, k, y, S, b, P', S', ho, hH, -⟩ := hz
  obtain ⟨Q, x₂, k₂, y₂, S₃, b₂, Q', T', ho₂, hH₂, -⟩ := hz'
  have hγ := nρ.erase mL
  have hmγ : mL ∉ ρ.erase mL := not_mem_erase_self nρ mL
  have hγD : ∀ c ∈ ρ.erase mL, D c := fun c hc => hρD c (List.mem_of_mem_erase hc)
  have hbefγ : ∀ c ∈ ρ.erase mL, Before c mL s.labels := fun c hc =>
    bef c (List.mem_of_mem_erase hc) (fun e => hmγ (e ▸ hc))
  obtain ⟨Z', h'⟩ := psim_run K (ρ.erase mL) hs hnd ht hndt h hγ hγD
    (fun c hc => ⟨mL, hm, hmγ, hbefγ c hc⟩)
  obtain ⟨-, x', k', y', S₂, b', ho', hu⟩ := h'.occ mL ⟨hm, hmγ⟩ P x k y S b ho
  obtain ⟨eQ, ex, ek, ey, eS, -⟩ := TState.occ_unique K.ax ho' ho₂
  subst eQ ex ek ey eS
  have hnosucc : ∀ ℓ ∈ ρ.erase mL, succOf mL s.labels ≠ some ℓ := fun ℓ hℓ e =>
    before_asymm _ hnd (before_of_succOf _ e) (hbefγ ℓ hℓ)
  obtain ⟨ek, eyS⟩ := run_keep_right K (ρ.erase mL) s hs hnd hγ hmγ hbefγ ho₀ ho
  obtain ⟨Pr, xr, yr, Sr, br, hor, -, -, -, -, hyr⟩ :=
    TState.occ_run K.ax K.S1 K.Sle K.τS hγ hmγ s hs ho₀
  obtain ⟨-, -, -, hyy, -, -⟩ := TState.occ_unique K.ax ho hor
  have hyl : y.length = y₀.length := by rw [hyy]; exact hyr hnosucc
  obtain ⟨hyy0, hSS⟩ := List.append_inj eyS hyl
  have hbefγt : ∀ ℓ ∈ ρ.erase mL, Before ℓ mL t.labels := by
    intro ℓ hℓ
    obtain ⟨Pℓ, xℓ, kℓ, yℓ, Sℓ, bℓ, hoℓ⟩ := TState.occ_exists hs (h.mem ℓ (hγD ℓ hℓ)).1
    obtain ⟨-, xℓ', kℓ', yℓ', Sℓ', bℓ', hoℓ', -⟩ := h.occ ℓ (hγD ℓ hℓ) Pℓ xℓ kℓ yℓ Sℓ bℓ hoℓ
    have hne : ℓ ≠ mL := fun e => hmγ (e ▸ hℓ)
    exact TC.before_transfer K hs hnd ht hndt (hbefγ ℓ hℓ) (h.mem ℓ (hγD ℓ hℓ)).2
      (h.mem mL hm).2 hne hoℓ ho₀ hoℓ' ho₀'
  have hnosucct : ∀ ℓ ∈ ρ.erase mL, succOf mL t.labels ≠ some ℓ := fun ℓ hℓ e =>
    before_asymm _ hndt (before_of_succOf _ e) (hbefγt ℓ hℓ)
  obtain ⟨-, eyS'⟩ := run_keep_right K (ρ.erase mL) t ht hndt hγ hmγ hbefγt ho₀' ho'
  obtain ⟨Pr', xr', yr', Sr', br', hor', -, -, -, -, hyr'⟩ :=
    TState.occ_run K.ax K.S1 K.Sle K.τS hγ hmγ t ht ho₀'
  obtain ⟨-, -, -, hyy', -, -⟩ := TState.occ_unique K.ax ho' hor'
  have hyl' : y'.length = y₀'.length := by rw [hyy']; exact hyr' hnosucct
  obtain ⟨-, hSS'⟩ := List.append_inj eyS' hyl'
  obtain ⟨hM, hcr, hfc, hkc⟩ := occAux_data _ _ _ ho
  obtain ⟨hM', -, -, -⟩ := occAux_data _ _ _ ho'
  have hA : P ++ (x ++ k ++ y) ++ S ∈ (ctxR T).Can := by
    rw [← TState.occ_word ho]
    exact (TState.invG_run K.ax K.S1 K.Sle K.τS (ρ.erase mL) s hs).1
  have hA₂ : P ++ (x' ++ k' ++ y') ++ S₂ ∈ (ctxR T).Can := by
    rw [← TState.occ_word ho']
    exact (TState.invG_run K.ax K.S1 K.Sle K.τS (ρ.erase mL) t ht).1
  have hμ := mu_run K.ax K.S1 K.Sle K.τS hs hnd hBs ho₀ hγ hmγ ho
  rw [← hu] at hA₂ hM' hH₂
  rw [hSS] at hA hM hH
  rw [hSS'] at hA₂ hM' hH₂
  rw [ek, hyy0, List.append_assoc x k₀ y₀] at hA hA₂ hM hM' hH hH₂ hfc hμ
  rw [ek] at hkc
  refine ⟨P, x, b, P', S', Q', T', hA, hA₂, hM, hM', hcr, hfc, ?_, hμ, hH, hH₂⟩
  simp only [List.length_append]
  omega

end Sides

theorem side4 {ι : Type*} [DecidableEq ι] (σ₀ : Final5.Stage3 m n 12 1) (hn : 449 ≤ n) (hsp : HatSplitW m n)
    {s t : TState ι (Fin m × Bool)} (hs : s.InvG (ctxR σ₀.val))
    (hnd : s.labels.Nodup) (ht : t.InvG (ctxR σ₀.val)) (hndt : t.labels.Nodup) (hBs : s.Bounded (ctxR σ₀.val))
    {D : ι → Prop} {Z : Wd m} (h : PSim (ctxR σ₀.val) s t D Z) {mL : ι} (hm : D mL)
    {P₀ x₀ k₀ y₀ S₀ b₀ x₀' k₀' y₀' S₀' b₀' : Wd m} (ho₀ : s.Occ (ctxR σ₀.val) mL P₀ x₀ k₀ y₀ S₀ b₀)
    (ho₀' : t.Occ (ctxR σ₀.val) mL P₀ x₀' k₀' y₀' S₀' b₀')
    {ρ₀ ρ₁ : List ι} (n₀ : ρ₀.Nodup) (n₁ : ρ₁.Nodup) (D₀ : ∀ c ∈ ρ₀, D c) (D₁ : ∀ c ∈ ρ₁, D c)
    (m₀ : mL ∈ ρ₀) (m₁ : mL ∈ ρ₁)
    (bef₀ : ∀ c ∈ ρ₀, c ≠ mL → Before c mL s.labels) (bef₁ : ∀ c ∈ ρ₁, c ≠ mL → Before c mL s.labels)
    {w₁ w₁' w₂ w₂' : Wd m} {B₁ B₁' B₂ B₂' : ℕ}
    (s₁ : s.Side (ctxR σ₀.val) ρ₀ mL w₁ B₁) (s₁' : s.Side (ctxR σ₀.val) ρ₁ mL w₁' B₁')
    (s₂ : t.Side (ctxR σ₀.val) ρ₀ mL w₂ B₂) (s₂' : t.Side (ctxR σ₀.val) ρ₁ mL w₂' B₂') :
    (w₁ = w₁' ↔ w₂ = w₂') ∧ w₁.length + w₂'.length = w₁'.length + w₂.length := by
  obtain ⟨P, x, b, Q₁, U₁, Q₂, U₂, hA, hA', hM, hM', hb, hfb, hK, hμ, H₁, H₂⟩ :=
    side_hat_data σ₀.val hn hs hnd ht hndt hBs h hm ho₀ ho₀' n₀ D₀ m₀ bef₀ s₁ s₂
  obtain ⟨P', x', b', Q₁', U₁', Q₂', U₂', hB, hB', hN, hN', hb', hfb', hK', hμ', H₁', H₂'⟩ :=
    side_hat_data σ₀.val hn hs hnd ht hndt hBs h hm ho₀ ho₀' n₁ D₁ m₁ bef₁ s₁' s₂'
  exact hsp σ₀ hA hA' hB hB' hM hM' hN hN' hb hfb hK hμ hb' hfb' hK' hμ' H₁ H₂ H₁' H₂'

theorem fixed_no_transfer_adj (s : Final5.Stage3 m n 12 1) (odd : n % 2 = 1) (hn : 449 ≤ n)
    (hsp : HatSplitW m n)
    {X A P u S : Wd m}
    (scan : X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-137))
    (can : A ∈ (rankData s.val (tieCR s.val) (s.val.dec 1)).Can)
    (turn : Turned s.val (tieCR s.val) X P u S)
    {X₀ : Wd m} (pX : X₀ <+: X) (pA : X₀ <+: A)
    {z : ℕ} {v : Wd m} (ov : OccAt (ctxR s.val) 63 X z v) (hz : P.length < z)
    (zend : z + v.length < X₀.length)
    (fix₁ : OwnVerdict ((TState.ofWord (ctxR s.val) 63 X).sys (ctxR s.val)) (thr n 12) z Bool.not)
    (fix₂ : OwnVerdict ((TState.ofWord (ctxR s.val) 63 A).sys (ctxR s.val)) (thr n 12) z Bool.not)
    (adj : succOf P.length (TState.ofWord (ctxR s.val) 63 X).labels = some z) : False := by
  classical
  letI := fbOrd m
  have hT : s.val.toTower.RelSpecUpTo 1 := s.property.1
  have hcan1 : ∀ X, s.val.can 1 X = Low.can1 n X := s.property.2.2 rfl
  have K := ctxR_std s.val (by decide) (by omega)
  have hτ : (ctxR s.val).τ + 1 ≤ 63 := by rw [ctxR_τ]; norm_num
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-137+88 ≤ n; linarith) scan
  obtain ⟨H', fixed⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val (s.val.dec 1) hT odd (by decide) hn can
  have ou : OccAt (ctxR s.val) 63 X P.length u := ⟨P, S, turn.1, rfl⟩
  have hu : P.length + u.length ≤ z + v.length := occ_end_le K.ax hτ ou ov hz.le
  obtain ⟨R, rfl⟩ := pX
  obtain ⟨R', rfl⟩ := pA
  have hlong : (ctxR s.val).LongOcc 63 (X₀ ++ R) P u S := turn.1
  obtain ⟨S', hl'⟩ := L519.longOcc_common_prefix (R' := R') hlong (by omega)
  have ez : L510.EndIn (ctxR s.val) 63 (X₀ ++ R) X₀ z := by
    obtain ⟨Pz, Sz, hlz, hPz⟩ := ov
    refine ⟨v, Sz, ?_, zend⟩
    have : (X₀ ++ R).take z = Pz := by rw [hlz.1, ← hPz, List.append_assoc, List.take_left]
    rw [this]; exact hlz
  obtain ⟨V, B₁, B₂, l₁, l₂, inV⟩ := L510.longStarts_split (R' := R') ez
  have e₁ : (TState.ofWord (ctxR s.val) 63 (X₀ ++ R)).labels = (V ++ [z]) ++ B₁ := by
    rw [TState.ofWord_labels K.ax H, l₁]; simp
  have e₂ : (TState.ofWord (ctxR s.val) 63 (X₀ ++ R')).labels = (V ++ [z]) ++ B₂ := by
    rw [TState.ofWord_labels K.ax H', l₂]; simp
  have zW : z ∈ V ++ [z] := by simp
  have ord₁ := TState.ofWord_sorted K.ax H
  have ord₂ := TState.ofWord_sorted K.ax H'
  have big₁ : ∀ b ∈ B₁, z < b := by
    intro b hb
    have o := ord₁
    rw [e₁] at o
    exact (List.pairwise_append.mp o).2.2 z zW b hb
  have en : ∀ i ∈ V ++ [z], L510.EndIn (ctxR s.val) 63 (X₀ ++ R) X₀ i := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact (inV i hi).2.1
    · rw [List.mem_singleton.mp hi]; exact ez
  have zmax : ∀ i ∈ V ++ [z], i ≤ z := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact (inV i hi).1.le
    · rw [List.mem_singleton.mp hi]
  have aV : P.length ∈ V := by
    have hm : P.length ∈ (TState.ofWord (ctxR s.val) 63 (X₀ ++ R)).labels :=
      (TState.ofWord_occ_of_long K.ax H hlong).1
    rw [e₁] at hm
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h | h
      · exact h
      · have := List.mem_singleton.mp h
        omega
    · exact absurd (big₁ _ h) (by omega)
  have aW : P.length ∈ V ++ [z] := List.mem_append_left _ aV
  have az : P.length ≠ z := by omega
  have hw := Sp12V.prefix_sides_w s hn H H' e₁ e₂ en zW zmax
  have hsw : ∀ ρ : List ℕ, ρ.Nodup → (∀ c ∈ ρ, c ∈ V ++ [z]) → ∀ i ∈ V ++ [z], i ≠ z →
      ∀ (w : Wd m) (B : ℕ),
      ((TState.ofWord (ctxR s.val) 63 (X₀ ++ R)).sys (ctxR s.val)).Side ρ i w B ↔
        ((TState.ofWord (ctxR s.val) 63 (X₀ ++ R')).sys (ctxR s.val)).Side ρ i w B :=
    fun ρ nρ hρ i hi hiz w B => hw ρ nρ hρ i hi (fun e => absurd e hiz) w B
  set s₁ := TState.ofWord (ctxR s.val) 63 (X₀ ++ R) with hs₁d
  set s₂ := TState.ofWord (ctxR s.val) 63 (X₀ ++ R') with hs₂d
  have hs₁ := TState.ofWord_invG K.ax H
  have hs₂ := TState.ofWord_invG K.ax H'
  have nd₁ := TState.ofWord_nodup K.ax H
  have nd₂ := TState.ofWord_nodup K.ax H'
  have sim := psim_ofWord K.ax H H'
  have DW : ∀ i ∈ V ++ [z], InX (ctxR s.val) 63 (X₀ ++ R) X₀ i :=
    fun i hi => inX_of_endIn K.ax H (en i hi)
  have zl : z ∈ s₁.labels := by rw [e₁]; exact List.mem_append_left _ zW
  obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀, o⟩ := TState.occ_exists hs₁ zl
  obtain ⟨-, x₀', k₀', y₀', S₀', b₀', o', -⟩ := sim.occ z (DW _ zW) P₀ x₀ k₀ y₀ S₀ b₀ o
  have befaz : Before P.length z s₁.labels :=
    (before_iff_lt _ ord₁ (by rw [e₁]; exact List.mem_append_left _ aW) zl).mpr hz
  have sub2 : ∀ {ρ : List ℕ}, (∀ c ∈ ρ, c = P.length ∨ c = z) → ∀ c ∈ ρ, c ∈ V ++ [z] := by
    intro ρ hρ c hc
    rcases hρ c hc with rfl | rfl
    · exact aW
    · exact zW
  have tsub : ∀ {ρ : List ℕ}, (∀ c ∈ ρ, c = P.length ∨ c = z) →
      ∀ c ∈ toggle P.length ρ, c = P.length ∨ c = z := by
    intro ρ hρ c hc
    rcases Sp12V.mem_of_mem_toggle hc with h | h
    · exact Or.inl h
    · exact hρ c h
  have pair : ∀ {ρ : List ℕ}, ρ.Nodup → (∀ c ∈ ρ, c = P.length ∨ c = z) → z ∈ ρ →
      ∀ {w₁ w₁' w₂ w₂' : Wd m} {B₁ B₁' B₂ B₂' : ℕ},
      (s₁.sys (ctxR s.val)).Side ρ z w₁ B₁ → (s₁.sys (ctxR s.val)).Side (toggle P.length ρ) z w₁' B₁' →
      (s₂.sys (ctxR s.val)).Side ρ z w₂ B₂ → (s₂.sys (ctxR s.val)).Side (toggle P.length ρ) z w₂' B₂' →
      (w₁ = w₁' ↔ w₂ = w₂') ∧ w₁.length + w₂'.length = w₁'.length + w₂.length := by
    intro ρ nρ hρ zρ w₁ w₁' w₂ w₂' B₁ B₁' B₂ B₂' t1 t1' t2 t2'
    have bef : ∀ {ρ' : List ℕ}, (∀ c ∈ ρ', c = P.length ∨ c = z) → ∀ c ∈ ρ', c ≠ z →
        Before c z s₁.labels := by
      intro ρ' hρ' c hc hcz
      rcases hρ' c hc with rfl | rfl
      · exact befaz
      · exact absurd rfl hcz
    exact side4 s hn hsp hs₁ nd₁ hs₂ nd₂ (TState.ofWord_bounded K.ax H) sim (DW _ zW)
      o o' nρ (toggle_nodup nρ) (fun c hc => DW _ (sub2 hρ c hc))
      (fun c hc => DW _ (sub2 (tsub hρ) c hc)) zρ
      ((mem_toggle_of_ne (Ne.symm az)).mpr zρ) (bef hρ) (bef (tsub hρ)) t1 t1' t2 t2'
  have essT : ∀ {Ya Yb : SideSys ℕ (Fin m × Bool)}, Ya.Ax → Yb.Ax →
      (∀ ρ : List ℕ, ρ.Nodup → (∀ c ∈ ρ, c ∈ V ++ [z]) → ∀ i ∈ V ++ [z], (i = z → z ∉ ρ) →
        ∀ (w : Wd m) (B : ℕ), Ya.Side ρ i w B → Yb.Side ρ i w B) →
      z ∈ Yb.labels →
      (∀ {ρ : List ℕ}, ρ.Nodup → (∀ c ∈ ρ, c = P.length ∨ c = z) → z ∈ ρ →
        ∀ {w₁ w₁' w₂ w₂' : Wd m} {B₁ B₁' B₂ B₂' : ℕ},
        Ya.Side ρ z w₁ B₁ → Ya.Side (toggle P.length ρ) z w₁' B₁' →
        Yb.Side ρ z w₂ B₂ → Yb.Side (toggle P.length ρ) z w₂' B₂' → (w₁ = w₁' ↔ w₂ = w₂')) →
      Ya.EssNonIso P.length z → Yb.EssNonIso P.length z := by
    intro Ya Yb axa axb tr zlb pr E
    obtain ⟨ρ, nρ, sρ, hc⟩ := E
    refine ⟨ρ, nρ, sρ, ?_⟩
    rcases hc with ⟨w, w', B, B', s1, s2, s3⟩ | ⟨w, w', B, B', s1, s2, s3⟩
    · left
      by_cases zρ : z ∈ ρ
      · obtain ⟨w₂, B₂, t2⟩ := axb.exists_side zlb nρ
        obtain ⟨w₂', B₂', t2'⟩ := axb.exists_side zlb (toggle_nodup nρ)
        exact ⟨w₂, w₂', B₂, B₂', t2, t2', fun e => s3 ((pr nρ sρ zρ s1 s2 t2 t2').mpr e)⟩
      · have zt : z ∉ toggle P.length ρ := fun h => zρ ((mem_toggle_of_ne (Ne.symm az)).mp h)
        exact ⟨w, w', B, B', tr ρ nρ (sub2 sρ) z zW (fun _ => zρ) w B s1,
          tr _ (toggle_nodup nρ) (sub2 (tsub sρ)) z zW (fun _ => zt) w' B' s2, s3⟩
    · right
      have tsz : ∀ c ∈ toggle z ρ, c = P.length ∨ c = z := by
        intro c hc
        rcases Sp12V.mem_of_mem_toggle hc with h | h
        · exact Or.inr h
        · exact sρ c h
      exact ⟨w, w', B, B', tr ρ nρ (sub2 sρ) _ aW (fun e => absurd e az) w B s1,
        tr _ (toggle_nodup nρ) (sub2 tsz) _ aW (fun e => absurd e az) w' B' s2, s3⟩
  have zl₂ : z ∈ s₂.labels := by rw [e₂]; exact List.mem_append_left _ zW
  have ax₁ := H.sysAx K.ax
  have ax₂ := H'.sysAx K.ax
  have hE : (s₁.sys (ctxR s.val)).EssNonIso P.length z → (s₂.sys (ctxR s.val)).EssNonIso P.length z :=
    essT ax₁ ax₂ (fun ρ nρ hρ i hi hiz w B => (hw ρ nρ hρ i hi hiz w B).mp) zl₂
      (fun {ρ} nρ hρ zρ {w₁ w₁' w₂ w₂' B₁ B₁' B₂ B₂'} t1 t1' t2 t2' => (pair nρ hρ zρ t1 t1' t2 t2').1)
  have hE' : (s₂.sys (ctxR s.val)).EssNonIso P.length z → (s₁.sys (ctxR s.val)).EssNonIso P.length z :=
    essT ax₂ ax₁ (fun ρ nρ hρ i hi hiz w B => (hw ρ nρ hρ i hi hiz w B).mpr) zl
      (fun {ρ} nρ hρ zρ {w₁ w₁' w₂ w₂' B₁ B₁' B₂ B₂'} t2 t2' t1 t1' => (pair nρ hρ zρ t1 t1' t2 t2').1.symm)
  have hC3 : succOf P.length (s₁.sys (ctxR s.val)).labels = some z → ∀ σ : List ℕ, σ.Nodup →
      (∀ c ∈ σ, c = P.length ∨ c = z) →
      ∀ (w w' : Wd m) (B B' : ℕ), (s₁.sys (ctxR s.val)).Side σ z w B →
        (s₁.sys (ctxR s.val)).Side (toggle P.length σ) z w' B' →
        ∃ w₂ w₂', (s₂.sys (ctxR s.val)).Side σ z w₂ B ∧
          (s₂.sys (ctxR s.val)).Side (toggle P.length σ) z w₂' B' ∧
          w₂.length + w'.length = w.length + w₂'.length := by
    intro _ σ nσ hσ w w' B B' t1 t1'
    by_cases zσ : z ∈ σ
    · obtain ⟨u₀, B₀, h0⟩ := ax₁.exists_side zl List.nodup_nil
      have h0' := (hw [] List.nodup_nil (by simp) z zW (fun _ => by simp) u₀ B₀).mp h0
      obtain ⟨w₂, B₂, t2⟩ := ax₂.exists_side zl₂ nσ
      obtain ⟨w₂', B₂', t2'⟩ := ax₂.exists_side zl₂ (toggle_nodup nσ)
      have r1 := (ax₁.root zl List.nodup_nil nσ h0 t1).1
      have r1' := (ax₁.root zl List.nodup_nil (toggle_nodup nσ) h0 t1').1
      have r2 := (ax₂.root zl₂ List.nodup_nil nσ h0' t2).1
      have r2' := (ax₂.root zl₂ List.nodup_nil (toggle_nodup nσ) h0' t2').1
      have eB : B₂ = B := r2.symm.trans r1
      have eB' : B₂' = B' := r2'.symm.trans r1'
      subst eB eB'
      have := (pair nσ hσ zσ t1 t1' t2 t2').2
      exact ⟨w₂, w₂', t2, t2', by omega⟩
    · have zt : z ∉ toggle P.length σ := fun h => zσ ((mem_toggle_of_ne (Ne.symm az)).mp h)
      exact ⟨w, w', (hw σ nσ (sub2 hσ) z zW (fun _ => zσ) w B).mp t1,
        (hw _ (toggle_nodup nσ) (sub2 (tsub hσ)) z zW (fun _ => zt) w' B').mp t1', rfl⟩
  have hq : succOf P.length (V ++ [z]) = some z := by
    have h := adj
    have nd := nd₁
    rw [e₁] at h nd
    exact (succOf_append_iff _ _ nd zW).mp h
  have loc : LocW (s₁.sys (ctxR s.val)) (s₂.sys (ctxR s.val)) V (V ++ [z]) B₁ B₂ P.length z :=
    ⟨ax₁, ax₂, e₁, e₂, aV, List.prefix_append _ _, hq,
      fun ρ nρ hρ i hi w B => hsw ρ nρ (fun c hc => List.mem_append_left _ (hρ c hc)) i
        (List.mem_append_left _ hi) (by have := (inV i hi).1; omega) w B,
      fun ρ nρ hρ w B => hsw ρ nρ hρ _ aW az w B, ⟨hE, hE'⟩⟩
  have transfer : ∀ kind seq σ,
      (s₁.sys (ctxR s.val)).Cand (thr n 12) mSeq kind seq σ → seq[0]? = some P.length →
      (s₂.sys (ctxR s.val)).Cand (thr n 12) mSeq kind seq σ :=
    fun kind seq σ c h0 => fixed_candidateW e₁ e₂ ax₁ ax₂ ord₁ ord₂ zW zmax
      fix₁ fix₂ hsw aW az (fun _ => hE) hC3 c h0
  obtain ⟨hlam, -, -⟩ := thr_ok (by decide : 4 ≤ 12) (by omega : 32*12+14 ≤ n)
  have dec := decision_of_locW K.ax hlam H H' hlong hl' loc transfer
  have win : P.length ∈ (ctxR s.val).canCfgW (5*12+3) (thr n 12) mSeq
      (tieCR s.val (X₀ ++ R')) (X₀ ++ R') := dec.mp turn.2
  rw [fixed] at win
  exact List.not_mem_nil win

theorem smallAdjRun_of_split (odd : n % 2 = 1) (hn : 449 ≤ n) (hsp : HatSplitW m n) :
    Sp12V.SmallAdjRun m n := by
  intro s X A L P u S scan can pX pA turn inL i v ov Pi iL adj _
  by_contra hno
  push_neg at hno
  have hT : s.val.toTower.RelSpecUpTo 1 := s.property.1
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-137+88 ≤ n; linarith) scan
  obtain ⟨H', -⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val (s.val.dec 1) hT odd (by decide) hn can
  have sv := Sp12V.smallVerdict_of (m := m) hn (Sp12V.hatMatched odd hn)
  have fix₁ := sv s H ov hno
  obtain ⟨R, rfl⟩ := pX
  obtain ⟨R', rfl⟩ := pA
  have ovA : OccAt (ctxR s.val) 63 (L ++ R') i v := occ_common ov iL
  have fix₂ := sv s H' ovA hno
  exact fixed_no_transfer_adj s odd hn hsp scan can turn (List.prefix_append _ _)
    (List.prefix_append _ _) ov Pi iL fix₁ fix₂ adj

end BurnsideOdd.Sp12AH
