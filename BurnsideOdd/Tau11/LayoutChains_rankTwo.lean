import BurnsideOdd.Tau11.LayoutChains_verdict
import BurnsideOdd.Tau11.LayoutChains_prefix
import BurnsideOdd.Sp12AHSplit

namespace BurnsideOdd.LayoutChains

section
open Sp12AH RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C Sp12D Sp12X Sp12Y Sp12Z Sp12R L510 Low Blk
variable {m n : ℕ}

def HatSplitW11 (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 11 1) {P₀ P₁ x₀ x₁ K R₀ R₁ b₀ b₁ : Wd m},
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

variable (T : TowerFull m n 11 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = can1 n X)

variable {ι : Type*} [DecidableEq ι]

theorem side_hat_data11 (hn : 413 ≤ n)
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

theorem side411 {ι : Type*} [DecidableEq ι] (σ₀ : Final5.Stage3 m n 11 1) (hn : 413 ≤ n) (hsp : HatSplitW11 m n)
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
    side_hat_data11 σ₀.val hn hs hnd ht hndt hBs h hm ho₀ ho₀' n₀ D₀ m₀ bef₀ s₁ s₂
  obtain ⟨P', x', b', Q₁', U₁', Q₂', U₂', hB, hB', hN, hN', hb', hfb', hK', hμ', H₁', H₂'⟩ :=
    side_hat_data11 σ₀.val hn hs hnd ht hndt hBs h hm ho₀ ho₀' n₁ D₁ m₁ bef₁ s₁' s₂'
  exact hsp σ₀ hA hA' hB hB' hM hM' hN hN' hb hfb hK hμ hb' hfb' hK' hμ' H₁ H₂ H₁' H₂'

theorem fixed_no_transfer_adj11 (s : Final5.Stage3 m n 11 1) (odd : n % 2 = 1) (hn : 413 ≤ n)
    (hsp : HatSplitW11 m n)
    {X A P u S : Wd m}
    (scan : X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-126))
    (can : A ∈ (rankData s.val (tieCR s.val) (s.val.dec 1)).Can)
    (turn : Turned s.val (tieCR s.val) X P u S)
    {X₀ : Wd m} (pX : X₀ <+: X) (pA : X₀ <+: A)
    {z : ℕ} {v : Wd m} (ov : OccAt (ctxR s.val) 58 X z v) (hz : P.length < z)
    (zend : z + v.length < X₀.length)
    (fix₁ : OwnVerdict ((TState.ofWord (ctxR s.val) 58 X).sys (ctxR s.val)) (thr n 11) z Bool.not)
    (fix₂ : OwnVerdict ((TState.ofWord (ctxR s.val) 58 A).sys (ctxR s.val)) (thr n 11) z Bool.not)
    (adj : succOf P.length (TState.ofWord (ctxR s.val) 58 X).labels = some z) : False := by
  classical
  letI := fbOrd m
  have hT : s.val.toTower.RelSpecUpTo 1 := s.property.1
  have hcan1 : ∀ X, s.val.can 1 X = Low.can1 n X := s.property.2.2 rfl
  have K := ctxR_std s.val (by decide) (by omega)
  have hτ : (ctxR s.val).τ + 1 ≤ 58 := by rw [ctxR_τ]; norm_num
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-126+81 ≤ n; linarith) scan
  obtain ⟨H', fixed⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val (s.val.dec 1) hT odd (by decide) hn can
  have ou : OccAt (ctxR s.val) 58 X P.length u := ⟨P, S, turn.1, rfl⟩
  have hu : P.length + u.length ≤ z + v.length := occ_end_le11 K.ax hτ ou ov hz.le
  obtain ⟨R, rfl⟩ := pX
  obtain ⟨R', rfl⟩ := pA
  have hlong : (ctxR s.val).LongOcc 58 (X₀ ++ R) P u S := turn.1
  obtain ⟨S', hl'⟩ := L519.longOcc_common_prefix (R' := R') hlong (by omega)
  have ez : L510.EndIn (ctxR s.val) 58 (X₀ ++ R) X₀ z := by
    obtain ⟨Pz, Sz, hlz, hPz⟩ := ov
    refine ⟨v, Sz, ?_, zend⟩
    have : (X₀ ++ R).take z = Pz := by rw [hlz.1, ← hPz, List.append_assoc, List.take_left]
    rw [this]; exact hlz
  obtain ⟨V, B₁, B₂, l₁, l₂, inV⟩ := L510.longStarts_split (R' := R') ez
  have e₁ : (TState.ofWord (ctxR s.val) 58 (X₀ ++ R)).labels = (V ++ [z]) ++ B₁ := by
    rw [TState.ofWord_labels K.ax H, l₁]; simp
  have e₂ : (TState.ofWord (ctxR s.val) 58 (X₀ ++ R')).labels = (V ++ [z]) ++ B₂ := by
    rw [TState.ofWord_labels K.ax H', l₂]; simp
  have zW : z ∈ V ++ [z] := by simp
  have ord₁ := TState.ofWord_sorted K.ax H
  have ord₂ := TState.ofWord_sorted K.ax H'
  have big₁ : ∀ b ∈ B₁, z < b := by
    intro b hb
    have o := ord₁
    rw [e₁] at o
    exact (List.pairwise_append.mp o).2.2 z zW b hb
  have en : ∀ i ∈ V ++ [z], L510.EndIn (ctxR s.val) 58 (X₀ ++ R) X₀ i := by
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
    have hm : P.length ∈ (TState.ofWord (ctxR s.val) 58 (X₀ ++ R)).labels :=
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
  have hw := LayoutChains.prefix_sides_w11 s hn H H' e₁ e₂ en zW zmax
  have hsw : ∀ ρ : List ℕ, ρ.Nodup → (∀ c ∈ ρ, c ∈ V ++ [z]) → ∀ i ∈ V ++ [z], i ≠ z →
      ∀ (w : Wd m) (B : ℕ),
      ((TState.ofWord (ctxR s.val) 58 (X₀ ++ R)).sys (ctxR s.val)).Side ρ i w B ↔
        ((TState.ofWord (ctxR s.val) 58 (X₀ ++ R')).sys (ctxR s.val)).Side ρ i w B :=
    fun ρ nρ hρ i hi hiz w B => hw ρ nρ hρ i hi (fun e => absurd e hiz) w B
  set s₁ := TState.ofWord (ctxR s.val) 58 (X₀ ++ R) with hs₁d
  set s₂ := TState.ofWord (ctxR s.val) 58 (X₀ ++ R') with hs₂d
  have hs₁ := TState.ofWord_invG K.ax H
  have hs₂ := TState.ofWord_invG K.ax H'
  have nd₁ := TState.ofWord_nodup K.ax H
  have nd₂ := TState.ofWord_nodup K.ax H'
  have sim := psim_ofWord K.ax H H'
  have DW : ∀ i ∈ V ++ [z], InX (ctxR s.val) 58 (X₀ ++ R) X₀ i :=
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
    exact side411 s hn hsp hs₁ nd₁ hs₂ nd₂ (TState.ofWord_bounded K.ax H) sim (DW _ zW)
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
      (s₁.sys (ctxR s.val)).Cand (thr n 11) mSeq kind seq σ → seq[0]? = some P.length →
      (s₂.sys (ctxR s.val)).Cand (thr n 11) mSeq kind seq σ :=
    fun kind seq σ c h0 => fixed_candidateW e₁ e₂ ax₁ ax₂ ord₁ ord₂ zW zmax
      fix₁ fix₂ hsw aW az (fun _ => hE) hC3 c h0
  obtain ⟨hlam, -, -⟩ := thr_ok (by decide : 4 ≤ 11) (by omega : 32*11+14 ≤ n)
  have dec := decision_of_locW K.ax hlam H H' hlong hl' loc transfer
  have win : P.length ∈ (ctxR s.val).canCfgW (5*11+3) (thr n 11) mSeq
      (tieCR s.val (X₀ ++ R')) (X₀ ++ R') := dec.mp turn.2
  rw [fixed] at win
  exact List.not_mem_nil win

theorem smallAdjRun_of_split11 (odd : n % 2 = 1) (hn : 413 ≤ n) (hsp : HatSplitW11 m n) :
    LayoutChains.SmallAdjRun11 m n := by
  intro s X A L P u S scan can pX pA turn inL i v ov Pi iL adj _
  by_contra hno
  push_neg at hno
  have hT : s.val.toTower.RelSpecUpTo 1 := s.property.1
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-126+81 ≤ n; linarith) scan
  obtain ⟨H', -⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val (s.val.dec 1) hT odd (by decide) hn can
  have sv := LayoutChains.smallVerdict_of11 (m := m) hn (LayoutChains.hatMatched11 odd hn)
  have fix₁ := sv s H ov hno
  obtain ⟨R, rfl⟩ := pX
  obtain ⟨R', rfl⟩ := pA
  have ovA : OccAt (ctxR s.val) 58 (L ++ R') i v := occ_common11 ov iL
  have fix₂ := sv s H' ovA hno
  exact fixed_no_transfer_adj11 s odd hn hsp scan can turn (List.prefix_append _ _)
    (List.prefix_append _ _) ov Pi iL fix₁ fix₂ adj

end

section
open Sp12AH RankCtx RankR Ind S71 S71b S71c GapMid Sp12C Sp12X Sp12Y Sp12R Sp12V Low
variable {m n : ℕ}

set_option maxHeartbeats 1000000 in
theorem hat_cover11 (s : Final5.Stage3 m n 11 1) (odd : n % 2 = 1) (hn : 413 ≤ n)
    {P u S P' w S' b a v L₀ V S₀ : Wd m} {c c₁ d₁ d : Fin m × Bool} {e f h g : ℕ}
    (hA : P ++ u ++ S ∈ (ctxR s.val).Can) (hmax : (ctxR s.val).MaxOcc P u S)
    (hb : b ∈ (ctxR s.val).Root) (hfb : FracPower b u)
    (h1 : ((ctxR s.val).τ + 1) * b.length ≤ u.length)
    (h2 : u.length + (2 * (ctxR s.val).S + (ctxR s.val).τ + 1) * b.length ≤ (ctxR s.val).n * b.length)
    (ha : a ∈ (ctxR s.val).Root) (hv : (ctxR s.val).IsCompl a u v)
    (Hh : (ctxR s.val).HatOcc P u S P' w S')
    (hL : P = L₀ ++ List.replicate e c) (hP₀ : L₀ = [] ∨ (1 ≤ e ∧ ∀ z ∈ L₀.getLast?, z.1 ≠ c.1))
    (hvf : v = List.replicate f c₁ ++ V ++ List.replicate h d₁) (hf : 1 ≤ f) (hh : 1 ≤ h)
    (hV : (∀ z ∈ V.head?, z.1 ≠ c₁.1) ∧ (∀ z ∈ V.getLast?, z.1 ≠ d₁.1) ∧ V ≠ [])
    (hS : S = List.replicate g d ++ S₀) (hS₀ : S₀ = [] ∨ (1 ≤ g ∧ ∀ z ∈ S₀.head?, z.1 ≠ d.1)) :
    P' ++ w ++ S' = L₀ ++ can1 n (List.replicate e c ++ List.replicate f c₁) ++ V ++
        (can1 n (List.replicate h d₁ ++ List.replicate g d) ++ S₀) ∧
      P'.length ≤ L₀.length + (can1 n (List.replicate e c ++ List.replicate f c₁)).length ∧
      L₀.length + (can1 n (List.replicate e c ++ List.replicate f c₁)).length + V.length ≤
        P'.length + w.length := by
  classical
  have hT : s.val.toTower.RelSpecUpTo 1 := s.property.1
  have hcan1 : ∀ X, s.val.can 1 X = can1 n X := s.property.2.2 rfl
  have hC : (ctxR s.val).Axioms := (hyps s.val (by omega) (by omega) (by omega)).1
  have hn3 : 3 ≤ n := by omega
  rw [ctxR_τ, ctxR_S, ctxR_n] at h2
  have h1' := h1
  rw [ctxR_τ] at h1
  obtain ⟨a₂, v₂, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, y₁, ha₂, hv₂, Tt, hLh, hRh, hweq, hMw⟩ :=
    Hh
  have hbl := (hC.root_primitive b hb).length_pos
  have hal : a.length = b.length := hC.root_length_eq hb ha hfb (IsCompl.fracPower hv) h1'
  have hal₂ : a₂.length = b.length := hC.root_length_eq hb ha₂ hfb (IsCompl.fracPower hv₂) h1'
  have haa : a₂ = a := by
    obtain ⟨w₀, hw₀, -⟩ := hv
    obtain ⟨wq₀, hwq₀, -⟩ := hv₂
    exact prefix_root_eq (p := u) (r := w₀) (r' := wq₀) hw₀ hwq₀ (by rw [hal₂, hal])
      (by rw [hal]; nlinarith)
  rw [haa] at hv₂
  have hvv : v₂ = v := by
    obtain ⟨w₀, hw₀, hv₀⟩ := hv
    obtain ⟨wq₀, hwq₀, hvq₀⟩ := hv₂
    have e' : wq₀ = w₀ := List.append_cancel_left (hwq₀.trans hw₀.symm)
    rw [hvq₀, hv₀, e']
  rw [hvv] at Tt
  have hlen := hv.length
  rw [ctxR_n, hal] at hlen
  obtain ⟨hcsD, hcsE, hvsum⟩ := hC.cost_sides ha hv Tt
  rw [ctxR_S, hal] at hcsD hcsE
  have nA : NF n (P ++ u ++ S) := (Rank2.mem_Can_ctxR1 s.val hcan1 odd hn3).mp hA
  have hun : u.length < n * a.length := by rw [hal]; omega
  have hvl : 11 ≤ v.length := by omega
  have nP : NF n P := nA.infix (by rw [List.append_assoc]; exact List.infix_append_left)
  have nSS : NF n S := nA.infix List.infix_append_right
  have nv : NF n v := Rank2.compl_nf s.val hT odd (by omega) (by omega) (by omega) ha hv
  have hvh : v.head? = some c₁ := by
    rw [hvf]
    obtain ⟨f₀, rfl⟩ : ∃ f₀, f = f₀ + 1 := ⟨f - 1, by omega⟩
    simp [List.replicate_succ]
  have hvl' : v.getLast? = some d₁ := by
    rw [hvf]
    obtain ⟨h₀, rfl⟩ : ∃ h₀, h = h₀ + 1 := ⟨h - 1, by omega⟩
    rw [List.replicate_succ', ← List.append_assoc, List.getLast?_append]
    simp
  have hc : 1 ≤ e → c ≠ li c₁ := by
    intro he1 e'
    have hLl : P.getLast? = some c := by
      obtain ⟨e₀, rfl⟩ : ∃ e₀, e = e₀ + 1 := ⟨e - 1, by omega⟩
      rw [hL, List.replicate_succ', ← List.append_assoc, List.getLast?_append]
      simp
    apply Rank2.compl_first s.val ha hmax hv hun c hLl c₁ hvh
    rw [e', li_li]
  have hd : 1 ≤ g → d₁ ≠ li d := by
    intro hg1 e'
    have hSh : S.head? = some d := by
      obtain ⟨g₀, rfl⟩ : ∃ g₀, g = g₀ + 1 := ⟨g - 1, by omega⟩
      rw [hS]
      simp [List.replicate_succ]
    exact Rank2.compl_last s.val ha hmax hv hun d₁ hvl' d hSh e'
  have hres0 : (ctxR s.val).can (P ++ v ++ S) = L₀ ++ can1 n (List.replicate e c ++ List.replicate f c₁) ++ V ++
      can1 n (List.replicate h d₁ ++ List.replicate g d) ++ S₀ := by
    rw [Rank2.can_ctxR1 s.val hcan1]
    have nP' : NF n (L₀ ++ List.replicate e c) := by rw [← hL]; exact nP
    have nv' : NF n (List.replicate f c₁ ++ V ++ List.replicate h d₁) := by rw [← hvf]; exact nv
    have nS' : NF n (List.replicate g d ++ S₀) := by rw [← hS]; exact nSS
    have := Rank2.turn_explicit s.val hT hcan1 odd hn3 nP' nv' nS' hf hh hP₀ hS₀ (Or.inr hV) hc hd
    rw [hL, hvf, hS, this]
  have hb' := hC.root_inv a ha
  rw [ctxR_winv] at hb'
  have hline : v ++ FreeGroup.invRev u = (List.replicate n (FreeGroup.invRev a)).flatten := by
    have r := hv.append_winv
    rw [ctxR_winv, ctxR_n, ctxR_winv] at r
    exact r
  have fp : FracPower (FreeGroup.invRev a) v :=
    ⟨n, (show v <+: (List.replicate n (FreeGroup.invRev a)).flatten from ⟨_, hline⟩).isInfix⟩
  have hia : (FreeGroup.invRev a).length = a.length := FreeGroup.invRev_length
  have hVlen : v.length = f + V.length + h := by rw [hvf]; simp; omega
  have lf := (line_run_lengths11 s hn hb' fp (show List.replicate f c₁ <:+: v by
    rw [hvf, List.append_assoc]; exact List.infix_append_left)).2
  have rf := (line_run_lengths11 s hn hb' fp (show List.replicate h d₁ <:+: v by
    rw [hvf]; exact List.infix_append_right)).2
  rw [hia] at lf rf
  have hvL : ∀ j, j < v.length → v[j]? = pw (FreeGroup.invRev a) j := by
    intro j hj
    have e1 : v[j]? = (v ++ FreeGroup.invRev u)[j]? := (List.getElem?_append_left hj).symm
    rw [e1, hline]
    apply flat_letter
    rw [← hline]; simp only [List.length_append]; omega
  obtain ⟨cL, hcL⟩ : ∃ cL, cL = can1 n (List.replicate e c ++ List.replicate f c₁) := ⟨_, rfl⟩
  obtain ⟨Rest, hRest⟩ : ∃ Rest, Rest = can1 n (List.replicate h d₁ ++ List.replicate g d) ++ S₀ :=
    ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (ctxR s.val).can (P ++ v ++ S) := ⟨_, rfl⟩
  have hRB : R = (L₀ ++ cL) ++ (V ++ Rest) := by
    rw [hR, hres0, hcL, hRest]; simp [List.append_assoc]
  have hRA : R = P' ++ w ++ S' := by
    rw [hR, Tt.hres, hweq]
    have e1 : L' ++ D₃ ++ v' ++ E₃ ++ R' = (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
      simp [List.append_assoc]
    rw [e1, hLh, hRh]; simp [List.append_assoc]
  have nR : NF n R := by rw [hR]; exact (Rank2.mem_Can_ctxR1 s.val hcan1 odd hn3).mp (hC.can_mem _)
  obtain ⟨j, hjf, hjD, hjmax⟩ : ∃ j, f ≤ j ∧ D₂.length ≤ j ∧ (j = f ∨ j = D₂.length) :=
    ⟨max f D₂.length, le_max_left _ _, le_max_right _ _, by omega⟩
  have hj1 : j ≤ f + V.length := by omega
  have hj2 : j ≤ D₂.length + v'.length := by omega
  have vtA := type2_vertex11 s odd hn Tt hjD hj2
  have vtB : can1 n (P ++ v.take j) = L₀ ++ cL ++ V.take (j - f) := by
    have hvt : v.take j = List.replicate f c₁ ++ V.take (j - f) := by
      rw [hvf, List.append_assoc, List.take_append, List.take_of_length_le (by simp; omega),
        List.take_append_of_le_length (by simp; omega)]
      simp
    apply Rank2.can1_eq_of s.val hT hcan1 odd hn3
    · apply nR.infix
      refine ⟨[], V.drop (j - f) ++ Rest, ?_⟩
      rw [hRB]
      simp only [List.nil_append, List.append_assoc]
      congr 1
      congr 1
      rw [← List.append_assoc, List.take_append_drop]
    · rw [hvt, hL, hcL]
      simp only [Rank2.cl_append, Rank2.cl_can1 s.val hT odd, mul_assoc]
  have hO : L'.length + D₃.length + f = L₀.length + cL.length + D₂.length := by
    have := congrArg List.length (vtA.symm.trans vtB)
    simp only [List.length_append, List.length_take] at this
    omega
  obtain ⟨Lq, hLq⟩ : ∃ Lq, Lq = (L₀ ++ cL).length := ⟨_, rfl⟩
  have hLq' : Lq = L₀.length + cL.length := by rw [hLq, List.length_append]
  have hPx : P'.length + x₁.length = L'.length + D₃.length := by
    have := congrArg List.length hLh
    simp only [List.length_append] at this
    omega
  have hwl : w.length = x₁.length + v'.length + y₁.length := by rw [hweq]; simp; omega
  have hRl : R.length = Lq + V.length + Rest.length := by
    rw [hRB, hLq]; simp only [List.length_append]; omega
  obtain ⟨K₁, hK₁⟩ : ∃ K, K = a.length * Lq := ⟨_, rfl⟩
  have hK₁l : Lq ≤ K₁ := by rw [hK₁]; exact Nat.le_mul_of_pos_left _ (by omega)
  let ℓf : ℕ → Option (Fin m × Bool) := fun p => pw (FreeGroup.invRev a) (f + p + K₁ - Lq)
  have hℓper : ∀ p, ℓf (p + a.length) = ℓf p := by
    intro p
    show pw (FreeGroup.invRev a) (f + (p + a.length) + K₁ - Lq) =
      pw (FreeGroup.invRev a) (f + p + K₁ - Lq)
    rw [show f + (p + a.length) + K₁ - Lq = (f + p + K₁ - Lq) + (FreeGroup.invRev a).length by
      rw [hia]; omega, pw_add_length]
  have hRV : ∀ p, Lq ≤ p → p < Lq + V.length → R[p]? = ℓf p := by
    intro p hp1 hp2
    obtain ⟨t, rfl⟩ : ∃ t, p = Lq + t := ⟨p - Lq, by omega⟩
    rw [hRB, hLq, get_right, List.getElem?_append_left (by omega)]
    have e1 : V[t]? = v[f + t]? := by
      rw [hvf, List.append_assoc]
      have := get_right (List.replicate f c₁) (V ++ List.replicate h d₁) t
      simp only [List.length_replicate] at this
      rw [this, List.getElem?_append_left (by omega)]
    rw [e1, hvL _ (by omega)]
    show pw (FreeGroup.invRev a) (f + t) = pw (FreeGroup.invRev a) (f + ((L₀ ++ cL).length + t) + K₁ - Lq)
    rw [show f + ((L₀ ++ cL).length + t) + K₁ - Lq = (f + t) + (FreeGroup.invRev a).length * Lq by
      rw [hia, ← hK₁, ← hLq]; omega, Sp12V.pw_add_mul]
  obtain ⟨cw, hcw, hcwf⟩ := hMw.1
  have hv'v : v' <:+: v := ⟨D₂, E₁, Tt.hv.symm⟩
  have hfv' : FracPower (FreeGroup.invRev a) v' := S47.frac_sub fp hv'v
  have hcv' : FracPower cw v' := S47.frac_sub hcwf ⟨x₁, y₁, by rw [hweq]⟩
  have hv'big : 12 * a.length < v'.length := by omega
  have hlenc : cw.length = (FreeGroup.invRev a).length :=
    hC.root_length_eq hb' hcw hfv' hcv' (by rw [ctxR_τ, hia]; omega)
  rw [hia] at hlenc
  obtain ⟨r, hr⟩ := hcwf.letters
  obtain ⟨K₂, hK₂⟩ : ∃ K, K = a.length * P'.length := ⟨_, rfl⟩
  have hK₂l : P'.length ≤ K₂ := by rw [hK₂]; exact Nat.le_mul_of_pos_left _ (by omega)
  let hfw : ℕ → Option (Fin m × Bool) := fun p => pw cw (r + p + K₂ - P'.length)
  have hfper : ∀ p, hfw (p + a.length) = hfw p := by
    intro p
    show pw cw (r + (p + a.length) + K₂ - P'.length) = pw cw (r + p + K₂ - P'.length)
    rw [show r + (p + a.length) + K₂ - P'.length = (r + p + K₂ - P'.length) + cw.length by
      rw [hlenc]; omega, pw_add_length]
  have hRw : ∀ p, P'.length ≤ p → p < P'.length + w.length → R[p]? = hfw p := by
    intro p hp1 hp2
    obtain ⟨t, rfl⟩ : ∃ t, p = P'.length + t := ⟨p - P'.length, by omega⟩
    rw [hRA, List.append_assoc, get_right, List.getElem?_append_left (by omega), hr t (by omega)]
    show pw cw (r + t) = pw cw (r + (P'.length + t) + K₂ - P'.length)
    rw [show r + (P'.length + t) + K₂ - P'.length = (r + t) + cw.length * P'.length by
      rw [hlenc, ← hK₂]; omega, Sp12V.pw_add_mul]
  have hpos : 0 < a.length := by omega
  have agree : ∀ p, hfw p = ℓf p := by
    apply agree_all hfper hℓper hpos (max P'.length Lq)
    intro t ht
    rw [← hRw _ (by omega) (by omega), hRV _ (by omega) (by omega)]
  have hleft : P'.length ≤ Lq := by
    by_contra hgt
    push_neg at hgt
    have hne : P' ≠ [] := by intro e; rw [e] at hgt; simp at hgt
    have hP'd := List.dropLast_append_getLast hne
    have hdl : P'.dropLast.length = P'.length - 1 := by simp
    have hR2 : R = P'.dropLast ++ ([P'.getLast hne] ++ w ++ []) ++ S' := by
      rw [hRA]; conv_lhs => rw [← hP'd]
      simp [List.append_assoc]
    have hfr : (ctxR s.val).IsFrac ([P'.getLast hne] ++ w ++ []) := by
      apply isFrac_of_letters hC hb' (f + (P'.length - 1) + K₁ - Lq)
      intro i hi
      have hRi : R[P'.length - 1 + i]? = ([P'.getLast hne] ++ w ++ [])[i]? := by
        rw [hR2, List.append_assoc, ← hdl, get_right, List.getElem?_append_left hi]
      rw [← hRi]
      have hl : R[P'.length - 1 + i]? = ℓf (P'.length - 1 + i) := by
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact hRV _ (by omega) (by omega)
        · rw [hRw _ (by omega) (by simp at hi; omega), agree]
      rw [hl]
      show pw (FreeGroup.invRev a) (f + (P'.length - 1 + i) + K₁ - Lq) =
        pw (FreeGroup.invRev a) (f + (P'.length - 1) + K₁ - Lq + i)
      congr 1
      omega
    have := (hMw.2 [P'.getLast hne] [] P'.dropLast S' hP'd.symm rfl hfr).1
    simp at this
  have hright : Lq + V.length ≤ P'.length + w.length := by
    by_contra hlt
    push_neg at hlt
    have hne : S' ≠ [] := by
      intro e
      have := congrArg List.length hRA
      rw [e, hRl] at this
      simp only [List.length_append, List.length_nil] at this
      omega
    have hS'd : S' = [S'.head hne] ++ S'.tail := by simp
    have hR2 : R = P' ++ ([] ++ w ++ [S'.head hne]) ++ S'.tail := by
      rw [hRA]; conv_lhs => rw [hS'd]
      simp [List.append_assoc]
    have hfr : (ctxR s.val).IsFrac ([] ++ w ++ [S'.head hne]) := by
      apply isFrac_of_letters hC hb' (f + P'.length + K₁ - Lq)
      intro i hi
      have hRi : R[P'.length + i]? = ([] ++ w ++ [S'.head hne])[i]? := by
        rw [hR2, List.append_assoc, get_right, List.getElem?_append_left hi]
      rw [← hRi]
      have hl : R[P'.length + i]? = ℓf (P'.length + i) := by
        simp only [List.nil_append, List.length_append, List.length_singleton] at hi
        rcases Nat.lt_or_ge i w.length with hi1 | hi1
        · rw [hRw _ (by omega) (by omega), agree]
        · exact hRV _ (by omega) (by omega)
      rw [hl]
      show pw (FreeGroup.invRev a) (f + (P'.length + i) + K₁ - Lq) =
        pw (FreeGroup.invRev a) (f + P'.length + K₁ - Lq + i)
      congr 1
      omega
    have := (hMw.2 [] [S'.head hne] P' S'.tail (by simp) hS'd hfr).2
    simp at this
  refine ⟨?_, ?_, ?_⟩
  · rw [← hRA, hRB, hcL, hRest]; simp [List.append_assoc]
  · rw [← hcL]; omega
  · rw [← hcL]; omega

end

section
open Sp12AH RankCtx RankR Ind S71 S71b S71c GapMid Sp12C Sp12X Sp12Y Sp12R Sp12V Low
variable {m n : ℕ}

theorem compl_spell11 (s : Final5.Stage3 m n 11 1) (hn : 413 ≤ n) {q v v' Q' : Wd m}
    {d₁ : Fin m × Bool} {h : ℕ} (hq : q ∈ (ctxR s.val).Root) (fp : FracPower q v)
    (nv : FreeGroup.IsReduced v) (hv : v = v' ++ (Q' ++ List.replicate h d₁))
    (hQ' : 11 ≤ Q'.length) (hQz : ∀ z ∈ Q'.getLast?, z.1 ≠ d₁.1) :
    ∃ c₁ f Vt, 1 ≤ f ∧ f ≤ 10 ∧
      v = List.replicate f c₁ ++ (Vt ++ Q'.drop 10) ++ List.replicate h d₁ ∧
      (∀ z ∈ (Vt ++ Q'.drop 10).head?, z.1 ≠ c₁.1) ∧
      (∀ z ∈ (Vt ++ Q'.drop 10).getLast?, z.1 ≠ d₁.1) ∧ Vt ++ Q'.drop 10 ≠ [] := by
  have hZ : v = (v' ++ Q') ++ List.replicate h d₁ := by rw [hv, List.append_assoc]
  have nZ : FreeGroup.IsReduced (v' ++ Q') :=
    FreeGroup.IsReduced.infix nv ⟨[], List.replicate h d₁, by rw [hZ]; simp⟩
  have Zne : v' ++ Q' ≠ [] := by
    intro e
    have := congrArg List.length e
    simp only [List.length_append, List.length_nil] at this
    omega
  obtain ⟨c₁, f, V, hZV, hf, hhead⟩ := Rank2.syl_first nZ Zne
  have hf11 : f ≤ 10 := (line_run_lengths11 s hn hq fp (show List.replicate f c₁ <:+: v from
    ⟨[], V ++ List.replicate h d₁, by rw [hZ, hZV]; simp [List.append_assoc]⟩)).1
  have hVd : V = (v' ++ Q').drop f := by
    rw [hZV]; simpa using (List.drop_left (List.replicate f c₁) V).symm
  have hsplit : v' ++ Q' = (v' ++ Q'.take 10) ++ Q'.drop 10 := by
    rw [List.append_assoc, List.take_append_drop]
  have hVe : V = (v' ++ Q'.take 10).drop f ++ Q'.drop 10 := by
    rw [hVd, hsplit, List.drop_append_of_le_length (by simp; omega)]
  have dne : Q'.drop 10 ≠ [] := by
    intro e
    have := congrArg List.length e
    simp only [List.length_drop, List.length_nil] at this
    omega
  refine ⟨c₁, f, (v' ++ Q'.take 10).drop f, hf, hf11, ?_, ?_, ?_, ?_⟩
  · rw [hZ, hZV, hVe]
  · rw [← hVe]; exact hhead
  · rw [getLast?_append_ne dne]
    have : Q'.getLast? = (Q'.drop 10).getLast? := by
      conv_lhs => rw [← List.take_append_drop 10 Q']
      exact getLast?_append_ne dne
    rw [← this]
    exact hQz
  · intro e
    exact dne (List.append_eq_nil_iff.mp e).2

theorem hatSplitW_proved11 (odd : n % 2 = 1) (hn : 413 ≤ n) : HatSplitW11 m n := by
  intro s P₀ P₁ x₀ x₁ K R₀ R₁ b₀ b₁ A₀₀ A₀₁ A₁₀ A₁₁ M₀₀ M₀₁ M₁₀ M₁₁ hb₀ hfb₀ hK₀ hμ₀ hb₁ hfb₁
    hK₁ hμ₁ Q₀₀ w₀₀ U₀₀ Q₀₁ w₀₁ U₀₁ Q₁₀ w₁₀ U₁₀ Q₁₁ w₁₁ U₁₁ H₀₀ H₀₁ H₁₀ H₁₁
  classical
  have hT : s.val.toTower.RelSpecUpTo 1 := s.property.1
  have hcan1 : ∀ X, s.val.can 1 X = can1 n X := s.property.2.2 rfl
  have hC : (ctxR s.val).Axioms := (hyps s.val (by omega) (by omega) (by omega)).1
  have hn3 : 3 ≤ n := by omega
  have eτ := ctxR_τ s.val
  have eS := ctxR_S s.val
  have eN := ctxR_n s.val
  obtain ⟨⟨a₀, v₀, ha₀, hv₀⟩, MM₀₀⟩ := hat_data H₀₀
  obtain ⟨-, MM₀₁⟩ := hat_data H₀₁
  obtain ⟨⟨a₁, v₁, ha₁, hv₁⟩, MM₁₀⟩ := hat_data H₁₀
  obtain ⟨-, MM₁₁⟩ := hat_data H₁₁
  have h1₀ : ((ctxR s.val).τ + 1) * b₀.length ≤ (x₀ ++ K).length :=
    le_trans hK₀ (by simp)
  have h1₁ : ((ctxR s.val).τ + 1) * b₁.length ≤ (x₁ ++ K).length :=
    le_trans hK₁ (by simp)
  have fK₀ : FracPower b₀ K := S47.frac_sub hfb₀ (List.suffix_append x₀ K).isInfix
  have fK₁ : FracPower b₁ K := S47.frac_sub hfb₁ (List.suffix_append x₁ K).isInfix
  have lb : b₁.length = b₀.length := hC.root_length_eq hb₀ hb₁ fK₀ fK₁ hK₀
  have la₀ : a₀.length = b₀.length :=
    hC.root_length_eq hb₀ ha₀ hfb₀ (IsCompl.fracPower hv₀) h1₀
  have la₁ : a₁.length = b₀.length := by
    rw [← lb]; exact hC.root_length_eq hb₁ ha₁ hfb₁ (IsCompl.fracPower hv₁) h1₁
  have hp : 0 < b₀.length := (hC.root_primitive b₀ hb₀).length_pos
  have hK₀' : 12 * b₀.length ≤ K.length := by have := hK₀; rw [eτ] at this; omega
  have hμ₀' : (x₀ ++ K).length + 34 * b₀.length ≤ n * b₀.length := by
    have := hμ₀; rw [eτ, eS, eN] at this; omega
  have hμ₁' : (x₁ ++ K).length + 34 * b₀.length ≤ n * b₀.length := by
    have := hμ₁; rw [eτ, eS, eN, lb] at this; omega
  have line₀ : v₀ ++ FreeGroup.invRev (x₀ ++ K) =
      (List.replicate n (FreeGroup.invRev a₀)).flatten := by
    have r := hv₀.append_winv; rw [ctxR_winv, ctxR_n, ctxR_winv] at r; exact r
  have line₁ : v₁ ++ FreeGroup.invRev (x₁ ++ K) =
      (List.replicate n (FreeGroup.invRev a₁)).flatten := by
    have r := hv₁.append_winv; rw [ctxR_winv, ctxR_n, ctxR_winv] at r; exact r
  have len₀ : (x₀ ++ K).length + v₀.length = n * b₀.length := by
    have := hv₀.length; rw [eN, la₀] at this; exact this
  have len₁ : (x₁ ++ K).length + v₁.length = n * b₀.length := by
    have := hv₁.length; rw [eN, la₁] at this; exact this
  have cs := compl_suffix line₀ line₁ (by rw [la₁, la₀]) (by rw [la₀]; exact hp)
    (by rw [la₀]; omega)
  obtain ⟨v₀', v₁', Q, e₀, e₁, hQl⟩ : ∃ v₀' v₁' Q, v₀ = v₀' ++ Q ∧ v₁ = v₁' ++ Q ∧
      34 * b₀.length ≤ Q.length := by
    rcases cs with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨[], t, v₀, by simp, ht.symm, by omega⟩
    · exact ⟨t, [], v₁, ht.symm, by simp, by omega⟩
  have nv₀ : NF n v₀ := Rank2.compl_nf s.val hT odd (by omega) (by omega) (by omega) ha₀ hv₀
  have nv₁ : NF n v₁ := Rank2.compl_nf s.val hT odd (by omega) (by omega) (by omega) ha₁ hv₁
  have hQred : FreeGroup.IsReduced Q :=
    FreeGroup.IsReduced.infix nv₀.1 (by rw [e₀]; exact (List.suffix_append _ _).isInfix)
  have hQne : Q ≠ [] := by
    intro e; rw [e] at hQl; simp only [List.length_nil] at hQl; omega
  obtain ⟨Q', d₁, h, hQ, hh, hQz⟩ := Rank2.syl_last hQred hQne
  have hq₀ : FreeGroup.invRev a₀ ∈ (ctxR s.val).Root := by
    have := hC.root_inv a₀ ha₀; rw [ctxR_winv] at this; exact this
  have hq₁ : FreeGroup.invRev a₁ ∈ (ctxR s.val).Root := by
    have := hC.root_inv a₁ ha₁; rw [ctxR_winv] at this; exact this
  have fp₀ : FracPower (FreeGroup.invRev a₀) v₀ :=
    ⟨n, (show v₀ <+: (List.replicate n (FreeGroup.invRev a₀)).flatten from ⟨_, line₀⟩).isInfix⟩
  have fp₁ : FracPower (FreeGroup.invRev a₁) v₁ :=
    ⟨n, (show v₁ <+: (List.replicate n (FreeGroup.invRev a₁)).flatten from ⟨_, line₁⟩).isInfix⟩
  have hh11 : h ≤ 10 := (line_run_lengths11 s hn hq₀ fp₀ (show List.replicate h d₁ <:+: v₀ from
    ⟨v₀' ++ Q', [], by rw [e₀, hQ]; simp [List.append_assoc]⟩)).1
  have hQ'l : 11 ≤ Q'.length := by
    have := congrArg List.length hQ
    simp only [List.length_append, List.length_replicate] at this
    omega
  obtain ⟨c₁₀, f₀, Vt₀, hf₀, hf₀', hvf₀, hV₀h, hV₀l, hV₀ne⟩ :=
    compl_spell11 s hn hq₀ fp₀ nv₀.1 (by rw [e₀, hQ]) hQ'l hQz
  obtain ⟨c₁₁, f₁, Vt₁, hf₁, hf₁', hvf₁, hV₁h, hV₁l, hV₁ne⟩ :=
    compl_spell11 s hn hq₁ fp₁ nv₁.1 (by rw [e₁, hQ]) hQ'l hQz
  have nA₀₀ : NF n (P₀ ++ (x₀ ++ K) ++ R₀) := (Rank2.mem_Can_ctxR1 s.val hcan1 odd hn3).mp A₀₀
  have nA₀₁ : NF n (P₀ ++ (x₀ ++ K) ++ R₁) := (Rank2.mem_Can_ctxR1 s.val hcan1 odd hn3).mp A₀₁
  have nA₁₀ : NF n (P₁ ++ (x₁ ++ K) ++ R₀) := (Rank2.mem_Can_ctxR1 s.val hcan1 odd hn3).mp A₁₀
  have rP₀ : FreeGroup.IsReduced P₀ :=
    (nA₀₀.infix (by rw [List.append_assoc]; exact List.infix_append_left)).1
  have rP₁ : FreeGroup.IsReduced P₁ :=
    (nA₁₀.infix (by rw [List.append_assoc]; exact List.infix_append_left)).1
  have rR₀ : FreeGroup.IsReduced R₀ := (nA₀₀.infix List.infix_append_right).1
  have rR₁ : FreeGroup.IsReduced R₁ := (nA₀₁.infix List.infix_append_right).1
  obtain ⟨L₀₀, c₀, e₀', hL₀, hP₀₀⟩ := spell_left rP₀ c₁₀
  obtain ⟨L₀₁, c₁, e₁', hL₁, hP₀₁⟩ := spell_left rP₁ c₁₁
  obtain ⟨dd₀, g₀, S₀₀, hS₀, hS₀₀⟩ := spell_right rR₀ d₁
  obtain ⟨dd₁, g₁, S₀₁, hS₁, hS₀₁⟩ := spell_right rR₁ d₁
  have C₀₀ := hat_cover11 s odd hn A₀₀ M₀₀ hb₀ hfb₀ h1₀ hμ₀ ha₀ hv₀ H₀₀ hL₀ hP₀₀ hvf₀ hf₀ hh
    ⟨hV₀h, hV₀l, hV₀ne⟩ hS₀ hS₀₀
  have C₀₁ := hat_cover11 s odd hn A₀₁ M₀₁ hb₀ hfb₀ h1₀ hμ₀ ha₀ hv₀ H₀₁ hL₀ hP₀₀ hvf₀ hf₀ hh
    ⟨hV₀h, hV₀l, hV₀ne⟩ hS₁ hS₀₁
  have C₁₀ := hat_cover11 s odd hn A₁₀ M₁₀ hb₁ hfb₁ h1₁ hμ₁ ha₁ hv₁ H₁₀ hL₁ hP₀₁ hvf₁ hf₁ hh
    ⟨hV₁h, hV₁l, hV₁ne⟩ hS₀ hS₀₀
  have C₁₁ := hat_cover11 s odd hn A₁₁ M₁₁ hb₁ hfb₁ h1₁ hμ₁ ha₁ hv₁ H₁₁ hL₁ hP₀₁ hvf₁ hf₁ hh
    ⟨hV₁h, hV₁l, hV₁ne⟩ hS₁ hS₀₁
  have fKc : FracPower (FreeGroup.invRev a₀) (Q'.drop 10) := S47.frac_sub fp₀
    ⟨v₀' ++ Q'.take 10, List.replicate h d₁, by
      rw [e₀, hQ]
      conv_rhs => rw [← List.take_append_drop 10 Q']
      simp [List.append_assoc]⟩
  have hKl : ((ctxR s.val).τ + 1) * (FreeGroup.invRev a₀).length ≤ (Q'.drop 10).length := by
    rw [eτ, FreeGroup.invRev_length, la₀, List.length_drop]
    have := congrArg List.length hQ
    simp only [List.length_append, List.length_replicate] at this
    omega
  refine four hC hq₀ fKc hKl MM₀₀ MM₀₁ MM₁₀ MM₁₁ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (A₀ := L₀₀ ++ can1 n (List.replicate e₀' c₀ ++ List.replicate f₀ c₁₀) ++ Vt₀)
    (A₁ := L₀₁ ++ can1 n (List.replicate e₁' c₁ ++ List.replicate f₁ c₁₁) ++ Vt₁)
    (B₀ := can1 n (List.replicate h d₁ ++ List.replicate g₀ dd₀) ++ S₀₀)
    (B₁ := can1 n (List.replicate h d₁ ++ List.replicate g₁ dd₁) ++ S₀₁)
  · rw [C₀₀.1]; simp [List.append_assoc]
  · rw [C₀₁.1]; simp [List.append_assoc]
  · rw [C₁₀.1]; simp [List.append_assoc]
  · rw [C₁₁.1]; simp [List.append_assoc]
  · have := C₀₀.2.1; simp only [List.length_append] at this ⊢; omega
  · have := C₀₀.2.2; simp only [List.length_append] at this ⊢; omega
  · have := C₀₁.2.1; simp only [List.length_append] at this ⊢; omega
  · have := C₀₁.2.2; simp only [List.length_append] at this ⊢; omega
  · have := C₁₀.2.1; simp only [List.length_append] at this ⊢; omega
  · have := C₁₀.2.2; simp only [List.length_append] at this ⊢; omega
  · have := C₁₁.2.1; simp only [List.length_append] at this ⊢; omega
  · have := C₁₁.2.2; simp only [List.length_append] at this ⊢; omega

theorem smallAdjRun_proved11 (odd : n % 2 = 1) (hn : 413 ≤ n) : LayoutChains.SmallAdjRun11 m n :=
  smallAdjRun_of_split11 odd hn (hatSplitW_proved11 odd hn)

end

theorem rankTwoCover {m n : ℕ} (odd : n%2=1) (floor : 413≤n) : AssemblyGeometry.RankTwoCover m n :=
  rankTwoCover_of_adjacent odd floor (smallAdjRun_proved11 odd floor)

end BurnsideOdd.LayoutChains
