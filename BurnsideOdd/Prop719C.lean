import BurnsideOdd.Prop719B
import BurnsideOdd.Section71k

namespace BurnsideOdd

namespace P719

set_option linter.unusedSectionVars false

section ListL

variable {α : Type*}

theorem seg_eq_of_take {X Y : List α} {N i l : ℕ} (h : X.take N = Y.take N) (hil : i + l ≤ N) :
    (X.drop i).take l = (Y.drop i).take l := by
  have e : ∀ Z : List α, (Z.drop i).take l = ((Z.take N).take (i + l)).drop i := by
    intro Z
    rw [List.take_take, Nat.min_eq_left hil, List.drop_take]
    simp
  rw [e X, e Y, h]

theorem seg_mid (L W Rr : List α) {i l : ℕ} (hi : L.length ≤ i)
    (hil : i + l ≤ L.length + W.length) :
    ((L ++ W ++ Rr).drop i).take l = (W.drop (i - L.length)).take l := by
  rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le hi, List.nil_append,
    List.drop_append, List.take_append_of_le_length (by simp only [List.length_drop]; omega)]

theorem prefix_take_of_prefix {Z A : List α} {N : ℕ} (h : Z <+: A) (hl : Z.length ≤ N) :
    Z <+: A.take N := by
  obtain ⟨t, rfl⟩ := h
  rw [List.take_append, List.take_of_length_le hl]
  exact List.prefix_append _ _

theorem frac_take {c u : List α} (h : FracPower c u) (i : ℕ) : FracPower c (u.take i) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, (List.take_prefix _ _).isInfix.trans hn⟩

theorem frac_drop {c u : List α} (h : FracPower c u) (i : ℕ) : FracPower c (u.drop i) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, (List.drop_suffix _ _).isInfix.trans hn⟩

theorem seg_prefix_pow {X W Pw : List α} (h : X ++ W <+: Pw) (i l : ℕ) :
    X ++ W.take i ++ (W.drop i).take l <+: Pw := by
  refine List.IsPrefix.trans ?_ h
  rw [List.append_assoc]
  refine (List.prefix_append_right_inj X).2 ?_
  have : W = W.take i ++ W.drop i := (List.take_append_drop i W).symm
  conv_rhs => rw [this]
  exact (List.prefix_append_right_inj _).2 (List.take_prefix _ _)

theorem suffix_cancel_right {l₁ l₂ t : List α} (h : l₁ ++ t <:+ l₂ ++ t) : l₁ <:+ l₂ := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u, List.append_cancel_right (by rw [List.append_assoc]; exact hu)⟩

theorem suffix_drop_of_suffix {Z A : List α} {N : ℕ} (h : Z <:+ A) (hl : Z.length ≤ N)
    (hN : N ≤ A.length) : Z <:+ A.drop (A.length - N) :=
  List.suffix_of_suffix_length_le h (List.drop_suffix _ _) (by simp only [List.length_drop]; omega)

end ListL

section Vis

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {A : List α}

theorem side_no_frac (hC : C.Axioms) {D c w : List α} (hD : C.Side D) (hc : c ∈ C.Root)
    (hf : FracPower c w) (hl : C.S * c.length ≤ w.length) (hw : w <:+: D) : False := by
  obtain ⟨c', hc', hp⟩ := hC.pow_prefix_of_frac hc hf (N := C.S) hl
  exact hC.side_runs D hD c' hc' (hp.isInfix.trans hw)

theorem occ_run_keep_right {ι : Type*} [DecidableEq ι] (K : TC.Std C) {a : ι} :
    ∀ (γ : List ι) (s : TState ι α), s.InvG C → s.labels.Nodup → γ.Nodup →
      (∀ c ∈ γ, Before c a s.labels) → ∀ {P x k y S b : List α}, s.Occ C a P x k y S b →
      ∃ P' x' b', (s.run C γ).Occ C a P' x' k y S b' := by
  intro γ
  induction γ with
  | nil => intro s _ _ _ _ P x k y S b h; exact ⟨P, x, b, h⟩
  | cons c γ ih =>
    intro s hs hnd hγ hbef P x k y S b h
    obtain ⟨hcγ, hγ'⟩ := List.nodup_cons.mp hγ
    have hca := hbef c (by simp)
    obtain ⟨P₁, x₁, b₁, h₁, -⟩ := TC.occ_step_keep_right K hs hnd hca h
    exact ih (s.step C c) (TState.invG_step K.ax K.S1 K.Sle K.τS c s hs)
      (TC.labels_nodup_step C hnd c) hγ' (fun c' hc' => by
        rw [TState.labels_step]
        exact (TC.before_erase (fun e => hcγ (by rw [e]; exact hc')) (before_ne s.labels hnd hca)
          s.labels).mpr (hbef c' (List.mem_cons_of_mem _ hc'))) h₁

theorem visL_occ (hC : C.Axioms) (hroot : L510.RootNotInv C) (H : C.WordHyp θ A)
    {lam m : ℕ → ℕ} (tie : ℕ → Bool) {a : ℕ} (ha : a ∈ C.canCfgW θ lam m tie A)
    (hamin : ∀ c ∈ C.canCfgW θ lam m tie A, a ≤ c) {P₀ x₀ k₀ y₀ S₀ b₀ : List α}
    (ho₀ : (TState.ofWord C θ A).Occ C a P₀ x₀ k₀ y₀ S₀ b₀) :
    ¬ A.take (P₀.length + (C.S + C.τ + 1) * b₀.length) <+: C.canR θ lam m tie A := by
  intro hpre
  set s := TState.ofWord C θ A with hsdef
  have K : TC.Std C := ⟨hC, H.S_pos, H.S_le, H.τ_le⟩
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hBd := TState.ofWord_bounded hC H
  have hsort := TState.ofWord_sorted hC H
  have hK := SideSys.canCfg_cfg (TState.sys_ax hC H.S_pos H.S_le H.τ_le hs hnd hBd) lam m tie
  set σ := C.canCfgW θ lam m tie A with hσdef
  have hσ : σ.Nodup := hK.1
  have hσl : ∀ c ∈ σ, c ∈ s.labels := hK.2
  have hal : a ∈ s.labels := hσl a ha
  obtain ⟨z, B, hz⟩ := TState.side_exists hC H.S_pos H.S_le H.τ_le hs hnd hBd hal hσ
  rw [TState.side_of_mem ha] at hz
  obtain ⟨P, x, k, y, S, b, P', S', ho, hH, -⟩ := hz
  set γ := σ.erase a with hγ
  have hγn : γ.Nodup := hσ.erase a
  have haγ : a ∉ γ := not_mem_erase_self hσ a
  have hγbef : ∀ c ∈ γ, Before a c s.labels := by
    intro c hc
    have hcσ := List.mem_of_mem_erase hc
    have hca : c ≠ a := fun e => haγ (e ▸ hc)
    exact (L510.before_iff_lt _ hsort hal (hσl c hcσ)).mpr (by have := hamin c hcσ; omega)
  obtain ⟨y₁, S₁, b₁, ho₁⟩ := L510.occ_run_keep_left K γ s hs hnd hγn hγbef ho₀
  obtain ⟨eP, ex, ek, -, -, -⟩ := TState.occ_unique hC ho ho₁
  subst eP ex ek
  obtain ⟨hbl, -, -, hlen⟩ := TState.occ_run_len hC H.S_pos H.S_le H.τ_le hs hnd hγn haγ ho₀ ho
  have hlen' := hlen (fun ℓ hℓ e => by
    have := ofWord_succOf_lt _ hsort e
    have := hamin ℓ (List.mem_of_mem_erase hℓ)
    omega)
  have hs' := TState.invG_run hC H.S_pos H.S_le H.τ_le γ s hs
  obtain ⟨a', v', L', D₁, D₂, D₃, v'', E₁, E₂, E₃, R', x₁, w₁, ha', hv', T, hLx, hRw, hw, hMw⟩ :=
    hH
  have hcan : C.canR θ lam m tie A = C.can (P ++ v' ++ S) := by
    rw [RankCtx.canR_eq, ← hσdef,
      TState.run_perm_of_invG hC H.S_pos H.S_le H.τ_le (perm_erase_append ha) hσ s hs,
      TState.run_append_singleton]
    exact TState.step_word_of_occ hC H.S_pos H.S_le H.τ_le _ hs' ho ha' hv'
  have hR0 : C.canR θ lam m tie A = L' ++ D₃ ++ v'' ++ E₃ ++ R' := by rw [hcan, T.hres]
  have hA1 : A = P ++ (x ++ k ++ y₀) ++ S₀ := by
    rw [← TState.occ_word ho₀, TState.ofWord_word]
  have hPL : P = L' ++ D₁ := T.hL
  obtain ⟨hM₀, hb₀, hfb₀, hkb₀⟩ := occAux_data _ _ _ ho₀
  obtain ⟨-, hb, hfb, hkb⟩ := occAux_data _ _ _ ho
  have hbl0 := (hC.root_primitive b₀ hb₀).length_pos
  have hBound := hBd a hal P x k y₀ S₀ b₀ ho₀
  obtain ⟨-, hlong⟩ := TState.ofWord_occ hC H ho₀
  obtain ⟨-, -, c₀, hc₀, hfc₀, hθc₀⟩ := hlong
  have hc₀l : c₀.length = b₀.length := hC.root_length_eq hb₀ hc₀ hfb₀ hfc₀
    (by simp only [List.length_append]; omega)
  rw [hc₀l] at hθc₀
  simp only [List.length_append] at hθc₀
  have hθ := H.θ_low
  have hfa' := RankCtx.IsCompl.fracPower hv'
  have ha'l : a'.length = b₀.length := by
    rw [← hbl]
    exact hC.root_length_eq hb ha' hfb hfa' (by simp only [List.length_append]; omega)
  have hwa' := hC.root_inv a' ha'
  have hwa'l : (winv C.inv a').length = b₀.length := by rw [winv_length, ha'l]
  have hvl : v'.length + (x ++ k ++ y).length = C.n * b₀.length := by
    have := congrArg List.length hv'.append_winv
    rw [List.length_append, winv_length, length_flatten_replicate, winv_length, ha'l] at this
    exact this
  have hfv' : FracPower (winv C.inv a') v' := ⟨C.n, ⟨[], winv C.inv (x ++ k ++ y), by
    rw [List.nil_append]; exact hv'.append_winv⟩⟩
  have hvv := T.hv
  have hD₂ : D₂.length < C.S * b₀.length := by
    rw [← hwa'l]
    exact L510.side_frac_lt hC ⟨D₁, D₂, D₃, T.triD, Or.inr (Or.inl rfl)⟩ hwa'
      (L510.frac_of_infix hfv' ⟨[], v'' ++ E₁, by rw [hvv]; simp [List.append_assoc]⟩)
  have hE₁ : E₁.length < C.S * b₀.length := by
    rw [← hwa'l]
    exact L510.side_frac_lt hC ⟨E₁, E₂, E₃, T.triE, Or.inl rfl⟩ hwa'
      (L510.frac_of_infix hfv' ⟨D₂ ++ v'', [], by rw [hvv]; simp [List.append_assoc]⟩)
  have hvl' := congrArg List.length hvv
  simp only [List.length_append] at hvl' hvl hlen' hBound
  have e5 : (4 * C.S + 3 * C.τ + 3) * b₀.length =
      4 * (C.S * b₀.length) + 3 * (C.τ * b₀.length) + 3 * b₀.length := by ring
  have e1 : C.S * b₀.length + (C.τ + 1) * b₀.length =
      C.S * b₀.length + C.τ * b₀.length + b₀.length := by ring
  have e2 : (2 * C.S + 3 * C.τ + 3) * b₀.length ≤ θ * b₀.length := Nat.mul_le_mul_right _ hθ
  have e3 : (2 * C.S + 3 * C.τ + 3) * b₀.length =
      2 * (C.S * b₀.length) + 3 * (C.τ * b₀.length) + 3 * b₀.length := by ring
  have e4 : (C.S + C.τ + 1) * b₀.length = C.S * b₀.length + C.τ * b₀.length + b₀.length := by
    ring
  have hSle := H.S_le
  have hSτ : C.S * b₀.length ≤ C.τ * b₀.length + b₀.length := by
    have := Nat.mul_le_mul_right b₀.length hSle
    rw [Nat.add_mul, one_mul] at this
    exact this
  rw [e5] at hBound
  rw [e1] at hlen'
  rw [e3] at e2
  rw [e4] at hpre
  have hv''l : C.S * b₀.length + 2 * (C.τ * b₀.length) + 2 * b₀.length < v''.length := by
    omega
  set R₀ := C.canR θ lam m tie A with hR₀def
  set N := P.length + (C.S * b₀.length + C.τ * b₀.length + b₀.length) with hN
  have hAl : N ≤ A.length := by
    rw [hA1]; simp only [List.length_append]; omega
  have hAN : (A.take N).length = N := by rw [List.length_take]; omega
  have hRN : R₀.take N = A.take N := by
    have := List.prefix_iff_eq_take.1 hpre
    rw [hAN] at this
    exact this.symm
  have toR : ∀ Z, Z <+: A → Z.length ≤ N → Z <+: R₀ := fun Z hZ hl =>
    (prefix_take_of_prefix hZ hl).trans hpre
  have toA : ∀ Z, Z <+: R₀ → Z.length ≤ N → Z <+: A := fun Z hZ hl => by
    have := prefix_take_of_prefix hZ hl
    rw [hRN] at this
    exact this.trans (List.take_prefix _ _)
  have hPA : P <+: A := ⟨(x ++ k ++ y₀) ++ S₀, by rw [hA1]; simp [List.append_assoc]⟩
  have hLD₃ : L' ++ D₃ <+: R₀ := ⟨v'' ++ E₃ ++ R', by rw [hR0]; simp [List.append_assoc]⟩
  have hPLl := congrArg List.length hPL
  simp only [List.length_append] at hPLl
  have h1 : D₃.length < D₁.length + C.S * b₀.length := by
    by_contra hge
    push Not at hge
    set w := (x ++ k ++ y₀).take (C.S * b₀.length) with hwdef
    have hwl : w.length = C.S * b₀.length := by
      rw [hwdef, List.length_take]; simp only [List.length_append]; omega
    have h1a : P ++ w <+: A := by
      rw [hA1, List.append_assoc]
      exact (List.prefix_append_right_inj P).2 ((List.take_prefix _ _).trans
        (List.prefix_append _ _))
    have h1b : P ++ w <+: R₀ := toR _ h1a (by simp only [List.length_append]; omega)
    have h1c : P ++ w <+: L' ++ D₃ := List.prefix_of_prefix_length_le h1b hLD₃
      (by simp only [List.length_append]; omega)
    rw [hPL, List.append_assoc] at h1c
    have h1d : D₁ ++ w <+: D₃ := (List.prefix_append_right_inj L').1 h1c
    exact side_no_frac hC ⟨D₁, D₂, D₃, T.triD, Or.inr (Or.inr rfl)⟩ hb₀ (frac_take hfb₀ _)
      (by rw [hwl]) ((List.infix_append D₁ w []).trans (by simpa using h1d.isInfix))
  have hfv'' : FracPower (winv C.inv a') v'' :=
    L510.frac_of_infix hfv' ⟨D₂, E₁, by rw [hvv]⟩
  have h2 : D₁.length < D₃.length + C.S * b₀.length := by
    by_contra hge
    push Not at hge
    set w := v''.take (C.S * b₀.length) with hwdef
    have hwl : w.length = C.S * b₀.length := by
      rw [hwdef, List.length_take]; omega
    have h2a : L' ++ D₃ ++ w <+: R₀ := by
      rw [hR0]
      have : L' ++ D₃ ++ v'' ++ E₃ ++ R' = (L' ++ D₃) ++ (v'' ++ (E₃ ++ R')) := by
        simp [List.append_assoc]
      rw [this]
      exact (List.prefix_append_right_inj _).2 ((List.take_prefix _ _).trans
        (List.prefix_append _ _))
    have h2b : L' ++ D₃ ++ w <+: A := toA _ h2a (by simp only [List.length_append]; omega)
    have h2c : L' ++ D₃ ++ w <+: P := List.prefix_of_prefix_length_le h2b hPA
      (by simp only [List.length_append]; omega)
    rw [hPL, List.append_assoc] at h2c
    have h2d : D₃ ++ w <+: D₁ := (List.prefix_append_right_inj L').1 h2c
    rw [← hwa'l] at hwl
    exact side_no_frac hC ⟨D₁, D₂, D₃, T.triD, Or.inl rfl⟩ hwa' (frac_take hfv'' _)
      (by rw [hwl]) ((List.infix_append D₃ w []).trans (by simpa using h2d.isInfix))
  set lo := max (L' ++ D₃).length P.length with hlo
  have hlo1 : (L' ++ D₃).length ≤ lo := le_max_left _ _
  have hlo2 : P.length ≤ lo := le_max_right _ _
  have hLD₃l : (L' ++ D₃).length = L'.length + D₃.length := List.length_append
  have hlo3 : lo < P.length + C.S * b₀.length := by
    rcases le_total (L' ++ D₃).length P.length with h | h
    · rw [hlo, max_eq_right h]; omega
    · rw [hlo, max_eq_left h]; omega
  set len := N - lo with hlen
  have hlenτ : (C.τ + 1) * b₀.length ≤ len := by
    have : (C.τ + 1) * b₀.length = C.τ * b₀.length + b₀.length := by ring
    omega
  have hcu : (A.drop lo).take len = ((x ++ k ++ y₀).drop (lo - P.length)).take len := by
    rw [hA1]
    exact seg_mid P (x ++ k ++ y₀) S₀ hlo2 (by simp only [List.length_append]; omega)
  have hcv : (R₀.drop lo).take len = (v''.drop (lo - (L' ++ D₃).length)).take len := by
    rw [hR0]
    have : L' ++ D₃ ++ v'' ++ E₃ ++ R' = (L' ++ D₃) ++ v'' ++ (E₃ ++ R') := by
      simp [List.append_assoc]
    rw [this]
    exact seg_mid (L' ++ D₃) v'' (E₃ ++ R') hlo1 (by omega)
  have hceq : (A.drop lo).take len = (R₀.drop lo).take len :=
    seg_eq_of_take hRN.symm (by omega)
  obtain ⟨K₀, s₁, t₁, hst⟩ := hfb₀
  have hvapp := hv'.append_winv
  have hX1 : D₂ ++ v'' <+: (List.replicate C.n (winv C.inv a')).flatten :=
    ⟨E₁ ++ winv C.inv (x ++ k ++ y), by
      rw [← hvapp, hvv]; simp only [List.append_assoc]⟩
  have hY1 : s₁ ++ (x ++ k ++ y₀) <+: (List.replicate K₀ b₀).flatten :=
    ⟨t₁, by rw [← hst]⟩
  have hX1' := seg_prefix_pow hX1 (lo - (L' ++ D₃).length) len
  have hY1' := seg_prefix_pow hY1 (lo - P.length) len
  rw [← hcv, ← hceq, hcu] at hX1'
  have r1 := hC.rotate_eq_of_common hwa' hb₀ hX1' hY1' (by
    rw [hwa'l, List.length_take, List.length_drop]
    simp only [List.length_append]
    omega)
  obtain ⟨wv, hwv, -⟩ := hv'
  have hX2 : x ++ k <+: (List.replicate C.n a').flatten :=
    ⟨y ++ wv, by rw [← hwv]; simp only [List.append_assoc]⟩
  have hY2 : (s₁ ++ x) ++ k <+: (List.replicate K₀ b₀).flatten :=
    ⟨y₀ ++ t₁, by rw [← hst]; simp only [List.append_assoc]⟩
  have r2 := hC.rotate_eq_of_common ha' hb₀ hX2 hY2 (by rw [ha'l, ← hbl]; exact hkb)
  obtain ⟨t, ht⟩ := L510.rotate_combine
    (s := (s₁ ++ (x ++ k ++ y₀).take (lo - P.length)).length) hbl0 r2
  exact hroot a' ha' _ t (r1.symm.trans ht)

theorem visR_occ (hC : C.Axioms) (hroot : L510.RootNotInv C) (H : C.WordHyp θ A)
    {lam m : ℕ → ℕ} (tie : ℕ → Bool) {a : ℕ} (ha : a ∈ C.canCfgW θ lam m tie A)
    (hamax : ∀ c ∈ C.canCfgW θ lam m tie A, c ≤ a) {P₀ x₀ k₀ y₀ S₀ b₀ : List α}
    (ho₀ : (TState.ofWord C θ A).Occ C a P₀ x₀ k₀ y₀ S₀ b₀) :
    ¬ A.drop (P₀.length + (x₀ ++ k₀ ++ y₀).length - (C.S + C.τ + 1) * b₀.length) <:+
      C.canR θ lam m tie A := by
  intro hsuf
  set s := TState.ofWord C θ A with hsdef
  have K : TC.Std C := ⟨hC, H.S_pos, H.S_le, H.τ_le⟩
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hBd := TState.ofWord_bounded hC H
  have hsort := TState.ofWord_sorted hC H
  have hK := SideSys.canCfg_cfg (TState.sys_ax hC H.S_pos H.S_le H.τ_le hs hnd hBd) lam m tie
  set σ := C.canCfgW θ lam m tie A with hσdef
  have hσ : σ.Nodup := hK.1
  have hσl : ∀ c ∈ σ, c ∈ s.labels := hK.2
  have hal : a ∈ s.labels := hσl a ha
  obtain ⟨z, B, hz⟩ := TState.side_exists hC H.S_pos H.S_le H.τ_le hs hnd hBd hal hσ
  rw [TState.side_of_mem ha] at hz
  obtain ⟨P, x, k, y, S, b, P', S', ho, hH, -⟩ := hz
  set γ := σ.erase a with hγ
  have hγn : γ.Nodup := hσ.erase a
  have haγ : a ∉ γ := not_mem_erase_self hσ a
  have hγbef : ∀ c ∈ γ, Before c a s.labels := by
    intro c hc
    have hcσ := List.mem_of_mem_erase hc
    have hca : c ≠ a := fun e => haγ (e ▸ hc)
    exact (L510.before_iff_lt _ hsort (hσl c hcσ) hal).mpr (by have := hamax c hcσ; omega)
  obtain ⟨P₁, x₁', b₁, ho₁⟩ := occ_run_keep_right K γ s hs hnd hγn hγbef ho₀
  obtain ⟨-, -, ek, ey, eS, -⟩ := TState.occ_unique hC ho ho₁
  subst ek ey eS
  obtain ⟨hbl, -, hlen, -⟩ := TState.occ_run_len hC H.S_pos H.S_le H.τ_le hs hnd hγn haγ ho₀ ho
  have hlen' := hlen (fun ℓ hℓ e => by
    have := ofWord_succOf_lt _ hsort e
    have := hamax ℓ (List.mem_of_mem_erase hℓ)
    omega)
  have hs' := TState.invG_run hC H.S_pos H.S_le H.τ_le γ s hs
  obtain ⟨a', v', L', D₁, D₂, D₃, v'', E₁, E₂, E₃, R', x₁, w₁, ha', hv', T, hLx, hRw, hw, hMw⟩ :=
    hH
  have hcan : C.canR θ lam m tie A = C.can (P ++ v' ++ S) := by
    rw [RankCtx.canR_eq, ← hσdef,
      TState.run_perm_of_invG hC H.S_pos H.S_le H.τ_le (perm_erase_append ha) hσ s hs,
      TState.run_append_singleton]
    exact TState.step_word_of_occ hC H.S_pos H.S_le H.τ_le _ hs' ho ha' hv'
  have hR0 : C.canR θ lam m tie A = L' ++ D₃ ++ v'' ++ E₃ ++ R' := by rw [hcan, T.hres]
  have hA1 : A = P₀ ++ (x₀ ++ k ++ y) ++ S := by
    rw [← TState.occ_word ho₀, TState.ofWord_word]
  have hSR : S = E₂ ++ R' := T.hR
  obtain ⟨hM₀, hb₀, hfb₀, hkb₀⟩ := occAux_data _ _ _ ho₀
  obtain ⟨-, hb, hfb, hkb⟩ := occAux_data _ _ _ ho
  have hbl0 := (hC.root_primitive b₀ hb₀).length_pos
  have hBound := hBd a hal P₀ x₀ k y S b₀ ho₀
  obtain ⟨-, hlong⟩ := TState.ofWord_occ hC H ho₀
  obtain ⟨-, -, c₀, hc₀, hfc₀, hθc₀⟩ := hlong
  have hc₀l : c₀.length = b₀.length := hC.root_length_eq hb₀ hc₀ hfb₀ hfc₀
    (by simp only [List.length_append]; omega)
  rw [hc₀l] at hθc₀
  simp only [List.length_append] at hθc₀
  have hθ := H.θ_low
  have hfa' := RankCtx.IsCompl.fracPower hv'
  have ha'l : a'.length = b₀.length := by
    rw [← hbl]
    exact hC.root_length_eq hb ha' hfb hfa' (by simp only [List.length_append]; omega)
  have hwa' := hC.root_inv a' ha'
  have hwa'l : (winv C.inv a').length = b₀.length := by rw [winv_length, ha'l]
  have hvl : v'.length + (x ++ k ++ y).length = C.n * b₀.length := by
    have := congrArg List.length hv'.append_winv
    rw [List.length_append, winv_length, length_flatten_replicate, winv_length, ha'l] at this
    exact this
  have hfv' : FracPower (winv C.inv a') v' := ⟨C.n, ⟨[], winv C.inv (x ++ k ++ y), by
    rw [List.nil_append]; exact hv'.append_winv⟩⟩
  have hvv := T.hv
  have hD₂ : D₂.length < C.S * b₀.length := by
    rw [← hwa'l]
    exact L510.side_frac_lt hC ⟨D₁, D₂, D₃, T.triD, Or.inr (Or.inl rfl)⟩ hwa'
      (L510.frac_of_infix hfv' ⟨[], v'' ++ E₁, by rw [hvv]; simp [List.append_assoc]⟩)
  have hE₁ : E₁.length < C.S * b₀.length := by
    rw [← hwa'l]
    exact L510.side_frac_lt hC ⟨E₁, E₂, E₃, T.triE, Or.inl rfl⟩ hwa'
      (L510.frac_of_infix hfv' ⟨D₂ ++ v'', [], by rw [hvv]; simp [List.append_assoc]⟩)
  have hvl' := congrArg List.length hvv
  simp only [List.length_append] at hvl' hvl hlen' hBound hsuf
  have e5 : (4 * C.S + 3 * C.τ + 3) * b₀.length =
      4 * (C.S * b₀.length) + 3 * (C.τ * b₀.length) + 3 * b₀.length := by ring
  have e1 : C.S * b₀.length + (C.τ + 1) * b₀.length =
      C.S * b₀.length + C.τ * b₀.length + b₀.length := by ring
  have e2 : (2 * C.S + 3 * C.τ + 3) * b₀.length ≤ θ * b₀.length := Nat.mul_le_mul_right _ hθ
  have e3 : (2 * C.S + 3 * C.τ + 3) * b₀.length =
      2 * (C.S * b₀.length) + 3 * (C.τ * b₀.length) + 3 * b₀.length := by ring
  have e4 : (C.S + C.τ + 1) * b₀.length = C.S * b₀.length + C.τ * b₀.length + b₀.length := by
    ring
  have hSle := H.S_le
  have hSτ : C.S * b₀.length ≤ C.τ * b₀.length + b₀.length := by
    have := Nat.mul_le_mul_right b₀.length hSle
    rw [Nat.add_mul, one_mul] at this
    exact this
  rw [e5] at hBound
  rw [e1] at hlen'
  rw [e3] at e2
  rw [e4] at hsuf
  have hv''l : C.S * b₀.length + 2 * (C.τ * b₀.length) + 2 * b₀.length < v''.length := by
    omega
  set R₀ := C.canR θ lam m tie A with hR₀def
  set δb := C.S * b₀.length + C.τ * b₀.length + b₀.length with hδb
  set N := S.length + δb with hN
  have hu₀l : δb ≤ x₀.length + k.length + y.length := by omega
  have hAl : A.length = P₀.length + (x₀.length + k.length + y.length) + S.length := by
    rw [hA1]; simp only [List.length_append]
  have hst : P₀.length + (x₀.length + k.length + y.length) - δb = A.length - N := by omega
  rw [hst] at hsuf
  have hWl : (A.drop (A.length - N)).length = N := by rw [List.length_drop]; omega
  have hRl : N ≤ R₀.length := by have := hsuf.length_le; omega
  have hRW : R₀.drop (R₀.length - N) = A.drop (A.length - N) := by
    have := List.suffix_iff_eq_drop.1 hsuf
    rw [hWl] at this
    exact this.symm
  have toR : ∀ Z, Z <:+ A → Z.length ≤ N → Z <:+ R₀ := fun Z hZ hl =>
    (suffix_drop_of_suffix hZ hl (by omega)).trans hsuf
  have toA : ∀ Z, Z <:+ R₀ → Z.length ≤ N → Z <:+ A := fun Z hZ hl => by
    have := suffix_drop_of_suffix hZ hl hRl
    rw [hRW] at this
    exact this.trans (List.drop_suffix _ _)
  have hSA : E₂ ++ R' <:+ A := ⟨P₀ ++ (x₀ ++ k ++ y), by rw [hA1, hSR]⟩
  have hE₃R : E₃ ++ R' <:+ R₀ := ⟨L' ++ D₃ ++ v'', by rw [hR0]; simp [List.append_assoc]⟩
  have hSl := congrArg List.length hSR
  simp only [List.length_append] at hSl
  have h1 : E₃.length < E₂.length + C.S * b₀.length := by
    by_contra hge
    push Not at hge
    set w := (x₀ ++ k ++ y).drop ((x₀ ++ k ++ y).length - C.S * b₀.length) with hwdef
    have hwl : w.length = C.S * b₀.length := by
      rw [hwdef, List.length_drop]; simp only [List.length_append]; omega
    have h1a : w ++ E₂ ++ R' <:+ A := by
      rw [hA1, hSR]
      refine ⟨P₀ ++ (x₀ ++ k ++ y).take ((x₀ ++ k ++ y).length - C.S * b₀.length), ?_⟩
      rw [hwdef]
      conv_rhs => rw [← List.take_append_drop ((x₀ ++ k ++ y).length - C.S * b₀.length)
        (x₀ ++ k ++ y)]
      simp only [List.append_assoc]
    have h1b : w ++ E₂ ++ R' <:+ R₀ := toR _ h1a (by simp only [List.length_append]; omega)
    have h1c : (w ++ E₂) ++ R' <:+ E₃ ++ R' := List.suffix_of_suffix_length_le h1b hE₃R
      (by simp only [List.length_append]; omega)
    have h1d : w ++ E₂ <:+ E₃ := suffix_cancel_right h1c
    exact side_no_frac hC ⟨E₁, E₂, E₃, T.triE, Or.inr (Or.inr rfl)⟩ hb₀ (frac_drop hfb₀ _)
      (by rw [hwl]) ((List.infix_append [] w E₂).trans (by simpa using h1d.isInfix))
  have hfv'' : FracPower (winv C.inv a') v'' :=
    L510.frac_of_infix hfv' ⟨D₂, E₁, by rw [hvv]⟩
  have h2 : E₂.length < E₃.length + C.S * b₀.length := by
    by_contra hge
    push Not at hge
    set w := v''.drop (v''.length - C.S * b₀.length) with hwdef
    have hwl : w.length = C.S * b₀.length := by
      rw [hwdef, List.length_drop]; omega
    have h2a : w ++ E₃ ++ R' <:+ R₀ := by
      rw [hR0]
      refine ⟨L' ++ D₃ ++ v''.take (v''.length - C.S * b₀.length), ?_⟩
      rw [hwdef]
      conv_rhs => rw [← List.take_append_drop (v''.length - C.S * b₀.length) v'']
      simp only [List.append_assoc]
    have h2b : w ++ E₃ ++ R' <:+ A := toA _ h2a (by simp only [List.length_append]; omega)
    have h2c : (w ++ E₃) ++ R' <:+ E₂ ++ R' := List.suffix_of_suffix_length_le h2b hSA
      (by simp only [List.length_append]; omega)
    have h2d : w ++ E₃ <:+ E₂ := suffix_cancel_right h2c
    rw [← hwa'l] at hwl
    exact side_no_frac hC ⟨E₁, E₂, E₃, T.triE, Or.inr (Or.inl rfl)⟩ hwa' (frac_drop hfv'' _)
      (by rw [hwl]) ((List.infix_append [] w E₃).trans (by simpa using h2d.isInfix))
  set hi := max S.length (E₃ ++ R').length with hhi
  have hhi1 : S.length ≤ hi := le_max_left _ _
  have hhi2 : (E₃ ++ R').length ≤ hi := le_max_right _ _
  have hE₃Rl : (E₃ ++ R').length = E₃.length + R'.length := List.length_append
  have hhi3 : hi < S.length + C.S * b₀.length := by
    rcases le_total S.length (E₃ ++ R').length with h | h
    · rw [hhi, max_eq_right h]; omega
    · rw [hhi, max_eq_left h]; omega
  set len := N - hi with hlen
  have hlenτ : (C.τ + 1) * b₀.length ≤ len := by
    have : (C.τ + 1) * b₀.length = C.τ * b₀.length + b₀.length := by ring
    omega
  have hR0l : R₀.length = (L' ++ D₃).length + v''.length + (E₃ ++ R').length := by
    rw [hR0]; simp only [List.length_append]; omega
  have hcu : ((A.drop (A.length - N))).take len =
      ((x₀ ++ k ++ y).drop ((x₀ ++ k ++ y).length - δb)).take len := by
    rw [hA1]
    rw [show (P₀ ++ (x₀ ++ k ++ y) ++ S).length - N = P₀.length + ((x₀ ++ k ++ y).length - δb) by
      simp only [List.length_append]; omega]
    rw [seg_mid P₀ (x₀ ++ k ++ y) S (by omega) (by simp only [List.length_append]; omega)]
    congr 2
    omega
  have hcv : ((R₀.drop (R₀.length - N))).take len =
      (v''.drop (R₀.length - N - (L' ++ D₃).length)).take len := by
    have e : R₀ = (L' ++ D₃) ++ v'' ++ (E₃ ++ R') := by rw [hR0]; simp [List.append_assoc]
    rw [show R₀.drop (R₀.length - N) = ((L' ++ D₃) ++ v'' ++ (E₃ ++ R')).drop (R₀.length - N) by
      rw [← e]]
    exact seg_mid (L' ++ D₃) v'' (E₃ ++ R') (by omega) (by omega)
  obtain ⟨K₀, s₁, t₁, hst₁⟩ := hfb₀
  have hvapp := hv'.append_winv
  have hX1 : D₂ ++ v'' <+: (List.replicate C.n (winv C.inv a')).flatten :=
    ⟨E₁ ++ winv C.inv (x ++ k ++ y), by
      rw [← hvapp, hvv]; simp only [List.append_assoc]⟩
  have hY1 : s₁ ++ (x₀ ++ k ++ y) <+: (List.replicate K₀ b₀).flatten :=
    ⟨t₁, by rw [← hst₁]⟩
  have hX1' := seg_prefix_pow hX1 (R₀.length - N - (L' ++ D₃).length) len
  have hY1' := seg_prefix_pow hY1 ((x₀ ++ k ++ y).length - δb) len
  rw [← hcv, hRW, hcu] at hX1'
  have r1 := hC.rotate_eq_of_common hwa' hb₀ hX1' hY1' (by
    rw [hwa'l, List.length_take, List.length_drop]
    simp only [List.length_append]
    omega)
  obtain ⟨wv, hwv, -⟩ := hv'
  have hX2 : x ++ k <+: (List.replicate C.n a').flatten :=
    ⟨y ++ wv, by rw [← hwv]; simp only [List.append_assoc]⟩
  have hY2 : (s₁ ++ x₀) ++ k <+: (List.replicate K₀ b₀).flatten :=
    ⟨y ++ t₁, by rw [← hst₁]; simp only [List.append_assoc]⟩
  have r2 := hC.rotate_eq_of_common ha' hb₀ hX2 hY2 (by rw [ha'l, ← hbl]; exact hkb)
  obtain ⟨t, ht⟩ := L510.rotate_combine
    (s := (s₁ ++ (x₀ ++ k ++ y).take ((x₀ ++ k ++ y).length - δb)).length) hbl0 r2
  exact hroot a' ha' _ t (r1.symm.trans ht)

end Vis

section Occ

variable {α : Type*} {C : RankCtx α}

theorem maxOcc_not_nested {Z P u S P' u' S' : List α} (hZ : Z = P ++ u ++ S)
    (hZ' : Z = P' ++ u' ++ S') (h1 : P.length ≤ P'.length)
    (h2 : P'.length + u'.length ≤ P.length + u.length) (hM' : C.MaxOcc P' u' S')
    (hu : C.IsFrac u) : P.length = P'.length ∧ u'.length = u.length := by
  have hPZ : P <+: Z := ⟨u ++ S, by rw [hZ, List.append_assoc]⟩
  have hP'Z : P' <+: Z := ⟨u' ++ S', by rw [hZ', List.append_assoc]⟩
  obtain ⟨x, hx⟩ := List.prefix_of_prefix_length_le hPZ hP'Z h1
  have e1 : u ++ S = x ++ u' ++ S' := by
    have : P ++ (u ++ S) = P ++ (x ++ u' ++ S') := by
      rw [← List.append_assoc, ← hZ, hZ', ← hx]; simp [List.append_assoc]
    exact List.append_cancel_left this
  have hxl := congrArg List.length hx
  simp only [List.length_append] at hxl
  have hpre1 : x ++ u' <+: u ++ S := ⟨S', by rw [e1]⟩
  have hpre2 : u <+: u ++ S := List.prefix_append _ _
  obtain ⟨y, hy⟩ := List.prefix_of_prefix_length_le hpre1 hpre2
    (by simp only [List.length_append]; omega)
  have e2 : S' = y ++ S := by
    have : x ++ u' ++ (y ++ S) = x ++ u' ++ S' := by
      rw [← List.append_assoc, hy, e1]
    exact (List.append_cancel_left this).symm
  have hfr : C.IsFrac (x ++ u' ++ y) := by rw [hy]; exact hu
  obtain ⟨rfl, rfl⟩ := hM'.2 x y P S hx.symm e2 hfr
  constructor
  · simp at hxl; omega
  · rw [← hy]; simp

theorem window_short {A'' E B'' P u S b : List α} (hZ : A'' ++ E ++ B'' = P ++ u ++ S)
    (hb : b ∈ C.Root) (hbp : 0 < b.length) (hfb : FracPower b u) {k δ θ' : ℕ}
    (hE : S47.Short C k E) (hθ : θ' * b.length ≤ u.length) (h2 : 2 * δ + k ≤ θ')
    (hk : 1 ≤ k)
    (h1 : A''.length < P.length + δ * b.length)
    (h3 : P.length + u.length < (A'' ++ E).length + δ * b.length) : False := by
  have hAEl : (A'' ++ E).length = A''.length + E.length := List.length_append
  obtain ⟨i₁, hi₁a, hi₁A, hi₁⟩ : ∃ i₁, P.length ≤ i₁ ∧ A''.length ≤ i₁ ∧
      (i₁ = P.length ∨ i₁ = A''.length) := by
    rcases le_total P.length A''.length with h | h
    · exact ⟨A''.length, h, le_rfl, Or.inr rfl⟩
    · exact ⟨P.length, le_rfl, h, Or.inl rfl⟩
  obtain ⟨i₂, hi₂a, hi₂A, hi₂⟩ : ∃ i₂, i₂ ≤ P.length + u.length ∧
      i₂ ≤ A''.length + E.length ∧
      (i₂ = P.length + u.length ∨ i₂ = A''.length + E.length) := by
    rcases le_total (P.length + u.length) (A''.length + E.length) with h | h
    · exact ⟨P.length + u.length, le_rfl, h, Or.inl rfl⟩
    · exact ⟨A''.length + E.length, h, le_rfl, Or.inr rfl⟩
  have hmid : i₂ - i₁ < k * b.length := by
    by_cases hlt : i₁ < i₂
    · set w := ((A'' ++ E ++ B'').drop i₁).take (i₂ - i₁) with hw
      have hwE : w = (E.drop (i₁ - A''.length)).take (i₂ - i₁) :=
        seg_mid A'' E B'' hi₁A (by omega)
      have hwu : w = (u.drop (i₁ - P.length)).take (i₂ - i₁) := by
        rw [hw, hZ]; exact seg_mid P u S hi₁a (by omega)
      have hwl : w.length = i₂ - i₁ := by
        rw [hwE, List.length_take, List.length_drop]; omega
      have hinf : w <:+: E := by
        rw [hwE]
        exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
      have hfw : FracPower b w := by rw [hwu]; exact frac_take (frac_drop hfb _) _
      have := hE b hb w hinf hfw
      omega
    · have : 1 * 1 ≤ k * b.length := Nat.mul_le_mul hk hbp
      omega
  have hθ' : (2 * δ + k) * b.length ≤ θ' * b.length := Nat.mul_le_mul_right _ h2
  have e : (2 * δ + k) * b.length = 2 * (δ * b.length) + k * b.length := by ring
  rw [e] at hθ'
  rcases hi₁ with hi₁ | hi₁ <;> rcases hi₂ with hi₂ | hi₂ <;> omega

end Occ

section Clause

variable {α : Type*} {C : RankCtx α}

theorem gapClause_canR (hC : C.Axioms) (hroot : L510.RootNotInv C) {θ : ℕ}
    {Z A'' E B'' M : List α} (H : C.WordHyp θ Z) (hZ : Z = A'' ++ E ++ B'')
    (hE : S47.Short C C.τ E) (hτ1 : 1 ≤ C.τ) (hθ : 2 * (C.S + C.τ + 1) + C.τ ≤ θ)
    {lam m : ℕ → ℕ} (tie : ℕ → Bool) (hc : C.canR θ lam m tie Z = A'' ++ M ++ B'') :
    C.canR θ lam m tie Z = Z := by
  classical
  set σ := C.canCfgW θ lam m tie Z with hσdef
  by_cases hσ : σ = []
  · exact canR_self_of_nil C θ lam m tie Z hσ
  exfalso
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hBd := TState.ofWord_bounded hC H
  have hK := SideSys.canCfg_cfg (TState.sys_ax hC H.S_pos H.S_le H.τ_le hs hnd hBd) lam m tie
  have hσl : ∀ c ∈ σ, c ∈ (TState.ofWord C θ Z).labels := hK.2
  have hex : ∃ a, a ∈ σ := List.exists_mem_of_ne_nil σ hσ
  set a := Nat.find hex with hadef
  have ha : a ∈ σ := Nat.find_spec hex
  have hamin : ∀ c ∈ σ, a ≤ c := fun c hc => Nat.find_min' hex hc
  have hne : σ.toFinset.Nonempty := ⟨a, List.mem_toFinset.2 ha⟩
  set a' := σ.toFinset.max' hne with ha'def
  have ha' : a' ∈ σ := List.mem_toFinset.1 (Finset.max'_mem _ _)
  have hamax : ∀ c ∈ σ, c ≤ a' := fun c hc => Finset.le_max' _ c (List.mem_toFinset.2 hc)
  obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀, ho₀⟩ := TState.occ_exists hs (hσl a ha)
  obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, ho₁⟩ := TState.occ_exists hs (hσl a' ha')
  have vL := visL_occ hC hroot H tie ha hamin ho₀
  have vR := visR_occ hC hroot H tie ha' hamax ho₁
  rw [hc] at vL vR
  obtain ⟨hP₀a, hl₀⟩ := TState.ofWord_occ hC H ho₀
  obtain ⟨hP₁a, hl₁⟩ := TState.ofWord_occ hC H ho₁
  obtain ⟨hM₀, hb₀, hfb₀, hkb₀⟩ := occAux_data _ _ _ ho₀
  obtain ⟨hM₁, hb₁, hfb₁, hkb₁⟩ := occAux_data _ _ _ ho₁
  have hb₀p := (hC.root_primitive b₀ hb₀).length_pos
  have hb₁p := (hC.root_primitive b₁ hb₁).length_pos
  obtain ⟨hZ₀, -, c₀, hc₀, hfc₀, hθc₀⟩ := hl₀
  obtain ⟨hZ₁, -, c₁, hc₁, hfc₁, hθc₁⟩ := hl₁
  have hc₀l : c₀.length = b₀.length := hC.root_length_eq hb₀ hc₀ hfb₀ hfc₀
    (by simp only [List.length_append]; omega)
  have hc₁l : c₁.length = b₁.length := hC.root_length_eq hb₁ hc₁ hfb₁ hfc₁
    (by simp only [List.length_append]; omega)
  rw [hc₀l] at hθc₀
  rw [hc₁l] at hθc₁
  set u₀ := x₀ ++ k₀ ++ y₀ with hu₀
  set u₁ := x₁ ++ k₁ ++ y₁ with hu₁
  set δ := C.S + C.τ + 1 with hδ
  have hδθ : δ ≤ θ := by omega
  have hδu₀ : δ * b₀.length ≤ u₀.length := (Nat.mul_le_mul_right _ hδθ).trans hθc₀
  have hδu₁ : δ * b₁.length ≤ u₁.length := (Nat.mul_le_mul_right _ hδθ).trans hθc₁
  have hZl := congrArg List.length hZ
  simp only [List.length_append] at hZl
  have h1 : A''.length < P₀.length + δ * b₀.length := by
    by_contra hge
    push Not at hge
    apply vL
    have : Z.take (P₀.length + δ * b₀.length) <+: A'' := by
      rw [hZ, List.append_assoc, List.take_append_of_le_length hge]
      exact List.take_prefix _ _
    exact this.trans ⟨M ++ B'', by simp [List.append_assoc]⟩
  have h3 : P₁.length + u₁.length < (A'' ++ E).length + δ * b₁.length := by
    by_contra hge
    push Not at hge
    apply vR
    have hle : (A'' ++ E).length ≤ P₁.length + u₁.length - δ * b₁.length := by omega
    have : Z.drop (P₁.length + u₁.length - δ * b₁.length) <:+ B'' := by
      rw [hZ]
      obtain ⟨d, hd⟩ : ∃ d, P₁.length + u₁.length - δ * b₁.length = (A'' ++ E).length + d :=
        ⟨_, (Nat.add_sub_of_le hle).symm⟩
      rw [hd, List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append]
      exact List.drop_suffix _ _
    exact this.trans ⟨A'' ++ M, rfl⟩
  have hord : P₀.length ≤ P₁.length := by rw [hP₀a, hP₁a]; exact hamin a' ha'
  have hends : P₀.length + u₀.length ≤ P₁.length + u₁.length := by
    by_contra hlt
    push Not at hlt
    obtain ⟨e1, e2⟩ := maxOcc_not_nested hZ₀ hZ₁ hord (le_of_lt hlt) hM₁ hM₀.1
    omega
  have hE' : S47.Short C C.τ E := hE
  rcases le_total b₁.length b₀.length with hbb | hbb
  · have : δ * b₁.length ≤ δ * b₀.length := Nat.mul_le_mul_left _ hbb
    exact window_short (hZ.symm.trans hZ₀) hb₀ hb₀p hfb₀ hE' hθc₀ hθ hτ1 h1 (by omega)
  · have : δ * b₀.length ≤ δ * b₁.length := Nat.mul_le_mul_left _ hbb
    exact window_short (hZ.symm.trans hZ₁) hb₁ hb₁p hfb₁ hE' hθc₁ hθ hτ1 (by omega) h3

end Clause

end P719

end BurnsideOdd
