import BurnsideOdd.StableD
import BurnsideOdd.Section47a
import BurnsideOdd.OfWord

namespace BurnsideOdd

namespace S47f

open RankCtx

variable {α ι : Type*}

def TurnM (C : RankCtx α) (A B : List α) (q : ℚ) : Prop :=
  ∃ L u R a v, S47.TurnData C A B L u R a v ∧ u ≠ [] ∧ q = (u.length : ℚ) / a.length

def StepM (C : RankCtx α) (P : ℚ → Prop) (S : Set (List α)) (A B : List α) : Prop :=
  A ∈ S ∧ B ∈ S ∧ ∃ q, P q ∧ TurnM C A B q

def PathM (C : RankCtx α) (P : ℚ → Prop) (S : Set (List α)) : List α → List α → Prop :=
  Relation.ReflTransGen (StepM C P S)

theorem le_meas {k u a : ℕ} (ha : 0 < a) (h : k * a ≤ u) : (k : ℚ) ≤ (u : ℚ) / a := by
  rw [le_div_iff₀ (by exact_mod_cast ha)]
  exact_mod_cast h

section Config

variable [DecidableEq ι] {C : RankCtx α}

theorem run_perm (hC : C.Axioms) {l σ σ' : List ι} {s : TState ι α} (h : Stb.C1 C l s)
    (hσ : σ.Nodup) (hsub : ∀ i ∈ σ, i ∈ l) (hp : σ.Perm σ') : s.run C σ = s.run C σ' :=
  Stb.prop_4_54 hC hp s (Stb.c1_sub h hσ hsub)

theorem fwd_step (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {s : TState ι α}
    (hs : Stb.Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) {σ : List ι}
    (hσ : σ.Nodup) (hsub : ∀ i ∈ σ, i ∈ l) {m : ι} (hm : m ∈ l) (hmσ : m ∉ σ) :
    ∃ q, (C.τ : ℚ) + 1 ≤ q ∧ TurnM C (s.run C σ).word (s.run C (σ ++ [m])).word q := by
  obtain ⟨l', hs', hA', hl', hin⟩ := Stb.stable_run hC hSτ σ l s hs hA hl hσ hsub
  have hml' := hin m hm hmσ
  have hsol' : Stb.SolA C l' [] (s.run C σ).head (s.run C σ).tail :=
    hs'.1.2 [] List.nodup_nil (by intro i hi; cases hi)
  obtain ⟨P, x, k, y, S, b, hocc⟩ := Stb.occ_exists_at hsol' (by rw [hl']; exact hml')
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ hocc
  obtain ⟨h1, h2⟩ := hs'.2 m hml' _ _ _ _ _ _ hocc
  have hlen : (x ++ k ++ y).length ≤ C.n * b.length := by
    have := Nat.le_add_right (x ++ k ++ y).length
      ((4 * C.τ + 1 + Stb.closeCount C l' (s.run C σ) m * (2 * C.τ + 1)) * b.length)
    omega
  obtain ⟨a, ha, hal, v, hv⟩ := hC.exists_compl hb hfb hlen
  have hword := TState.occ_word hocc
  have hstep := Stb.step_word_occ hC hsol' hA' hml' hocc ha hv
  rw [Stb.run_concat]
  have hbl := (hC.root_primitive b hb).length_pos
  refine ⟨((x ++ k ++ y).length : ℚ) / a.length, ?_,
    ⟨P, x ++ k ++ y, S, a, v, ⟨hword, hA', hM, ha, hv, hstep⟩, ?_, rfl⟩⟩
  · have := le_meas (k := C.τ + 1) (u := (x ++ k ++ y).length) (a := a.length)
      (by rw [hal]; exact hbl) (by rw [hal]; exact h1)
    push_cast at this
    exact this
  · exact List.ne_nil_of_length_pos (lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) hbl) h1)

theorem hat_long (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {s : TState ι α}
    (hs : Stb.Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) {σ : List ι}
    (hσ : σ.Nodup) (hsub : ∀ i ∈ σ, i ∈ l) {j : ι} (hj : j ∈ σ) {P' w S' : List α}
    (hh : Stb.HatIn C s σ j P' w S') {c : List α} (hc : c ∈ C.Root) (hfc : FracPower c w) :
    (C.τ + 1) * c.length ≤ w.length := by
  obtain ⟨l', hs', hA', -, hjl'⟩ := Stb.before_last hC hSτ hs hA hl hσ hsub hj
  obtain ⟨P, x, k, y, S, b, hocc, hhat⟩ := hh
  have hhat' := hhat
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, ha, hv, T, hL, hR, hw, hM⟩ := hhat
  obtain ⟨hMo, hb, hfb, hkb⟩ := occAux_data _ _ _ hocc
  obtain ⟨h1, h2⟩ := hs'.2 j hjl' _ _ _ _ _ _ hocc
  have hword := TState.occ_word hocc
  have hA'' : P ++ (x ++ k ++ y) ++ S ∈ C.Can := by rw [← hword]; exact hA'
  have hal : a.length = b.length := hC.root_length_eq hb ha (fracPower_core hfb)
    (fracPower_core (IsCompl.fracPower hv)) hkb
  have hcost := hC.cost_remainder ha hv T
  have hlen := hv.length
  rw [hal] at hcost hlen
  have hτ := hC.tau_pos hb
  have eK : (4 * C.τ + 1 + Stb.closeCount C l' (s.run C (σ.erase j)) j * (2 * C.τ + 1)) *
      b.length = (4 * C.τ + 1) * b.length +
        Stb.closeCount C l' (s.run C (σ.erase j)) j * (2 * C.τ + 1) * b.length := by ring
  have e2 : (4 * C.τ + 1) * b.length = (C.τ + 1) * b.length + 3 * (C.τ * b.length) := by ring
  have e3 := Nat.mul_le_mul_right b.length hSτ
  have hv' : (C.τ + 1) * b.length ≤ v'.length := by omega
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hfa : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  have hv'w : v' <:+: w := ⟨x₁, w₁, by rw [hw]⟩
  have hfc' : FracPower c v' := S47.frac_sub hfc hv'w
  have hia : (winv C.inv a).length = b.length := by rw [winv_length, hal]
  have hcl : c.length = (winv C.inv a).length :=
    hC.root_length_eq (hC.root_inv a ha) hc hfa hfc' (by rw [hia]; exact hv')
  rw [hcl, hia]
  have := hv'w.length_le
  omega

theorem bwd_step (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {s : TState ι α}
    (hs : Stb.Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) {σ : List ι}
    (hσ : σ.Nodup) (hsub : ∀ i ∈ σ, i ∈ l) {j : ι} (hj : j ∈ σ)
    (hbd : S47.Bounded C (C.n : ℚ) (s.run C σ).word) :
    ∃ q, (C.τ : ℚ) + 1 ≤ q ∧ TurnM C (s.run C σ).word (s.run C (σ.erase j)).word q := by
  obtain ⟨-, -, hAσ, -, -⟩ := Stb.stable_run hC hSτ σ l s hs hA hl hσ hsub
  obtain ⟨P', w, S', hh⟩ := Stb.hat_exists hC hSτ hs hA hl hσ hsub hj
  have hwd := Stb.hat_word hC hSτ hs hA hl hσ hsub hj hh
  have hM : C.MaxOcc P' w S' := by
    obtain ⟨_, _, _, _, _, _, _, hhat⟩ := hh
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hM⟩ := hhat
    exact hM
  obtain ⟨c, hc, hfc⟩ := hM.1
  have hcl := (hC.root_primitive c hc).length_pos
  have hlenw : w.length ≤ C.n * c.length := by
    have := hbd c hc w ⟨P', S', by rw [hwd]⟩ hfc
    exact_mod_cast this
  obtain ⟨c', hc', hcc, ŵ, hŵ⟩ := hC.exists_compl hc hfc hlenw
  have hinv := Stb.hat_inverse hC hSτ hs hA hl hσ hsub hj hh hc' hŵ
  have hlong := hat_long hC hSτ hs hA hl hσ hsub hj hh hc hfc
  refine ⟨(w.length : ℚ) / c'.length, ?_, ⟨P', w, S', c', ŵ, ⟨hwd, hAσ, hM, hc', hŵ, hinv.symm⟩,
    ?_, rfl⟩⟩
  · have := le_meas (k := C.τ + 1) (u := w.length) (a := c'.length)
      (by rw [hcc]; exact hcl) (by rw [hcc]; exact hlong)
    push_cast at this
    exact this
  · exact List.ne_nil_of_length_pos (lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) hcl) hlong)

def Agree (l σ₁ σ₂ : List ι) (m : ι) : Prop :=
  (∀ A p B, l = A ++ p :: m :: B → (p ∈ σ₁ ↔ p ∈ σ₂)) ∧
    (∀ A q B, l = A ++ m :: q :: B → (q ∈ σ₁ ↔ q ∈ σ₂))

def Near (l σ σr : List ι) (m : ι) : Prop :=
  Agree l σ σr m ∨ (∃ q ∈ l, q ∉ σ ∧ q ≠ m ∧ Agree l (σ ++ [q]) σr m) ∨
    (∃ q ∈ σ, q ≠ m ∧ Agree l (σ.erase q) σr m)

omit [DecidableEq ι] in
theorem nodup_concat {σ : List ι} (hσ : σ.Nodup) {q : ι} (hq : q ∉ σ) : (σ ++ [q]).Nodup :=
  (List.perm_append_singleton q σ).nodup_iff.mpr (List.nodup_cons.mpr ⟨hq, hσ⟩)

theorem perm_erase_concat {σ : List ι} {q : ι} (hq : q ∈ σ) : σ.Perm (σ.erase q ++ [q]) :=
  (List.perm_cons_erase hq).trans (List.perm_append_singleton q _).symm

theorem ref_bound (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {s : TState ι α}
    (hs : Stb.Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) {σ' σr : List ι}
    (hσ' : σ'.Nodup) (hsub' : ∀ i ∈ σ', i ∈ l) (hσr : σr.Nodup) (hsubr : ∀ i ∈ σr, i ∈ l)
    {m : ι} (hm : m ∈ l) (hmσ' : m ∉ σ') (hmr : m ∉ σr) {κ : ℚ}
    (hbd : S47.Bounded C κ (s.run C σr).word) (hag : Agree l σ' σr m)
    {P x k y S b : List α} (hocc : (s.run C σ').Occ C m P x k y S b) :
    ((x ++ k ++ y).length : ℚ) ≤ κ * b.length := by
  obtain ⟨l', hs', -, hl', hin⟩ := Stb.stable_run hC hSτ σr l s hs hA hl hσr hsubr
  have hsol' : Stb.SolA C l' [] (s.run C σr).head (s.run C σr).tail :=
    hs'.1.2 [] List.nodup_nil (by intro i hi; cases hi)
  obtain ⟨Pr, xr, kr, yr, Sr, br, hoccr⟩ :=
    Stb.occ_exists_at hsol' (by rw [hl']; exact hin m hm hmr)
  obtain ⟨e, -⟩ := Stb.remark_4_60_full hC hSτ hs hA hl hm hσ' hσr hsub' hsubr hmσ' hmr
    hag.1 hag.2 hocc hoccr
  obtain ⟨-, hb, hfb, -⟩ := occAux_data _ _ _ hocc
  have hwr := TState.occ_word hoccr
  exact hbd b hb (x ++ k ++ y) ⟨Pr, Sr, by rw [e, hwr]⟩ hfb

omit [DecidableEq ι] in
theorem fin_arith {X X' bl bl' : ℕ} {κ : ℚ} (S τ : ℕ) (hbb : bl' = bl)
    (h : X ≤ X' + (S * bl + (τ + 1) * bl)) (hr : (X' : ℚ) ≤ κ * bl') :
    (X : ℚ) ≤ (κ + (S + τ + 1)) * bl := by
  subst hbb
  have h' : (X : ℚ) ≤ X' + (S * bl' + (τ + 1) * bl') := by exact_mod_cast h
  have e : (κ + (S + τ + 1)) * (bl' : ℚ) = κ * bl' + (S * bl' + (τ + 1) * bl') := by ring
  rw [e]
  linarith

theorem trk_bound (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {s : TState ι α}
    (hs : Stb.Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) {σ σr : List ι}
    (hσ : σ.Nodup) (hsub : ∀ i ∈ σ, i ∈ l) (hσr : σr.Nodup) (hsubr : ∀ i ∈ σr, i ∈ l)
    {m : ι} (hm : m ∈ l) (hmσ : m ∉ σ) (hmr : m ∉ σr) {κ : ℚ}
    (hbd : S47.Bounded C κ (s.run C σr).word) (hnear : Near l σ σr m)
    {P x k y S b : List α} (hocc : (s.run C σ).Occ C m P x k y S b) :
    ((x ++ k ++ y).length : ℚ) ≤ (κ + (C.S + C.τ + 1)) * b.length := by
  have hb0 : (0 : ℚ) ≤ b.length := by positivity
  have hD : (0 : ℚ) ≤ ((C.S : ℚ) + C.τ + 1) * b.length := by positivity
  clear hD
  rcases hnear with hag | ⟨q, hql, hqσ, hqm, hag⟩ | ⟨q, hqσ, hqm, hag⟩
  · have := ref_bound hC hSτ hs hA hl hσ hsub hσr hsubr hm hmσ hmr hbd hag hocc
    nlinarith
  · have hσ' := nodup_concat hσ hqσ
    have hsub' : ∀ i ∈ σ ++ [q], i ∈ l := by
      intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact hsub i hi
      · rw [List.mem_singleton.mp hi]; exact hql
    have hmσ' : m ∉ σ ++ [q] := by
      intro h
      rcases List.mem_append.mp h with h | h
      · exact hmσ h
      · exact hqm (List.mem_singleton.mp h).symm
    obtain ⟨l', hs', hA', hl', hin⟩ := Stb.stable_run hC hSτ σ l s hs hA hl hσ hsub
    obtain ⟨l'', hs'', -, hl'', hin''⟩ := Stb.stable_run hC hSτ _ l s hs hA hl hσ' hsub'
    have hsol'' : Stb.SolA C l'' [] (s.run C (σ ++ [q])).head (s.run C (σ ++ [q])).tail :=
      hs''.1.2 [] List.nodup_nil (by intro i hi; cases hi)
    obtain ⟨P', x', k', y', S', b', hocc'⟩ :=
      Stb.occ_exists_at hsol'' (by rw [hl'']; exact hin'' m hm hmσ')
    have hr := ref_bound hC hSτ hs hA hl hσ' hsub' hσr hsubr hm hmσ' hmr hbd hag hocc'
    rw [Stb.run_concat] at hocc'
    obtain ⟨e1, e2, -, h4, -⟩ := Stb.rel_after_step hC hSτ hs' hA' hl' (hin q hql hqσ)
      (Ne.symm hqm) hocc hocc'
    have hk := congrArg List.length e1
    have h5 : (x ++ k ++ y).length ≤ (x' ++ k' ++ y').length +
        (C.S * b.length + (C.τ + 1) * b.length) := by
      simp only [List.length_append] at hk ⊢; omega
    exact fin_arith C.S C.τ e2 h5 hr
  · have hσ' := hσ.erase q
    have hsub' : ∀ i ∈ σ.erase q, i ∈ l := fun i hi => hsub i (List.mem_of_mem_erase hi)
    have hmσ' : m ∉ σ.erase q := fun h => hmσ (List.mem_of_mem_erase h)
    obtain ⟨l', hs', hA', hl', hin⟩ := Stb.stable_run hC hSτ _ l s hs hA hl hσ' hsub'
    have hsol' : Stb.SolA C l' [] (s.run C (σ.erase q)).head (s.run C (σ.erase q)).tail :=
      hs'.1.2 [] List.nodup_nil (by intro i hi; cases hi)
    obtain ⟨P', x', k', y', S', b', hocc'⟩ :=
      Stb.occ_exists_at hsol' (by rw [hl']; exact hin m hm hmσ')
    have hr := ref_bound hC hSτ hs hA hl hσ' hsub' hσr hsubr hm hmσ' hmr hbd hag hocc'
    have hrun : s.run C σ = (s.run C (σ.erase q)).step C q := by
      rw [run_perm hC hs.1 hσ hsub (perm_erase_concat hqσ), Stb.run_concat]
    rw [hrun] at hocc
    have hqn : q ∉ σ.erase q := hσ.not_mem_erase
    obtain ⟨e1, e2, h3, -, -⟩ := Stb.rel_after_step hC hSτ hs' hA' hl'
      (hin q (hsub q hqσ) hqn) (Ne.symm hqm) hocc' hocc
    have hk := congrArg List.length e1
    rw [← e2] at h3
    have h5 : (x ++ k ++ y).length ≤ (x' ++ k' ++ y').length +
        (C.S * b.length + (C.τ + 1) * b.length) := by
      simp only [List.length_append] at hk ⊢; omega
    exact fin_arith C.S C.τ e2.symm h5 hr

theorem hatIn_perm (hC : C.Axioms) {l σ σ' : List ι} {s : TState ι α} (h : Stb.C1 C l s)
    (hσ : σ.Nodup) (hsub : ∀ i ∈ σ, i ∈ l) (hp : σ.Perm σ') {j : ι} {P w S : List α}
    (hh : Stb.HatIn C s σ j P w S) : Stb.HatIn C s σ' j P w S := by
  obtain ⟨P0, x, k, y, S0, b, hocc, hhat⟩ := hh
  have e : s.run C (σ.erase j) = s.run C (σ'.erase j) :=
    run_perm hC h (hσ.erase j) (fun i hi => hsub i (List.mem_of_mem_erase hi)) (hp.erase j)
  exact ⟨P0, x, k, y, S0, b, e ▸ hocc, hhat⟩

omit [DecidableEq ι] in
theorem hatOcc_maxOcc {P u S P' w S' : List α} (h : C.HatOcc P u S P' w S') :
    C.MaxOcc P' w S' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hM⟩ := h
  exact hM

theorem hatIn_maxOcc {s : TState ι α} {σ : List ι} {j : ι} {P w S : List α}
    (hh : Stb.HatIn C s σ j P w S) : C.MaxOcc P w S := by
  obtain ⟨_, _, _, _, _, _, _, hhat⟩ := hh
  exact hatOcc_maxOcc hhat

structure HatLocal (C : RankCtx α) (l : List ι) (s : TState ι α) : Prop where
  same : ∀ σ₁ σ₂ : List ι, σ₁.Nodup → σ₂.Nodup → (∀ i ∈ σ₁, i ∈ l) → (∀ i ∈ σ₂, i ∈ l) →
    ∀ j, j ∈ σ₁ → j ∈ σ₂ → Agree l σ₁ σ₂ j →
    ∀ P₁ w₁ S₁ P₂ w₂ S₂, Stb.HatIn C s σ₁ j P₁ w₁ S₁ → Stb.HatIn C s σ₂ j P₂ w₂ S₂ → w₁ = w₂
  up : ∀ σ : List ι, σ.Nodup → (∀ i ∈ σ, i ∈ l) → ∀ j q, j ∈ σ → q ∈ l → q ∉ σ →
    ∀ P₁ w₁ S₁ P₂ w₂ S₂, Stb.HatIn C s σ j P₁ w₁ S₁ → Stb.HatIn C s (σ ++ [q]) j P₂ w₂ S₂ →
    ∀ c ∈ C.Root, FracPower c w₁ → ∀ c' ∈ C.Root, FracPower c' w₂ →
      (w₁.length : ℚ) / c.length < (w₂.length : ℚ) / c'.length + S47.eps C ∧
      (w₂.length : ℚ) / c'.length < (w₁.length : ℚ) / c.length + S47.eps C

omit [DecidableEq ι] in
theorem div_bound {w c wr cr : ℕ} {κ e : ℚ} (hc : 0 < c) (hcr : 0 < cr)
    (h : (w : ℚ) / c < (wr : ℚ) / cr + e) (hr : (wr : ℚ) ≤ κ * cr) : (w : ℚ) ≤ (κ + e) * c := by
  have hcr' : (0 : ℚ) < cr := by exact_mod_cast hcr
  have hc' : (0 : ℚ) < c := by exact_mod_cast hc
  have h1 : (wr : ℚ) / cr ≤ κ := by rw [div_le_iff₀ hcr']; exact hr
  have h2 : (w : ℚ) / c < κ + e := by linarith
  rw [div_lt_iff₀ hc'] at h2
  linarith

theorem hat_bound (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {s : TState ι α}
    (hs : Stb.Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l)
    (hloc : HatLocal C l s) {σ σr : List ι}
    (hσ : σ.Nodup) (hsub : ∀ i ∈ σ, i ∈ l) (hσr : σr.Nodup) (hsubr : ∀ i ∈ σr, i ∈ l)
    {j : ι} (hjσ : j ∈ σ) (hjr : j ∈ σr) {κ : ℚ}
    (hbd : S47.Bounded C κ (s.run C σr).word) (hnear : Near l σ σr j)
    {P w S : List α} (hh : Stb.HatIn C s σ j P w S) {c : List α} (hc : c ∈ C.Root)
    (hfc : FracPower c w) : (w.length : ℚ) ≤ (κ + S47.eps C) * c.length := by
  have he : (0 : ℚ) ≤ S47.eps C := by unfold S47.eps; positivity
  have hcl := (hC.root_primitive c hc).length_pos
  have hcl' : (0 : ℚ) ≤ c.length := by positivity
  obtain ⟨Pr, wr, Sr, hr⟩ := Stb.hat_exists hC hSτ hs hA hl hσr hsubr hjr
  have hwr := Stb.hat_word hC hSτ hs hA hl hσr hsubr hjr hr
  obtain ⟨cr, hcr, hfcr⟩ := (hatIn_maxOcc hr).1
  have hcrl := (hC.root_primitive cr hcr).length_pos
  have hbr : (wr.length : ℚ) ≤ κ * cr.length := hbd cr hcr wr ⟨Pr, Sr, hwr.symm⟩ hfcr
  rcases hnear with hag | ⟨q, hql, hqσ, hqj, hag⟩ | ⟨q, hqσ, hqj, hag⟩
  · have e := hloc.same σ σr hσ hσr hsub hsubr j hjσ hjr hag _ _ _ _ _ _ hh hr
    subst e
    have := hbd c hc w ⟨Pr, Sr, hwr.symm⟩ hfc
    nlinarith
  · have hσ' := nodup_concat hσ hqσ
    have hsub' : ∀ i ∈ σ ++ [q], i ∈ l := by
      intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact hsub i hi
      · rw [List.mem_singleton.mp hi]; exact hql
    have hj' : j ∈ σ ++ [q] := List.mem_append_left _ hjσ
    obtain ⟨P₂, w₂, S₂, h₂⟩ := Stb.hat_exists hC hSτ hs hA hl hσ' hsub' hj'
    have e := hloc.same _ σr hσ' hσr hsub' hsubr j hj' hjr hag _ _ _ _ _ _ h₂ hr
    subst e
    have := (hloc.up σ hσ hsub j q hjσ hql hqσ _ _ _ _ _ _ hh h₂ c hc hfc cr hcr hfcr).1
    exact div_bound hcl hcrl this hbr
  · have hσ' := hσ.erase q
    have hsub' : ∀ i ∈ σ.erase q, i ∈ l := fun i hi => hsub i (List.mem_of_mem_erase hi)
    have hj' : j ∈ σ.erase q := (List.mem_erase_of_ne (Ne.symm hqj)).mpr hjσ
    obtain ⟨P₁, w₁, S₁, h₁⟩ := Stb.hat_exists hC hSτ hs hA hl hσ' hsub' hj'
    have e := hloc.same _ σr hσ' hσr hsub' hsubr j hj' hjr hag _ _ _ _ _ _ h₁ hr
    subst e
    have hh' := hatIn_perm hC hs.1 hσ hsub (perm_erase_concat hqσ) hh
    have hqn : q ∉ σ.erase q := hσ.not_mem_erase
    have := (hloc.up _ hσ' hsub' j q hj' (hsub q hqσ) hqn _ _ _ _ _ _ h₁ hh' cr hcr hfcr
      c hc hfc).2
    exact div_bound hcl hcrl this hbr

def NoNew (C : RankCtx α) (l : List ι) (s : TState ι α) (θ₁ : ℚ) : Prop :=
  ∀ σ : List ι, σ.Nodup → (∀ i ∈ σ, i ∈ l) → ∀ P w S c, (s.run C σ).word = P ++ w ++ S →
    C.MaxOcc P w S → c ∈ C.Root → FracPower c w → θ₁ * c.length ≤ w.length →
    (∃ j ∈ σ, Stb.HatIn C s σ j P w S) ∨
    (∃ m ∈ l, m ∉ σ ∧ ∃ x k y b, (s.run C σ).Occ C m P x k y S b ∧ w = x ++ k ++ y)

theorem config_bounded (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {s : TState ι α}
    (hs : Stb.Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) {θ₁ κ : ℚ}
    (hnew : NoNew C l s θ₁) (hloc : HatLocal C l s) (hθ : θ₁ ≤ κ + S47.eps C)
    (hτκ : (C.τ : ℚ) + 1 ≤ κ + S47.eps C) {σ : List ι} (hσ : σ.Nodup) (hsub : ∀ i ∈ σ, i ∈ l)
    (htrk : ∀ m ∈ l, m ∉ σ → ∃ σr : List ι, σr.Nodup ∧ (∀ i ∈ σr, i ∈ l) ∧ m ∉ σr ∧
      S47.Bounded C κ (s.run C σr).word ∧ Near l σ σr m)
    (hhat : ∀ j ∈ σ, ∃ σr : List ι, σr.Nodup ∧ (∀ i ∈ σr, i ∈ l) ∧ j ∈ σr ∧
      S47.Bounded C κ (s.run C σr).word ∧ Near l σ σr j) :
    S47.Bounded C (κ + S47.eps C) (s.run C σ).word := by
  rw [S47.bounded_iff_max hC hτκ]
  intro P w S hX hM c hc hfc
  have hcl' : (0 : ℚ) ≤ c.length := by positivity
  by_cases hlt : (w.length : ℚ) < θ₁ * c.length
  · have : θ₁ * c.length ≤ (κ + S47.eps C) * c.length := mul_le_mul_of_nonneg_right hθ hcl'
    linarith
  · have hlt := not_lt.mp hlt
    rcases hnew σ hσ hsub P w S c hX hM hc hfc hlt with ⟨j, hj, hh⟩ |
      ⟨m, hm, hmσ, x, k, y, b, hocc, hw⟩
    · obtain ⟨σr, hσr, hsubr, hjr, hbd, hnear⟩ := hhat j hj
      exact hat_bound hC hSτ hs hA hl hloc hσ hsub hσr hsubr hj hjr hbd hnear hh hc hfc
    · obtain ⟨σr, hσr, hsubr, hmr, hbd, hnear⟩ := htrk m hm hmσ
      have h1 := trk_bound hC hSτ hs hA hl hσ hsub hσr hsubr hm hmσ hmr hbd hnear hocc
      obtain ⟨-, hb, hfb, hkb⟩ := occAux_data _ _ _ hocc
      have hkl : (C.τ + 1) * b.length ≤ (x ++ k ++ y).length := by
        have : k.length ≤ (x ++ k ++ y).length := by simp only [List.length_append]; omega
        omega
      have hcb : c.length = b.length := hC.root_length_eq hb hc hfb (hw ▸ hfc) hkl
      rw [hw, hcb]
      have hSτq : (C.S : ℚ) ≤ C.τ := by exact_mod_cast hSτ
      have hb0 : (0 : ℚ) ≤ b.length := by positivity
      have : (κ + (C.S + C.τ + 1)) * (b.length : ℚ) ≤ (κ + S47.eps C) * b.length := by
        apply mul_le_mul_of_nonneg_right _ hb0
        unfold S47.eps
        linarith
      linarith

def gam (X₁ X₂ L R : List ι) : List ι :=
  L.filter (fun i => decide (i ∈ X₁)) ++ R.filter (fun i => decide (i ∈ X₂))

theorem mem_gam {X₁ X₂ L R : List ι} {x : ι} :
    x ∈ gam X₁ X₂ L R ↔ (x ∈ L ∧ x ∈ X₁) ∨ (x ∈ R ∧ x ∈ X₂) := by
  simp [gam, List.mem_filter]

theorem gam_nodup {X₁ X₂ L R : List ι} (h : (L ++ R).Nodup) : (gam X₁ X₂ L R).Nodup :=
  (List.filter_sublist.append List.filter_sublist).nodup h

omit [DecidableEq ι] in
theorem nb_left_of_L {L R A B : List ι} {p m : ι} (hnd : (L ++ R).Nodup) (hm : m ∈ L)
    (h : L ++ R = A ++ p :: m :: B) : p ∈ L := by
  have hdis := List.disjoint_of_nodup_append hnd
  rcases List.append_eq_append_iff.mp h with ⟨a', -, hR⟩ | ⟨c', hL, hc⟩
  · exact absurd (by rw [hR]; simp) (hdis hm)
  · rcases c' with _ | ⟨x, t⟩
    · exact absurd (by rw [show R = p :: m :: B by simpa using hc.symm]; simp) (hdis hm)
    · simp only [List.cons_append, List.cons.injEq] at hc
      rw [hL, hc.1]; simp

omit [DecidableEq ι] in
theorem nb_right_of_L {L R A B : List ι} {m q : ι} (hnd : (L ++ R).Nodup) (hm : m ∈ L)
    (h : L ++ R = A ++ m :: q :: B) : q ∈ L ∨ ∃ R', R = q :: R' := by
  have hdis := List.disjoint_of_nodup_append hnd
  rcases List.append_eq_append_iff.mp h with ⟨a', -, hR⟩ | ⟨c', hL, hc⟩
  · exact absurd (by rw [hR]; simp) (hdis hm)
  · rcases c' with _ | ⟨x, _ | ⟨y, t⟩⟩
    · exact absurd (by rw [show R = m :: q :: B by simpa using hc.symm]; simp) (hdis hm)
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hc
      exact Or.inr ⟨B, hc.2.symm⟩
    · simp only [List.cons_append, List.cons.injEq] at hc
      left; rw [hL, hc.2.1]; simp

omit [DecidableEq ι] in
theorem nb_right_of_R {L R A B : List ι} {m q : ι} (hnd : (L ++ R).Nodup) (hm : m ∈ R)
    (h : L ++ R = A ++ m :: q :: B) : q ∈ R := by
  have hdis := List.disjoint_of_nodup_append hnd
  rcases List.append_eq_append_iff.mp h with ⟨a', -, hR⟩ | ⟨c', hL, hc⟩
  · rw [hR]; simp
  · rcases c' with _ | ⟨x, t⟩
    · rw [show R = m :: q :: B by simpa using hc.symm]; simp
    · simp only [List.cons_append, List.cons.injEq] at hc
      exact absurd hm (hdis (by rw [hL, ← hc.1]; simp))

omit [DecidableEq ι] in
theorem nb_left_of_R {L R A B : List ι} {p m : ι} (hnd : (L ++ R).Nodup) (hm : m ∈ R)
    (h : L ++ R = A ++ p :: m :: B) : p ∈ R ∨ ∃ L', L = L' ++ [p] := by
  have hdis := List.disjoint_of_nodup_append hnd
  rcases List.append_eq_append_iff.mp h with ⟨a', -, hR⟩ | ⟨c', hL, hc⟩
  · left; rw [hR]; simp
  · rcases c' with _ | ⟨x, _ | ⟨y, t⟩⟩
    · left; rw [show R = p :: m :: B by simpa using hc.symm]; simp
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hc
      exact Or.inr ⟨A, by rw [hL, hc.1]⟩
    · simp only [List.cons_append, List.cons.injEq] at hc
      exact absurd hm (hdis (by rw [hL, ← hc.2.1]; simp))

omit [DecidableEq ι] in
theorem agree_of {l σ σr : List ι} {m : ι}
    (h : ∀ x, ((∃ A B, l = A ++ x :: m :: B) ∨ (∃ A B, l = A ++ m :: x :: B)) →
      (x ∈ σ ↔ x ∈ σr)) : Agree l σ σr m :=
  ⟨fun A p B hl => h p (Or.inl ⟨A, B, hl⟩), fun A q B hl => h q (Or.inr ⟨A, B, hl⟩)⟩

theorem near_left {X₁ X₂ L R : List ι} (hnd : (L ++ R).Nodup) {m : ι} (hm : m ∈ L) :
    Near (L ++ R) (gam X₁ X₂ L R) X₁ m := by
  have hdis := List.disjoint_of_nodup_append hnd
  have hnb : ∀ x, ((∃ A B, L ++ R = A ++ x :: m :: B) ∨ (∃ A B, L ++ R = A ++ m :: x :: B)) →
      x ∈ L ∨ ∃ R', R = x :: R' := by
    rintro x (⟨A, B, h⟩ | ⟨A, B, h⟩)
    · exact Or.inl (nb_left_of_L hnd hm h)
    · exact nb_right_of_L hnd hm h
  have hL : ∀ x ∈ L, (x ∈ gam X₁ X₂ L R ↔ x ∈ X₁) := by
    intro x hx
    rw [mem_gam]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h (hdis hx)
    · intro h; exact Or.inl ⟨hx, h⟩
  rcases R with _ | ⟨q₀, R'⟩
  · refine Or.inl (agree_of fun x hx => ?_)
    rcases hnb x hx with h | ⟨R', h⟩
    · exact hL x h
    · cases h
  · have hq₀L : q₀ ∉ L := fun h => hdis h (by simp)
    have hq₀m : q₀ ≠ m := fun h => hq₀L (h ▸ hm)
    have hq₀g : q₀ ∈ gam X₁ X₂ L (q₀ :: R') ↔ q₀ ∈ X₂ := by
      rw [mem_gam]
      constructor
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd h hq₀L
        · exact h
      · intro h; exact Or.inr ⟨by simp, h⟩
    by_cases hq : (q₀ ∈ X₁ ↔ q₀ ∈ X₂)
    · refine Or.inl (agree_of fun x hx => ?_)
      rcases hnb x hx with h | ⟨R'', h⟩
      · exact hL x h
      · simp only [List.cons.injEq] at h
        rw [← h.1, hq₀g, hq]
    · by_cases h1 : q₀ ∈ X₁
      · have h2 : q₀ ∉ X₂ := fun h2 => hq ⟨fun _ => h2, fun _ => h1⟩
        refine Or.inr (Or.inl ⟨q₀, by simp, fun h => h2 (hq₀g.mp h), hq₀m,
          agree_of fun x hx => ?_⟩)
        rcases hnb x hx with h | ⟨R'', h⟩
        · have hxq : x ≠ q₀ := fun e => hq₀L (e ▸ h)
          rw [List.mem_append, List.mem_singleton, hL x h]
          constructor
          · rintro (h' | h'); exact h'; exact absurd h' hxq
          · intro h'; exact Or.inl h'
        · simp only [List.cons.injEq] at h
          rw [← h.1]
          simp [h1]
      · have h2 : q₀ ∈ X₂ := by
          by_contra h2; exact hq ⟨fun h => absurd h h1, fun h => absurd h h2⟩
        have hqg : q₀ ∈ gam X₁ X₂ L (q₀ :: R') := hq₀g.mpr h2
        refine Or.inr (Or.inr ⟨q₀, hqg, hq₀m, agree_of fun x hx => ?_⟩)
        rcases hnb x hx with h | ⟨R'', h⟩
        · have hxq : x ≠ q₀ := fun e => hq₀L (e ▸ h)
          rw [List.mem_erase_of_ne hxq, hL x h]
        · simp only [List.cons.injEq] at h
          rw [← h.1]
          simp only [h1, iff_false]
          exact (gam_nodup hnd).not_mem_erase

theorem near_right {X₁ X₂ L R : List ι} (hnd : (L ++ R).Nodup) {m : ι} (hm : m ∈ R) :
    Near (L ++ R) (gam X₁ X₂ L R) X₂ m := by
  have hdis := List.disjoint_of_nodup_append hnd
  have hnb : ∀ x, ((∃ A B, L ++ R = A ++ x :: m :: B) ∨ (∃ A B, L ++ R = A ++ m :: x :: B)) →
      x ∈ R ∨ ∃ L', L = L' ++ [x] := by
    rintro x (⟨A, B, h⟩ | ⟨A, B, h⟩)
    · exact nb_left_of_R hnd hm h
    · exact Or.inl (nb_right_of_R hnd hm h)
  have hR : ∀ x ∈ R, (x ∈ gam X₁ X₂ L R ↔ x ∈ X₂) := by
    intro x hx
    rw [mem_gam]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd hx (hdis h)
      · exact h
    · intro h; exact Or.inr ⟨hx, h⟩
  rcases List.eq_nil_or_concat L with hL0 | ⟨L', p₀, hL0⟩
  · subst hL0
    refine Or.inl (agree_of fun x hx => ?_)
    rcases hnb x hx with h | ⟨L', h⟩
    · exact hR x h
    · exact absurd h (by simp)
  · rw [List.concat_eq_append] at hL0
    subst hL0
    have hp₀R : p₀ ∉ R := fun h => hdis (by simp) h
    have hp₀m : p₀ ≠ m := fun h => hp₀R (h ▸ hm)
    have hp₀g : p₀ ∈ gam X₁ X₂ (L' ++ [p₀]) R ↔ p₀ ∈ X₁ := by
      rw [mem_gam]
      constructor
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact h
        · exact absurd h hp₀R
      · intro h; exact Or.inl ⟨by simp, h⟩
    have hnbx : ∀ x, ((∃ A B, L' ++ [p₀] ++ R = A ++ x :: m :: B) ∨
        (∃ A B, L' ++ [p₀] ++ R = A ++ m :: x :: B)) → x ∈ R ∨ x = p₀ := by
      intro x hx
      rcases hnb x hx with h | ⟨L'', h⟩
      · exact Or.inl h
      · have h' := (List.append_inj' h rfl).2
        simp only [List.cons.injEq, and_true] at h'
        exact Or.inr h'.symm
    by_cases hq : (p₀ ∈ X₁ ↔ p₀ ∈ X₂)
    · refine Or.inl (agree_of fun x hx => ?_)
      rcases hnbx x hx with h | h
      · exact hR x h
      · rw [h, hp₀g, hq]
    · by_cases h1 : p₀ ∈ X₂
      · have h2 : p₀ ∉ X₁ := fun h2 => hq ⟨fun _ => h1, fun _ => h2⟩
        refine Or.inr (Or.inl ⟨p₀, by simp, fun h => h2 (hp₀g.mp h), hp₀m,
          agree_of fun x hx => ?_⟩)
        rcases hnbx x hx with h | h
        · have hxp : x ≠ p₀ := fun e => hp₀R (e ▸ h)
          rw [List.mem_append, List.mem_singleton, hR x h]
          constructor
          · rintro (h' | h'); exact h'; exact absurd h' hxp
          · intro h'; exact Or.inl h'
        · rw [h]
          simp [h1]
      · have h2 : p₀ ∈ X₁ := by
          by_contra h2; exact hq ⟨fun h => absurd h h2, fun h => absurd h h1⟩
        have hpg : p₀ ∈ gam X₁ X₂ (L' ++ [p₀]) R := hp₀g.mpr h2
        refine Or.inr (Or.inr ⟨p₀, hpg, hp₀m, agree_of fun x hx => ?_⟩)
        rcases hnbx x hx with h | h
        · have hxp : x ≠ p₀ := fun e => hp₀R (e ▸ h)
          rw [List.mem_erase_of_ne hxp, hR x h]
        · rw [h]
          simp only [h1, iff_false]
          exact (gam_nodup hnd).not_mem_erase

omit [DecidableEq ι] in
theorem perm_of_mem {σ σ' : List ι} (h1 : σ.Nodup) (h2 : σ'.Nodup)
    (h : ∀ x, x ∈ σ ↔ x ∈ σ') : σ.Perm σ' :=
  (List.perm_ext_iff_of_nodup h1 h2).mpr h

theorem gam_bounded (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {s : TState ι α}
    (hs : Stb.Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) {θ₁ κ : ℚ}
    (hnew : NoNew C l s θ₁) (hloc : HatLocal C l s) (hθ : θ₁ ≤ κ + S47.eps C)
    (hτκ : (C.τ : ℚ) + 1 ≤ κ + S47.eps C) {X₁ X₂ : List ι} (hX₁ : X₁.Nodup) (hX₂ : X₂.Nodup)
    (hs₁ : ∀ i ∈ X₁, i ∈ l) (hs₂ : ∀ i ∈ X₂, i ∈ l)
    (hB₁ : S47.Bounded C κ (s.run C X₁).word) (hB₂ : S47.Bounded C κ (s.run C X₂).word)
    {L R : List ι} (hLR : L ++ R = l) :
    S47.Bounded C (κ + S47.eps C) (s.run C (gam X₁ X₂ L R)).word := by
  have hnd : (L ++ R).Nodup := by rw [hLR, ← hl]; rw [hl]; exact hs.1.1
  have hsubg : ∀ i ∈ gam X₁ X₂ L R, i ∈ l := by
    intro i hi
    rw [← hLR, List.mem_append]
    rcases mem_gam.mp hi with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  refine config_bounded hC hSτ hs hA hl hnew hloc hθ hτκ (gam_nodup hnd) hsubg ?_ ?_
  · intro m hm hmγ
    rw [← hLR, List.mem_append] at hm
    rcases hm with hm | hm
    · have hm1 : m ∉ X₁ := fun h => hmγ (mem_gam.mpr (Or.inl ⟨hm, h⟩))
      have := near_left (X₁ := X₁) (X₂ := X₂) hnd hm
      rw [hLR] at this
      exact ⟨X₁, hX₁, hs₁, hm1, hB₁, this⟩
    · have hm2 : m ∉ X₂ := fun h => hmγ (mem_gam.mpr (Or.inr ⟨hm, h⟩))
      have := near_right (X₁ := X₁) (X₂ := X₂) hnd hm
      rw [hLR] at this
      exact ⟨X₂, hX₂, hs₂, hm2, hB₂, this⟩
  · intro j hj
    rcases mem_gam.mp hj with ⟨hm, h1⟩ | ⟨hm, h2⟩
    · have := near_left (X₁ := X₁) (X₂ := X₂) hnd hm
      rw [hLR] at this
      exact ⟨X₁, hX₁, hs₁, h1, hB₁, this⟩
    · have := near_right (X₁ := X₁) (X₂ := X₂) hnd hm
      rw [hLR] at this
      exact ⟨X₂, hX₂, hs₂, h2, hB₂, this⟩

theorem toggle_path (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {s : TState ι α}
    (hs : Stb.Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) {X₁ X₂ : List ι}
    (hX₁ : X₁.Nodup) (hX₂ : X₂.Nodup) (hs₁ : ∀ i ∈ X₁, i ∈ l) (hs₂ : ∀ i ∈ X₂, i ∈ l)
    {K : ℚ} (hKn : K ≤ C.n)
    (hBd : ∀ L R, L ++ R = l → S47.Bounded C K (s.run C (gam X₁ X₂ L R)).word) :
    PathM C (fun q => (C.τ : ℚ) + 1 ≤ q) (S47.SCan C K) (s.run C X₂).word
      (s.run C X₁).word := by
  have lnd : l.Nodup := hs.1.1
  have hsubg : ∀ L R, L ++ R = l → ∀ i ∈ gam X₁ X₂ L R, i ∈ l := by
    intro L R hLR i hi
    rw [← hLR, List.mem_append]
    rcases mem_gam.mp hi with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hgnd : ∀ L R, L ++ R = l → (gam X₁ X₂ L R).Nodup := fun L R hLR =>
    gam_nodup (by rw [hLR]; exact lnd)
  have hmem : ∀ L R, L ++ R = l → (s.run C (gam X₁ X₂ L R)).word ∈ S47.SCan C K := by
    intro L R hLR
    obtain ⟨-, -, hw, -, -⟩ := Stb.stable_run hC hSτ _ l s hs hA hl (hgnd L R hLR)
      (hsubg L R hLR)
    exact ⟨hw, hBd L R hLR⟩
  have key : ∀ R L, L ++ R = l → PathM C (fun q => (C.τ : ℚ) + 1 ≤ q) (S47.SCan C K)
      (s.run C (gam X₁ X₂ L R)).word (s.run C (gam X₁ X₂ l [])).word := by
    intro R
    induction R with
    | nil =>
      intro L hLR
      simp only [List.append_nil] at hLR
      subst hLR
      exact Relation.ReflTransGen.refl
    | cons r R ih =>
      intro L hLR
      have hLR' : (L ++ [r]) ++ R = l := by rw [← hLR]; simp
      refine Relation.ReflTransGen.trans ?_ (ih (L ++ [r]) hLR')
      have hnd : (L ++ r :: R).Nodup := by rw [hLR]; exact lnd
      have hrL : r ∉ L := fun h => List.disjoint_of_nodup_append hnd h (by simp)
      have hrR : r ∉ R :=
        (List.nodup_cons.mp (hnd.sublist (List.sublist_append_right L (r :: R)))).1
      have hrl : r ∈ l := by rw [← hLR]; simp
      set γ := gam X₁ X₂ L (r :: R) with hγ
      set γ' := gam X₁ X₂ (L ++ [r]) R with hγ'
      have hγnd : γ.Nodup := hgnd _ _ hLR
      have hγ'nd : γ'.Nodup := hgnd _ _ hLR'
      have hγsub := hsubg _ _ hLR
      have hm1 := hmem _ _ hLR
      have hm2 := hmem _ _ hLR'
      have hoth : ∀ x, x ≠ r → (x ∈ γ ↔ x ∈ γ') := by
        intro x hx
        rw [hγ, hγ', mem_gam, mem_gam]
        simp [hx]
      have hrγ : r ∈ γ ↔ r ∈ X₂ := by
        rw [hγ, mem_gam]; simp [hrL]
      have hrγ' : r ∈ γ' ↔ r ∈ X₁ := by
        rw [hγ', mem_gam]; simp [hrR]
      by_cases hr : (r ∈ X₁ ↔ r ∈ X₂)
      · have hp : γ.Perm γ' := perm_of_mem hγnd hγ'nd (fun x => by
          by_cases hx : x = r
          · subst hx; rw [hrγ, hrγ', hr]
          · exact hoth x hx)
        rw [run_perm hC hs.1 hγnd hγsub hp]
      · by_cases h1 : r ∈ X₁
        · have h2 : r ∉ X₂ := fun h2 => hr ⟨fun _ => h2, fun _ => h1⟩
          have hrn : r ∉ γ := fun h => h2 (hrγ.mp h)
          obtain ⟨q, hq, ht⟩ := fwd_step hC hSτ hs hA hl hγnd hγsub hrl hrn
          have hp : (γ ++ [r]).Perm γ' := perm_of_mem (nodup_concat hγnd hrn) hγ'nd
            (fun x => by
              by_cases hx : x = r
              · subst hx; simp [hrγ'.mpr h1]
              · rw [List.mem_append, List.mem_singleton, ← hoth x hx]; simp [hx])
          have hsub' : ∀ i ∈ γ ++ [r], i ∈ l := by
            intro i hi
            rcases List.mem_append.mp hi with hi | hi
            · exact hγsub i hi
            · rw [List.mem_singleton.mp hi]; exact hrl
          rw [run_perm hC hs.1 (nodup_concat hγnd hrn) hsub' hp] at ht
          exact Relation.ReflTransGen.single ⟨hm1, hm2, q, hq, ht⟩
        · have h2 : r ∈ X₂ := by
            by_contra h2; exact hr ⟨fun h => absurd h h1, fun h => absurd h h2⟩
          have hrin : r ∈ γ := hrγ.mpr h2
          obtain ⟨q, hq, ht⟩ := bwd_step hC hSτ hs hA hl hγnd hγsub hrin
            (hm1.2.mono hKn)
          have hp : (γ.erase r).Perm γ' := perm_of_mem (hγnd.erase r) hγ'nd
            (fun x => by
              by_cases hx : x = r
              · subst hx
                simp only [hγnd.not_mem_erase, false_iff]
                exact fun h => h1 (hrγ'.mp h)
              · rw [List.mem_erase_of_ne hx]; exact hoth x hx)
          rw [run_perm hC hs.1 (hγnd.erase r)
            (fun i hi => hγsub i (List.mem_of_mem_erase hi)) hp] at ht
          exact Relation.ReflTransGen.single ⟨hm1, hm2, q, hq, ht⟩
  have h0 := key l [] (by simp)
  have e1 : (gam X₁ X₂ [] l).Perm X₂ := perm_of_mem (hgnd [] l (by simp)) hX₂ (fun x => by
    rw [mem_gam]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · cases h
      · exact h
    · intro h; exact Or.inr ⟨hs₂ x h, h⟩)
  have e2 : (gam X₁ X₂ l []).Perm X₁ := perm_of_mem (hgnd l [] (by simp)) hX₁ (fun x => by
    rw [mem_gam]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · cases h
    · intro h; exact Or.inl ⟨hs₁ x h, h⟩)
  rw [run_perm hC hs.1 (hgnd [] l (by simp)) (hsubg [] l (by simp)) e1,
    run_perm hC hs.1 (hgnd l [] (by simp)) (hsubg l [] (by simp)) e2] at h0
  exact h0

theorem lemma_4_75_conf (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {s : TState ι α}
    (hs : Stb.Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) {θ₁ κ : ℚ}
    (hnew : NoNew C l s θ₁) (hloc : HatLocal C l s) (hθ : θ₁ ≤ κ + S47.eps C)
    (hτκ : (C.τ : ℚ) + 1 ≤ κ + S47.eps C) (hKn : κ + S47.eps C ≤ C.n) {X₁ X₂ : List ι}
    (hX₁ : X₁.Nodup) (hX₂ : X₂.Nodup) (hs₁ : ∀ i ∈ X₁, i ∈ l) (hs₂ : ∀ i ∈ X₂, i ∈ l)
    (hB₁ : S47.Bounded C κ (s.run C X₁).word) (hB₂ : S47.Bounded C κ (s.run C X₂).word) :
    PathM C (fun q => (C.τ : ℚ) + 1 ≤ q) (S47.SCan C (κ + S47.eps C)) (s.run C X₂).word
      (s.run C X₁).word :=
  toggle_path hC hSτ hs hA hl hX₁ hX₂ hs₁ hs₂ hKn (fun _ _ hLR =>
    gam_bounded hC hSτ hs hA hl hnew hloc hθ hτκ hX₁ hX₂ hs₁ hs₂ hB₁ hB₂ hLR)

end Config

section Full

variable {C : RankCtx α}

def mu (C : RankCtx α) : ℚ := (C.n : ℚ) - (8 * (C.τ : ℚ) + 3)

structure FullState (C : RankCtx α) (A : List α) (s : TState ℕ α) : Prop where
  word : s.word = A
  stable : Stb.Stable C s.labels s
  complete : ∀ P u S, C.LongOcc (5 * C.τ + 3) A P u S →
    ∃ m ∈ s.labels, ∃ x k y b, s.Occ C m P x k y S b ∧ u = x ++ k ++ y
  sound : ∀ m P x k y S b, s.Occ C m P x k y S b →
    C.LongOcc (5 * C.τ + 3) A P (x ++ k ++ y) S

theorem nat_of_bound {u a n d : ℕ} (h : (u : ℚ) ≤ ((n : ℚ) - d) * a) : u + d * a ≤ n * a := by
  have h' : (u : ℚ) + d * a ≤ n * a := by
    have e : ((n : ℚ) - d) * a = n * a - d * a := by ring
    rw [e] at h
    linarith
  exact_mod_cast h'

theorem mu_bound {A P u S a : List α} (hA : A ∈ S47.SCan C (mu C)) (hAu : A = P ++ u ++ S)
    (ha : a ∈ C.Root) (hf : FracPower a u) :
    u.length + (8 * C.τ + 3) * a.length ≤ C.n * a.length := by
  have h := hA.2 a ha u ⟨P, S, hAu.symm⟩ hf
  apply nat_of_bound
  unfold mu at h
  push_cast
  exact h

theorem exists_full (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSτ : C.S ≤ C.τ)
    (hτS : C.τ ≤ 2 * C.S + 2) {A : List α} (hA : A ∈ S47.SCan C (mu C)) :
    ∃ s : TState ℕ α, FullState C A s := by
  have hθ : 2 * C.S + 3 * C.τ + 3 ≤ 5 * C.τ + 3 := by omega
  have hB : C.SemiCanAbove (5 * C.τ + 3) (4 * C.S + 3 * C.τ + 4) A := by
    intro P u S a hAu _ ha hf _
    have h1 := mu_bound hA hAu ha hf
    have h2 : (4 * C.S + 3 * C.τ + 4) * a.length ≤ (8 * C.τ + 3) * a.length :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨O, hO, hOk⟩ := ofWord_exists_family hC hθ hB (C.longStarts (5 * C.τ + 3) A)
    (fun i hi => hi)
  have hsort : O.Pairwise (fun p q => p.2.P.length < q.2.P.length) := by
    have h1 : (O.map (fun p => p.1)).Pairwise (· < ·) := by
      rw [hO]
      exact C.longStarts_sorted _ A
    rw [List.pairwise_map] at h1
    exact h1.imp_of_mem (fun {p q} hp hq h => by rw [(hOk p hp).2.1, (hOk q hq).2.1]; exact h)
  have hnd : (O.map (fun p => p.1)).Nodup := by
    rw [hO]
    exact C.longStarts_nodup _ A
  have hart : ∀ p ∈ O, Stb.OccART C A p.2 := by
    intro p hp
    obtain ⟨⟨hAu, hM, ha, hv, -, -⟩, -, hlong⟩ := hOk p hp
    obtain ⟨-, -, a₀, ha₀, hfa₀, hθa⟩ := hlong
    have hτ := hC.tau_pos ha
    have hl0 : (C.τ + 1) * a₀.length ≤ p.2.u.length := by
      have : (C.τ + 1) * a₀.length ≤ (5 * C.τ + 3) * a₀.length := Nat.mul_le_mul_right _ (by omega)
      omega
    have hal : p.2.a.length = a₀.length :=
      hC.root_length_eq ha₀ ha hfa₀ (IsCompl.fracPower hv) hl0
    refine ⟨hAu, hM, ha, hv, by rw [hal]; exact hθa, mu_bound hA hAu ha (IsCompl.fracPower hv)⟩
  obtain ⟨s, hsw, hlab, hocc, hst⟩ := Stb.remark_4_56 hC hS1 hSτ hτS hA.1 O hart hsort hnd
  have hlab' : s.labels = C.longStarts (5 * C.τ + 3) A := by rw [hlab, hO]
  rw [← hlab] at hst
  refine ⟨s, ⟨hsw, hst, ?_, ?_⟩⟩
  · intro P u S hlong
    have hm : P.length ∈ s.labels := by rw [hlab']; exact hlong.mem_longStarts
    have hsol : Stb.SolA C s.labels [] s.head s.tail :=
      hst.1.2 [] List.nodup_nil (by intro i hi; cases hi)
    obtain ⟨P', x, k, y, S', b, ho⟩ := Stb.occ_exists_at hsol hm
    obtain ⟨o, hoO, hP, hu, hS⟩ := hocc _ _ _ _ _ _ _ ho
    obtain ⟨-, hol, hlo⟩ := hOk _ hoO
    obtain ⟨e1, e2, e3⟩ := C.maxOcc_eq_of_start hlong.1 hlo.1 hlong.2.1 hlo.2.1 (by
      simp only at hol; rw [hol])
    refine ⟨P.length, hm, x, k, y, b, ?_, ?_⟩
    · rw [hP, hS, ← e1, ← e3] at ho; exact ho
    · rw [hu, e2]
  · intro m P x k y S b ho
    obtain ⟨o, hoO, hP, hu, hS⟩ := hocc _ _ _ _ _ _ _ ho
    obtain ⟨-, -, hlo⟩ := hOk _ hoO
    rw [hP, hu, hS]
    exact hlo

end Full

end S47f

end BurnsideOdd
