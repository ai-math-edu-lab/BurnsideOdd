import BurnsideOdd.Prop719ActF
import BurnsideOdd.TurnProp

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace P719a

open S47 S47h

section WinB

variable {α : Type*} {C : RankCtx α}

def WinB (C : RankCtx α) (δ K : ℕ) (L₀ M R₀ : List α) : Prop :=
  ∀ c ∈ C.Root, ∀ U z V : List α, L₀ ++ M ++ R₀ = U ++ z ++ V → FracPower c z →
    L₀.length < U.length + δ * c.length →
    U.length + z.length < (L₀ ++ M).length + δ * c.length → z.length < K * c.length

theorem winB_of_short (hC : C.Axioms) {δ k K : ℕ} {L₀ M R₀ : List α} (hM : Short C k M)
    (hk : 1 ≤ k) (hK : 2 * δ + k ≤ K) : WinB C δ K L₀ M R₀ := by
  intro c hc U z V hX hf h1 h3
  by_contra hge
  push Not at hge
  exact P719.window_short hX hc (root_pos hC hc) hf hM hge hK hk h1 h3

theorem canR_self_winB (hC : C.Axioms) (hroot : L510.RootNotInv C) {θ : ℕ}
    {Z A'' E B'' M : List α} (H : C.WordHyp θ Z) (hZ : Z = A'' ++ E ++ B'') {K θ' : ℕ}
    (hW : WinB C (C.S + C.τ + 1) K A'' E B'') (hθ' : K ≤ θ') (hδθ : C.S + C.τ + 1 ≤ θ')
    (hcut : 2 * θ' + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ C.n)
    {lam m : ℕ → ℕ} (tie : ℕ → Bool) (hc : C.canR θ lam m tie Z = A'' ++ M ++ B'') :
    C.canR θ lam m tie Z = Z := by
  classical
  set σ := C.canCfgW θ lam m tie Z with hσdef
  by_cases hσ : σ = []
  · exact P719.canR_self_of_nil C θ lam m tie Z hσ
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
  have vL := P719.visL_occ hC hroot H tie ha hamin ho₀
  have vR := P719.visR_occ hC hroot H tie ha' hamax ho₁
  rw [hc] at vL vR
  have t₀ := turned_big hC H tie ha ho₀
  have t₁ := turned_big hC H tie ha' ho₁
  obtain ⟨hP₀a, hl₀⟩ := TState.ofWord_occ hC H ho₀
  obtain ⟨hP₁a, hl₁⟩ := TState.ofWord_occ hC H ho₁
  obtain ⟨hM₀, hb₀, hfb₀, -⟩ := occAux_data _ _ _ ho₀
  obtain ⟨hM₁, hb₁, hfb₁, -⟩ := occAux_data _ _ _ ho₁
  have hb₀p := (hC.root_primitive b₀ hb₀).length_pos
  have hb₁p := (hC.root_primitive b₁ hb₁).length_pos
  obtain ⟨hZ₀, -⟩ := hl₀
  obtain ⟨hZ₁, -⟩ := hl₁
  set u₀ := x₀ ++ k₀ ++ y₀ with hu₀
  set u₁ := x₁ ++ k₁ ++ y₁ with hu₁
  set δ := C.S + C.τ + 1 with hδ
  have hθc₀ : θ' * b₀.length ≤ u₀.length := by
    have h1 := Nat.mul_le_mul_right b₀.length hcut
    have e : (2 * θ' + 2 * C.S + 4 * δ) * b₀.length =
        2 * (θ' * b₀.length) + 2 * C.S * b₀.length + 4 * (δ * b₀.length) := by ring
    rw [e] at h1
    omega
  have hθc₁ : θ' * b₁.length ≤ u₁.length := by
    have h1 := Nat.mul_le_mul_right b₁.length hcut
    have e : (2 * θ' + 2 * C.S + 4 * δ) * b₁.length =
        2 * (θ' * b₁.length) + 2 * C.S * b₁.length + 4 * (δ * b₁.length) := by ring
    rw [e] at h1
    omega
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
    obtain ⟨e1, e2⟩ := P719.maxOcc_not_nested hZ₀ hZ₁ hord (le_of_lt hlt) hM₁ hM₀.1
    omega
  rcases le_total b₁.length b₀.length with hbb | hbb
  · have : δ * b₁.length ≤ δ * b₀.length := Nat.mul_le_mul_left _ hbb
    have hlt := hW b₀ hb₀ P₀ u₀ S₀ (hZ.symm.trans hZ₀) hfb₀ h1 (by omega)
    have := Nat.mul_le_mul_right b₀.length hθ'
    omega
  · have : δ * b₀.length ≤ δ * b₁.length := Nat.mul_le_mul_left _ hbb
    have hlt := hW b₁ hb₁ P₁ u₁ S₁ (hZ.symm.trans hZ₁) hfb₁ (by omega) h3
    have := Nat.mul_le_mul_right b₁.length hθ'
    omega

end WinB

section TurnW

variable {α : Type*} {C : RankCtx α}

open TurnProp S71 S71b S71c L510

theorem type2_winB (hC : C.Axioms) (hS1 : 1 ≤ C.S)
    {L u R vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' a : List α}
    (hA : L ++ u ++ R ∈ C.Can) (hM : C.MaxOcc L u R) (ha : a ∈ C.Root) (hv : C.IsCompl a u vv)
    (h1 : C.τ * a.length ≤ u.length)
    (T : C.Type2 L R vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    {q K : ℕ} (hvq : vv.length < q * a.length)
    (hK1 : 2 * (C.S + C.τ + 1) + 2 * C.S + (C.τ + 1) ≤ K) (hK2 : 2 * C.S + q ≤ K)
    (hK3 : q + C.S + (C.S + C.τ + 1) ≤ K) :
    WinB C (C.S + C.τ + 1) K L' (D₃ ++ v' ++ E₃) R' := by
  intro c hc U z V hB0 hz hw1 hw3
  have hia := hC.root_inv a ha
  have hal := (hC.root_primitive a ha).length_pos
  have hcl := (hC.root_primitive c hc).length_pos
  have hial : (winv C.inv a).length = a.length := winv_length _ _
  obtain ⟨w, hw, hvw⟩ := id hv
  have hcyc : vv ++ winv C.inv u = (List.replicate C.n (winv C.inv a)).flatten := by
    rw [hvw, ← winv_append, hw, winv_pow]
  have hfvv : FracPower (winv C.inv a) vv :=
    ⟨C.n, ⟨[], winv C.inv u, by rw [List.nil_append, hcyc]⟩⟩
  have sD₃ : C.Side D₃ := ⟨D₁, D₂, D₃, T.triD, Or.inr (Or.inr rfl)⟩
  have sE₃ : C.Side E₃ := ⟨E₁, E₂, E₃, T.triE, Or.inr (Or.inr rfl)⟩
  have hv'0 : 0 < v'.length := List.length_pos_of_ne_nil T.hne
  have hvvl : vv.length = D₂.length + v'.length + E₁.length := by
    rw [T.hv]; simp only [List.length_append]
  have hcl' := hv.length
  have h2 : u.length < C.n * a.length := by omega
  set B := L' ++ D₃ ++ v' ++ E₃ ++ R' with hBdef
  have ez : B = U ++ z ++ V := by rw [hBdef, ← hB0]; simp only [List.append_assoc]
  have eD : B = L' ++ D₃ ++ (v' ++ E₃ ++ R') := by rw [hBdef]; simp only [List.append_assoc]
  have ev : B = (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by rw [hBdef]; simp only [List.append_assoc]
  have eE : B = (L' ++ D₃ ++ v') ++ E₃ ++ R' := by rw [hBdef]
  have hBl : B.length = L'.length + D₃.length + v'.length + E₃.length + R'.length := by
    rw [hBdef]; simp only [List.length_append]
  have hzl : U.length + z.length ≤ B.length := by
    rw [ez]; simp only [List.length_append]; omega
  have hw3' : U.length + z.length < L'.length + D₃.length + v'.length + E₃.length +
      (C.S + C.τ + 1) * c.length := by
    simp only [List.length_append] at hw3; omega
  obtain ⟨l, hl⟩ : ∃ l, l = L'.length := ⟨_, rfl⟩
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, m₀ = L'.length + D₃.length := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m₁, m₁ = L'.length + D₃.length + v'.length := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = L'.length + D₃.length + v'.length + E₃.length := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = U.length := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = U.length + z.length := ⟨_, rfl⟩
  have zfrac : ∀ i L, s ≤ i → i + L ≤ t → FracPower c (win B i L) := by
    intro i L h1' h2'
    apply S71.fracPower_infix hz
    exact win_in ez (by omega) (by omega)
  have vfrac : ∀ i L, m₀ ≤ i → i + L ≤ m₁ → FracPower (winv C.inv a) (win B i L) := by
    intro i L h1' h2'
    apply S71.fracPower_infix (S71.fracPower_infix hfvv ⟨D₂, E₁, by rw [T.hv]⟩)
    exact win_in ev (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega)
  have wlen : ∀ i L, i + L ≤ B.length → (win B i L).length = L := fun i L h => win_length h
  have hDpart : min t m₀ - max s l < C.S * c.length := by
    rcases Nat.lt_or_ge (max s l) (min t m₀) with hlt | hge
    · have := CanAlt.frac_in_side hC sD₃ hc (zfrac (max s l) (min t m₀ - max s l)
        (le_max_left _ _) (by omega)) (win_in eD (by omega) (by omega))
      rwa [wlen _ _ (by omega)] at this
    · have : 0 < C.S * c.length := Nat.mul_pos (by omega) hcl
      omega
  have hEpart : min t r - max s m₁ < C.S * c.length := by
    rcases Nat.lt_or_ge (max s m₁) (min t r) with hlt | hge
    · have := CanAlt.frac_in_side hC sE₃ hc (zfrac (max s m₁) (min t r - max s m₁)
        (le_max_left _ _) (by omega)) (win_in eE (by simp only [List.length_append]; omega)
          (by simp only [List.length_append]; omega))
      rwa [wlen _ _ (by omega)] at this
    · have : 0 < C.S * c.length := Nat.mul_pos (by omega) hcl
      omega
  have eδ : (C.S + C.τ + 1) * c.length = C.S * c.length + (C.τ + 1) * c.length := by ring
  rcases Nat.lt_or_ge (min t m₁ - max s m₀) ((C.τ + 1) * c.length) with hsmall | hbig
  ·
    have hK := Nat.mul_le_mul_right c.length hK1
    have e : (2 * (C.S + C.τ + 1) + 2 * C.S + (C.τ + 1)) * c.length =
        2 * (C.S * c.length + (C.τ + 1) * c.length) + 2 * (C.S * c.length) +
          (C.τ + 1) * c.length := by ring
    rw [e] at hK
    omega
  ·
    have hcpos : 0 < (C.τ + 1) * c.length := Nat.mul_pos (by omega) hcl
    have hca : c.length = a.length := by
      have e := hC.root_length_eq hc hia (zfrac (max s m₀) (min t m₁ - max s m₀)
        (le_max_left _ _) (by omega)) (vfrac _ _ (le_max_right _ _) (by omega))
        (by rw [wlen _ _ (by omega)]; exact hbig)
      rw [hial] at e
      exact e.symm
    have hqc : q * c.length = q * a.length := by rw [hca]
    have hSc : C.S * c.length = C.S * a.length := by rw [hca]
    by_cases hcov : s ≤ m₀ ∧ m₁ ≤ t
    · have hτc : (C.τ + 1) * c.length = (C.τ + 1) * a.length := by rw [hca]
      obtain ⟨-, hlft, hrgt⟩ := TurnProp.cover_remainder hC hS1 hA hM ha hv h1 h2 T
        (by omega) hc hz ez (by omega) (by omega)
      have hK := Nat.mul_le_mul_right c.length hK2
      have e : (2 * C.S + q) * c.length = 2 * (C.S * c.length) + q * c.length := by ring
      rw [e] at hK
      omega
    · have hK := Nat.mul_le_mul_right c.length hK3
      have e : (q + C.S + (C.S + C.τ + 1)) * c.length =
          q * c.length + C.S * c.length + (C.S * c.length + (C.τ + 1) * c.length) := by ring
      rw [e] at hK
      omega

theorem turn_winB (hC : C.Axioms) (hcl : Classif C) (hch : ClassifHigh C) (hS1 : 1 ≤ C.S)
    {Y X P w S a v : List α} (t : TurnG C Y X P w S a v) {q h K : ℕ}
    (hq1 : C.τ + 1 ≤ q) (hq2 : 2 * C.τ ≤ q) (hhq : h ≤ 2 * C.S + q) (hh1 : C.τ + 1 ≤ h)
    (hK1 : 2 * (C.S + C.τ + 1) + 2 * C.S + (2 * C.τ + 1) ≤ K) (hK2 : 2 * C.S + q ≤ K)
    (hK3 : q + C.S + (C.S + C.τ + 1) ≤ K) (hK4 : 2 * (C.S + C.τ + 1) + h ≤ K)
    (hlo : C.n * a.length < w.length + q * a.length) (hhi : w.length < (C.n + h) * a.length)
    (hτw : C.τ * a.length ≤ w.length) :
    ∃ L₀ M R₀, X = L₀ ++ M ++ R₀ ∧ L₀ <+: P ∧ R₀ <:+ S ∧ Short C (2 * C.S + q) M ∧
      WinB C (C.S + C.τ + 1) K L₀ M R₀ := by
  have hYc : P ++ w ++ S ∈ C.Can := by rw [← t.hA]; exact t.can
  have ha := t.root
  have hap := root_pos hC ha
  have sideS : ∀ D, C.Side D → Short C C.S D := fun D hD => side_short hC hD
  have hfw : FracPower a w := compl_fracPower t.compl
  have hτq : C.τ * a.length ≤ q * a.length := Nat.mul_le_mul_right _ (by omega)
  rcases t.compl with hv | hv
  ·
    have hvl := hv.length
    have hb := hC.root_inv a ha
    have hbl : (winv C.inv a).length = a.length := winv_length _ _
    have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
    have hvf : FracPower (winv C.inv a) v := ⟨C.n, hvb.isInfix⟩
    have hvq : v.length < q * a.length := by omega
    have sv : Short C q v := short_of_frac hC hq1 hb hvf (by rw [hbl]; omega)
    rcases hcl a ha P w S v hYc t.max hv hτw with ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T2⟩ |
      ⟨L', Q₁, Q₂, s, R', hres, hL', hR', ⟨D, hD, hQ₁⟩, hQ₂, hs, hsl⟩
    · refine ⟨L', D₃ ++ v' ++ E₃, R', ?_, ⟨D₁, T2.hL.symm⟩, ⟨E₂, T2.hR.symm⟩, ?_, ?_⟩
      · rw [t.hB, T2.hres]; simp only [List.append_assoc]
      · have s1 := sideS D₃ ⟨D₁, D₂, D₃, T2.triD, Or.inr (Or.inr rfl)⟩
        have s3 := sideS E₃ ⟨E₁, E₂, E₃, T2.triE, Or.inr (Or.inr rfl)⟩
        have s2 : Short C q v' := sv.infix ⟨D₂, E₁, T2.hv.symm⟩
        exact (short_append (short_append s1 s2) s3).mono (by omega)
      · exact type2_winB hC hS1 hYc t.max ha hv hτw T2 hvq (by omega) hK2 hK3
    · have s1 := (sideS D hD).infix hQ₁
      have s2 := sideS Q₂ hQ₂
      have s3 : Short C (C.τ + 1) s := short_of_frac hC le_rfl ha (frac_sub hfw hs.isInfix)
        (lt_of_lt_of_le hsl (Nat.mul_le_mul_right _ (Nat.le_succ _)))
      have sM := short_append (short_append s1 s2) s3
      refine ⟨L', Q₁ ++ Q₂ ++ s, R', by rw [t.hB, hres], hL', hR', sM.mono (by omega), ?_⟩
      exact winB_of_short hC sM (by omega) (by omega)
  ·
    have hvh := hv
    obtain ⟨hw, N, hN⟩ := hv
    have hvf : FracPower a v := ⟨N, hN.isInfix⟩
    have hwl : w.length = C.n * a.length + v.length := by
      rw [hw, List.length_append, length_flatten_replicate]
    obtain ⟨h1, h2⟩ := hch a ha P w S v hYc t.max hvh
    have ehh := Nat.add_mul C.n h a.length
    by_cases hge : (C.n + C.τ) * a.length ≤ w.length
    · have sv : Short C h v := short_of_frac hC hh1 ha hvf (by omega)
      refine ⟨P, v, S, by rw [t.hB, h1 hge], List.prefix_refl _, List.suffix_refl _,
        sv.mono hhq, ?_⟩
      exact winB_of_short hC sv (by omega) hK4
    · have ehτ := Nat.add_mul C.n C.τ a.length
      have hvτ : v.length < (C.τ + 1) * a.length := by
        have := Nat.add_mul C.τ 1 a.length
        omega
      rcases h2 (Nat.lt_of_not_le hge) with ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T2⟩ |
        ⟨L', Q₁, Q₂, Rt, hres, hL', ⟨D, hD, hQ₁⟩, hQ₂, s, hs, hsor, hRt⟩
      · have s1 := sideS D₃ ⟨D₁, D₂, D₃, T2.triD, Or.inr (Or.inr rfl)⟩
        have s3 := sideS E₃ ⟨E₁, E₂, E₃, T2.triE, Or.inr (Or.inr rfl)⟩
        have s2 : Short C (C.τ + 1) v' :=
          (short_of_frac hC le_rfl ha hvf hvτ).infix ⟨D₂, E₁, T2.hv.symm⟩
        have sM := short_append (short_append s1 s2) s3
        refine ⟨L', D₃ ++ v' ++ E₃, R', ?_, ⟨D₁, T2.hL.symm⟩, ⟨E₂, T2.hR.symm⟩,
          sM.mono (by omega), ?_⟩
        · rw [t.hB, T2.hres]; simp only [List.append_assoc]
        · exact winB_of_short hC sM (by omega) (by omega)
      · have s1 := (sideS D hD).infix hQ₁
        have s2 := sideS Q₂ hQ₂
        rcases suffix_append_cases hRt with hR | ⟨s₀, hs₀, hRt'⟩
        · have sM := short_append s1 s2
          refine ⟨L', Q₁ ++ Q₂, Rt, by rw [t.hB, hres]; simp only [List.append_assoc], hL', hR,
            sM.mono (by omega), ?_⟩
          exact winB_of_short hC sM (by omega) (by omega)
        · have hsl2 : s₀.length < (2 * C.τ + 1) * a.length := by
            have l0 := hs₀.length_le
            rcases hsor with rfl | hlt
            · rw [List.length_nil] at l0
              have : 1 * 1 ≤ (2 * C.τ + 1) * a.length := Nat.mul_le_mul (by omega) hap
              omega
            · have e2 : (2 * C.τ + 1) * a.length = C.τ * a.length + C.τ * a.length + a.length := by
                ring
              omega
          have hsl : s₀.length < q * a.length := by
            have l0 := hs₀.length_le
            rcases hsor with rfl | hlt
            · rw [List.length_nil] at l0
              have : 1 * 1 ≤ q * a.length := Nat.mul_le_mul (by omega) hap
              omega
            · have h2q := Nat.mul_le_mul_right a.length hq2
              have e2 : 2 * C.τ * a.length = C.τ * a.length + C.τ * a.length := by ring
              omega
          have fs₀ : FracPower a s₀ := frac_sub hfw (hs₀.trans hs).isInfix
          have s3 : Short C q s₀ := short_of_frac hC hq1 ha fs₀ hsl
          have s3' : Short C (2 * C.τ + 1) s₀ := short_of_frac hC (by omega) ha fs₀ hsl2
          refine ⟨L', Q₁ ++ Q₂ ++ s₀, S, by rw [t.hB, hres, hRt']; simp [List.append_assoc],
            hL', List.suffix_refl _, (short_append (short_append s1 s2) s3).mono (by omega), ?_⟩
          exact winB_of_short hC (short_append (short_append s1 s2) s3') (by omega) (by omega)

end TurnW

end P719a

end BurnsideOdd
