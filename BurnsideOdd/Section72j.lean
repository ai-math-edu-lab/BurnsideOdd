import BurnsideOdd.Section72i

namespace BurnsideOdd

namespace S72e

open S72 S72c

variable {m n τ δ : ℕ} {R : ℕ∞}

section Win

variable {α : Type*} {C : RankCtx α}

open S47

theorem prefix_split {U L c : List α} (h : c <+: U ++ L) (hl : U.length ≤ c.length) :
    ∃ L₀, c = U ++ L₀ ∧ L₀ <+: L := by
  obtain ⟨r, hr⟩ := h
  rcases List.append_eq_append_iff.mp hr with ⟨a', hU, -⟩ | ⟨c', hc, hL⟩
  · have h1 := congrArg List.length hU
    simp only [List.length_append] at h1
    have h0 : a' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0
    rw [List.append_nil] at hU
    exact ⟨[], by rw [hU, List.append_nil], List.nil_prefix⟩
  · exact ⟨c', hc, ⟨r, hL.symm⟩⟩

theorem suffix_split {R V d : List α} (h : d <:+ R ++ V) (hl : V.length ≤ d.length) :
    ∃ R₀, d = R₀ ++ V ∧ R₀ <:+ R := by
  obtain ⟨r, hr⟩ := h
  rcases List.append_eq_append_iff.mp hr with ⟨a', hR, hd⟩ | ⟨c', -, hV⟩
  · exact ⟨a', hd, ⟨r, hR.symm⟩⟩
  · have h1 := congrArg List.length hV
    simp only [List.length_append] at h1
    have h0 : c' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0
    rw [List.nil_append] at hV
    exact ⟨[], by rw [hV, List.nil_append], List.nil_suffix⟩

theorem mid_of {Z c Q d L'' Q'' R'' : List α} (h1 : Z = c ++ Q ++ d) (h2 : Z = L'' ++ Q'' ++ R'')
    (hc : L''.length ≤ c.length) (hd : R''.length ≤ d.length) : Q <:+: Q'' := by
  have hLZ : L'' <+: Z := ⟨Q'' ++ R'', by rw [h2, List.append_assoc]⟩
  have hcZ : c <+: Z := ⟨Q ++ d, by rw [h1, List.append_assoc]⟩
  obtain ⟨c₁, hc₁⟩ := List.prefix_of_prefix_length_le hLZ hcZ hc
  have hRZ : R'' <:+ Z := ⟨L'' ++ Q'', h2.symm⟩
  have hdZ : d <:+ Z := ⟨c ++ Q, h1.symm⟩
  obtain ⟨d₁, hd₁⟩ := List.suffix_of_suffix_length_le hRZ hdZ hd
  have e : L'' ++ (c₁ ++ Q ++ d₁) ++ R'' = L'' ++ Q'' ++ R'' := by
    rw [← h2, h1, ← hc₁, ← hd₁]; simp only [List.append_assoc]
  exact ⟨c₁, d₁, List.append_cancel_left (List.append_cancel_right e)⟩

theorem win_split {Z U V B' L R c d L'' Q'' R'' : List α} (hZ : Z = U ++ B' ++ V)
    (hcZ : c <+: Z) (hcP : c <+: U ++ L) (hc : U.length ≤ c.length)
    (hdZ : d <:+ Z) (hdS : d <:+ R ++ V) (hd : V.length ≤ d.length)
    (hcd : c.length + d.length ≤ Z.length) (hZ'' : Z = L'' ++ Q'' ++ R'')
    (h1 : L''.length ≤ c.length) (h2 : R''.length ≤ d.length) :
    ∃ L₀ Q R₀, B' = L₀ ++ Q ++ R₀ ∧ L₀ <+: L ∧ R₀ <:+ R ∧ Q <:+: Q'' := by
  obtain ⟨z, hz⟩ := hcZ
  have hzl : z.length + c.length = Z.length := by
    rw [← hz, List.length_append]; omega
  obtain ⟨Q, hQ⟩ := List.suffix_of_suffix_length_le hdZ ⟨c, hz⟩ (by omega)
  have hZ1 : Z = c ++ Q ++ d := by rw [← hz, ← hQ, List.append_assoc]
  obtain ⟨L₀, hcL, hL₀⟩ := prefix_split hcP hc
  obtain ⟨R₀, hdR, hR₀⟩ := suffix_split hdS hd
  refine ⟨L₀, Q, R₀, ?_, hL₀, hR₀, mid_of hZ1 hZ'' h1 h2⟩
  have e : U ++ B' ++ V = U ++ (L₀ ++ Q ++ R₀) ++ V := by
    rw [← hZ, hZ1, hcL, hdR]; simp only [List.append_assoc]
  exact List.append_cancel_left (List.append_cancel_right e)

theorem win_overL {Z U V Gl M' Gr L c : List α} (hZ : Z = U ++ (Gl ++ M' ++ Gr) ++ V)
    (hcZ : c <+: Z) (hcP : c <+: U ++ L) (hlen : Z.length < c.length + (Gr ++ V).length) :
    Gl ++ M' <+: L := by
  have h1 : U ++ (Gl ++ M') <+: Z := ⟨Gr ++ V, by rw [hZ]; simp only [List.append_assoc]⟩
  have hl : (U ++ (Gl ++ M')).length ≤ c.length := by
    have := congrArg List.length hZ
    simp only [List.length_append] at this hlen ⊢
    omega
  exact (List.prefix_append_right_inj U).mp ((List.prefix_of_prefix_length_le h1 hcZ hl).trans hcP)

theorem win_overR {Z U V Gl M' Gr R d : List α} (hZ : Z = U ++ (Gl ++ M' ++ Gr) ++ V)
    (hdZ : d <:+ Z) (hdS : d <:+ R ++ V) (hlen : Z.length < (U ++ Gl).length + d.length) :
    M' ++ Gr <:+ R := by
  have h1 : (M' ++ Gr) ++ V <:+ Z := ⟨U ++ Gl, by rw [hZ]; simp only [List.append_assoc]⟩
  have hl : ((M' ++ Gr) ++ V).length ≤ d.length := by
    have := congrArg List.length hZ
    simp only [List.length_append] at this hlen ⊢
    omega
  obtain ⟨r, hr⟩ := (List.suffix_of_suffix_length_le h1 hdZ hl).trans hdS
  refine ⟨r, List.append_cancel_right (?_ : r ++ (M' ++ Gr) ++ V = R ++ V)⟩
  rw [← hr]; simp only [List.append_assoc]

theorem win_short {Z U V Gl M' Gr T₁ T₂ L'' Q'' R'' : List α}
    (hZ : Z = U ++ (Gl ++ M' ++ Gr) ++ V) (hZ'' : Z = L'' ++ Q'' ++ R'')
    (hL'' : L'' <+: U ++ (Gl ++ T₁)) (hR'' : R'' <:+ (T₂ ++ Gr) ++ V) :
    ∃ L₀ Q R₀, Gl ++ M' ++ Gr = L₀ ++ Q ++ R₀ ∧ L₀ <+: Gl ++ T₁ ∧ R₀ <:+ T₂ ++ Gr ∧
      (Q = [] ∨ Q <:+: Q'') := by
  have hl1 := congrArg List.length hZ
  have hl2 := congrArg List.length hZ''
  simp only [List.length_append] at hl1 hl2
  have cZ0 : U ++ Gl <+: Z := ⟨M' ++ Gr ++ V, by rw [hZ]; simp only [List.append_assoc]⟩
  have cP0 : U ++ Gl <+: U ++ (Gl ++ T₁) := ⟨T₁, by simp only [List.append_assoc]⟩
  have dZ0 : Gr ++ V <:+ Z := ⟨U ++ Gl ++ M', by rw [hZ]; simp only [List.append_assoc]⟩
  have dS0 : Gr ++ V <:+ (T₂ ++ Gr) ++ V := ⟨T₂, by simp only [List.append_assoc]⟩
  have cZ1 : L'' <+: Z := ⟨Q'' ++ R'', by rw [hZ'', List.append_assoc]⟩
  have dZ1 : R'' <:+ Z := ⟨L'' ++ Q'', hZ''.symm⟩
  have lUG : (U ++ Gl).length = U.length + Gl.length := List.length_append
  have lGV : (Gr ++ V).length = Gr.length + V.length := List.length_append
  rcases le_total L''.length (U ++ Gl).length with h1 | h1 <;>
    rcases le_total R''.length (Gr ++ V).length with h2 | h2
  · obtain ⟨L₀, Q, R₀, e, hL, hR, hQ⟩ := win_split (B' := Gl ++ M' ++ Gr) hZ cZ0 cP0
      (by omega) dZ0 dS0 (by omega) (by omega) hZ'' h1 h2
    exact ⟨L₀, Q, R₀, e, hL, hR, Or.inr hQ⟩
  · by_cases hcd : (U ++ Gl).length + R''.length ≤ Z.length
    · obtain ⟨L₀, Q, R₀, e, hL, hR, hQ⟩ := win_split (B' := Gl ++ M' ++ Gr) hZ cZ0 cP0
        (by omega) dZ1 hR'' (by omega) hcd hZ'' h1 le_rfl
      exact ⟨L₀, Q, R₀, e, hL, hR, Or.inr hQ⟩
    · have h := win_overR hZ dZ1 hR'' (by omega)
      exact ⟨Gl, [], M' ++ Gr, by simp only [List.append_nil, List.append_assoc],
        List.prefix_append _ _, h, Or.inl rfl⟩
  · by_cases hcd : L''.length + (Gr ++ V).length ≤ Z.length
    · obtain ⟨L₀, Q, R₀, e, hL, hR, hQ⟩ := win_split (B' := Gl ++ M' ++ Gr) hZ cZ1 hL''
        (by omega) dZ0 dS0 (by omega) hcd hZ'' le_rfl h2
      exact ⟨L₀, Q, R₀, e, hL, hR, Or.inr hQ⟩
    · have h := win_overL hZ cZ1 hL'' (by omega)
      exact ⟨Gl ++ M', [], Gr, by simp only [List.append_nil], h, List.suffix_append _ _,
        Or.inl rfl⟩
  · obtain ⟨L₀, Q, R₀, e, hL, hR, hQ⟩ := win_split (B' := Gl ++ M' ++ Gr) hZ cZ1 hL''
      (by omega) dZ1 hR'' (by omega) (by omega) hZ'' le_rfl le_rfl
    exact ⟨L₀, Q, R₀, e, hL, hR, Or.inr hQ⟩

theorem split_suf {U LL L'' D : List α} (h : U ++ LL = L'' ++ D) (hl : D.length ≤ LL.length) :
    ∃ L₀, L'' = U ++ L₀ ∧ LL = L₀ ++ D := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hL, hLL⟩ | ⟨c', hU, hD⟩
  · exact ⟨a', hL, hLL⟩
  · have h1 := congrArg List.length hD
    simp only [List.length_append] at h1
    have h0 : c' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0
    rw [List.append_nil] at hU
    rw [List.nil_append] at hD
    exact ⟨[], by rw [hU, List.append_nil], by rw [hD, List.nil_append]⟩

theorem split_pre {RR V E R'' : List α} (h : RR ++ V = E ++ R'') (hl : E.length ≤ RR.length) :
    ∃ R₀, R'' = R₀ ++ V ∧ RR = E ++ R₀ := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hE, hR⟩ | ⟨c', hRR, hR⟩
  · have h1 := congrArg List.length hE
    simp only [List.length_append] at h1
    have h0 : a' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0
    rw [List.append_nil] at hE
    rw [List.nil_append] at hR
    exact ⟨[], by rw [hR, List.nil_append], by rw [hE, List.append_nil]⟩
  · exact ⟨c', hR, hRR⟩

theorem est_close (hC : C.Axioms) {kk : ℕ} (hkk : C.τ + 1 ≤ kk) {L u R a L₀ Q R₀ : List α}
    {N : ℚ} (hmax : C.MaxOcc L u R) (ha : a ∈ C.Root) (hfa : FracPower a u)
    (hbig : kk * a.length ≤ u.length) (hL : L₀ <+: L) (hR : R₀ <:+ R)
    (hsum : ∑ t ∈ occs C (kk : ℚ) (L₀ ++ Q ++ R₀), ex C (kk : ℚ) L₀ Q t ≤
      u.length / a.length - N) :
    dsum C (kk : ℚ) (L₀ ++ Q ++ R₀) + N ≤ dsum C (kk : ℚ) (L ++ u ++ R) := by
  obtain ⟨L₂, hL₂⟩ := hL
  obtain ⟨R₂, hR₂⟩ := hR
  have hk : (C.τ : ℚ) + 1 ≤ kk := by exact_mod_cast hkk
  have hu : Big C kk u := ⟨a, ha, hfa, by exact_mod_cast hbig⟩
  have hh : (C.τ + 1) * a.length ≤ u.length := le_trans (Nat.mul_le_mul_right _ hkk) hbig
  have h1 := account hC hk (Q := Q) hmax hu hL₂.symm hR₂.symm
  rw [meas_eq hC ha hfa hh] at h1
  linarith

end Win

theorem gapC1EstOut_of (T : Tower m n τ δ R) {i : ℕ} (hC : (T.ctxS (i + 1) τ).Axioms)
    (hcl : S47.Classif (T.ctxS (i + 1) τ)) (hch : S47h.ClassifHigh (T.ctxS (i + 1) τ))
    (hτ : 2 ≤ τ) (hn : 36 * τ + 17 ≤ n) : GapC1EstOut T i := by
  intro X Z P' S' u a v Pz Qz e₁ e₂ M' T₁ T₂ b t hlong hout hb hP hS hZ _ _
  obtain ⟨y, hy⟩ : ∃ y, y = (List.replicate (τ + 1) b).flatten := ⟨_, rfl⟩
  have hblk : (List.replicate (2 * τ + 2) b).flatten = y ++ y := by
    rw [hy, ← flatten_replicate_add, show τ + 1 + (τ + 1) = 2 * τ + 2 by ring]
  rw [hblk] at hP hS hZ
  rw [← hy]
  have hP' : P' = (Pz ++ y) ++ ((y ++ e₁) ++ T₁) := by rw [hP]; simp only [List.append_assoc]
  have hS' : S' = (T₂ ++ (e₂ ++ y)) ++ (y ++ Qz) := by rw [hS]; simp only [List.append_assoc]
  have hZ' : Z = (Pz ++ y) ++ ((y ++ e₁) ++ M' ++ (e₂ ++ y)) ++ (y ++ Qz) := by
    rw [hZ]; simp only [List.append_assoc]
  have hsrc : y ++ (e₁ ++ T₁ ++ u ++ T₂ ++ e₂) ++ y =
      ((y ++ e₁) ++ T₁) ++ u ++ (T₂ ++ (e₂ ++ y)) := by simp only [List.append_assoc]
  have hdst : y ++ (e₁ ++ M' ++ e₂) ++ y = (y ++ e₁) ++ M' ++ (e₂ ++ y) := by
    simp only [List.append_assoc]
  rw [hsrc, hdst]
  have hX : P' ++ u ++ S' ∈ (T.ctxS (i + 1) τ).Can := t.hA ▸ t.can
  have hmax : (T.ctxS (i + 1) τ).MaxOcc ((y ++ e₁) ++ T₁) u (T₂ ++ (e₂ ++ y)) := by
    have h1 := t.max
    rw [hP', hS'] at h1
    exact maxOcc_restrR (maxOcc_restrL h1)
  have hap : 0 < a.length := S47.root_pos hC t.root
  have hapq : (0 : ℚ) < a.length := by exact_mod_cast hap
  have hfa : FracPower a u := S47h.compl_fracPower t.compl
  have hmu : mu n τ - τ = n - 9 * τ - 3 := by unfold mu; omega
  rw [hmu] at hlong
  have hlam : (n : ℚ) - 9 * τ - 3 < u.length / a.length := by
    rw [lt_div_iff₀ hapq]
    obtain ⟨N0, hN0⟩ : ∃ N0, N0 = n - 9 * τ - 3 := ⟨_, rfl⟩
    rw [← hN0] at hlong
    have e : (N0 : ℚ) + 9 * τ + 3 = n := by exact_mod_cast (show N0 + 9 * τ + 3 = n by omega)
    have h2 : ((N0 * a.length : ℕ) : ℚ) < u.length := by exact_mod_cast hlong
    push_cast at h2
    have : ((n : ℚ) - 9 * τ - 3) = N0 := by linarith
    rw [this]
    all_goals exact h2
  have hτq : (2 : ℚ) ≤ τ := by exact_mod_cast hτ
  have hbig : (3 * τ + 2) * a.length ≤ u.length :=
    le_trans (Nat.mul_le_mul_right _ (show 3 * τ + 2 ≤ n - 9 * τ - 3 by omega)) hlong.le
  have hτu : (T.ctxS (i + 1) τ).τ * a.length ≤ u.length :=
    le_trans (Nat.mul_le_mul_right _ (show τ ≤ 3 * τ + 2 by omega)) hbig
  have hkk : (T.ctxS (i + 1) τ).τ + 1 ≤ 3 * τ + 2 := by show τ + 1 ≤ 3 * τ + 2; omega
  have hyb : FracPower b y := ⟨τ + 1, by rw [hy]⟩
  have hy_side : ∀ D, (T.ctxS (i + 1) τ).Side D → ¬ y <:+: D := by
    intro D hD hyD
    have h1 := S47.side_short hC hD b hb y hyD hyb
    rw [hy, length_flatten_replicate] at h1
    have h2 : τ * b.length ≤ (τ + 1) * b.length := Nat.mul_le_mul_right _ (Nat.le_succ τ)
    have h3 : (T.ctxS (i + 1) τ).S = τ := rfl
    rw [h3] at h1
    omega
  unfold dArt
  rcases hout with hlow | hhigh
  ·
    have hv : (T.ctxS (i + 1) τ).IsCompl a u v := by
      rcases t.compl with h | h
      · exact h
      · exfalso
        have h1 := h.length
        have h2 : 0 < τ * a.length := Nat.mul_pos (by omega) hap
        have h3 : (T.ctxS (i + 1) τ).n = n := rfl
        rw [h3] at h1
        omega
    rcases S47.turn_cases hC (show τ ≤ τ from le_rfl) hcl hX t.max t.root hv hτu with
      ⟨L'', D₁, D₂, D₃, v', E₁, E₂, E₃, R'', T2, hv'⟩ |
      ⟨L'', Q₁, Q₂, Q₃, R'', hres, hL'', hR'', sm⟩
    ·
      have hres' : Z = L'' ++ (D₃ ++ v' ++ E₃) ++ R'' := by
        rw [t.hB, T2.hres]; simp only [List.append_assoc]
      have hD₁ : D₁.length ≤ ((y ++ e₁) ++ T₁).length := by
        by_contra hcon
        push Not at hcon
        have h1 : (y ++ e₁) ++ T₁ <:+ D₁ :=
          List.suffix_of_suffix_length_le ⟨Pz ++ y, hP'.symm⟩ ⟨L'', T2.hL.symm⟩ hcon.le
        exact hy_side D₁ ⟨D₁, D₂, D₃, T2.triD, Or.inl rfl⟩
          (List.IsInfix.trans (⟨[], e₁ ++ T₁, by simp only [List.nil_append, List.append_assoc]⟩ :
            y <:+: (y ++ e₁) ++ T₁) h1.isInfix)
      have hE₂ : E₂.length ≤ (T₂ ++ (e₂ ++ y)).length := by
        by_contra hcon
        push Not at hcon
        have h1 : T₂ ++ (e₂ ++ y) <+: E₂ :=
          List.prefix_of_prefix_length_le ⟨y ++ Qz, hS'.symm⟩ ⟨R'', T2.hR.symm⟩ hcon.le
        exact hy_side E₂ ⟨E₁, E₂, E₃, T2.triE, Or.inr (Or.inl rfl)⟩
          (List.IsInfix.trans (⟨T₂ ++ e₂, [], by simp only [List.append_nil, List.append_assoc]⟩ :
            y <:+: T₂ ++ (e₂ ++ y)) h1.isInfix)
      obtain ⟨L₀, hL'', hLL⟩ := split_suf (hP'.symm.trans T2.hL) hD₁
      obtain ⟨R₀, hR'', hRR⟩ := split_pre (hS'.symm.trans T2.hR) hE₂
      have hB : (y ++ e₁) ++ M' ++ (e₂ ++ y) = L₀ ++ (D₃ ++ v' ++ E₃) ++ R₀ := by
        have e : (Pz ++ y) ++ ((y ++ e₁) ++ M' ++ (e₂ ++ y)) ++ (y ++ Qz) =
            (Pz ++ y) ++ (L₀ ++ (D₃ ++ v' ++ E₃) ++ R₀) ++ (y ++ Qz) := by
          rw [← hZ', hres', hL'', hR'']; simp only [List.append_assoc]
        exact List.append_cancel_left (List.append_cancel_right e)
      rw [hB]
      have hhi : u.length < (T.ctxS (i + 1) τ).n * a.length := by
        have h1 := hv.length
        have h2 := T2.length_v
        have h3 : 0 < v'.length := List.length_pos_iff.mpr T2.hne
        omega
      refine est_close hC hkk hmax t.root hfa hbig ⟨D₁, hLL.symm⟩ ⟨E₂, hRR.symm⟩ ?_
      have hbr := hC.root_inv a t.root
      have hbl : (winv (T.ctxS (i + 1) τ).inv a).length = a.length := winv_length _ _
      have hvb : v <+: (List.replicate (T.ctxS (i + 1) τ).n
          (winv (T.ctxS (i + 1) τ).inv a)).flatten := ⟨_, hv.append_winv⟩
      have hv'v : v' <:+: v := ⟨D₂, E₁, T2.hv.symm⟩
      have hv'f : FracPower (winv (T.ctxS (i + 1) τ).inv a) v' :=
        ⟨(T.ctxS (i + 1) τ).n, hv'v.trans hvb.isInfix⟩
      have h0V : (0 : ℚ) ≤ (v'.length + 2 * ((T.ctxS (i + 1) τ).S * a.length)) / a.length :=
        div_nonneg (by positivity) (Nat.cast_nonneg _)
      have h2 := sum_ex_longN hC (kk := 3 * τ + 2) (by show τ + 2 * τ + 2 ≤ 3 * τ + 2; omega)
        (S47.side_short hC T2.side_D₃) (S47.side_short hC T2.side_E₃) hbr hv'f
        (by rw [hbl]; exact hv') h0V (L' := L₀) (R' := R₀) (fun t' ht' hV => by
          obtain ⟨x₁, x₃, hw, hX1, hZ1⟩ := hV
          obtain ⟨-, hM, -⟩ := S47.mem_occs.mp ht'
          obtain ⟨c, hc, hf⟩ := hM.1
          rw [hw] at hf
          have h1 : x₁ <:+ L'' ++ D₃ := ⟨Pz ++ y ++ t'.1, by
            rw [hL'', List.append_assoc (Pz ++ y) L₀ D₃, hX1]; simp only [List.append_assoc]⟩
          have h3 : x₃ <+: E₃ ++ R'' := ⟨t'.2.2 ++ (y ++ Qz), by
            rw [hR'', ← List.append_assoc E₃, hZ1]; simp only [List.append_assoc]⟩
          obtain ⟨hca, hlt⟩ := S47.type2_contains_raw hC hX t.max t.root hv hhi hτu T2 hv'
            h1 h3 hc hf
          have hh' : ((T.ctxS (i + 1) τ).τ + 1) * c.length ≤ (x₁ ++ v' ++ x₃).length := by
            rw [hca]; simp only [List.length_append]; omega
          rw [hw, S47.meas_eq hC hc hf hh', hca]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) hapq.le)
      have hvl := hv.length
      have hvl2 := T2.length_v
      have hn' : (T.ctxS (i + 1) τ).n = n := rfl
      have hS' : (T.ctxS (i + 1) τ).S = τ := rfl
      have hτ' : (T.ctxS (i + 1) τ).τ = τ := rfl
      rw [hn'] at hvl
      rw [hS'] at h0V h2
      rw [hτ'] at h2
      have e1 : (u.length : ℚ) + v.length = n * a.length := by exact_mod_cast hvl
      have e2 : (v.length : ℚ) = D₂.length + v'.length + E₁.length := by exact_mod_cast hvl2
      have e3 : ((v'.length : ℚ) + 2 * (τ * a.length)) / a.length =
          v'.length / a.length + 2 * τ := by
        rw [add_div, ← mul_assoc, mul_div_assoc, div_self hapq.ne', mul_one]
      have e4 : (v'.length : ℚ) / a.length ≤ n - u.length / a.length := by
        rw [div_le_iff₀ hapq, sub_mul, div_mul_cancel₀ _ hapq.ne']
        have : (0 : ℚ) ≤ D₂.length := Nat.cast_nonneg _
        have : (0 : ℚ) ≤ E₁.length := Nat.cast_nonneg _
        linarith
      push_cast at h2 e3 ⊢
      rw [e3] at h2
      linarith
    ·
      have hres' : Z = L'' ++ (Q₁ ++ Q₂ ++ Q₃) ++ R'' := by rw [t.hB, hres]
      obtain ⟨L₀, Q, R₀, hB, hL₀, hR₀, hQ⟩ := win_short hZ' hres' (by rw [← hP']; exact hL'')
        (by rw [← hS']; exact hR'')
      rw [hB]
      have sQ : S47.Short (T.ctxS (i + 1) τ) (3 * τ + 1) Q := by
        rcases hQ with h | h
        · rw [h]; exact S47.short_nil hC (by omega)
        · exact sm.short.infix h
      refine est_close hC hkk hmax t.root hfa hbig hL₀ hR₀ ?_
      have h2 := sum_ex_shortN hC (kk := 3 * τ + 2) (m := 3 * τ + 1)
        (by show 2 * τ + 2 ≤ 3 * τ + 2; omega) (by omega) sQ (L' := L₀) (R' := R₀)
      have hτ' : (T.ctxS (i + 1) τ).τ = τ := rfl
      rw [hτ'] at h2
      push_cast at h2 ⊢
      linarith
  ·
    have e1 : (n + τ + 1) * a.length = n * a.length + τ * a.length + a.length := by ring
    have hvh := S47h.compl_high_of_ge t.compl (C := T.ctxS (i + 1) τ) (by
      show n * a.length ≤ u.length
      omega)
    have hZv : Z = P' ++ v ++ S' := by
      rw [t.hB]
      exact (hch a t.root P' u S' v hX t.max hvh).1 (by
        show (n + τ) * a.length ≤ u.length
        have : (n + τ) * a.length = n * a.length + τ * a.length := by ring
        omega)
    have hul : u.length = n * a.length + v.length := hvh.length
    have hvl : (τ + 1) * a.length ≤ v.length := by
      have : (τ + 1) * a.length = τ * a.length + a.length := by ring
      omega
    have hM : (y ++ e₁) ++ M' ++ (e₂ ++ y) = ((y ++ e₁) ++ T₁) ++ ([] ++ v ++ []) ++
        (T₂ ++ (e₂ ++ y)) := by
      have e : (Pz ++ y) ++ ((y ++ e₁) ++ M' ++ (e₂ ++ y)) ++ (y ++ Qz) =
          (Pz ++ y) ++ (((y ++ e₁) ++ T₁) ++ ([] ++ v ++ []) ++ (T₂ ++ (e₂ ++ y))) ++
            (y ++ Qz) := by
        rw [← hZ', hZv, hP', hS']; simp only [List.append_assoc, List.nil_append,
          List.append_nil]
      exact List.append_cancel_left (List.append_cancel_right e)
    rw [hM]
    refine est_close hC hkk hmax t.root hfa hbig (List.prefix_refl _) (List.suffix_refl _) ?_
    have hfv : FracPower a v := hvh.fracPower_v
    have hav : a <+: v := by
      obtain ⟨N, hN⟩ := hvh.2
      have hN1 : 1 ≤ N := by
        by_contra h0
        have : N = 0 := by omega
        subst this
        have := hN.length_le
        simp only [List.replicate_zero, List.flatten_nil, List.length_nil] at this
        have : 0 < (τ + 1) * a.length := Nat.mul_pos (by omega) hap
        omega
      have hpre : a <+: (List.replicate N a).flatten := by
        rw [show N = 1 + (N - 1) by omega, flatten_replicate_add, S41.pow_one]
        exact List.prefix_append _ _
      exact List.prefix_of_prefix_length_le hpre hN (by
        have : a.length ≤ (τ + 1) * a.length := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        omega)
    have hu1 : u = a ++ ((List.replicate (n - 1) a).flatten ++ v) := by
      rw [hvh.1, show (T.ctxS (i + 1) τ).n = 1 + (n - 1) by show n = 1 + (n - 1); omega,
        flatten_replicate_add, S41.pow_one, List.append_assoc]
    have hu2 : u = (List.replicate n a).flatten ++ v := hvh.1
    have h0V : (0 : ℚ) ≤ v.length / a.length := div_nonneg (Nat.cast_nonneg _) hapq.le
    have h2 := sum_ex_longN hC (kk := 3 * τ + 2) (by show τ + 2 * τ + 2 ≤ 3 * τ + 2; omega)
      (S47.short_nil hC (by show 1 ≤ τ; omega)) (S47.short_nil hC (by show 1 ≤ τ; omega))
      t.root hfv hvl h0V (L' := (y ++ e₁) ++ T₁) (R' := T₂ ++ (e₂ ++ y)) (fun t' ht' hV => by
        obtain ⟨x₁, x₃, hw, hX1, hZ1⟩ := hV
        rw [List.append_nil] at hX1
        rw [List.nil_append] at hZ1
        obtain ⟨-, hM', -⟩ := S47.mem_occs.mp ht'
        obtain ⟨c, hc, hf⟩ := hM'.1
        rw [hw] at hf
        have hca : c.length = a.length :=
          hC.root_length_eq t.root hc hfv (S47.frac_sub hf ⟨x₁, x₃, rfl⟩) hvl
        have hcp : 0 < c.length := by omega
        have hfl : FracPower c (x₁ ++ a) := S47.frac_sub hf (by
          obtain ⟨r, hr⟩ := hav
          exact ⟨[], r ++ x₃, by rw [← hr]; simp only [List.nil_append, List.append_assoc]⟩)
        have hg1 := S47.frac_glue (c := c) (d := a) (x₁ := x₁) (x₂ := a)
          (y := (List.replicate (n - 1) a).flatten ++ v) hcp hca (hfl) (by rw [← hu1]; exact hfa)
          (by omega)
        have hx₁ : x₁ = [] := (hmax.2 x₁ [] t'.1 (T₂ ++ (e₂ ++ y)) hX1 (List.nil_append _).symm
          ⟨c, hc, by rw [hu1, List.append_nil, ← List.append_assoc]; exact hg1⟩).1
        have hfr : FracPower c (v ++ x₃) := S47.frac_sub hf ⟨x₁, [], by simp⟩
        have hg2 := S47.frac_glue (c := a) (d := c) (x₁ := (List.replicate n a).flatten) (x₂ := v)
          (y := x₃) hap hca.symm (by rw [← hu2]; exact hfa) hfr (by
            have : a.length ≤ (τ + 1) * a.length := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
            omega)
        have hx₃ : x₃ = [] := (hmax.2 [] x₃ ((y ++ e₁) ++ T₁) t'.2.2 (List.append_nil _).symm hZ1
          ⟨a, t.root, by rw [List.nil_append, hu2]; exact hg2⟩).2
        rw [hw, hx₁, hx₃, List.nil_append, List.append_nil,
          S47.meas_eq hC t.root hfv hvl])
    have hτ' : (T.ctxS (i + 1) τ).τ = τ := rfl
    have hS' : (T.ctxS (i + 1) τ).S = τ := rfl
    rw [hτ', hS'] at h2
    have e1 : (u.length : ℚ) = n * a.length + v.length := by exact_mod_cast hul
    have e2 : (v.length : ℚ) / a.length = u.length / a.length - n := by
      rw [e1, add_div, mul_div_assoc, div_self hapq.ne', mul_one]; ring
    push_cast at h2 ⊢
    linarith

end S72e

end BurnsideOdd
