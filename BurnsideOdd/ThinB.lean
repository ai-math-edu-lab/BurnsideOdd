import BurnsideOdd.Section71l

namespace BurnsideOdd

namespace Thin

open RankCtx Blk

variable {α ι : Type*}

section WordsC

variable {C : RankCtx α} {a L u R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem prolong_left_side_pre (hC : C.Axioms) (ha : a ∈ C.Root) (hA : L ++ u ++ R ∈ C.Can)
    (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v) (h1 : C.τ * a.length ≤ u.length)
    (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    {g : List α} (hg : g <+: v') (hgl : (C.τ + 1) * a.length ≤ g.length) {x : List α}
    (hx1 : x <:+ L' ++ D₃) (hfr : C.IsFrac (x ++ g)) :
    ∃ D, C.Side D ∧ x <:+: D := by
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hm := (hC.root_primitive _ hc₀).length_pos
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hD₂v : D₂ <+: v := ⟨v' ++ E₁, by rw [T.hv, List.append_assoc]⟩
  have hD₂ : D₂ <+: (List.replicate C.n (winv C.inv a)).flatten := hD₂v.trans hvb
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hfg : FracPower (winv C.inv a) g := ⟨C.n, (hg.isInfix.trans hv'v).trans hvb.isInfix⟩
  have hgv' : g.length ≤ v'.length := hg.length_le
  have hvl : ∀ i, i < g.length → g[i]? = pw (winv C.inv a) (D₂.length + i) := by
    intro i hi
    have hi' : i < v'.length := by omega
    have hj : D₂.length + i < v.length := by
      rw [T.length_v]
      omega
    have h1' : D₂.length + i < (D₂ ++ v').length := by
      rw [List.length_append]
      omega
    have h2' : D₂.length ≤ D₂.length + i := by omega
    have e : v[D₂.length + i]? = v'[i]? := by
      rw [T.hv, List.getElem?_append_left h1', List.getElem?_append_right h2',
        Nat.add_sub_cancel_left]
    obtain ⟨t, ht⟩ := hg
    have e2 : g[i]? = v'[i]? := by
      rw [← ht, List.getElem?_append_left hi]
    rw [e2, ← e, List.getElem?_eq_getElem hj, ← pw_eq_of_prefix hvb hj]
  obtain ⟨c, hc, hxc⟩ := hfr
  have hcg : FracPower c g := by
    obtain ⟨m, hm'⟩ := hxc
    have i1 : g <:+: x ++ g := ⟨x, [], by simp⟩
    exact ⟨m, i1.trans hm'⟩
  have hgc₀ : (C.τ + 1) * (winv C.inv a).length ≤ g.length := by
    rw [hc₀l]
    exact hgl
  have hlenc : c.length = (winv C.inv a).length :=
    hC.root_length_eq hc₀ hc hfg hcg hgc₀
  obtain ⟨ρ, hρ⟩ := hxc.letters
  have hle : (winv C.inv a).length ≤ g.length := by
    have h3 : (winv C.inv a).length ≤ (C.τ + 1) * (winv C.inv a).length :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hph := hC.phase hc₀ hlenc hvl hρ hle
  have hge : x.length ≤ x.length * (winv C.inv a).length := Nat.le_mul_of_pos_right _ hm
  have hGl : ((List.replicate x.length (winv C.inv a)).flatten ++ D₂).length =
      x.length * (winv C.inv a).length + D₂.length := by
    rw [List.length_append, length_flatten_replicate]
  have hx2 : x <:+ (List.replicate x.length (winv C.inv a)).flatten ++ D₂ := by
    refine suffix_of_getElem? ?_ ?_
    · rw [hGl]
      omega
    · intro i hi
      have hj : x.length * (winv C.inv a).length + D₂.length - x.length + i <
          x.length * (winv C.inv a).length + D₂.length := by omega
      rw [hGl, getElem?_pow_append_prefix x.length hD₂ hj, hph i hi,
        show D₂.length + (x.length * (winv C.inv a).length - x.length + i) =
          x.length * (winv C.inv a).length + D₂.length - x.length + i by omega]
  exact side_of_left hC ha hA hmax hv h1 h2 T hx1 hx2

theorem no_reach (hC : C.Axioms) (ha : a ∈ C.Root) (hA : L ++ u ++ R ∈ C.Can)
    (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v) (h1 : C.τ * a.length ≤ u.length)
    (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    {g : List α} (hg : g <+: v') (hgl : (C.τ + 1) * a.length ≤ g.length)
    {Q k Q₂ c : List α} (hL' : L' = Q ++ k ++ Q₂) (hc : c ∈ C.Root) (hk : FracPower c k)
    (hkl : C.S * c.length ≤ k.length) (hfr : C.IsFrac (k ++ Q₂ ++ D₃ ++ g)) : False := by
  obtain ⟨D, hD, hxD⟩ := prolong_left_side_pre hC ha hA hmax hv h1 h2 T hg hgl
    (x := k ++ Q₂ ++ D₃) ⟨Q, by rw [hL']; simp [List.append_assoc]⟩ hfr
  obtain ⟨c', hc', hpre⟩ := hC.pow_prefix_of_frac hc hk hkl
  exact hC.side_runs D hD c' hc'
    ((hpre.isInfix.trans ⟨[], Q₂ ++ D₃, by simp [List.append_assoc]⟩).trans hxD)

theorem prefix_pow_split {w v : List α} {n m : ℕ} (hv : v <+: (List.replicate n w).flatten)
    (hmn : m ≤ n) (hl : m * w.length ≤ v.length) :
    v = (List.replicate m w).flatten ++ v.drop (m * w.length) := by
  have h1 : (List.replicate m w).flatten <+: (List.replicate n w).flatten := by
    rw [show n = m + (n - m) by omega, flatten_replicate_add]
    exact List.prefix_append _ _
  have h2 : (List.replicate m w).flatten <+: v :=
    List.prefix_of_prefix_length_le h1 hv (by rw [length_flatten_replicate]; exact hl)
  obtain ⟨t, ht⟩ := h2
  rw [← ht, List.drop_left' (length_flatten_replicate m w)]

theorem turn_interior (hC : C.Axioms) {P v S₁ S₂ e A V₂ : List α} (he : e ∈ C.Root)
    (hvA : v = A ++ (List.replicate C.τ e).flatten ++ V₂)
    {L₁ D₁₁ D₂₁ D₃₁ v₁ E₁₁ E₂₁ E₃₁ R₁ : List α}
    (T₁ : C.Type2 P S₁ v L₁ D₁₁ D₂₁ D₃₁ v₁ E₁₁ E₂₁ E₃₁ R₁)
    {L₂ D₁₂ D₂₂ D₃₂ v₂ E₁₂ E₂₂ E₃₂ R₂ : List α}
    (T₂ : C.Type2 P S₂ v L₂ D₁₂ D₂₂ D₃₂ v₂ E₁₂ E₂₂ E₃₂ R₂)
    (hD₁ : D₂₁.length ≤ A.length) (hD₂ : D₂₂.length ≤ A.length)
    (hE₁ : E₁₁.length ≤ V₂.length) (hE₂ : E₁₂.length ≤ V₂.length) :
    ∃ A₁ A₂ V₁ V₁', A = D₂₁ ++ A₁ ∧ A = D₂₂ ++ A₂ ∧
      v₁ = A₁ ++ (List.replicate C.τ e).flatten ++ V₁ ∧
      v₂ = A₂ ++ (List.replicate C.τ e).flatten ++ V₁' ∧
      L₁ ++ D₃₁ ++ A₁ = L₂ ++ D₃₂ ++ A₂ := by
  have split : ∀ {L D₁ D₂ D₃ v' E₁ E₂ E₃ R'' : List α} {S' : List α},
      C.Type2 P S' v L D₁ D₂ D₃ v' E₁ E₂ E₃ R'' → D₂.length ≤ A.length →
      E₁.length ≤ V₂.length →
      ∃ A' V', A = D₂ ++ A' ∧ v' = A' ++ (List.replicate C.τ e).flatten ++ V' ∧
        C.can (P ++ v ++ S') = (L ++ D₃ ++ A') ++ (List.replicate C.τ e).flatten ++ (V' ++ E₃ ++ R'') ∧
        C.cls (L ++ D₃ ++ A') = C.cls P * C.cls A := by
    intro L D₁ D₂ D₃ v' E₁ E₂ E₃ R'' S' T hD hE
    have hpD : D₂ <+: A := List.prefix_of_prefix_length_le
      ⟨v' ++ E₁, by rw [← List.append_assoc, ← T.hv]⟩
      ⟨(List.replicate C.τ e).flatten ++ V₂, by rw [← List.append_assoc, ← hvA]⟩ hD
    obtain ⟨A', hA'⟩ := hpD
    have hsE : E₁ <:+ V₂ := List.suffix_of_suffix_length_le
      ⟨D₂ ++ v', by rw [← T.hv]⟩
      ⟨A ++ (List.replicate C.τ e).flatten, by rw [← hvA]⟩ hE
    obtain ⟨V', hV'⟩ := hsE
    have hv' : v' = A' ++ (List.replicate C.τ e).flatten ++ V' := by
      have h := T.hv.symm.trans hvA
      rw [← hA', ← hV'] at h
      have h2 : D₂ ++ (v' ++ E₁) = D₂ ++ ((A' ++ (List.replicate C.τ e).flatten ++ V') ++ E₁) := by
        simpa [List.append_assoc] using h
      exact List.append_cancel_right (List.append_cancel_left h2)
    refine ⟨A', V', hA'.symm, hv', ?_, ?_⟩
    · rw [T.hres, hv']
      simp [List.append_assoc]
    · have ht := hC.tri_cls _ _ _ T.triD
      rw [hC.cls_append, hC.cls_append, ← ht, T.hL, ← hA', hC.cls_append, hC.cls_append]
      simp only [mul_assoc]
  obtain ⟨A₁, V₁, hA₁, hv₁, hr₁, hc₁⟩ := split T₁ hD₁ hE₁
  obtain ⟨A₂, V₁', hA₂, hv₂, hr₂, hc₂⟩ := split T₂ hD₂ hE₂
  have m₁ : (L₁ ++ D₃₁ ++ A₁) ++ (List.replicate C.τ e).flatten ++ (V₁ ++ E₃₁ ++ R₁) ∈ C.Can := by
    rw [← hr₁]
    exact hC.can_mem _
  have m₂ : (L₂ ++ D₃₂ ++ A₂) ++ (List.replicate C.τ e).flatten ++ (V₁' ++ E₃₂ ++ R₂) ∈ C.Can := by
    rw [← hr₂]
    exact hC.can_mem _
  exact ⟨A₁, A₂, V₁, V₁', hA₁, hA₂, hv₁, hv₂,
    hC.left_determined he m₁ m₂ (hc₁.trans hc₂.symm)⟩

end WordsC

section SimLast

variable [DecidableEq ι] {C : RankCtx α}

open L510

theorem core_in_L' (K : TC.Std C) {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    {b a₀ : ι} (hbef : Before b a₀ s.labels)
    {P x k y S c Pb xb kb yb Sb cb : List α} (ho : s.Occ C a₀ P x k y S c)
    (hob : s.Occ C b Pb xb kb yb Sb cb)
    {v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α} (T : C.Type2 P S v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') :
    ∃ Q₂, L' = Pb ++ xb ++ kb ++ Q₂ := by
  obtain ⟨p, hpa, hbp⟩ : ∃ p, succOf p s.labels = some a₀ ∧ (p = b ∨ Before b p s.labels) := by
    rcases before_pred_cases _ hnd hbef with h | ⟨p, hp, hb⟩
    · exact ⟨b, h, Or.inl rfl⟩
    · exact ⟨p, hp, Or.inr hb⟩
  obtain ⟨Pp, xp, kp, yp', Sp, cp, hop⟩ := TState.occ_exists hs (succOf_mem_self _ hpa)
  have hs' := hs
  obtain ⟨-, yp, cl, hi⟩ := hs'
  obtain ⟨N₁, N₂, -, hsN₂, -, -, hPe, -⟩ :=
    occAux_adj K.ax s.tail [] s.head yp cl hi hnd hpa hop ho
  obtain ⟨w, bw, hbw, hw, hwN, hwl⟩ := hsN₂
  rw [hPe] at T
  obtain ⟨M', -, -, hL'⟩ := K.ax.isolated_left T hbw hw hwN hwl
  have hpre : Pb ++ xb ++ kb <+: Pp ++ xp ++ kp := by
    rcases hbp with e | e
    · subst e
      obtain ⟨e1, e2, e3, -, -, -⟩ := TState.occ_unique K.ax hob hop
      rw [e1, e2, e3]
    · have hlt := TC.occ_end_before K hs hnd e hob hop
      have w1 : Pb ++ xb ++ kb <+: s.word := by
        rw [TState.occ_word hob]
        exact ⟨yb ++ Sb, by simp [List.append_assoc]⟩
      have w2 : Pp ++ xp ++ kp <+: s.word := by
        rw [TState.occ_word hop]
        exact ⟨yp' ++ Sp, by simp [List.append_assoc]⟩
      refine List.prefix_of_prefix_length_le w1 w2 ?_
      simp only [List.length_append] at hlt ⊢
      omega
  obtain ⟨r, hr⟩ := hpre
  exact ⟨r ++ M', by rw [hL', ← hr]; simp [List.append_assoc]⟩

theorem psim_step_last (K : TC.Std C) (hSτ : C.S ≤ C.τ) {s t : TState ι α} (hs : s.InvG C)
    (hnd : s.labels.Nodup) (ht : t.InvG C) (hndt : t.labels.Nodup) {D : ι → Prop}
    {Z : List α} (h : PSim C s t D Z) {a₀ : ι} (ha₀ : D a₀) {P x k y S c : List α}
    (ho : s.Occ C a₀ P x k y S c)
    (hμ : (x ++ k ++ y).length + (3 * C.S + 2 * C.τ + 1) * c.length ≤ C.n * c.length) :
    ∃ W₀ F e Z₁ Z₂, e ∈ C.Root ∧ FracPower e F ∧ C.S * e.length ≤ F.length ∧
      (s.step C a₀).word = W₀ ++ F ++ (List.replicate C.τ e).flatten ++ Z₁ ∧
      (t.step C a₀).word = W₀ ++ F ++ (List.replicate C.τ e).flatten ++ Z₂ ∧
      PSim C (s.step C a₀) (t.step C a₀) (fun b => D b ∧ Before b a₀ s.labels)
        (W₀ ++ F ++ (List.replicate C.τ e).flatten) ∧
      ∀ b, D b → Before b a₀ s.labels → ∀ P₁ x₁ k₁ y₁ S₁ c₁,
        (s.step C a₀).Occ C b P₁ x₁ k₁ y₁ S₁ c₁ → (P₁ ++ (x₁ ++ k₁ ++ y₁)).length ≤ W₀.length := by
  obtain ⟨ha₀s, ha₀t⟩ := h.mem a₀ ha₀
  obtain ⟨-, x', k', y', S₂, c', ho', hu⟩ := h.occ a₀ ha₀ P x k y S c ho
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ha, hv, h1, h2, T, -⟩ :=
    TState.turn_data K.ax K.τS hs ho
  obtain ⟨a₂, v₂, L'₂, D₁₂, D₂₂, D₃₂, v'₂, E₁₂, E₂₂, E₃₂, R'₂, ha₂, hv₂, -, -, T₂, -⟩ :=
    TState.turn_data K.ax K.τS ht ho'
  rw [← hu] at hv₂
  obtain ⟨hM, hcr, hfc, hkc⟩ := occAux_data _ _ _ ho
  have hlen : (C.τ + 1) * c.length ≤ (x ++ k ++ y).length := by
    simp only [List.length_append]
    omega
  have hal : a.length = c.length :=
    K.ax.root_length_eq hcr ha hfc (RankCtx.IsCompl.fracPower hv) hlen
  have hal₂ : a₂.length = c.length :=
    K.ax.root_length_eq hcr ha₂ hfc (RankCtx.IsCompl.fracPower hv₂) hlen
  have hcl := (K.ax.root_primitive c hcr).length_pos
  obtain ⟨rfl, rfl⟩ := isCompl_unique K.ax ha hv hv₂ (by omega) (by
    have : c.length ≤ (C.τ + 1) * c.length := Nat.le_mul_of_pos_left _ (by omega)
    omega)
  have hc₀ := K.ax.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hvlen := hv.length
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ a.length
  have e31 : (3 * C.S + 2 * C.τ + 1) * a.length =
      3 * (C.S * a.length) + 2 * (C.τ * a.length) + a.length := by ring
  have e221 : (2 * C.S + 2 * C.τ + 1) * a.length =
      2 * (C.S * a.length) + 2 * (C.τ * a.length) + a.length := by ring
  have hτa : C.τ * a.length ≤ C.τ * a.length := le_rfl
  rw [← hal] at hμ
  have hvl' : (2 * C.S + 2 * C.τ + 1) * (winv C.inv a).length ≤ v.length := by
    rw [hc₀l]
    omega
  have hmn : 2 * C.S + 2 * C.τ + 1 ≤ C.n := by
    by_contra hcon
    have : C.n * a.length < (2 * C.S + 2 * C.τ + 1) * a.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  have hsplit := prefix_pow_split hvb hmn hvl'
  set V₂ := v.drop ((2 * C.S + 2 * C.τ + 1) * (winv C.inv a).length) with hV₂
  have hV₂l : C.S * a.length ≤ V₂.length := by
    rw [hV₂, List.length_drop, hc₀l]
    omega
  have hpw : (List.replicate (2 * C.S + 2 * C.τ + 1) (winv C.inv a)).flatten =
      ((List.replicate (C.S + C.τ + 1) (winv C.inv a)).flatten ++
        (List.replicate C.S (winv C.inv a)).flatten) ++
        (List.replicate C.τ (winv C.inv a)).flatten := by
    rw [← flatten_replicate_add, ← flatten_replicate_add]
    congr 2
    omega
  set A := (List.replicate (C.S + C.τ + 1) (winv C.inv a)).flatten ++
    (List.replicate C.S (winv C.inv a)).flatten with hA
  have hvA : v = A ++ (List.replicate C.τ (winv C.inv a)).flatten ++ V₂ := by
    rw [hsplit, hpw]
  have hAl : A.length = (2 * C.S + C.τ + 1) * a.length := by
    rw [hA, List.length_append, length_flatten_replicate, length_flatten_replicate, hc₀l]
    ring
  obtain ⟨hcsD, hcsE, -⟩ := K.ax.cost_sides ha hv T
  obtain ⟨hcsD₂, hcsE₂, -⟩ := K.ax.cost_sides ha hv T₂
  obtain ⟨A₁, A₂, V₁, V₁', hA₁, hA₂, hv₁, hv'₂, hW⟩ := turn_interior K.ax hc₀ hvA T T₂
    (by omega) (by omega) (by omega) (by omega)
  have getG : ∀ {D A' : List α}, A = D ++ A' → D.length < C.S * a.length →
      ∃ G, A' = G ++ (List.replicate C.S (winv C.inv a)).flatten ∧
        (List.replicate (C.S + C.τ + 1) (winv C.inv a)).flatten = D ++ G := by
    intro D A' hDA hDl
    rw [hA] at hDA
    rcases List.append_eq_append_iff.mp hDA with ⟨a', h1, -⟩ | ⟨c', h1, h2⟩
    · exfalso
      have := congrArg List.length h1
      rw [List.length_append, length_flatten_replicate, hc₀l] at this
      have : (C.S + C.τ + 1) * a.length = C.S * a.length + C.τ * a.length + a.length := by ring
      omega
    · exact ⟨c', h2, h1⟩
  obtain ⟨G, hA₁G, hGD⟩ := getG hA₁ hcsD
  obtain ⟨G₂, hA₂G, hGD₂⟩ := getG hA₂ hcsD₂
  have hGl : G.length + D₂.length = (C.S + C.τ + 1) * a.length := by
    have := congrArg List.length hGD
    rw [List.length_append, length_flatten_replicate, hc₀l] at this
    omega
  set W₀ := L' ++ D₃ ++ G with hW₀
  have hW₀₂ : L'₂ ++ D₃₂ ++ G₂ = W₀ := by
    rw [hA₁G, hA₂G] at hW
    have h3 : (L'₂ ++ D₃₂ ++ G₂) ++ (List.replicate C.S (winv C.inv a)).flatten =
        W₀ ++ (List.replicate C.S (winv C.inv a)).flatten := by
      rw [hW₀]
      simpa [List.append_assoc] using hW.symm
    exact List.append_cancel_right h3
  have hsw : (s.step C a₀).word = W₀ ++ (List.replicate C.S (winv C.inv a)).flatten ++
      (List.replicate C.τ (winv C.inv a)).flatten ++ (V₁ ++ E₃ ++ R') := by
    rw [TState.step_word_of_occ K.ax K.S1 K.Sle K.τS s hs ho ha hv, T.hres, hv₁, hA₁G, hW₀]
    simp [List.append_assoc]
  have hv' : C.IsCompl a (x' ++ k' ++ y') v := by rw [← hu]; exact hv
  have htw : (t.step C a₀).word = W₀ ++ (List.replicate C.S (winv C.inv a)).flatten ++
      (List.replicate C.τ (winv C.inv a)).flatten ++ (V₁' ++ E₃₂ ++ R'₂) := by
    rw [TState.step_word_of_occ K.ax K.S1 K.Sle K.τS t ht ho' ha hv', T₂.hres, hv'₂, hA₂G,
      ← hW₀₂]
    simp [List.append_assoc]
  set Z' := W₀ ++ (List.replicate C.S (winv C.inv a)).flatten ++
    (List.replicate C.τ (winv C.inv a)).flatten with hZ'
  have hZ's : Z' <+: (s.step C a₀).word := ⟨_, hsw.symm⟩
  have hZ't : Z' <+: (t.step C a₀).word := ⟨_, htw.symm⟩
  have hZ'l : W₀.length < Z'.length := by
    simp only [hZ', List.length_append, length_flatten_replicate, hc₀l]
    have hτ1 := K.ax.tau_pos ha
    have : 0 < C.τ * a.length := Nat.mul_pos (by omega) (by omega)
    omega
  have hA0 : P ++ (x ++ k ++ y) ++ S ∈ C.Can := by
    rw [← TState.occ_word ho]
    exact hs.1
  have hbound : ∀ b, D b → Before b a₀ s.labels → ∀ P₁ x₁ k₁ y₁ S₁ c₁,
      (s.step C a₀).Occ C b P₁ x₁ k₁ y₁ S₁ c₁ → (P₁ ++ (x₁ ++ k₁ ++ y₁)).length ≤ W₀.length := by
    intro b hb hba P₁ x₁ k₁ y₁ S₁ c₁ h₁
    obtain ⟨Pb, xb, kb, yb, Sb, cb, hob⟩ := TState.occ_exists hs (h.mem b hb).1
    obtain ⟨y₃, S₃, c₃, h₃, -⟩ := TC.occ_step_keep_left K hs hnd hba hob
    obtain ⟨e1, e2, e3, e4, e5, -⟩ := TState.occ_unique K.ax h₁ h₃
    subst e1 e2 e3 e4 e5
    obtain ⟨Q₂, hL'⟩ := core_in_L' K hs hnd hba ho hob T
    obtain ⟨hM₁, hc₁, hfc₁, hkc₁⟩ := occAux_data _ _ _ h₁
    obtain ⟨-, hcb, hfcb, hkcb⟩ := occAux_data _ _ _ hob
    by_contra hgt
    have hw := (TState.occ_word h₁).symm.trans hsw
    simp only [hZ'] at hw
    have hW₀e : W₀ = (P₁ ++ x₁) ++ (k₁ ++ Q₂ ++ D₃ ++ G) := by
      rw [hW₀, hL']
      simp [List.append_assoc]
    rw [hW₀e] at hw
    have hw2 : (P₁ ++ x₁) ++ ((k₁ ++ y₁) ++ S₁) = (P₁ ++ x₁) ++ ((k₁ ++ Q₂ ++ D₃ ++ G) ++
        ((List.replicate C.S (winv C.inv a)).flatten ++
          (List.replicate C.τ (winv C.inv a)).flatten ++ (V₁ ++ E₃ ++ R'))) := by
      simpa [List.append_assoc] using hw
    have hw3 := List.append_cancel_left hw2
    have hpre : k₁ ++ Q₂ ++ D₃ ++ G <+: k₁ ++ y₁ := by
      refine List.prefix_of_prefix_length_le ⟨_, hw3.symm⟩ ⟨S₁, rfl⟩ ?_
      have := congrArg List.length hW₀e
      simp only [List.length_append] at this hgt ⊢
      omega
    have hfr : C.IsFrac (k₁ ++ Q₂ ++ D₃ ++ G) := by
      refine ⟨c₁, hc₁, ?_⟩
      obtain ⟨nn, hnn⟩ := hfc₁
      exact ⟨nn, (hpre.isInfix.trans ⟨x₁, [], by simp [List.append_assoc]⟩).trans hnn⟩
    have hGv : G <+: v' := ⟨(List.replicate C.S (winv C.inv a)).flatten ++
        (List.replicate C.τ (winv C.inv a)).flatten ++ V₁, by
      rw [hv₁, hA₁G]
      simp [List.append_assoc]⟩
    have hcbl := (K.ax.root_primitive cb hcb).length_pos
    have hkS : C.S * cb.length ≤ k₁.length := by
      have : C.S * cb.length ≤ (C.τ + 1) * cb.length := Nat.mul_le_mul_right _ (by omega)
      omega
    have eS1 : (C.S + C.τ + 1) * a.length = C.S * a.length + C.τ * a.length + a.length := by ring
    have eT1 : (C.τ + 1) * a.length = C.τ * a.length + a.length := by ring
    exact no_reach K.ax ha hA0 hM hv h1 h2 T hGv (by omega) (Q := P₁ ++ x₁) (by rw [hL'])
      hcb (RankCtx.fracPower_core hfcb) hkS hfr
  refine ⟨W₀, (List.replicate C.S (winv C.inv a)).flatten, winv C.inv a, V₁ ++ E₃ ++ R',
    V₁' ++ E₃₂ ++ R'₂, hc₀, ⟨C.S, List.infix_refl _⟩,
    by rw [length_flatten_replicate], hsw, htw, ⟨hZ's, hZ't, fun b hb => ?_, ?_⟩, hbound⟩
  · have hba : b ≠ a₀ := before_ne _ hnd hb.2
    exact ⟨TState.mem_labels_step C (h.mem b hb.1).1 hba,
      TState.mem_labels_step C (h.mem b hb.1).2 hba⟩
  · rintro b ⟨hb, hba⟩ P₁ x₁ k₁ y₁ S₁ c₁ h₁
    have hend := hbound b hb hba P₁ x₁ k₁ y₁ S₁ c₁ h₁
    have hlt0 : (P₁ ++ (x₁ ++ k₁ ++ y₁)).length < Z'.length := lt_of_le_of_lt hend hZ'l
    obtain ⟨hbs, hbt⟩ := h.mem b hb
    obtain ⟨Pb, xb, kb, yb, Sb, cb, hob⟩ := TState.occ_exists hs hbs
    obtain ⟨-, xb', kb', yb', Sb', cb', hob', hub⟩ := h.occ b hb Pb xb kb yb Sb cb hob
    obtain ⟨y₃, S₃, c₃, h₃, -⟩ := TC.occ_step_keep_left K hs hnd hba hob
    obtain ⟨e1, e2, e3, e4, e5, -⟩ := TState.occ_unique K.ax h₁ h₃
    subst e1 e2 e3 e4 e5
    have hne : b ≠ a₀ := before_ne _ hnd hba
    have e' := TC.before_transfer K hs hnd ht hndt hba hbt ha₀t hne hob ho hob' ho'
    obtain ⟨y₄, S₄, c₄, h₄, -⟩ := TC.occ_step_keep_left K ht hndt e' hob'
    have w3 := TState.occ_word h₁
    obtain ⟨S₆, h₆, hM₆⟩ := maxOcc_prefix_transfer hZ's hZ't w3 (occAux_data _ _ _ h₁).1
      (by simpa only [List.length_append] using hlt0)
    obtain ⟨-, ew, -⟩ := RankCtx.maxOcc_eq_of_start h₆ (TState.occ_word h₄) hM₆
      (occAux_data _ _ _ h₄).1 rfl
    exact ⟨hlt0, xb', kb', y₄, S₄, c₄, h₄, ew⟩

theorem hat_transfer_last (K : TC.Std C) (hSτ : C.S ≤ C.τ) {s₁ t₁ : TState ι α}
    (hs₁ : s₁.InvG C) {W₀ F e Z₁ Z₂ : List α} (he : e ∈ C.Root) (hF : FracPower e F)
    (hFl : C.S * e.length ≤ F.length)
    (hsw : s₁.word = W₀ ++ F ++ (List.replicate C.τ e).flatten ++ Z₁)
    (htw : t₁.word = W₀ ++ F ++ (List.replicate C.τ e).flatten ++ Z₂)
    {i : ι} {P x k y S c x' k' y' S₂ c' : List α} (ho : s₁.Occ C i P x k y S c)
    (ho' : t₁.Occ C i P x' k' y' S₂ c') (hu : x ++ k ++ y = x' ++ k' ++ y')
    (hend : (P ++ (x ++ k ++ y)).length ≤ W₀.length)
    (hμ : (x ++ k ++ y).length + (2 * C.S + C.τ + 1) * c.length ≤ C.n * c.length)
    {P₁ w₁ S₁ P₂ w₂ S₂' : List α}
    (H₁ : C.HatOcc P (x ++ k ++ y) S P₁ w₁ S₁) (H₂ : C.HatOcc P (x' ++ k' ++ y') S₂ P₂ w₂ S₂') :
    w₂ = w₁ := by
  have w1 := TState.occ_word ho
  have w2 := TState.occ_word ho'
  have hpre : P ++ (x ++ k ++ y) <+: W₀ :=
    List.prefix_of_prefix_length_le ⟨S, w1.symm⟩
      ⟨F ++ (List.replicate C.τ e).flatten ++ Z₁, by rw [hsw]; simp [List.append_assoc]⟩ hend
  obtain ⟨N₀, hN₀⟩ := hpre
  have hS : S = ((N₀ ++ F) ++ []) ++ (List.replicate C.τ e).flatten ++ Z₁ := by
    have e1 : P ++ (x ++ k ++ y) ++ S =
        P ++ (x ++ k ++ y) ++ (((N₀ ++ F) ++ []) ++ (List.replicate C.τ e).flatten ++ Z₁) := by
      rw [← w1, hsw, ← hN₀]
      simp [List.append_assoc]
    exact List.append_cancel_left e1
  have hS₂ : S₂ = ((N₀ ++ F) ++ []) ++ (List.replicate C.τ e).flatten ++ Z₂ := by
    have e1 : P ++ (x' ++ k' ++ y') ++ S₂ =
        P ++ (x' ++ k' ++ y') ++ (((N₀ ++ F) ++ []) ++ (List.replicate C.τ e).flatten ++ Z₂) := by
      rw [← w2, htw, ← hN₀, hu]
      simp [List.append_assoc]
    exact List.append_cancel_left e1
  have hsep : C.Sep (N₀ ++ F) := ⟨F, e, he, hF, ⟨N₀, [], by simp⟩, hFl⟩
  obtain ⟨hM, hcr, hfc, hkc⟩ := occAux_data _ _ _ ho
  have hA : P ++ (x ++ k ++ y) ++ S ∈ C.Can := by rw [← w1]; exact hs₁.1
  have h1 : (C.τ + 1) * c.length ≤ (x ++ k ++ y).length := by
    simp only [List.length_append]
    omega
  rw [hS] at hA hM H₁
  rw [hS₂, ← hu] at H₂
  exact hat_local_right_tau K.ax hSτ he hsep hA hM hcr hfc h1 hμ H₁ H₂

theorem run_last (K : TC.Std C) (hSτ : C.S ≤ C.τ) {s t : TState ι α} (hs : s.InvG C)
    (hnd : s.labels.Nodup) (ht : t.InvG C) (hndt : t.labels.Nodup) (hBs : s.Bounded C)
    {D : ι → Prop} {Z : List α} (h : PSim C s t D Z) {γ : List ι} (hγ : γ.Nodup)
    (hγD : ∀ a ∈ γ, D a) {a₀ : ι} (ha₀γ : a₀ ∈ γ)
    (hbefγ : ∀ b ∈ γ, b ≠ a₀ → Before b a₀ s.labels) :
    ∃ W₀ F e Z₁ Z₂, e ∈ C.Root ∧ FracPower e F ∧ C.S * e.length ≤ F.length ∧
      (s.run C γ).word = W₀ ++ F ++ (List.replicate C.τ e).flatten ++ Z₁ ∧
      (t.run C γ).word = W₀ ++ F ++ (List.replicate C.τ e).flatten ++ Z₂ ∧
      PSim C (s.run C γ) (t.run C γ) (fun b => D b ∧ b ∉ γ ∧ Before b a₀ s.labels)
        (W₀ ++ F ++ (List.replicate C.τ e).flatten) ∧
      ∀ b, D b → b ∉ γ → Before b a₀ s.labels → ∀ P₁ x₁ k₁ y₁ S₁ c₁,
        (s.run C γ).Occ C b P₁ x₁ k₁ y₁ S₁ c₁ → (P₁ ++ (x₁ ++ k₁ ++ y₁)).length ≤ W₀.length := by
  set γ' := γ.erase a₀ with hγ'
  have hγ'nd : γ'.Nodup := hγ.erase a₀
  have ha₀γ' : a₀ ∉ γ' := not_mem_erase_self hγ a₀
  have hrs : s.run C γ = (s.run C γ').step C a₀ := by
    rw [TState.run_perm_of_invG K.ax K.S1 K.Sle K.τS (perm_erase_append ha₀γ) hγ s hs,
      TState.run_append_singleton]
  have hrt : t.run C γ = (t.run C γ').step C a₀ := by
    rw [TState.run_perm_of_invG K.ax K.S1 K.Sle K.τS (perm_erase_append ha₀γ) hγ t ht,
      TState.run_append_singleton]
  have hmemγ' : ∀ b ∈ γ', b ∈ γ ∧ b ≠ a₀ := fun b hb =>
    ⟨List.mem_of_mem_erase hb, fun e => ha₀γ' (e ▸ hb)⟩
  obtain ⟨Z₁', h₁⟩ := psim_run K γ' hs hnd ht hndt h hγ'nd
    (fun b hb => hγD b (hmemγ' b hb).1)
    (fun b hb => ⟨a₀, hγD a₀ ha₀γ, ha₀γ', hbefγ b (hmemγ' b hb).1 (hmemγ' b hb).2⟩)
  have hs₁ := TState.invG_run K.ax K.S1 K.Sle K.τS γ' s hs
  have ht₁ := TState.invG_run K.ax K.S1 K.Sle K.τS γ' t ht
  have hnd₁ := TState.labels_run_nodup C γ' s hnd
  have hndt₁ := TState.labels_run_nodup C γ' t hndt
  have ha₀s : a₀ ∈ s.labels := (h.mem a₀ (hγD a₀ ha₀γ)).1
  obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀, ho₀⟩ := TState.occ_exists hs ha₀s
  obtain ⟨P, x, k, y, S, c, ho⟩ :=
    TState.occ_exists hs₁ (TState.mem_labels_run C γ' s ha₀γ' ha₀s)
  obtain ⟨hbl, -, hlen3, -⟩ := TState.occ_run_len K.ax K.S1 K.Sle K.τS hs hnd hγ'nd ha₀γ' ho₀ ho
  have hlen := hlen3 (fun ℓ hℓ e => by
    have hb := hbefγ ℓ (hmemγ' ℓ hℓ).1 (hmemγ' ℓ hℓ).2
    exact before_asymm _ hnd (before_of_succOf _ e) hb)
  have hB0 := hBs a₀ ha₀s P₀ x₀ k₀ y₀ S₀ b₀ ho₀
  have hμ : (x ++ k ++ y).length + (3 * C.S + 2 * C.τ + 1) * c.length ≤ C.n * c.length := by
    rw [hbl]
    have e1 : (3 * C.S + 2 * C.τ + 1) * b₀.length =
        3 * (C.S * b₀.length) + 2 * (C.τ * b₀.length) + b₀.length := by ring
    have e2 : (4 * C.S + 3 * C.τ + 3) * b₀.length =
        4 * (C.S * b₀.length) + 3 * (C.τ * b₀.length) + 3 * b₀.length := by ring
    have e3 : (C.τ + 1) * b₀.length = C.τ * b₀.length + b₀.length := by ring
    omega
  obtain ⟨W₀, F, e, Z₁, Z₂, he, hF, hFl, hsw, htw, h₂, hbd⟩ :=
    psim_step_last K hSτ hs₁ hnd₁ ht₁ hndt₁ h₁ ⟨hγD a₀ ha₀γ, ha₀γ'⟩ ho hμ
  have hconv : ∀ b, D b → b ∉ γ → Before b a₀ s.labels →
      (D b ∧ b ∉ γ') ∧ Before b a₀ (s.run C γ').labels := by
    intro b hb hbγ hba
    have hbγ' : b ∉ γ' := fun hm => hbγ (List.mem_of_mem_erase hm)
    exact ⟨⟨hb, hbγ'⟩, (TC.before_run C γ' s hbγ' ha₀γ').mpr hba⟩
  refine ⟨W₀, F, e, Z₁, Z₂, he, hF, hFl, by rw [hrs]; exact hsw, by rw [hrt]; exact htw,
    ?_, ?_⟩
  · rw [hrs, hrt]
    exact h₂.mono (fun b ⟨hb, hbγ, hba⟩ => hconv b hb hbγ hba)
  · intro b hb hbγ hba P₁ x₁ k₁ y₁ S₁ c₁ h₁'
    obtain ⟨hb1, hb2⟩ := hconv b hb hbγ hba
    rw [hrs] at h₁'
    exact hbd b hb1 hb2 P₁ x₁ k₁ y₁ S₁ c₁ h₁'

theorem side_transfer_last (K : TC.Std C) (hSτ : C.S ≤ C.τ) {s t : TState ι α}
    (hs : s.InvG C) (hnd : s.labels.Nodup) (ht : t.InvG C) (hndt : t.labels.Nodup)
    (hBs : s.Bounded C) (hBt : t.Bounded C) {D : ι → Prop} {Z : List α} (h : PSim C s t D Z)
    {ρ : List ι} (hρ : ρ.Nodup) (hρD : ∀ a ∈ ρ, D a) {a₀ : ι} (ha₀ρ : a₀ ∈ ρ)
    (hbefρ : ∀ b ∈ ρ, b ≠ a₀ → Before b a₀ s.labels) {i : ι} (hi : D i)
    (hia : Before i a₀ s.labels) {z : List α} {B : ℕ} (hz : s.Side C ρ i z B) :
    t.Side C ρ i z B := by
  have hia' : i ≠ a₀ := before_ne _ hnd hia
  have hbb : ∀ {P x k y S b x' k' y' S' b' : List α} {s' t' : TState ι α},
      s'.Occ C i P x k y S b → t'.Occ C i P x' k' y' S' b' → x ++ k ++ y = x' ++ k' ++ y' →
      b'.length = b.length := by
    intro P x k y S b x' k' y' S' b' s' t' ho ho' hu
    obtain ⟨-, hbr, hfb, hkb⟩ := occAux_data _ _ _ ho
    obtain ⟨-, hbr', hfb', -⟩ := occAux_data _ _ _ ho'
    exact K.ax.root_length_eq hbr hbr' hfb (by rw [hu]; exact hfb')
      (by simp only [List.length_append]; omega)
  have his : i ∈ s.labels := (h.mem i hi).1
  obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀, ho₀⟩ := TState.occ_exists hs his
  by_cases hiρ : i ∈ ρ
  · rw [TState.side_of_mem hiρ] at hz
    obtain ⟨P, x, k, y, S, b, P', S', ho, hH, hB⟩ := hz
    have hγ := hρ.erase i
    have hiγ : i ∉ ρ.erase i := not_mem_erase_self hρ i
    have ha₀γ : a₀ ∈ ρ.erase i := (List.mem_erase_of_ne (Ne.symm hia')).mpr ha₀ρ
    obtain ⟨W₀, F, e, Z₁, Z₂, he, hF, hFl, hsw, htw, h', hbd⟩ :=
      run_last K hSτ hs hnd ht hndt hBs h hγ (fun a ha => hρD a (List.mem_of_mem_erase ha))
        ha₀γ (fun b hb hb' => hbefρ b (List.mem_of_mem_erase hb) hb')
    obtain ⟨-, x', k', y', S₂, b', ho', hu⟩ := h'.occ i ⟨hi, hiγ, hia⟩ P x k y S b ho
    have hend := hbd i hi hiγ hia P x k y S b ho
    obtain ⟨z', B', hz'⟩ := TState.side_exists K.ax K.S1 K.Sle K.τS ht hndt hBt (h.mem i hi).2 hρ
    rw [TState.side_of_mem hiρ] at hz'
    obtain ⟨Q, x₂, k₂, y₂, S₃, b₂, Q', T', ho₂, hH₂, hB₂⟩ := hz'
    obtain ⟨eQ, ex, ek, ey, eS, eb⟩ := TState.occ_unique K.ax ho' ho₂
    subst eQ ex ek ey eS
    have hμ := mu_run K.ax K.S1 K.Sle K.τS hs hnd hBs ho₀ hγ hiγ ho
    have hzz := hat_transfer_last K hSτ (TState.invG_run K.ax K.S1 K.Sle K.τS _ s hs) he hF hFl
      hsw htw ho ho' hu hend hμ hH hH₂
    subst hzz
    rw [TState.side_of_mem hiρ]
    exact ⟨P, x', k', y', S₂, b', Q', T', ho', hH₂, by rw [hB, hbb ho ho' hu]⟩
  · rw [TState.side_of_not_mem hiρ] at hz
    obtain ⟨P, x, k, y, S, b, ho, rfl, hB⟩ := hz
    obtain ⟨W₀, F, e, Z₁, Z₂, -, -, -, -, -, h', -⟩ :=
      run_last K hSτ hs hnd ht hndt hBs h hρ hρD ha₀ρ hbefρ
    obtain ⟨-, x', k', y', S₂, b', ho', hu⟩ := h'.occ i ⟨hi, hiρ, hia⟩ P x k y S b ho
    rw [TState.side_of_not_mem hiρ]
    exact ⟨P, x', k', y', S₂, b', ho', hu, by rw [hB, hbb ho ho' hu]⟩

theorem side_transfer_unturned (K : TC.Std C) {s t : TState ι α} (hs : s.InvG C)
    (hnd : s.labels.Nodup) (ht : t.InvG C) (hndt : t.labels.Nodup) {D : ι → Prop}
    {Z : List α} (h : PSim C s t D Z) {ρ : List ι} (hρ : ρ.Nodup) (hρD : ∀ a ∈ ρ, D a)
    (hlater : ∀ a ∈ ρ, ∃ j, D j ∧ j ∉ ρ ∧ Before a j s.labels) {i : ι} (hi : D i)
    (hiρ : i ∉ ρ) {z : List α} {B : ℕ} (hz : s.Side C ρ i z B) : t.Side C ρ i z B := by
  rw [TState.side_of_not_mem hiρ] at hz
  obtain ⟨P, x, k, y, S, b, ho, rfl, hB⟩ := hz
  obtain ⟨Z', h'⟩ := psim_run K ρ hs hnd ht hndt h hρ hρD hlater
  obtain ⟨-, x', k', y', S₂, b', ho', hu⟩ := h'.occ i ⟨hi, hiρ⟩ P x k y S b ho
  obtain ⟨-, hbr, hfb, hkb⟩ := occAux_data _ _ _ ho
  obtain ⟨-, hbr', hfb', -⟩ := occAux_data _ _ _ ho'
  have hbb : b'.length = b.length := K.ax.root_length_eq hbr hbr' hfb (by rw [hu]; exact hfb')
    (by simp only [List.length_append]; omega)
  rw [TState.side_of_not_mem hiρ]
  exact ⟨P, x', k', y', S₂, b', ho', hu, by rw [hB, hbb]⟩

theorem run_keep_right (K : TC.Std C) {m : ι} :
    ∀ (γ : List ι) (s : TState ι α), s.InvG C → s.labels.Nodup → γ.Nodup → m ∉ γ →
      (∀ ℓ ∈ γ, Before ℓ m s.labels) →
      ∀ {P x k y S b P' x' k' y' S' b' : List α}, s.Occ C m P x k y S b →
        (s.run C γ).Occ C m P' x' k' y' S' b' → k' = k ∧ y' ++ S' = y ++ S := by
  intro γ
  induction γ with
  | nil =>
    intro s _ _ _ _ _ P x k y S b P' x' k' y' S' b' ho ho'
    obtain ⟨-, -, e3, e4, e5, -⟩ := TState.occ_unique K.ax ho ho'
    exact ⟨e3.symm, by rw [e4, e5]⟩
  | cons ℓ γ ih =>
    intro s hs hnd hγ hmγ hbef P x k y S b P' x' k' y' S' b' ho ho'
    obtain ⟨hℓγ, hγ'⟩ := List.nodup_cons.mp hγ
    have hℓm : Before ℓ m s.labels := hbef ℓ (by simp)
    have hℓm' : ℓ ≠ m := before_ne _ hnd hℓm
    have hs₁ := TState.invG_step K.ax K.S1 K.Sle K.τS ℓ s hs
    have hnd₁ := TC.labels_nodup_step C hnd ℓ
    have hm₁ : m ∈ (s.step C ℓ).labels :=
      TState.mem_labels_step C (before_mem _ hℓm).2 (Ne.symm hℓm')
    obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, ho₁⟩ := TState.occ_exists hs₁ hm₁
    obtain ⟨e1, e2⟩ := occAux_step_after s.tail [] s.head hnd hℓm ho ho₁
    have hbef₁ : ∀ ℓ' ∈ γ, Before ℓ' m (s.step C ℓ).labels := by
      intro ℓ' hℓ'
      rw [TState.labels_step]
      have hne : ℓ ≠ ℓ' := fun e => hℓγ (by rw [e]; exact hℓ')
      exact (TC.before_erase hne hℓm' s.labels).mpr
        (hbef ℓ' (List.mem_cons_of_mem _ hℓ'))
    obtain ⟨e3, e4⟩ := ih (s.step C ℓ) hs₁ hnd₁ hγ' (fun h => hmγ (List.mem_cons_of_mem _ h))
      hbef₁ ho₁ ho'
    exact ⟨e3.trans e1, e4.trans e2⟩

theorem hat_transfer_iso (K : TC.Std C) (hSτ : C.S ≤ C.τ) {s t : TState ι α} (hs : s.InvG C)
    (hnd : s.labels.Nodup) (ht : t.InvG C) (hndt : t.labels.Nodup) (hBs : s.Bounded C)
    {D : ι → Prop} {Z : List α} (h : PSim C s t D Z) {γ : List ι} (hγ : γ.Nodup)
    (hγD : ∀ a ∈ γ, D a) {m : ι} (hm : D m) (hmγ : m ∉ γ)
    (hbefγ : ∀ ℓ ∈ γ, Before ℓ m s.labels)
    {P₀ x₀ k₀ y₀ S₀ b₀ x₀' k₀' y₀' S₀' b₀' : List α} (ho₀ : s.Occ C m P₀ x₀ k₀ y₀ S₀ b₀)
    (ho₀' : t.Occ C m P₀ x₀' k₀' y₀' S₀' b₀')
    {N M₀ d Z₁ Z₂ : List α} (hd : d ∈ C.Root) (hsep : C.Sep N)
    (hS₀ : S₀ = (N ++ M₀) ++ (List.replicate C.τ d).flatten ++ Z₁)
    (hS₀' : S₀' = (N ++ M₀) ++ (List.replicate C.τ d).flatten ++ Z₂)
    {P x k y S b x' k' y' S' b' : List α} (ho : (s.run C γ).Occ C m P x k y S b)
    (ho' : (t.run C γ).Occ C m P x' k' y' S' b') (hu : x ++ k ++ y = x' ++ k' ++ y')
    {P₁ w₁ S₁ P₂ w₂ S₂ : List α}
    (H₁ : C.HatOcc P (x ++ k ++ y) S P₁ w₁ S₁) (H₂ : C.HatOcc P (x' ++ k' ++ y') S' P₂ w₂ S₂) :
    w₂ = w₁ := by
  have hms : m ∈ s.labels := (h.mem m hm).1
  have hmt : m ∈ t.labels := (h.mem m hm).2
  have hnosucc : ∀ ℓ ∈ γ, succOf m s.labels ≠ some ℓ := fun ℓ hℓ e =>
    before_asymm _ hnd (before_of_succOf _ e) (hbefγ ℓ hℓ)
  obtain ⟨ek, eyS⟩ := run_keep_right K γ s hs hnd hγ hmγ hbefγ ho₀ ho
  obtain ⟨Pr, xr, yr, Sr, br, hor, -, -, -, -, hyr⟩ :=
    TState.occ_run K.ax K.S1 K.Sle K.τS hγ hmγ s hs ho₀
  obtain ⟨-, -, -, hyy, -, -⟩ := TState.occ_unique K.ax ho hor
  have hyl : y.length = y₀.length := by rw [hyy]; exact hyr hnosucc
  obtain ⟨-, hSS⟩ := List.append_inj eyS hyl
  have hbefγt : ∀ ℓ ∈ γ, Before ℓ m t.labels := by
    intro ℓ hℓ
    obtain ⟨Pℓ, xℓ, kℓ, yℓ, Sℓ, bℓ, hoℓ⟩ := TState.occ_exists hs (h.mem ℓ (hγD ℓ hℓ)).1
    obtain ⟨-, xℓ', kℓ', yℓ', Sℓ', bℓ', hoℓ', -⟩ := h.occ ℓ (hγD ℓ hℓ) Pℓ xℓ kℓ yℓ Sℓ bℓ hoℓ
    have hne : ℓ ≠ m := fun e => hmγ (e ▸ hℓ)
    exact TC.before_transfer K hs hnd ht hndt (hbefγ ℓ hℓ) (h.mem ℓ (hγD ℓ hℓ)).2 hmt hne hoℓ
      ho₀ hoℓ' ho₀'
  have hnosucct : ∀ ℓ ∈ γ, succOf m t.labels ≠ some ℓ := fun ℓ hℓ e =>
    before_asymm _ hndt (before_of_succOf _ e) (hbefγt ℓ hℓ)
  obtain ⟨ek', eyS'⟩ := run_keep_right K γ t ht hndt hγ hmγ hbefγt ho₀' ho'
  obtain ⟨Pr', xr', yr', Sr', br', hor', -, -, -, -, hyr'⟩ :=
    TState.occ_run K.ax K.S1 K.Sle K.τS hγ hmγ t ht ho₀'
  obtain ⟨-, -, -, hyy', -, -⟩ := TState.occ_unique K.ax ho' hor'
  have hyl' : y'.length = y₀'.length := by rw [hyy']; exact hyr' hnosucct
  obtain ⟨-, hSS'⟩ := List.append_inj eyS' hyl'
  obtain ⟨hM, hcr, hfc, hkc⟩ := occAux_data _ _ _ ho
  have hA : P ++ (x ++ k ++ y) ++ S ∈ C.Can := by
    rw [← TState.occ_word ho]
    exact (TState.invG_run K.ax K.S1 K.Sle K.τS γ s hs).1
  have h1 : (C.τ + 1) * b.length ≤ (x ++ k ++ y).length := by
    simp only [List.length_append]
    omega
  have hμ := mu_run K.ax K.S1 K.Sle K.τS hs hnd hBs ho₀ hγ hmγ ho
  rw [hSS, hS₀] at hA hM H₁
  rw [hSS', hS₀', ← hu] at H₂
  exact hat_local_right_tau K.ax hSτ hd hsep hA hM hcr hfc h1 hμ H₁ H₂

end SimLast

section LocEndSec

open L510

variable {ι α : Type*} [DecidableEq ι] {Y₁ Y₂ : SideSys ι α} {W T₁ T₂ : List ι} {a : ι}

structure LocEnd (Y₁ Y₂ : SideSys ι α) (W T₁ T₂ : List ι) (a : ι) : Prop where
  ax₁ : Y₁.Ax
  ax₂ : Y₂.Ax
  e₁ : Y₁.labels = W ++ T₁
  e₂ : Y₂.labels = W ++ T₂
  side : SideEqOn Y₁ Y₂ (· ∈ W)
  ha : a ∈ W
  last : succOf a W = none
  iso₁ : ∀ c, succOf a Y₁.labels = some c → ¬ Y₁.EssNonIso a c
  iso₂ : ∀ c, succOf a Y₂.labels = some c → ¬ Y₂.EssNonIso a c

theorem LocEnd.symm (h : LocEnd Y₁ Y₂ W T₁ T₂ a) : LocEnd Y₂ Y₁ W T₂ T₁ a :=
  ⟨h.ax₂, h.ax₁, h.e₂, h.e₁, h.side.symm, h.ha, h.last, h.iso₂, h.iso₁⟩

theorem LocEnd.nd₁ (h : LocEnd Y₁ Y₂ W T₁ T₂ a) : (W ++ T₁).Nodup := by
  rw [← h.e₁]; exact h.ax₁.nodup

theorem LocEnd.nd₂ (h : LocEnd Y₁ Y₂ W T₁ T₂ a) : (W ++ T₂).Nodup := by
  rw [← h.e₂]; exact h.ax₂.nodup

theorem LocEnd.succ_notW₁ (h : LocEnd Y₁ Y₂ W T₁ T₂ a) {c : ι}
    (hc : succOf a Y₁.labels = some c) : c ∉ W := by
  intro hcW
  rw [h.e₁] at hc
  have := (succOf_append_iff W T₁ h.nd₁ hcW).mp hc
  rw [h.last] at this
  exact absurd this (by simp)

theorem LocEnd.succ_not_adm₁ (h : LocEnd Y₁ Y₂ W T₁ T₂ a) {lam m : ℕ → ℕ} {γ : List ι}
    (hA : Y₁.Adm lam m a γ) {c : ι} (hc : succOf a Y₁.labels = some c) : c ∉ γ := by
  intro hm
  exact h.iso₁ c hc ((hA.2.2.2.1 c hc).1 hm).1

theorem LocEnd.pred (h : LocEnd Y₁ Y₂ W T₁ T₂ a) {p : ι} (hp : succOf a Y₂.rev.labels = some p) :
    succOf a Y₁.rev.labels = some p ∧ p ∈ W := by
  have h1 : succOf p Y₂.labels = some a := (succOf_reverse h.ax₂.nodup).mp hp
  rw [h.e₂] at h1
  have h2 := (succOf_append_iff W T₂ h.nd₂ h.ha).mp h1
  refine ⟨(succOf_reverse h.ax₁.nodup).mpr ?_, succOf_mem_self _ h2⟩
  rw [h.e₁]
  exact (succOf_append_iff W T₁ h.nd₁ h.ha).mpr h2

theorem LocEnd.hasSeqLeft (h : LocEnd Y₁ Y₂ W T₁ T₂ a) {lam m : ℕ → ℕ} {kind : Bool} {p : ι}
    {f : Bool} (H : Y₁.rev.HasSeq lam m kind a p f) : Y₂.rev.HasSeq lam m kind a p f := by
  have e₁ : Y₁.rev.labels = T₁.reverse ++ W.reverse := by
    show Y₁.labels.reverse = _; rw [h.e₁, List.reverse_append]
  have e₂ : Y₂.rev.labels = T₂.reverse ++ W.reverse := by
    show Y₂.labels.reverse = _; rw [h.e₂, List.reverse_append]
  exact hasSeq_suffix e₁ e₂ (List.nodup_reverse.mpr h.ax₁.nodup)
    (List.nodup_reverse.mpr h.ax₂.nodup)
    (h.side.rev.mono (fun c hc => List.mem_reverse.mp hc)) (List.mem_reverse.mpr h.ha) H

theorem LocEnd.adm (h : LocEnd Y₁ Y₂ W T₁ T₂ a) {lam m : ℕ → ℕ} {γ : List ι}
    (hA : Y₁.Adm lam m a γ) : Y₂.Adm lam m a (γ.filter (fun c => decide (c ∈ W))) := by
  obtain ⟨n1, l1, a1, -, lf1⟩ := hA
  have hmem : ∀ c, c ∈ γ.filter (fun c => decide (c ∈ W)) ↔ c ∈ γ ∧ c ∈ W := by
    intro c; simp [List.mem_filter]
  refine ⟨n1.filter _, fun c hc => ?_, fun hc => a1 ((hmem a).mp hc).1, ?_, ?_⟩
  · rw [h.e₂]; exact List.mem_append_left _ ((hmem c).mp hc).2
  · intro q' hq'
    have hqW : q' ∉ W := h.symm.succ_notW₁ hq'
    refine ⟨fun hm => absurd ((hmem q').mp hm).2 hqW, fun _ hE => absurd hE (h.iso₂ q' hq')⟩
  · intro p hp
    obtain ⟨hp1, hpW⟩ := h.pred hp
    obtain ⟨l1a, l1b⟩ := lf1 p hp1
    refine ⟨fun hm => ?_, fun hm hE => ?_⟩
    · obtain ⟨e1, e2⟩ := l1a ((hmem p).mp hm).1
      exact ⟨h.side.rev.ess h.ha hpW e1, h.hasSeqLeft e2⟩
    · have hn : p ∉ γ := fun hγ => hm ((hmem p).mpr ⟨hγ, hpW⟩)
      exact h.hasSeqLeft (l1b hn (h.side.symm.rev.ess h.ha hpW hE))

theorem LocEnd.side_filter (h : LocEnd Y₁ Y₂ W T₁ T₂ a) {δ : List ι} (nδ : δ.Nodup)
    (lδ : ∀ c ∈ δ, c ∈ Y₁.labels) (hδ : ∀ c, succOf a Y₁.labels = some c → c ∉ δ)
    {z : List α} {B : ℕ} (hz : Y₁.Side δ a z B) :
    ∃ z' B', Y₂.Side (δ.filter (fun c => decide (c ∈ W))) a z' B' ∧ z'.length = z.length := by
  have hmem : ∀ c, c ∈ δ.filter (fun c => decide (c ∈ W)) ↔ c ∈ δ ∧ c ∈ W := by
    intro c; simp [List.mem_filter]
  have haL : a ∈ Y₁.labels := by rw [h.e₁]; exact List.mem_append_left _ h.ha
  have nδ₀ := nδ.filter (fun c => decide (c ∈ W))
  have lδ₀ : ∀ c ∈ δ.filter (fun c => decide (c ∈ W)), c ∈ Y₁.labels :=
    fun c hc => lδ c ((hmem c).mp hc).1
  obtain ⟨z₀, B₀, hz₀⟩ := h.ax₁.exists_side haL nδ₀
  have hpre : ∀ c, succOf c Y₁.labels = some a → c ∈ W := fun c hc =>
    succOf_append_mem h.nd₁ h.ha (by rw [← h.e₁]; exact hc)
  obtain ⟨-, hl⟩ := h.ax₁.congr haL nδ nδ₀ lδ lδ₀
    ⟨fun hm => (hmem a).mpr ⟨hm, h.ha⟩, fun hm => ((hmem a).mp hm).1⟩
    ⟨fun ⟨c, hc, hs⟩ => ⟨c, (hmem c).mpr ⟨hc, hpre c hs⟩, hs⟩,
      fun ⟨c, hc, hs⟩ => ⟨c, ((hmem c).mp hc).1, hs⟩⟩
    ⟨fun ⟨c, hc, hs⟩ => absurd hc (hδ c hs),
      fun ⟨c, hc, hs⟩ => absurd ((hmem c).mp hc).1 (hδ c hs)⟩ hz hz₀
  refine ⟨z₀, B₀, (h.side _ nδ₀ (fun c hc => ((hmem c).mp hc).2) a h.ha z₀ B₀).mp hz₀, hl.symm⟩

theorem LocEnd.lenU (h : LocEnd Y₁ Y₂ W T₁ T₂ a) {lam m : ℕ → ℕ} {N : ℕ}
    (H : Y₁.LenU lam m a N) : Y₂.LenU lam m a N := by
  obtain ⟨γ, z, B, hA, hz, hl⟩ := H
  obtain ⟨z', B', hz', hl'⟩ := h.side_filter hA.1 hA.2.1
    (fun c hc => h.succ_not_adm₁ hA hc) hz
  exact ⟨_, z', B', h.adm hA, hz', by rw [hl', hl]⟩

theorem LocEnd.lenV (h : LocEnd Y₁ Y₂ W T₁ T₂ a) {lam m : ℕ → ℕ} {N : ℕ}
    (H : Y₁.LenV lam m a N) : Y₂.LenV lam m a N := by
  obtain ⟨γ, z, B, hA, hz, hl⟩ := H
  have haL : a ∈ Y₁.labels := by rw [h.e₁]; exact List.mem_append_left _ h.ha
  have hδ : ∀ c ∈ a :: γ, c ∈ Y₁.labels := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact haL
    · exact hA.2.1 c hc
  have hns : ∀ c, succOf a Y₁.labels = some c → c ∉ a :: γ := by
    intro c hc hm
    rcases List.mem_cons.mp hm with e | hm
    · exact succOf_ne _ h.ax₁.nodup hc e.symm
    · exact h.succ_not_adm₁ hA hc hm
  obtain ⟨z', B', hz', hl'⟩ := h.side_filter (List.nodup_cons.mpr ⟨hA.2.2.1, hA.1⟩) hδ hns hz
  rw [List.filter_cons_of_pos (by simpa using h.ha)] at hz'
  exact ⟨_, z', B', h.adm hA, hz', by rw [hl', hl]⟩

theorem LocEnd.lenU_eq (h : LocEnd Y₁ Y₂ W T₁ T₂ a) {lam m : ℕ → ℕ} :
    Y₁.LenU lam m a = Y₂.LenU lam m a := by
  funext N
  exact propext ⟨h.lenU, h.symm.lenU⟩

theorem LocEnd.lenV_eq (h : LocEnd Y₁ Y₂ W T₁ T₂ a) {lam m : ℕ → ℕ} :
    Y₁.LenV lam m a = Y₂.LenV lam m a := by
  funext N
  exact propext ⟨h.lenV, h.symm.lenV⟩

theorem LocEnd.winsV (h : LocEnd Y₁ Y₂ W T₁ T₂ a) {lam m : ℕ → ℕ} (t : Prop) :
    Y₁.WinsV lam m t a ↔ Y₂.WinsV lam m t a := by
  unfold SideSys.WinsV SideSys.MinU SideSys.MinV
  rw [h.lenU_eq, h.lenV_eq]

theorem LocEnd.resetL (h : LocEnd Y₁ Y₂ W T₁ T₂ a) {γ γ' : List ι} (H : Y₁.ResetL a γ γ') :
    Y₂.ResetL a (γ.filter (fun c => decide (c ∈ W))) (γ'.filter (fun c => decide (c ∈ W))) := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  refine ⟨h1.filter _, fun c hc => ?_, fun c hc hm => ?_, fun c hc => ?_⟩
  · rw [h.e₂]; exact List.mem_append_left _ (mem_filterW.mp hc).2
  · have hcW' : succOf c W = some a :=
      (succOf_append_iff W T₂ h.nd₂ h.ha).mp (by rw [← h.e₂]; exact hc)
    have hc1 : succOf c Y₁.labels = some a := by
      rw [h.e₁]; exact (succOf_append_iff W T₁ h.nd₁ h.ha).mpr hcW'
    exact h3 c hc1 (mem_filterW.mp hm).1
  · rw [mem_filterW, mem_filterW]
    by_cases hcW : c ∈ W
    · have hc1 : succOf c Y₁.labels ≠ some a := by
        intro e
        apply hc
        rw [h.e₂]
        rw [h.e₁] at e
        exact (succOf_append_iff W T₂ h.nd₂ h.ha).mpr ((succOf_append_iff W T₁ h.nd₁ h.ha).mp e)
      rw [h4 c hc1]
    · simp [hcW]

theorem succ_not_reset {Y : SideSys ι α} (hnd : Y.labels.Nodup) {γ γ' : List ι}
    (H : Y.ResetL a γ γ') {c : ι} (hc : succOf a Y.labels = some c) (hcγ : c ∉ γ) : c ∉ γ' := by
  have hne : succOf c Y.labels ≠ some a := fun e =>
    before_asymm _ hnd (before_of_succOf _ e) (before_of_succOf _ hc)
  rw [H.2.2.2 c hne]
  exact hcγ

theorem LocEnd.markL (h : LocEnd Y₁ Y₂ W T₁ T₂ a) {lam m : ℕ → ℕ} {NU NV LU LV : ℕ}
    (H : Y₁.MarkL lam m a NU NV LU LV) : Y₂.MarkL lam m a NU NV LU LV := by
  obtain ⟨γU, γU', γV, γV', zU, zU', zV, zV', b₁, b₂, b₃, b₄, hA, hs1, hl1, hmU, hr1, hs2, hl2,
    hA', hs3, hl3, hmV, hr2, hs4, hl4⟩ := H
  have hnd₁ : Y₁.labels.Nodup := h.ax₁.nodup
  have hha : a ∈ Y₁.labels := by rw [h.e₁]; exact List.mem_append_left _ h.ha
  have consL : ∀ γ : List ι, (∀ c ∈ γ, c ∈ Y₁.labels) → ∀ c ∈ a :: γ, c ∈ Y₁.labels := by
    intro γ hγ c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hha
    · exact hγ c hc
  have aV' := SideSys.NdAgree.notMem_reset hnd₁ hA'.2.2.1 hr2.2.2.2
  have hfa : ∀ γ : List ι, (a :: γ).filter (fun c => decide (c ∈ W)) =
      a :: γ.filter (fun c => decide (c ∈ W)) :=
    fun γ => List.filter_cons_of_pos (by simpa using h.ha)
  have consS : ∀ γ : List ι, (∀ c, succOf a Y₁.labels = some c → c ∉ γ) →
      ∀ c, succOf a Y₁.labels = some c → c ∉ a :: γ := by
    intro γ hγ c hc hm
    rcases List.mem_cons.mp hm with e | hm
    · exact succOf_ne _ hnd₁ hc e.symm
    · exact hγ c hc hm
  have sU : ∀ c, succOf a Y₁.labels = some c → c ∉ γU := fun c hc => h.succ_not_adm₁ hA hc
  have sV : ∀ c, succOf a Y₁.labels = some c → c ∉ γV := fun c hc => h.succ_not_adm₁ hA' hc
  have sU' : ∀ c, succOf a Y₁.labels = some c → c ∉ γU' :=
    fun c hc => succ_not_reset hnd₁ hr1 hc (sU c hc)
  have sV' : ∀ c, succOf a Y₁.labels = some c → c ∉ γV' :=
    fun c hc => succ_not_reset hnd₁ hr2 hc (sV c hc)
  obtain ⟨yU, c₁, t1, k1⟩ := h.side_filter hA.1 hA.2.1 sU hs1
  obtain ⟨yU', c₂, t2, k2⟩ := h.side_filter hr1.1 hr1.2.1 sU' hs2
  obtain ⟨yV, c₃, t3, k3⟩ := h.side_filter (List.nodup_cons.mpr ⟨hA'.2.2.1, hA'.1⟩)
    (consL _ hA'.2.1) (consS _ sV) hs3
  obtain ⟨yV', c₄, t4, k4⟩ := h.side_filter (List.nodup_cons.mpr ⟨aV', hr2.1⟩)
    (consL _ hr2.2.1) (consS _ sV') hs4
  rw [hfa] at t3 t4
  refine ⟨_, _, _, _, yU, yU', yV, yV', c₁, c₂, c₃, c₄, h.adm hA, t1, by rw [k1, hl1], ?_,
    h.resetL hr1, t2, by rw [k2, hl2], h.adm hA', t3, by rw [k3, hl3], ?_, h.resetL hr2, t4,
    by rw [k4, hl4]⟩
  · unfold SideSys.MinU; rw [← h.lenU_eq]; exact hmU
  · unfold SideSys.MinV; rw [← h.lenV_eq]; exact hmV

end LocEndSec

section TieEnd

open L510

variable {α : Type*} {C : RankCtx α} {θ : ℕ}

theorem tieData_locEnd (hC : C.Axioms) {A B : List α} (HA : C.WordHyp θ A) (HB : C.WordHyp θ B)
    {W T₁ T₂ : List ℕ} {a : ℕ} {lam m : ℕ → ℕ}
    (h : LocEnd ((TState.ofWord C θ A).sys C) ((TState.ofWord C θ B).sys C) W T₁ T₂ a)
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1))
    {P u S S' : List α} (hl : C.LongOcc θ A P u S) (hl' : C.LongOcc θ B P u S')
    (hP : P.length = a) {r : List α} {p : ℤ} {NU NV : ℕ} (hd : C.TieData θ lam m A a r p NU NV) :
    C.TieData θ lam m B a r p NU NV := by
  have haB : a ∈ (TState.ofWord C θ B).labels := by
    rw [← hP]; exact (TState.ofWord_occ_of_long hC HB hl').1
  have hY := HB.sysAx hC
  obtain ⟨r', p', NU', NV', hd'⟩ := C.tieData_exists hC HB hlam haB
  have hmA : ∃ LU LV, ((TState.ofWord C θ A).sys C).MarkL lam m a NU NV LU LV := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, LU, LV, -, -, -, -, -, -, -, -,
      hmark, -⟩ := hd
    exact ⟨LU, LV, hmark⟩
  have hmB' : ∃ LU LV, ((TState.ofWord C θ B).sys C).MarkL lam m a NU' NV' LU LV := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, LU, LV, -, -, -, -, -, -, -, -,
      hmark, -⟩ := hd'
    exact ⟨LU, LV, hmark⟩
  obtain ⟨LU, LV, hmA⟩ := hmA
  obtain ⟨LU', LV', hmB'⟩ := hmB'
  obtain ⟨eU, eV, -, -⟩ := hY.markL_unique haB (h.markL hmA) hmB'
  subst eU eV
  obtain ⟨b, hb, hfb, hθb⟩ := hl.2.2
  have hθ := HA.θ_low
  have hτb : (C.τ + 1) * b.length ≤ u.length :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hθb
  obtain ⟨e1, e2⟩ := RankCtx.TieData.point_left hC HA HB hd hd'
    ⟨P, u, S, u, S', u, [], [], b, hl, hP, hl', hP, by simp, by simp, hb, hfb, hτb⟩
    (fun LU LV LU' LV' m1 m2 => by
      obtain ⟨-, -, e3, e4⟩ := hY.markL_unique haB (h.markL m1) m2
      exact ⟨e3, e4⟩)
  subst e1 e2
  exact hd'

end TieEnd

end Thin

end BurnsideOdd
