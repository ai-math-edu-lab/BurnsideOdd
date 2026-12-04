import BurnsideOdd.Lemma510B
import BurnsideOdd.Section71g

namespace BurnsideOdd

namespace L510

variable {α : Type*} {C : RankCtx α}

def RootNotInv (C : RankCtx α) : Prop :=
  ∀ a ∈ C.Root, ∀ k j, (winv C.inv a).rotate k ≠ a.rotate j

def Reduced (C : RankCtx α) (w : List α) : Prop :=
  ∀ i c, w[i]? = some c → w[i + 1]? ≠ some (C.inv c)

theorem winv_self_nil (hC : C.Axioms) {x : List α} (hr : Reduced C x) (h : winv C.inv x = x) :
    x = [] := by
  by_contra hne
  have hl : 0 < x.length := List.length_pos_iff.mpr hne
  have hget : ∀ i j, i + j + 1 = x.length → x[j]? = (x[i]?).map C.inv := by
    intro i j hij
    have e := congrArg (fun l => l[j]?) h
    simp only [winv, List.getElem?_map, List.getElem?_reverse (show j < x.length by omega)] at e
    rw [show x.length - 1 - j = i by omega] at e
    exact e.symm
  rcases Nat.even_or_odd x.length with ⟨r, hr2⟩ | ⟨r, hr2⟩
  ·
    have h1 := hget (r - 1) r (by omega)
    obtain ⟨c, hc⟩ : ∃ c, x[r - 1]? = some c :=
      ⟨x[r - 1]'(by omega), List.getElem?_eq_getElem _⟩
    rw [hc, Option.map_some] at h1
    exact hr (r - 1) c hc (by rw [show r - 1 + 1 = r by omega, h1])
  ·
    have h1 := hget r r (by omega)
    obtain ⟨c, hc⟩ : ∃ c, x[r]? = some c := ⟨x[r]'(by omega), List.getElem?_eq_getElem _⟩
    rw [hc, Option.map_some, Option.some.injEq] at h1
    exact hC.inv_ne _ h1.symm

theorem reduced_infix {x w : List α} (hr : Reduced C w) (h : x <:+: w) : Reduced C x := by
  obtain ⟨s, t, rfl⟩ := h
  intro i c hi hi1
  apply hr (s.length + i) c
  · rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by
        by_contra hc; rw [List.getElem?_eq_none (by omega)] at hi; simp at hi)]
    exact hi
  · rw [List.append_assoc, List.getElem?_append_right (by omega),
      show s.length + i + 1 - s.length = i + 1 by omega, List.getElem?_append_left (by
        by_contra hc; rw [List.getElem?_eq_none (by omega)] at hi1; simp at hi1)]
    exact hi1

theorem rootNotInv_of_reduced (hC : C.Axioms) (hred : ∀ a ∈ C.Root, Reduced C a) :
    RootNotInv C := by
  intro a ha k j h
  have hrot : ∀ i, a.rotate i ∈ C.Root := fun i => hC.root_rotate a ha i
  have hal := (hC.root_primitive a ha).length_pos
  set b := a.rotate j with hb
  have hbr := hred b (hrot j)
  have hbl : b.length = a.length := List.length_rotate _ _
  have hwb : ∃ k', (winv C.inv b).rotate k' = b := by
    have e1 : winv C.inv b = (winv C.inv a).rotate (a.length - j % a.length) := by
      rw [hb, ← List.rotate_mod a j, List.rotate_eq_drop_append_take (Nat.le_of_lt
        (Nat.mod_lt _ hal)), winv_append]
      rw [List.rotate_eq_drop_append_take (by simp [winv_length])]
      have e2 : winv C.inv a = winv C.inv (a.drop (j % a.length)) ++
          winv C.inv (a.take (j % a.length)) := by
        rw [← winv_append, List.take_append_drop]
      rw [e2, List.drop_left' (by rw [winv_length, List.length_drop]),
        List.take_left' (by rw [winv_length, List.length_drop])]
    refine ⟨(k + a.length * (a.length + 1) - (a.length - j % a.length)) , ?_⟩
    rw [e1, List.rotate_rotate, ← List.rotate_mod, ← h, ← List.rotate_mod (winv C.inv a) k]
    congr 1
    rw [winv_length]
    have hm : j % a.length < a.length := Nat.mod_lt _ hal
    rw [show a.length - j % a.length + (k + a.length * (a.length + 1) - (a.length - j % a.length))
      = k + a.length * (a.length + 1) by
        have : a.length - j % a.length ≤ a.length * (a.length + 1) := by
          have := Nat.le_mul_of_pos_right a.length (show 0 < a.length + 1 by omega); omega
        omega]
    rw [Nat.add_mul_mod_self_left]
  obtain ⟨k', hk'⟩ := hwb
  set i := k' % b.length with hi
  have hil : i < b.length := Nat.mod_lt _ (by omega)
  rw [← List.rotate_mod, winv_length, ← hi, List.rotate_eq_drop_append_take (by rw [winv_length]; omega)] at hk'
  set x := b.take (b.length - i) with hx
  set y := b.drop (b.length - i) with hy
  have hbxy : b = x ++ y := (List.take_append_drop _ _).symm
  have hwxy : winv C.inv b = winv C.inv y ++ winv C.inv x := by rw [hbxy, winv_append]
  have hyl : (winv C.inv y).length = i := by rw [winv_length, hy, List.length_drop]; omega
  rw [hwxy, List.drop_left' hyl, List.take_left' hyl] at hk'
  have hxl : (winv C.inv x).length = x.length := winv_length _ _
  obtain ⟨e1, e2⟩ := List.append_inj (hk'.trans hbxy) hxl
  have hx0 := winv_self_nil hC (reduced_infix hbr ⟨[], y, by rw [List.nil_append, ← hbxy]⟩) e1
  have hy0 := winv_self_nil hC (reduced_infix hbr ⟨x, [], by rw [List.append_nil, ← hbxy]⟩) e2
  have : b = [] := by rw [hbxy, hx0, hy0]; rfl
  rw [this] at hbl
  simp at hbl
  omega

section Fixed

variable {ι : Type*} [DecidableEq ι]

theorem occ_run_keep_left (K : TC.Std C) {a : ι} :
    ∀ (γ : List ι) (s : TState ι α), s.InvG C → s.labels.Nodup → γ.Nodup →
      (∀ c ∈ γ, Before a c s.labels) → ∀ {P x k y S b : List α}, s.Occ C a P x k y S b →
      ∃ y' S' b', (s.run C γ).Occ C a P x k y' S' b' := by
  intro γ
  induction γ with
  | nil => intro s _ _ _ _ P x k y S b h; exact ⟨y, S, b, h⟩
  | cons c γ ih =>
    intro s hs hnd hγ hbef P x k y S b h
    obtain ⟨hcγ, hγ'⟩ := List.nodup_cons.mp hγ
    have hac := hbef c (by simp)
    obtain ⟨y₁, S₁, b₁, h₁, -⟩ := TC.occ_step_keep_left K hs hnd hac h
    exact ih (s.step C c) (TState.invG_step K.ax K.S1 K.Sle K.τS c s hs)
      (TC.labels_nodup_step C hnd c) hγ' (fun c' hc' => by
        rw [TState.labels_step]
        exact (TC.before_erase (before_ne s.labels hnd hac).symm
          (fun e => hcγ (by rw [e]; exact hc')) s.labels).mpr (hbef c' (List.mem_cons_of_mem _ hc'))) h₁

end Fixed

theorem rotate_combine {l l' : List α} {p q s : ℕ} (hl : 0 < l.length)
    (h : l.rotate p = l'.rotate q) : ∃ t, l.rotate s = l'.rotate t := by
  refine ⟨q + (s + l.length * (p + 1) - p), ?_⟩
  have hp : p ≤ l.length * (p + 1) :=
    calc p ≤ 1 * (p + 1) := by omega
      _ ≤ l.length * (p + 1) := Nat.mul_le_mul_right _ hl
  rw [← List.rotate_rotate, ← h, List.rotate_rotate,
    show p + (s + l.length * (p + 1) - p) = s + l.length * (p + 1) by omega,
    ← List.rotate_mod l (s + l.length * (p + 1)), Nat.add_mul_mod_self_left, List.rotate_mod]

theorem side_frac_lt (hC : C.Axioms) {D c : List α} (hD : C.Side D) (hc : c ∈ C.Root)
    (hf : FracPower c D) : D.length < C.S * c.length := by
  by_contra hge
  push Not at hge
  obtain ⟨c', hc', hp⟩ := hC.pow_prefix_of_frac hc hf (N := C.S) hge
  exact hC.side_runs D hD c' hc' hp.isInfix

theorem frac_of_infix {c u w : List α} (hf : FracPower c w) (h : u <:+: w) : FracPower c u := by
  obtain ⟨n, hn⟩ := hf
  exact ⟨n, h.trans hn⟩

theorem side_overlap_lt (hC : C.Axioms) {D G Q T W c : List α} (hD : C.Side D)
    (hc : c ∈ C.Root) (hf : FracPower c T) (hT : C.S * c.length ≤ T.length)
    (h : D ++ G = Q ++ T ++ W) : D.length < Q.length + C.S * c.length := by
  by_contra hge
  push Not at hge
  have hT₀ : FracPower c (T.take (C.S * c.length)) := frac_of_infix hf (List.take_prefix _ _).isInfix
  have hl₀ : (T.take (C.S * c.length)).length = C.S * c.length := by
    rw [List.length_take]; omega
  obtain ⟨c', hc', hp⟩ := hC.pow_prefix_of_frac hc hT₀ (N := C.S) (by rw [hl₀])
  apply hC.side_runs D hD c' hc'
  have p1 : Q ++ T.take (C.S * c.length) <+: D ++ G := by
    rw [h]
    exact ⟨T.drop (C.S * c.length) ++ W, by
      rw [← List.append_assoc, List.append_assoc Q, List.take_append_drop]⟩
  have p2 : D <+: D ++ G := List.prefix_append _ _
  have p3 := List.prefix_of_prefix_length_le p1 p2
    (by simp only [List.length_append]; rw [hl₀]; omega)
  exact (hp.isInfix.trans ⟨Q, [], by simp⟩).trans p3.isInfix

theorem noTurnOfFixed (hC : C.Axioms) (hroot : RootNotInv C) {θ : ℕ} {lam m : ℕ → ℕ}
    {tieW : List α → ℕ → Bool} : S71c.NoTurnOfFixed C θ lam m tieW := by
  intro A H hfix
  set tie := tieW A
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
  by_contra hne
  classical
  have hex : ∃ a, a ∈ σ := List.exists_mem_of_ne_nil σ hne
  set a := Nat.find hex with hadef
  have ha : a ∈ σ := Nat.find_spec hex
  have hamin : ∀ c ∈ σ, a ≤ c := fun c hc => Nat.find_min' hex hc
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
  obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀, ho₀⟩ := TState.occ_exists hs hal
  obtain ⟨y₁, S₁, b₁, ho₁⟩ := occ_run_keep_left K γ s hs hnd hγn hγbef ho₀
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
  have hA2 : A = L' ++ D₃ ++ v'' ++ E₃ ++ R' := by rw [← hfix, hcan, T.hres]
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
    exact side_frac_lt hC ⟨D₁, D₂, D₃, T.triD, Or.inr (Or.inl rfl)⟩ hwa'
      (frac_of_infix hfv' ⟨[], v'' ++ E₁, by rw [hvv]; simp [List.append_assoc]⟩)
  have hE₁ : E₁.length < C.S * b₀.length := by
    rw [← hwa'l]
    exact side_frac_lt hC ⟨E₁, E₂, E₃, T.triE, Or.inl rfl⟩ hwa'
      (frac_of_infix hfv' ⟨D₂ ++ v'', [], by rw [hvv]; simp [List.append_assoc]⟩)
  have hvl' := congrArg List.length hvv
  simp only [List.length_append] at hvl' hvl hlen' hBound
  have e5 : (4 * C.S + 3 * C.τ + 3) * b₀.length =
      4 * (C.S * b₀.length) + 3 * (C.τ * b₀.length) + 3 * b₀.length := by ring
  have e1 : C.S * b₀.length + (C.τ + 1) * b₀.length =
      C.S * b₀.length + C.τ * b₀.length + b₀.length := by ring
  have e2 : (2 * C.S + 3 * C.τ + 3) * b₀.length ≤ θ * b₀.length := Nat.mul_le_mul_right _ hθ
  have e3 : (2 * C.S + 3 * C.τ + 3) * b₀.length =
      2 * (C.S * b₀.length) + 3 * (C.τ * b₀.length) + 3 * b₀.length := by ring
  rw [e5] at hBound
  rw [e1] at hlen'
  rw [e3] at e2
  have hv''l : C.S * b₀.length + 2 * (C.τ * b₀.length) + 2 * b₀.length < v''.length := by
    omega
  have hAeq : D₃ ++ (v'' ++ E₃ ++ R') = D₁ ++ ((x ++ k ++ y₀) ++ S₀) := by
    have : L' ++ (D₃ ++ (v'' ++ E₃ ++ R')) = L' ++ (D₁ ++ ((x ++ k ++ y₀) ++ S₀)) := by
      rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
        ← List.append_assoc, ← hPL, ← hA1, hA2]
    exact List.append_cancel_left this
  have hD₃D₁ : D₃.length < D₁.length + C.S * b₀.length :=
    side_overlap_lt hC ⟨D₁, D₂, D₃, T.triD, Or.inr (Or.inr rfl)⟩ hb₀ hfb₀
      (by simp only [List.length_append]; omega) (G := v'' ++ E₃ ++ R') (W := S₀)
      (by rw [hAeq]; simp only [List.append_assoc])
  have hfv'' : FracPower (winv C.inv a') v'' :=
    frac_of_infix hfv' ⟨D₂, E₁, by rw [hvv]⟩
  have hD₁D₃ : D₁.length < D₃.length + C.S * b₀.length := by
    rw [← hwa'l]
    exact side_overlap_lt hC ⟨D₁, D₂, D₃, T.triD, Or.inl rfl⟩ hwa' hfv''
      (by rw [hwa'l]; omega) (G := (x ++ k ++ y₀) ++ S₀) (W := E₃ ++ R')
      (by rw [← hAeq]; simp only [List.append_assoc])
  have hA2' : A = P' ++ (x₁ ++ v'' ++ w₁) ++ S' := by
    rw [hA2]
    have : L' ++ D₃ ++ v'' ++ E₃ ++ R' = (L' ++ D₃) ++ v'' ++ (E₃ ++ R') := by
      simp only [List.append_assoc]
    rw [this, hLx, hRw]
    simp only [List.append_assoc]
  rw [hw] at hMw
  obtain ⟨cw, hcw, hfcw⟩ := hMw.1
  have hLxl := congrArg List.length hLx
  have hPLl := congrArg List.length hPL
  simp only [List.length_append] at hLxl hPLl
  have hmin1 : (C.τ + 1) * min b₀.length cw.length ≤ (C.τ + 1) * b₀.length :=
    Nat.mul_le_mul_left _ (min_le_left _ _)
  have hmin2 : (C.τ + 1) * min cw.length b₀.length ≤ (C.τ + 1) * b₀.length :=
    Nat.mul_le_mul_left _ (min_le_right _ _)
  have eτ : (C.τ + 1) * b₀.length = C.τ * b₀.length + b₀.length := by ring
  have hPP : P.length = P'.length := by
    rcases Nat.lt_trichotomy P.length P'.length with hlt | heq | hgt
    · have := hC.occ_overlap (hA1.symm.trans hA2') hM₀ hb₀ hfb₀ hMw hcw hfcw hlt
      simp only [List.length_append] at this
      omega
    · exact heq
    · have := hC.occ_overlap (hA2'.symm.trans hA1) hMw hcw hfcw hM₀ hb₀ hfb₀ hgt
      simp only [List.length_append] at this
      omega
  obtain ⟨-, hu₀w, -⟩ := RankCtx.maxOcc_eq_of_start hA1 hA2' hM₀ hMw hPP
  obtain ⟨K₀, s₁, t₁, hst⟩ := hfb₀
  have hvapp := hv'.append_winv
  obtain ⟨wv, hwv, -⟩ := hv'
  have hX1 : D₂ ++ v'' <+: (List.replicate C.n (winv C.inv a')).flatten :=
    ⟨E₁ ++ winv C.inv (x ++ k ++ y), by
      rw [← hvapp, hvv]; simp only [List.append_assoc]⟩
  have hY1 : (s₁ ++ x₁) ++ v'' <+: (List.replicate K₀ b₀).flatten :=
    ⟨w₁ ++ t₁, by rw [← hst, hu₀w]; simp only [List.append_assoc]⟩
  have r1 := hC.rotate_eq_of_common hwa' hb₀ hX1 hY1 (by rw [hwa'l]; omega)
  have hX2 : x ++ k <+: (List.replicate C.n a').flatten :=
    ⟨y ++ wv, by rw [← hwv]; simp only [List.append_assoc]⟩
  have hY2 : (s₁ ++ x) ++ k <+: (List.replicate K₀ b₀).flatten :=
    ⟨y₀ ++ t₁, by rw [← hst]; simp only [List.append_assoc]⟩
  have r2 := hC.rotate_eq_of_common ha' hb₀ hX2 hY2 (by rw [ha'l, ← hbl]; exact hkb)
  obtain ⟨t, ht⟩ := rotate_combine (s := (s₁ ++ x₁).length) hbl0 r2
  exact hroot a' ha' D₂.length t (r1.symm.trans ht)

end L510

end BurnsideOdd
