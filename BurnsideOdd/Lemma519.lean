import BurnsideOdd.TurnCorr
import BurnsideOdd.Section47a

namespace BurnsideOdd

namespace L519

variable {α ι : Type*}

def seg (W : List α) (i l : ℕ) : List α := (W.drop i).take l

theorem seg_length {W : List α} {i l : ℕ} (_h : i + l ≤ W.length) : (seg W i l).length = l := by
  simp only [seg, List.length_take, List.length_drop]
  omega

theorem seg_eq {W X w Y : List α} (h : W = X ++ w ++ Y) : seg W X.length w.length = w := by
  subst h
  simp [seg, List.append_assoc]

theorem take_add_seg (W : List α) (i l : ℕ) : W.take i ++ seg W i l = W.take (i + l) := by
  unfold seg
  rw [List.take_add]

theorem seg_add (W : List α) (i l m : ℕ) : seg W i (l + m) = seg W i l ++ seg W (i + l) m := by
  unfold seg
  rw [List.take_add, List.drop_drop]

theorem seg_drop {W : List α} {i l : ℕ} (_h : i + l ≤ W.length) :
    seg W i l ++ W.drop (i + l) = W.drop i := by
  unfold seg
  have e : W.drop (i + l) = (W.drop i).drop l := by rw [List.drop_drop]
  rw [e, List.take_append_drop]

theorem seg_split {W : List α} {i l : ℕ} (h : i + l ≤ W.length) :
    W = W.take i ++ seg W i l ++ W.drop (i + l) := by
  rw [List.append_assoc, seg_drop h, List.take_append_drop]

theorem seg_infix (W : List α) (i l : ℕ) : seg W i l <:+: W :=
  ((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix

theorem seg_seg (W : List α) (i l j m : ℕ) (h : j + m ≤ l) :
    seg (seg W i l) j m = seg W (i + j) m := by
  unfold seg
  rw [List.drop_take, List.take_take, List.drop_drop]
  congr 1
  · omega

theorem seg_sub_infix (W : List α) {i l j m : ℕ} (h1 : i ≤ j) (h2 : j + m ≤ i + l) :
    seg W j m <:+: seg W i l := by
  have e := seg_seg W i l (j - i) m (by omega)
  rw [show i + (j - i) = j by omega] at e
  rw [← e]
  exact seg_infix _ _ _

theorem seg_append_left {X Y : List α} {i l : ℕ} (h : i + l ≤ X.length) :
    seg (X ++ Y) i l = seg X i l := by
  unfold seg
  rw [List.drop_append_of_le_length (by omega)]
  rw [List.take_append_of_le_length (by simp only [List.length_drop]; omega)]

theorem seg_append_right {X Y : List α} {i l : ℕ} (h : X.length ≤ i) :
    seg (X ++ Y) i l = seg Y (i - X.length) l := by
  obtain ⟨d, rfl⟩ : ∃ d, i = X.length + d := ⟨i - X.length, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have hX : (X.drop (X.length + d)) = [] := List.drop_eq_nil_of_le (by omega)
  simp [seg, List.drop_append, hX]

theorem seg_common_prefix {W W' : List α} {L i l : ℕ} (h : W.take L = W'.take L)
    (hW : L ≤ W.length) (hW' : L ≤ W'.length) (hil : i + l ≤ L) : seg W i l = seg W' i l := by
  have e1 : seg W i l = seg (W.take L) i l := by
    conv_lhs => rw [← List.take_append_drop L W]
    exact seg_append_left (by rw [List.length_take]; omega)
  have e2 : seg W' i l = seg (W'.take L) i l := by
    conv_lhs => rw [← List.take_append_drop L W']
    exact seg_append_left (by rw [List.length_take]; omega)
  rw [e1, e2, h]

theorem seg_common_suffix {X X' R : List α} {i l : ℕ} (h : X.length ≤ i) :
    seg (X ++ R) i l = seg (X' ++ R) (i - X.length + X'.length) l := by
  rw [seg_append_right h, seg_append_right (by omega)]
  congr 1
  omega

theorem seg_split3 {W : List α} {i l p q : ℕ} (h1 : i ≤ p) (h2 : p + q ≤ i + l) :
    seg W i l = seg W i (p - i) ++ seg W p q ++ seg W (p + q) (i + l - (p + q)) := by
  have e1 : l = (p - i) + (q + (i + l - (p + q))) := by omega
  conv_lhs => rw [e1, seg_add, seg_add]
  rw [show i + (p - i) = p by omega, List.append_assoc]

section Occ

variable (C : RankCtx α)

def Oc (W : List α) (i l : ℕ) (c : List α) : Prop :=
  c ∈ C.Root ∧ i + l ≤ W.length ∧ FracPower c (seg W i l)

def Mx (W : List α) (i l : ℕ) : Prop :=
  i + l ≤ W.length ∧ C.MaxOcc (W.take i) (seg W i l) (W.drop (i + l))

variable {C}

theorem Oc.piece {W : List α} {i l j m : ℕ} {c : List α} (h : Oc C W i l c) (h1 : i ≤ j)
    (h2 : j + m ≤ i + l) : Oc C W j m c :=
  ⟨h.1, by have := h.2.1; omega, S47.frac_sub h.2.2 (seg_sub_infix W h1 h2)⟩

theorem mx_of {W P w S : List α} (hW : W = P ++ w ++ S) (hM : C.MaxOcc P w S) :
    Mx C W P.length w.length := by
  have hl : P.length + w.length ≤ W.length := by
    rw [hW]
    simp only [List.length_append]
    omega
  refine ⟨hl, ?_⟩
  have e1 : W.take P.length = P := by rw [hW, List.append_assoc]; simp
  have e2 : seg W P.length w.length = w := seg_eq hW
  have e3 : W.drop (P.length + w.length) = S := by
    rw [hW]
    simp [List.append_assoc]
  rw [e1, e2, e3]
  exact hM

theorem oc_of {W P w S c : List α} (hW : W = P ++ w ++ S) (hc : c ∈ C.Root)
    (hf : FracPower c w) : Oc C W P.length w.length c := by
  refine ⟨hc, ?_, by rw [seg_eq hW]; exact hf⟩
  rw [hW]
  simp only [List.length_append]
  omega

theorem Mx.word {W : List α} {i l : ℕ} (h : Mx C W i l) :
    W = W.take i ++ seg W i l ++ W.drop (i + l) := seg_split h.1

theorem mx_same_start {W : List α} {i l m : ℕ} (h : Mx C W i l) (h' : Mx C W i m) : l = m := by
  obtain ⟨-, e2, -⟩ := C.maxOcc_eq_of_start h.word h'.word h.2 h'.2 rfl
  have := congrArg List.length e2
  rwa [seg_length h.1, seg_length h'.1] at this

theorem mx_prefix {W : List α} {i l m : ℕ} {c : List α} (h : Mx C W i l) (h' : Oc C W i m c) :
    m ≤ l := by
  by_contra hlt
  have hml : i + m ≤ W.length := h'.2.1
  have e : seg W i m = seg W i l ++ seg W (i + l) (m - l) := by
    rw [← seg_add]
    congr 1
    omega
  have hfr : C.IsFrac ([] ++ seg W i l ++ seg W (i + l) (m - l)) := by
    rw [List.nil_append, ← e]
    exact ⟨c, h'.1, h'.2.2⟩
  have hR : W.drop (i + l) = seg W (i + l) (m - l) ++ W.drop (i + l + (m - l)) :=
    (seg_drop (by omega)).symm
  have := (h.2.2 [] (seg W (i + l) (m - l)) (W.take i) (W.drop (i + l + (m - l)))
    (by simp) hR hfr).2
  have hlen := congrArg List.length this
  rw [seg_length (by omega), List.length_nil] at hlen
  omega

theorem mx_eq_of_overlap (hC : C.Axioms) {W : List α} {i l j m p : ℕ} {c : List α}
    (h : Mx C W i l) (hc : Oc C W i l c) (h' : Mx C W j m) (hip : i ≤ p) (hjp : j ≤ p)
    (hp1 : p + (C.τ + 1) * c.length ≤ i + l) (hp2 : p + (C.τ + 1) * c.length ≤ j + m) :
    i = j ∧ l = m := by
  set q := (C.τ + 1) * c.length with hq
  have hil := h.1
  have hjm := h'.1
  have s1 := seg_split3 (W := W) hip hp1
  have s2 := seg_split3 (W := W) hjp hp2
  have hM1 : C.MaxOcc (W.take i)
      (seg W i (p - i) ++ seg W p q ++ seg W (p + q) (i + l - (p + q))) (W.drop (i + l)) := by
    rw [← s1]
    exact h.2
  have hM2 : C.MaxOcc (W.take j)
      (seg W j (p - j) ++ seg W p q ++ seg W (p + q) (j + m - (p + q))) (W.drop (j + m)) := by
    rw [← s2]
    exact h'.2
  have hy : FracPower c (seg W p q) := (hc.piece hip hp1).2.2
  have hP1 : W.take i ++ seg W i (p - i) = W.take p := by
    rw [take_add_seg]
    congr 1
    omega
  have hP2 : W.take j ++ seg W j (p - j) = W.take p := by
    rw [take_add_seg]
    congr 1
    omega
  have hS1 : seg W (p + q) (i + l - (p + q)) ++ W.drop (i + l) = W.drop (p + q) := by
    have := seg_drop (W := W) (i := p + q) (l := i + l - (p + q)) (by omega)
    rw [show p + q + (i + l - (p + q)) = i + l by omega] at this
    exact this
  have hS2 : seg W (p + q) (j + m - (p + q)) ++ W.drop (j + m) = W.drop (p + q) := by
    have := seg_drop (W := W) (i := p + q) (l := j + m - (p + q)) (by omega)
    rw [show p + q + (j + m - (p + q)) = j + m by omega] at this
    exact this
  have hql : q ≤ (seg W p q).length := by rw [seg_length (by omega)]
  obtain ⟨hx, -⟩ := hC.maxOcc_unique hM1 hM2 (hP1.trans hP2.symm) (hS1.trans hS2.symm) hc.1 hy hql
  have hxl := congrArg List.length hx
  rw [seg_length (by omega), seg_length (by omega)] at hxl
  have hij : i = j := by omega
  subst hij
  exact ⟨rfl, mx_same_start h h'⟩

theorem mx_overlap_lt (hC : C.Axioms) {W : List α} {i l j m : ℕ} {c d : List α}
    (h : Mx C W i l) (hc : Oc C W i l c) (h' : Mx C W j m) (hd : Oc C W j m d) (hij : i < j) :
    i + l < j + (C.τ + 1) * min c.length d.length := by
  have h1 := h.1
  have h2 := h'.1
  have := hC.occ_overlap (h.word.symm.trans h'.word) h.2 hc.1 hc.2.2 h'.2 hd.1 hd.2.2
    (by rw [List.length_take, List.length_take]; omega)
  rw [List.length_take, List.length_take, seg_length h.1] at this
  omega

theorem short_in {W X D Y c : List α} {k i l : ℕ} (hW : W = X ++ D ++ Y) (hD : S47.Short C k D)
    (hc : Oc C W i l c) (h1 : X.length ≤ i) (h2 : i + l ≤ X.length + D.length) :
    l < k * c.length := by
  have e : seg W i l = seg D (i - X.length) l := by
    rw [hW, List.append_assoc, seg_append_right h1, seg_append_left (by omega)]
  have hl : (seg D (i - X.length) l).length = l := seg_length (by omega)
  have := hD c hc.1 (seg D (i - X.length) l) (seg_infix _ _ _) (by rw [← e]; exact hc.2.2)
  rwa [hl] at this

theorem root_len_of_inside (hC : C.Axioms) {W : List α} {i l j m : ℕ} {c b : List α}
    (hc : Oc C W i l c) (hb : Oc C W j m b) (h1 : j ≤ i) (h2 : i + l ≤ j + m)
    (hl : (C.τ + 1) * c.length ≤ l) : b.length = c.length := by
  have hfb : FracPower b (seg W i l) := (hb.piece h1 h2).2.2
  exact hC.root_length_eq hc.1 hb.1 hc.2.2 hfb (by rw [seg_length hc.2.1]; exact hl)

theorem mx_no_left_ext {W : List α} {j m q ly : ℕ} {c d : List α} (hM : Mx C W j m)
    (hd : Oc C W j m d) (hY : Oc C W q ly c) (hcl : 0 < c.length) (hcd : c.length = d.length)
    (hq : q < j) (h1 : j + (C.τ + 1) * c.length ≤ q + ly) (h2 : q + ly ≤ j + m) : False := by
  have hc1 : c.length ≤ (C.τ + 1) * c.length := Nat.le_mul_of_pos_left _ (by omega)
  have e1 : seg W q ly = seg W q (j - q) ++ seg W j (q + ly - j) := by
    have := seg_add W q (j - q) (q + ly - j)
    rwa [show q + (j - q) = j by omega, show (j - q) + (q + ly - j) = ly by omega] at this
  have e2 : seg W j m = seg W j (q + ly - j) ++ seg W (q + ly) (j + m - (q + ly)) := by
    have := seg_add W j (q + ly - j) (j + m - (q + ly))
    rwa [show j + (q + ly - j) = q + ly by omega,
      show (q + ly - j) + (j + m - (q + ly)) = m by omega] at this
  have f1 : FracPower c (seg W q (j - q) ++ seg W j (q + ly - j)) := by rw [← e1]; exact hY.2.2
  have f2 : FracPower d (seg W j (q + ly - j) ++ seg W (q + ly) (j + m - (q + ly))) := by
    rw [← e2]; exact hd.2.2
  have hl : c.length ≤ (seg W j (q + ly - j)).length := by
    rw [seg_length (by have := hM.1; omega)]
    omega
  have hg := S47.frac_glue hcl hcd f1 f2 hl
  have hfr : C.IsFrac (seg W q (j - q) ++ seg W j m ++ []) := by
    rw [List.append_nil, e2, ← List.append_assoc]
    exact ⟨c, hY.1, hg⟩
  have hP : W.take j = W.take q ++ seg W q (j - q) := by
    rw [take_add_seg, show q + (j - q) = j by omega]
  have := (hM.2.2 (seg W q (j - q)) [] (W.take q) (W.drop (j + m)) hP (by simp) hfr).1
  have hlen := congrArg List.length this
  rw [seg_length (by have := hM.1; omega), List.length_nil] at hlen
  omega

end Occ

section States

variable {C : RankCtx α}

theorem occ_bound_run [DecidableEq ι] (K : TC.Std C) {s : TState ι α} (hs : s.InvG C)
    (hnd : s.labels.Nodup) (hBd : s.Bounded C) {ρ : List ι} (hρ : ρ.Nodup) {b : ι} (hb : b ∉ ρ)
    {P x k y S c : List α} (h : (s.run C ρ).Occ C b P x k y S c) :
    (x ++ k ++ y).length + (2 * C.S + C.τ + 1) * c.length ≤ C.n * c.length := by
  have hbr : b ∈ (s.run C ρ).labels := occAux_mem _ _ _ h
  have hbs : b ∈ s.labels := ((TC.mem_labels_run C ρ s hnd).mp hbr).1
  obtain ⟨P₀, x₀, k₀, y₀, S₀, c₀, h₀⟩ := TState.occ_exists hs hbs
  obtain ⟨hcl, hlen, -, -⟩ := TState.occ_run_len K.ax K.S1 K.Sle K.τS hs hnd hρ hb h₀ h
  have hB := hBd b hbs P₀ x₀ k₀ y₀ S₀ c₀ h₀
  obtain ⟨l1, -, l3, -, -, -, l7, l8, -, -⟩ := lin_S C.S C.τ c₀.length
  rw [hcl]
  have e : (2 * C.S + C.τ + 1) * c₀.length = 2 * (C.S * c₀.length) + C.τ * c₀.length +
      c₀.length := by ring
  have e2 : (C.τ + 1) * c₀.length = C.τ * c₀.length + c₀.length := by ring
  omega

theorem hat_pic [DecidableEq ι] (K : TC.Std C) {t : TState ι α} (ht : t.InvG C) {b : ι}
    {P x k y S c P' z S' : List α} (h : t.Occ C b P x k y S c)
    (hbd : (x ++ k ++ y).length + (2 * C.S + C.τ + 1) * c.length ≤ C.n * c.length)
    (hh : C.HatOcc P (x ++ k ++ y) S P' z S') :
    ∃ a L' D₁ D₃ v' E₂ E₃ R' x₁ w₁, a ∈ C.Root ∧ a.length = c.length ∧
      FracPower (winv C.inv a) v' ∧ (C.τ + 1) * a.length ≤ v'.length ∧
      S47.Short C C.S D₃ ∧ S47.Short C C.S E₃ ∧ P = L' ++ D₁ ∧ S = E₂ ++ R' ∧
      (t.step C b).word = L' ++ D₃ ++ v' ++ E₃ ++ R' ∧ L' ++ D₃ = P' ++ x₁ ∧
      E₃ ++ R' = w₁ ++ S' ∧ z = x₁ ++ v' ++ w₁ ∧ C.MaxOcc P' z S' ∧
      (t.step C b).word = P' ++ z ++ S' := by
  obtain ⟨hM, hc, hfc, hkc⟩ := occAux_data _ _ _ h
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, ha, hv, T, hL, hR, hw, hMz⟩ := hh
  have hu : (x ++ k ++ y).length = x.length + k.length + y.length := by
    simp only [List.length_append]
  have hal : a.length = c.length :=
    K.ax.root_length_eq hc ha hfc (RankCtx.IsCompl.fracPower hv) (by omega)
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hlen := hv.length
  have hcost := K.ax.cost_remainder ha hv T
  have hvl := T.length_v
  rw [hal] at hlen hcost
  have e1 : (2 * C.S + C.τ + 1) * c.length = 2 * (C.S * c.length) + C.τ * c.length +
      c.length := by ring
  have e2 : (C.τ + 1) * c.length = C.τ * c.length + c.length := by ring
  have hw' : (t.step C b).word = L' ++ D₃ ++ v' ++ E₃ ++ R' := by
    rw [TState.step_word_of_occ K.ax K.S1 K.Sle K.τS t ht h ha hv, T.hres]
  refine ⟨a, L', D₁, D₃, v', E₂, E₃, R', x₁, w₁, ha, hal, ⟨C.n, hv'v.trans hvb.isInfix⟩,
    by rw [hal]; omega, S47.side_short K.ax T.side_D₃, S47.side_short K.ax T.side_E₃, T.hL,
    T.hR, hw', hL, hR, hw, hMz, ?_⟩
  rw [hw', hw]
  have e : L' ++ D₃ ++ v' ++ E₃ ++ R' = (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
    simp [List.append_assoc]
  rw [e, hL, hR]
  simp [List.append_assoc]

def PSideAt [DecidableEq ι] (C : RankCtx α) (s : TState ι α) (γ : List ι) (b : ι)
    (j m : ℕ) : Prop :=
  if b ∈ γ then
    ∃ P x k y S c P' z S', (s.run C (γ.erase b)).Occ C b P x k y S c ∧
      C.HatOcc P (x ++ k ++ y) S P' z S' ∧ j = P'.length ∧ m = z.length
  else ∃ P x k y S c, (s.run C γ).Occ C b P x k y S c ∧ j = P.length ∧
    m = (x ++ k ++ y).length

theorem run_erase_step [DecidableEq ι] (K : TC.Std C) {s : TState ι α} (hs : s.InvG C)
    {γ : List ι} (hγ : γ.Nodup) {b : ι} (hb : b ∈ γ) :
    s.run C γ = (s.run C (γ.erase b)).step C b := by
  rw [TState.run_perm_of_invG K.ax K.S1 K.Sle K.τS (perm_erase_append hb) hγ s hs,
    TState.run_append_singleton]

theorem psideAt_spec [DecidableEq ι] (K : TC.Std C) {s : TState ι α} (hs : s.InvG C)
    (hnd : s.labels.Nodup) (hBd : s.Bounded C) {γ : List ι} (hγ : γ.Nodup) {b : ι} {j m : ℕ}
    (h : PSideAt C s γ b j m) :
    Mx C (s.run C γ).word j m ∧ ∃ B, s.Side C γ b (seg (s.run C γ).word j m) B ∧
      ∃ d ∈ C.Root, d.length = B ∧ FracPower d (seg (s.run C γ).word j m) ∧
        (C.τ + 1) * B ≤ m := by
  by_cases hb : b ∈ γ
  · simp only [PSideAt, hb, ↓reduceIte] at h
    obtain ⟨P, x, k, y, S, c, P', z, S', ho, hh, rfl, rfl⟩ := h
    have hrun := run_erase_step K hs hγ hb
    have hs' := TState.invG_run K.ax K.S1 K.Sle K.τS (γ.erase b) s hs
    have hbd := occ_bound_run K hs hnd hBd (hγ.erase b) (not_mem_erase_self hγ b) ho
    obtain ⟨a, L', D₁, D₃, v', E₂, E₃, R', x₁, w₁, ha, hal, hfv, hv', -, -, -, -, -, -, -,
      hz, hMz, hW⟩ := hat_pic K hs' ho hbd hh
    rw [← hrun] at hW
    have hseg : seg (s.run C γ).word P'.length z.length = z := seg_eq hW
    refine ⟨mx_of hW hMz, c.length, ?_, ?_⟩
    · rw [hseg, TState.side_of_mem hb]
      exact ⟨P, x, k, y, S, c, P', S', ho, hh, rfl⟩
    · obtain ⟨d, hd, hfd⟩ := hMz.1
      have hv'z : v' <:+: z := ⟨x₁, w₁, hz.symm⟩
      have hdl : d.length = (winv C.inv a).length :=
        K.ax.root_length_eq (K.ax.root_inv a ha) hd hfv (S47.frac_sub hfd hv'z)
          (by rw [winv_length]; exact hv')
      rw [winv_length, hal] at hdl
      refine ⟨d, hd, hdl, by rw [hseg]; exact hfd, ?_⟩
      have := hv'z.length_le
      rw [← hal]
      omega
  · simp only [PSideAt, hb, ↓reduceIte] at h
    obtain ⟨P, x, k, y, S, c, ho, rfl, rfl⟩ := h
    obtain ⟨hM, hc, hfc, hkc⟩ := occAux_data _ _ _ ho
    have hW := TState.occ_word ho
    have hseg : seg (s.run C γ).word P.length (x ++ k ++ y).length = x ++ k ++ y := seg_eq hW
    refine ⟨mx_of hW hM, c.length, ?_, c, hc, rfl, by rw [hseg]; exact hfc, ?_⟩
    · rw [hseg, TState.side_of_not_mem hb]
      exact ⟨P, x, k, y, S, c, ho, rfl, rfl⟩
    · simp only [List.length_append]
      omega

theorem psideAt_exists [DecidableEq ι] (K : TC.Std C) {s : TState ι α} (hs : s.InvG C)
    (hnd : s.labels.Nodup) (hBd : s.Bounded C) {γ : List ι} (hγ : γ.Nodup) {b : ι}
    (hbl : b ∈ s.labels) : ∃ j m, PSideAt C s γ b j m := by
  by_cases hb : b ∈ γ
  · obtain ⟨P₀, x₀, k₀, y₀, S₀, c₀, h₀⟩ := TState.occ_exists hs hbl
    obtain ⟨w, P, x, k, y, S, c, P', S', ho, hh⟩ := TState.hatAt_exists K.ax K.S1 K.Sle K.τS hs
      hnd (hγ.erase b) (not_mem_erase_self hγ b) h₀ (hBd b hbl P₀ x₀ k₀ y₀ S₀ c₀ h₀)
    refine ⟨P'.length, w.length, ?_⟩
    simp only [PSideAt, hb, ↓reduceIte]
    exact ⟨P, x, k, y, S, c, P', w, S', ho, hh, rfl, rfl⟩
  · have hs' := TState.invG_run K.ax K.S1 K.Sle K.τS γ s hs
    have hbl' := TState.mem_labels_run C γ s hb hbl
    obtain ⟨P, x, k, y, S, c, ho⟩ := TState.occ_exists hs' hbl'
    refine ⟨P.length, (x ++ k ++ y).length, ?_⟩
    simp only [PSideAt, hb, ↓reduceIte]
    exact ⟨P, x, k, y, S, c, ho, rfl, rfl⟩

theorem psideAt_unique [DecidableEq ι] (K : TC.Std C) {s : TState ι α} (hs : s.InvG C)
    (hnd : s.labels.Nodup) (hBd : s.Bounded C) {γ : List ι} (hγ : γ.Nodup) {b : ι}
    {j m j' m' : ℕ} (h : PSideAt C s γ b j m) (h' : PSideAt C s γ b j' m') :
    j = j' ∧ m = m' := by
  have hM := (psideAt_spec K hs hnd hBd hγ h).1
  have hM' := (psideAt_spec K hs hnd hBd hγ h').1
  have hj : j = j' := by
    by_cases hb : b ∈ γ
    · simp only [PSideAt, hb, ↓reduceIte] at h h'
      obtain ⟨P, x, k, y, S, c, P₁, z, S₁, ho, hh, rfl, -⟩ := h
      obtain ⟨P₂, x₂, k₂, y₂, S₂, c₂, P₃, z₃, S₃, ho₂, hh₂, rfl, -⟩ := h'
      obtain ⟨e1, e2, e3, e4, e5, -⟩ := TState.occ_unique K.ax ho ho₂
      subst e1 e2 e3 e4 e5
      have hbd := occ_bound_run K hs hnd hBd (hγ.erase b) (not_mem_erase_self hγ b) ho
      obtain ⟨-, hc, hfc, hkc⟩ := occAux_data _ _ _ ho
      have e : (2 * C.S + C.τ + 1) * c.length = (2 * C.S + C.τ + 1) * c.length := rfl
      rw [TC.hat_same_start K.ax hc hfc hkc hbd hbd hh hh₂]
    · simp only [PSideAt, hb, ↓reduceIte] at h h'
      obtain ⟨P, x, k, y, S, c, ho, rfl, -⟩ := h
      obtain ⟨P₂, x₂, k₂, y₂, S₂, c₂, ho₂, rfl, -⟩ := h'
      rw [(TState.occ_unique K.ax ho ho₂).1]
  subst hj
  exact ⟨rfl, mx_same_start hM hM'⟩

end States

section Gap

variable {C : RankCtx α}

def Consec [DecidableEq ι] (l : List ι) (o₁ o₂ : Option ι) : Prop :=
  (∀ b, o₁ = some b → b ∈ l) ∧ (∀ b, o₂ = some b → b ∈ l) ∧
  (∀ b₁ b₂, o₁ = some b₁ → o₂ = some b₂ → succOf b₁ l = some b₂) ∧
  (∀ d ∈ l, o₁ ≠ some d → o₂ ≠ some d →
    (∃ b₁, o₁ = some b₁ ∧ Before d b₁ l) ∨ (∃ b₂, o₂ = some b₂ ∧ Before b₂ d l))

theorem consec_erase [DecidableEq ι] {l : List ι} (hnd : l.Nodup) {o₁ o₂ : Option ι} {ℓ : ι}
    (h : Consec l o₁ o₂) (h1 : o₁ ≠ some ℓ) (h2 : o₂ ≠ some ℓ) : Consec (l.erase ℓ) o₁ o₂ := by
  obtain ⟨m1, m2, hs, hd⟩ := h
  refine ⟨fun b hb => (List.mem_erase_of_ne (fun e => h1 (by rw [hb, e]))).mpr (m1 b hb),
    fun b hb => (List.mem_erase_of_ne (fun e => h2 (by rw [hb, e]))).mpr (m2 b hb), ?_, ?_⟩
  · intro b₁ b₂ hb₁ hb₂
    have hsc := hs b₁ b₂ hb₁ hb₂
    have hne : succOf b₁ l ≠ some ℓ := by
      rw [hsc]
      intro e
      apply h2
      rw [hb₂, Option.some.inj e]
    rw [succOf_erase (fun e => h1 (by rw [hb₁, e])) l hne]
    exact hsc
  · intro d hdl hd1 hd2
    obtain ⟨hdℓ, hdl'⟩ := (List.Nodup.mem_erase_iff hnd).mp hdl
    rcases hd d hdl' hd1 hd2 with ⟨b₁, hb₁, hbef⟩ | ⟨b₂, hb₂, hbef⟩
    · exact Or.inl ⟨b₁, hb₁, before_erase (Ne.symm hdℓ) (fun e => h1 (by rw [hb₁, e])) _ hbef⟩
    · exact Or.inr ⟨b₂, hb₂, before_erase (fun e => h2 (by rw [hb₂, e])) (Ne.symm hdℓ) _ hbef⟩

def CoreEnd [DecidableEq ι] (C : RankCtx α) (t : TState ι α) : Option ι → List α → ℕ → Prop
  | none, Q, yl => Q = [] ∧ yl = 0
  | some b, Q, yl => ∃ P x k y S c, t.Occ C b P x k y S c ∧ Q = P ++ x ++ k ∧ y.length = yl

def CoreStart [DecidableEq ι] (C : RankCtx α) (t : TState ι α) : Option ι → List α → ℕ → Prop
  | none, Q, xl => Q = [] ∧ xl = 0
  | some b, Q, xl => ∃ P x k y S c, t.Occ C b P x k y S c ∧ Q = k ++ y ++ S ∧ x.length = xl

def GapSeg [DecidableEq ι] (C : RankCtx α) (t : TState ι α) (o₁ o₂ : Option ι) (G : List α)
    (yl xl : ℕ) : Prop :=
  ∃ Q₁ Q₂, t.word = Q₁ ++ G ++ Q₂ ∧ CoreEnd C t o₁ Q₁ yl ∧ CoreStart C t o₂ Q₂ xl

theorem pred_ne_of_succ [DecidableEq ι] {l : List ι} (hnd : l.Nodup) {b₁ b₂ ℓ : ι}
    (hs : succOf b₁ l = some b₂) (hne : ℓ ≠ b₁) : predOf b₂ none l ≠ some ℓ := by
  intro h
  exact hne (succOf_inj l hnd (succOf_of_predOf hnd h) hs)

theorem gapSeg_step [DecidableEq ι] (K : TC.Std C) {t : TState ι α} (ht : t.InvG C)
    (hnd : t.labels.Nodup) {o₁ o₂ : Option ι} {G : List α} {yl xl : ℕ}
    (hG : GapSeg C t o₁ o₂ G yl xl) (hc : Consec t.labels o₁ o₂) {ℓ : ι} (h1 : o₁ ≠ some ℓ)
    (h2 : o₂ ≠ some ℓ) : GapSeg C (t.step C ℓ) o₁ o₂ G yl xl := by
  by_cases hℓ : ℓ ∈ t.labels
  · obtain ⟨Q₁, Q₂, hw, hE, hS⟩ := hG
    rcases hc.2.2.2 ℓ hℓ h1 h2 with ⟨b₁, rfl, hbef⟩ | ⟨b₂, rfl, hbef⟩
    ·
      obtain ⟨P, x, k, y, S, c, ho, rfl, hy⟩ := hE
      obtain ⟨P', x', c', ho', -⟩ := TC.occ_step_keep_right K ht hnd hbef ho
      have hyS : y ++ S = G ++ Q₂ := by
        have e1 := TState.occ_word ho
        rw [hw] at e1
        have e2 : P ++ x ++ k ++ G ++ Q₂ = (P ++ x ++ k) ++ (G ++ Q₂) := by
          simp [List.append_assoc]
        have e3 : P ++ (x ++ k ++ y) ++ S = (P ++ x ++ k) ++ (y ++ S) := by
          simp [List.append_assoc]
        rw [e2, e3] at e1
        exact (List.append_cancel_left e1).symm
      have hw' : (t.step C ℓ).word = (P' ++ x' ++ k) ++ G ++ Q₂ := by
        rw [TState.occ_word ho', List.append_assoc (P' ++ x' ++ k), ← hyS]
        simp [List.append_assoc]
      refine ⟨P' ++ x' ++ k, Q₂, hw', ⟨P', x', k, y, S, c', ho', rfl, hy⟩, ?_⟩
      cases o₂ with
      | none => exact hS
      | some b₂ =>
        obtain ⟨P₂, x₂, k₂, y₂, S₂, c₂, ho₂, rfl, hx⟩ := hS
        have hsc := hc.2.2.1 b₁ b₂ rfl rfl
        have hbef₂ : Before ℓ b₂ t.labels := before_succOf _ hnd hbef hsc
        have hne₂ : b₂ ≠ ℓ := fun e => h2 (by rw [e])
        obtain ⟨P₃, x₃, y₃, S₃, c₃, ho₃, -, -, -, hx₃, -⟩ :=
          TState.occ_step K.ax K.S1 K.Sle K.τS hne₂ t ht ho₂
        obtain ⟨P₄, x₄, c₄, ho₄, -⟩ := TC.occ_step_keep_right K ht hnd hbef₂ ho₂
        obtain ⟨-, -, -, ey, eS, -⟩ := TState.occ_unique K.ax ho₃ ho₄
        rw [ey, eS] at ho₃
        have hne₁ : ℓ ≠ b₁ := fun e => h1 (by rw [e])
        exact ⟨P₃, x₃, k₂, y₂, S₂, c₃, ho₃, rfl,
          by rw [hx₃ (pred_ne_of_succ hnd hsc hne₁), hx]⟩
    ·
      obtain ⟨P, x, k, y, S, c, ho, rfl, hx⟩ := hS
      obtain ⟨y', S', c', ho', -⟩ := TC.occ_step_keep_left K ht hnd hbef ho
      have hPx : P ++ x = Q₁ ++ G := by
        have e1 := TState.occ_word ho
        rw [hw] at e1
        have e3 : P ++ (x ++ k ++ y) ++ S = (P ++ x) ++ (k ++ y ++ S) := by
          simp [List.append_assoc]
        rw [e3] at e1
        exact (List.append_cancel_right e1).symm
      have hw' : (t.step C ℓ).word = Q₁ ++ G ++ (k ++ y' ++ S') := by
        rw [TState.occ_word ho', ← hPx]
        simp [List.append_assoc]
      refine ⟨Q₁, k ++ y' ++ S', hw', ?_, ⟨P, x, k, y', S', c', ho', rfl, hx⟩⟩
      cases o₁ with
      | none => exact hE
      | some b₁ =>
        obtain ⟨P₁, x₁, k₁, y₁, S₁, c₁, ho₁, rfl, hy⟩ := hE
        have hsc := hc.2.2.1 b₁ b₂ rfl rfl
        have hbef₁ : Before b₁ ℓ t.labels := before_of_succOf_of_before _ hnd hsc hbef
        have hne₁ : b₁ ≠ ℓ := fun e => h1 (by rw [e])
        obtain ⟨P₃, x₃, y₃, S₃, c₃, ho₃, -, -, -, -, hy₃⟩ :=
          TState.occ_step K.ax K.S1 K.Sle K.τS hne₁ t ht ho₁
        obtain ⟨y₄, S₄, c₄, ho₄, -⟩ := TC.occ_step_keep_left K ht hnd hbef₁ ho₁
        obtain ⟨eP, ex, -, -, -, -⟩ := TState.occ_unique K.ax ho₃ ho₄
        rw [eP, ex] at ho₃
        have hne₂ : b₂ ≠ ℓ := fun e => h2 (by rw [e])
        exact ⟨P₁, x₁, k₁, y₃, S₃, c₃, ho₃, rfl,
          by rw [hy₃ (by rw [hsc]; intro e; exact hne₂ (Option.some.inj e)), hy]⟩
  · rw [TState.step_of_not_mem C ℓ t hℓ]
    exact hG

theorem gapSeg_run [DecidableEq ι] (K : TC.Std C) {o₁ o₂ : Option ι} {G : List α} {yl xl : ℕ} :
    ∀ (ρ : List ι) (t : TState ι α), t.InvG C → t.labels.Nodup → GapSeg C t o₁ o₂ G yl xl →
      Consec t.labels o₁ o₂ → (∀ ℓ ∈ ρ, o₁ ≠ some ℓ ∧ o₂ ≠ some ℓ) →
      GapSeg C (t.run C ρ) o₁ o₂ G yl xl := by
  intro ρ
  induction ρ with
  | nil => intro t _ _ h _ _; exact h
  | cons ℓ ρ ih =>
    intro t ht hnd hG hc hρ
    show GapSeg C ((t.step C ℓ).run C ρ) o₁ o₂ G yl xl
    have h1 := (hρ ℓ (by simp)).1
    have h2 := (hρ ℓ (by simp)).2
    apply ih (t.step C ℓ) (TState.invG_step K.ax K.S1 K.Sle K.τS ℓ t ht)
      (by rw [TState.labels_step]; exact hnd.erase ℓ) (gapSeg_step K ht hnd hG hc h1 h2)
      (by rw [TState.labels_step]; exact consec_erase hnd hc h1 h2)
      (fun a ha => hρ a (List.mem_cons_of_mem _ ha))

theorem gapSeg_exists [DecidableEq ι] (K : TC.Std C) {t : TState ι α} (ht : t.InvG C)
    (hnd : t.labels.Nodup) {o₁ o₂ : Option ι} (hc : Consec t.labels o₁ o₂) :
    ∃ G yl xl, GapSeg C t o₁ o₂ G yl xl := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => exact ⟨t.word, 0, 0, [], [], by simp, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    | some b₂ =>
      obtain ⟨P, x, k, y, S, c, ho⟩ := TState.occ_exists ht (hc.2.1 b₂ rfl)
      refine ⟨P ++ x, 0, x.length, [], k ++ y ++ S, ?_, ⟨rfl, rfl⟩,
        ⟨P, x, k, y, S, c, ho, rfl, rfl⟩⟩
      rw [TState.occ_word ho]
      simp [List.append_assoc]
  | some b₁ =>
    obtain ⟨P, x, k, y, S, c, ho⟩ := TState.occ_exists ht (hc.1 b₁ rfl)
    cases o₂ with
    | none =>
      refine ⟨y ++ S, y.length, 0, P ++ x ++ k, [], ?_, ⟨P, x, k, y, S, c, ho, rfl, rfl⟩,
        ⟨rfl, rfl⟩⟩
      rw [TState.occ_word ho]
      simp [List.append_assoc]
    | some b₂ =>
      obtain ⟨P₂, x₂, k₂, y₂, S₂, c₂, ho₂⟩ := TState.occ_exists ht (hc.2.1 b₂ rfl)
      have hbef : Before b₁ b₂ t.labels := before_of_succOf _ (hc.2.2.1 b₁ b₂ rfl rfl)
      have hlt := TC.occ_end_before K ht hnd hbef ho ho₂
      have hw1 := TState.occ_word ho
      have hw2 := TState.occ_word ho₂
      have e1 : t.word.take (P ++ x ++ k).length = P ++ x ++ k := by
        rw [hw1, show P ++ (x ++ k ++ y) ++ S = (P ++ x ++ k) ++ (y ++ S) by
          simp [List.append_assoc]]
        exact List.take_left' rfl
      have e3 : t.word.drop (P₂ ++ x₂).length = k₂ ++ y₂ ++ S₂ := by
        rw [hw2, show P₂ ++ (x₂ ++ k₂ ++ y₂) ++ S₂ = (P₂ ++ x₂) ++ (k₂ ++ y₂ ++ S₂) by
          simp [List.append_assoc]]
        exact List.drop_left' rfl
      have hl : (P ++ x ++ k).length ≤ (P₂ ++ x₂).length := by
        simp only [List.length_append] at hlt ⊢
        omega
      have key : t.word = t.word.take (P ++ x ++ k).length ++
          seg t.word (P ++ x ++ k).length ((P₂ ++ x₂).length - (P ++ x ++ k).length) ++
          t.word.drop (P₂ ++ x₂).length := by
        rw [take_add_seg, show (P ++ x ++ k).length + ((P₂ ++ x₂).length -
          (P ++ x ++ k).length) = (P₂ ++ x₂).length by omega, List.take_append_drop]
      rw [e1, e3] at key
      exact ⟨_, y.length, x₂.length, P ++ x ++ k, k₂ ++ y₂ ++ S₂, key,
        ⟨P, x, k, y, S, c, ho, rfl, rfl⟩, ⟨P₂, x₂, k₂, y₂, S₂, c₂, ho₂, rfl, rfl⟩⟩

theorem gap_not_inside [DecidableEq ι] (K : TC.Std C) {s : TState ι α} (hs : s.InvG C)
    (hnd : s.labels.Nodup) {o₁ o₂ : Option ι} (hc : Consec s.labels o₁ o₂) {G Q₁ Q₂ : List α}
    {yl xl : ℕ} (hw : s.word = Q₁ ++ G ++ Q₂) (hE : CoreEnd C s o₁ Q₁ yl)
    (hS : CoreStart C s o₂ Q₂ xl) {e f : ℕ} (he : Q₁.length + yl ≤ e) (hef : e < f)
    (hf : f + xl ≤ Q₁.length + G.length) :
    ∀ d ∈ s.labels, ∀ P x k y S c, s.Occ C d P x k y S c →
      ¬ (P.length ≤ e ∧ f ≤ P.length + (x ++ k ++ y).length) := by
  intro d hd P x k y S c ho ⟨h1, h2⟩
  have hu : (x ++ k ++ y).length = x.length + k.length + y.length := by
    simp only [List.length_append]
  by_cases hd1 : o₁ = some d
  · subst hd1
    obtain ⟨P₁, x₁, k₁, y₁, S₁, c₁, ho₁, rfl, hy⟩ := hE
    obtain ⟨e1, e2, e3, e4, -, -⟩ := TState.occ_unique K.ax ho ho₁
    subst e1 e2 e3 e4
    simp only [List.length_append] at he
    omega
  by_cases hd2 : o₂ = some d
  · subst hd2
    obtain ⟨P₂, x₂, k₂, y₂, S₂, c₂, ho₂, rfl, hx⟩ := hS
    obtain ⟨e1, e2, -, -, -, -⟩ := TState.occ_unique K.ax ho ho₂
    subst e1 e2
    have e := TState.occ_word ho₂
    rw [hw] at e
    have := congrArg List.length e
    simp only [List.length_append] at this
    omega
  rcases hc.2.2.2 d hd hd1 hd2 with ⟨b₁, rfl, hbef⟩ | ⟨b₂, rfl, hbef⟩
  · obtain ⟨P₁, x₁, k₁, y₁, S₁, c₁, ho₁, rfl, hy⟩ := hE
    have hlt := TC.occ_start_lt K hs hnd hbef ho ho₁
    obtain ⟨hM₁, hc₁, hfc₁, hkc₁⟩ := occAux_data _ _ _ ho₁
    obtain ⟨hM, -, -, -⟩ := occAux_data _ _ _ ho
    have hW₁ := TState.occ_word ho₁
    have hW := TState.occ_word ho
    have mx1 := mx_of hW₁ hM₁
    have oc1 := oc_of hW₁ hc₁ hfc₁
    have mx2 := mx_of hW hM
    have hu₁ : (x₁ ++ k₁ ++ y₁).length = x₁.length + k₁.length + y₁.length := by
      simp only [List.length_append]
    simp only [List.length_append] at he
    have := mx_eq_of_overlap K.ax mx1 oc1 mx2 (p := P₁.length + x₁.length) (by omega) (by omega)
      (by omega) (by omega)
    omega
  · obtain ⟨P₂, x₂, k₂, y₂, S₂, c₂, ho₂, rfl, hx⟩ := hS
    have hlt := TC.occ_start_lt K hs hnd hbef ho₂ ho
    have e := TState.occ_word ho₂
    rw [hw] at e
    have := congrArg List.length e
    simp only [List.length_append] at this
    omega

end Gap

section Clean

variable {C : RankCtx α} {θ : ℕ} {A : List α}

theorem clean_ofWord (hC : C.Axioms) (H : C.WordHyp θ A) {i l : ℕ} {c : List α}
    (hc : Oc C A i l c)
    (hout : ∀ d ∈ (TState.ofWord C θ A).labels, ∀ P x k y S b,
      (TState.ofWord C θ A).Occ C d P x k y S b →
        ¬ (P.length ≤ i ∧ i + l ≤ P.length + (x ++ k ++ y).length)) :
    l < θ * c.length := by
  by_contra hcon
  have hθ := H.θ_low
  have hcl := (hC.root_primitive c hc.1).length_pos
  have hil := hc.2.1
  have hW := seg_split hil
  obtain ⟨P₀, x, w, S₀, hP, hS, hM⟩ := C.exists_maxOcc ⟨c, hc.1, hc.2.2⟩ (A.take i)
    (A.drop (i + l))
  obtain ⟨c', hc', hfc'⟩ := hM.1
  have hsl : (seg A i l).length = l := seg_length hil
  have hτθ : (C.τ + 1) * c.length ≤ θ * c.length := Nat.mul_le_mul_right _ (by omega)
  have hτl : (C.τ + 1) * c.length ≤ (seg A i l).length := by rw [hsl]; omega
  have hcc : c'.length = c.length := by
    have hsub : seg A i l <:+: x ++ seg A i l ++ w := ⟨x, w, rfl⟩
    exact hC.root_length_eq hc.1 hc' hc.2.2 (S47.frac_sub hfc' hsub) hτl
  have hA : A = P₀ ++ (x ++ seg A i l ++ w) ++ S₀ := by
    conv_lhs => rw [hW]
    rw [hP, hS]
    simp [List.append_assoc]
  have hlong : C.LongOcc θ A P₀ (x ++ seg A i l ++ w) S₀ :=
    ⟨hA, hM, c', hc', hfc', by
      rw [hcc]
      simp only [List.length_append]
      omega⟩
  obtain ⟨hm, x', k', y', b', hu, ho⟩ := TState.ofWord_occ_of_long hC H hlong
  apply hout _ hm P₀ x' k' y' S₀ b' ho
  have hPl : (A.take i).length = i := by rw [List.length_take]; omega
  have e1 := congrArg List.length hP
  have e2 := congrArg List.length hu
  rw [hPl, List.length_append] at e1
  simp only [List.length_append] at e2 ⊢
  rw [hsl] at e2
  constructor <;> omega

end Clean

section Main

variable {C : RankCtx α}

def eraseO [DecidableEq ι] (o : Option ι) (γ : List ι) : List ι :=
  match o with
  | none => γ
  | some b => γ.erase b

theorem eraseO_nodup [DecidableEq ι] (o : Option ι) {γ : List ι} (h : γ.Nodup) :
    (eraseO o γ).Nodup := by
  cases o with
  | none => exact h
  | some b => exact h.erase b

theorem eraseO_sub [DecidableEq ι] (o : Option ι) {γ : List ι} {a : ι} (h : a ∈ eraseO o γ) :
    a ∈ γ := by
  cases o with
  | none => exact h
  | some b => exact List.mem_of_mem_erase h

theorem eraseO_mem [DecidableEq ι] {o : Option ι} {γ : List ι} {a : ι} (h : a ∈ γ)
    (hne : o ≠ some a) : a ∈ eraseO o γ := by
  cases o with
  | none => exact h
  | some b =>
    exact (List.mem_erase_of_ne (fun e => hne (by rw [e]))).mpr h

theorem not_mem_eraseO [DecidableEq ι] {γ : List ι} (hγ : γ.Nodup) {o : Option ι} {b : ι}
    (hb : o = some b) : b ∉ eraseO o γ := by
  subst hb
  exact not_mem_erase_self hγ b

theorem not_mem_eraseO_erase [DecidableEq ι] {γ : List ι} (hγ : γ.Nodup) {o : Option ι}
    {b₁ b₂ : ι} (hb : o = some b₂) : b₂ ∉ (eraseO o γ).erase b₁ :=
  fun h => not_mem_eraseO hγ hb (List.mem_of_mem_erase h)

theorem stepR [DecidableEq ι] (K : TC.Std C) {s : TState ι α} (hs : s.InvG C)
    (hnd : s.labels.Nodup) (hBd : s.Bounded C) {γ : List ι} (hγ : γ.Nodup)
    {i l : ℕ} {c : List α} (hM : Mx C (s.run C γ).word i l) (hc : Oc C (s.run C γ).word i l c)
    (hlong : (C.S + C.τ + 1) * c.length ≤ l) {o₂ : Option ι}
    (ho₂ : ∀ b₂, o₂ = some b₂ → b₂ ∈ s.labels ∧ ∀ j m, PSideAt C s γ b₂ j m → i < j) :
    ∃ l₁ Lc, l₁ ≤ l ∧ l < l₁ + (C.S + C.τ + 1) * c.length ∧ i + l₁ ≤ Lc ∧
      Lc ≤ (s.run C γ).word.length ∧ Lc ≤ (s.run C (eraseO o₂ γ)).word.length ∧
      (s.run C γ).word.take Lc = (s.run C (eraseO o₂ γ)).word.take Lc ∧
      Oc C (s.run C (eraseO o₂ γ)).word i l₁ c ∧
      (∀ b₂, o₂ = some b₂ → ∀ P x k y S c', (s.run C (eraseO o₂ γ)).Occ C b₂ P x k y S c' →
        Lc ≤ P.length) := by
  have hil := hM.1
  have hcl := (K.ax.root_primitive c hc.1).length_pos
  have e3 : (C.S + C.τ + 1) * c.length = C.S * c.length + (C.τ + 1) * c.length := by ring
  have hG0 : 0 < (C.S + C.τ + 1) * c.length := Nat.mul_pos (by omega) hcl
  cases o₂ with
  | none =>
    exact ⟨l, (s.run C γ).word.length, le_rfl, by omega, hil, le_rfl, le_rfl, rfl, hc,
      fun b₂ hb => by simp at hb⟩
  | some b₂ =>
    obtain ⟨hb₂l, hlt⟩ := ho₂ b₂ rfl
    by_cases hb₂ : b₂ ∈ γ
    ·
      simp only [eraseO]
      obtain ⟨P₀, x₀, k₀, y₀, S₀, c₀, h₀⟩ := TState.occ_exists hs hb₂l
      obtain ⟨z, P, x, k, y, S, c₂, P', S', ho, hh⟩ := TState.hatAt_exists K.ax K.S1 K.Sle K.τS
        hs hnd (hγ.erase b₂) (not_mem_erase_self hγ b₂) h₀ (hBd b₂ hb₂l P₀ x₀ k₀ y₀ S₀ c₀ h₀)
      have hps : PSideAt C s γ b₂ P'.length z.length := by
        simp only [PSideAt, hb₂, ↓reduceIte]
        exact ⟨P, x, k, y, S, c₂, P', z, S', ho, hh, rfl, rfl⟩
      have hij := hlt _ _ hps
      have hs₁ := TState.invG_run K.ax K.S1 K.Sle K.τS (γ.erase b₂) s hs
      have hbd := occ_bound_run K hs hnd hBd (hγ.erase b₂) (not_mem_erase_self hγ b₂) ho
      obtain ⟨a, L', D₁, D₃, v', E₂, E₃, R', x₁, w₁, ha, hal, hfv, hv', sD, -, hP, hS, hW₁, hL,
        -, hz, hMz, hW₂⟩ := hat_pic K hs₁ ho hbd hh
      have hrun := run_erase_step K hs hγ hb₂
      rw [← hrun] at hW₁ hW₂
      set W := (s.run C γ).word with hWdef
      have hMx := mx_of hW₂ hMz
      have lL := congrArg List.length hL
      have lz := congrArg List.length hz
      simp only [List.length_append] at lL lz
      have hWl := congrArg List.length hW₁
      simp only [List.length_append] at hWl
      have hvW : W = (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
        rw [hW₁]
        simp [List.append_assoc]
      have ocv := oc_of hvW (K.ax.root_inv a ha) hfv
      have hbl : (winv C.inv a).length = a.length := winv_length _ _
      simp only [List.length_append] at ocv
      have hend : i + l < L'.length + D₃.length + (C.τ + 1) * c.length := by
        by_contra hcon
        by_cases hbig : L'.length + D₃.length + v'.length ≤ i + l
        · have hca := root_len_of_inside K.ax ocv hc (by omega) hbig
            (by rw [hbl]; exact hv')
          rw [hbl] at hca
          have := mx_eq_of_overlap K.ax hM hc hMx (p := L'.length + D₃.length) (by omega)
            (by omega) (by omega) (by rw [hca]; omega)
          omega
        · have := mx_eq_of_overlap K.ax hM hc hMx (p := L'.length + D₃.length) (by omega)
            (by omega) (by omega) (by omega)
          omega
      have hWD : W = L' ++ D₃ ++ (v' ++ E₃ ++ R') := by
        rw [hW₁]
        simp [List.append_assoc]
      have tail : ∀ q, L'.length ≤ q → i ≤ q → q ≤ i + l →
          i + l - q < (C.S + C.τ + 1) * c.length := by
        intro q hq1 hq2 hq3
        by_cases hq4 : q ≤ L'.length + D₃.length
        · have h5 := short_in hWD sD (hc.piece (j := q)
            (m := min (i + l) (L'.length + D₃.length) - q) hq2 (by omega)) hq1 (by omega)
          omega
        · omega
      have hiL : i < L'.length := by
        by_contra hcon
        have := tail i (by omega) le_rfl (by omega)
        omega
      refine ⟨min l (L'.length - i), L'.length, by omega, ?_, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · by_cases hlL : l ≤ L'.length - i
        · rw [min_eq_left hlL]
          omega
        · have := tail (i + min l (L'.length - i)) (by omega) (by omega) (by omega)
          omega
      · rw [TState.occ_word ho, hP]
        simp only [List.length_append]
        omega
      · rw [hW₁, TState.occ_word ho, hP, hS]
        simp [List.append_assoc]
      · have hc' := hc.piece (j := i) (m := min l (L'.length - i)) le_rfl (by omega)
        have hlen : L'.length ≤ (s.run C (γ.erase b₂)).word.length := by
          rw [TState.occ_word ho, hP]
          simp only [List.length_append]
          omega
        refine ⟨hc.1, by omega, ?_⟩
        rw [← seg_common_prefix (L := L'.length) (W := W) (by
          rw [hW₁, TState.occ_word ho, hP, hS]; simp [List.append_assoc]) (by omega) hlen
          (by omega)]
        exact hc'.2.2
      · intro b hb P₂ x₂ k₂ y₂ S₂ c₂' ho₂'
        have hbb : b = b₂ := Option.some.inj hb.symm
        subst hbb
        rw [(TState.occ_unique K.ax ho₂' ho).1, hP]
        simp only [List.length_append]
        omega
    ·
      have he : eraseO (some b₂) γ = γ := List.erase_of_not_mem hb₂
      rw [he]
      have hs' := TState.invG_run K.ax K.S1 K.Sle K.τS γ s hs
      obtain ⟨P, x, k, y, S, c₂, ho⟩ :=
        TState.occ_exists hs' (TState.mem_labels_run C γ s hb₂ hb₂l)
      have hps : PSideAt C s γ b₂ P.length (x ++ k ++ y).length := by
        simp only [PSideAt, hb₂, ↓reduceIte]
        exact ⟨P, x, k, y, S, c₂, ho, rfl, rfl⟩
      have hij := hlt _ _ hps
      obtain ⟨hM₂, hc₂, hfc₂, -⟩ := occAux_data _ _ _ ho
      have hW := TState.occ_word ho
      have hov := mx_overlap_lt K.ax hM hc (mx_of hW hM₂) (oc_of hW hc₂ hfc₂) hij
      have hmin : (C.τ + 1) * min c.length c₂.length ≤ (C.τ + 1) * c.length :=
        Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
      have hPl : P.length ≤ (s.run C γ).word.length := by
        rw [hW]
        simp only [List.length_append]
        omega
      refine ⟨min l (P.length - i), P.length, by omega, by omega, by omega, hPl, hPl, rfl,
        hc.piece le_rfl (by omega), ?_⟩
      intro b hb P₂ x₂ k₂ y₂ S₂ c₂' ho₂'
      have hbb : b = b₂ := Option.some.inj hb.symm
      subst hbb
      rw [(TState.occ_unique K.ax ho₂' ho).1]

theorem eraseO_erase [DecidableEq ι] (o : Option ι) (γ : List ι) (b : ι) :
    eraseO o (γ.erase b) = (eraseO o γ).erase b := by
  cases o with
  | none => rfl
  | some b₂ => exact List.erase_comm b b₂

theorem left_keep [DecidableEq ι] (K : TC.Std C) {s : TState ι α} (hs : s.InvG C)
    (hnd : s.labels.Nodup) {σ : List ι} (hσ : σ.Nodup) {b₁ : ι} (hb₁ : b₁ ∉ σ)
    {o₂ : Option ι} (ho₂ : ∀ b₂, o₂ = some b₂ → Before b₁ b₂ s.labels)
    {P x k y S c : List α} (ho : (s.run C (eraseO o₂ σ)).Occ C b₁ P x k y S c) :
    ∃ y' S' c', (s.run C σ).Occ C b₁ P x k y' S' c' := by
  cases o₂ with
  | none => exact ⟨y, S, c, ho⟩
  | some b₂ =>
    by_cases hb₂ : b₂ ∈ σ
    · rw [run_erase_step K hs hσ hb₂]
      have hbef := TState.before_run C (σ.erase b₂) s (fun h => hb₁ (List.mem_of_mem_erase h))
        (not_mem_erase_self hσ b₂) (ho₂ b₂ rfl)
      obtain ⟨y', S', c', h', -⟩ := TC.occ_step_keep_left K
        (TState.invG_run K.ax K.S1 K.Sle K.τS _ s hs) (TState.labels_run_nodup C _ s hnd) hbef
        ho
      exact ⟨y', S', c', h'⟩
    · have e : eraseO (some b₂) σ = σ := List.erase_of_not_mem hb₂
      rw [e] at ho
      exact ⟨y, S, c, ho⟩

theorem noov_transfer (hC : C.Axioms) {W T : List α} {i l l₁ Lc jz mz m p : ℕ} {c d : List α}
    (hM : Mx C W i l) (hc : Oc C W i l c) (hpre : W.take Lc = T.take Lc) (hLW : Lc ≤ W.length)
    (hLT : Lc ≤ T.length) (hZ : Oc C T jz mz d) (hji : jz < i) (hPS : Mx C W jz m)
    (hl₁ : l₁ ≤ l) (hiL : i + l₁ ≤ Lc) (hp : i ≤ p)
    (hp1 : p + (C.τ + 1) * c.length ≤ i + l₁) (hp2 : p + (C.τ + 1) * c.length ≤ jz + mz) :
    False := by
  have hZ' : Oc C W jz (min mz (Lc - jz)) d := by
    refine ⟨hZ.1, by omega, ?_⟩
    rw [seg_common_prefix hpre hLW hLT (by omega)]
    exact (hZ.piece le_rfl (by omega)).2.2
  have hm := mx_prefix hPS hZ'
  have := mx_eq_of_overlap hC hM hc hPS (p := p) hp (by omega) (by omega) (by omega)
  omega

theorem stepL [DecidableEq ι] (K : TC.Std C) {s : TState ι α} (hs : s.InvG C)
    (hnd : s.labels.Nodup) (hBd : s.Bounded C) {γ : List ι} (hγ : γ.Nodup)
    {o₁ o₂ : Option ι} (hcon : Consec s.labels o₁ o₂)
    {i l : ℕ} {c : List α} (hM : Mx C (s.run C γ).word i l) (hc : Oc C (s.run C γ).word i l c)
    (hreg1 : ∀ b₁, o₁ = some b₁ → ∀ j m, PSideAt C s γ b₁ j m → j < i)
    {l₁ Lc : ℕ} (hl₁l : l₁ ≤ l) (hl₁ : (C.S + C.τ + 1) * c.length ≤ l₁) (hiLc : i + l₁ ≤ Lc)
    (hLW : Lc ≤ (s.run C γ).word.length) (hLt : Lc ≤ (s.run C (eraseO o₂ γ)).word.length)
    (hpre : (s.run C γ).word.take Lc = (s.run C (eraseO o₂ γ)).word.take Lc)
    (hc₁ : Oc C (s.run C (eraseO o₂ γ)).word i l₁ c)
    (hR : ∀ b₂, o₂ = some b₂ → ∀ P x k y S c', (s.run C (eraseO o₂ γ)).Occ C b₂ P x k y S c' →
      Lc ≤ P.length) :
    ∃ i₂ l₂, l₁ < l₂ + (C.S + C.τ + 1) * c.length ∧
      Oc C (s.run C (eraseO o₁ (eraseO o₂ γ))).word i₂ l₂ c ∧
      (∀ b₁, o₁ = some b₁ → ∀ P x k y S c',
        (s.run C (eraseO o₁ (eraseO o₂ γ))).Occ C b₁ P x k y S c' →
          P.length + (x ++ k ++ y).length ≤ i₂) ∧
      (∀ b₂, o₂ = some b₂ → ∀ P x k y S c',
        (s.run C (eraseO o₁ (eraseO o₂ γ))).Occ C b₂ P x k y S c' →
          i₂ + l₂ ≤ max i₂ P.length) := by
  have hcl := (K.ax.root_primitive c hc.1).length_pos
  have e3 : (C.S + C.τ + 1) * c.length = C.S * c.length + (C.τ + 1) * c.length := by ring
  have hG0 : 0 < (C.S + C.τ + 1) * c.length := Nat.mul_pos (by omega) hcl
  have hρ₂ := eraseO_nodup o₂ hγ
  have rb_same : ∀ (t : TState ι α) (i₂ l₂ : ℕ), t = s.run C (eraseO o₂ γ) → i₂ + l₂ ≤ Lc →
      ∀ b₂, o₂ = some b₂ → ∀ P x k y S c', t.Occ C b₂ P x k y S c' →
        i₂ + l₂ ≤ max i₂ P.length := by
    intro t i₂ l₂ ht hle b₂ hb₂ P x k y S c' ho
    subst ht
    have h1 := hR b₂ hb₂ P x k y S c' ho
    omega
  cases o₁ with
  | none =>
    refine ⟨i, l₁, by omega, hc₁, fun b hb => by simp at hb, ?_⟩
    exact rb_same _ i l₁ rfl hiLc
  | some b₁ =>
    have hb₁l : b₁ ∈ s.labels := hcon.1 b₁ rfl
    have hbef : ∀ b₂, o₂ = some b₂ → Before b₁ b₂ s.labels :=
      fun b₂ hb₂ => before_of_succOf _ (hcon.2.2.1 b₁ b₂ rfl hb₂)
    have hb12 : o₂ ≠ some b₁ := by
      intro e
      exact before_ne _ hnd (hbef b₁ e) rfl
    have hreg := hreg1 b₁ rfl
    set W := (s.run C γ).word with hWdef
    by_cases hb₁ : b₁ ∈ γ
    ·
      rw [show eraseO (some b₁) (eraseO o₂ γ) = (eraseO o₂ γ).erase b₁ from rfl]
      have hb₁ρ : b₁ ∈ eraseO o₂ γ := eraseO_mem hb₁ hb12
      have hrun := run_erase_step K hs hρ₂ hb₁ρ
      set t₀ := s.run C ((eraseO o₂ γ).erase b₁) with ht₀
      have ht₀s : t₀.InvG C := TState.invG_run K.ax K.S1 K.Sle K.τS _ s hs
      have hb₁n : b₁ ∉ (eraseO o₂ γ).erase b₁ := not_mem_erase_self hρ₂ b₁
      obtain ⟨P₀, x₀, k₀, y₀, S₀, c₀, h₀⟩ := TState.occ_exists hs hb₁l
      obtain ⟨h, P, x, k, y, S, cb, P', S', ho, hh⟩ := TState.hatAt_exists K.ax K.S1 K.Sle K.τS
        hs hnd (hρ₂.erase b₁) hb₁n h₀ (hBd b₁ hb₁l P₀ x₀ k₀ y₀ S₀ c₀ h₀)
      have hbd := occ_bound_run K hs hnd hBd (hρ₂.erase b₁) hb₁n ho
      obtain ⟨hMo, hcb, hfcb, hkcb⟩ := occAux_data _ _ _ ho
      obtain ⟨a, L', D₁, D₃, v', E₂, E₃, R', x₁, w₁, ha, hal, hfv, hv', -, sE, hP, hS, hW₁, hL,
        -, hz, hMz, hW₂⟩ := hat_pic K ht₀s ho hbd hh
      rw [← hrun] at hW₁ hW₂
      have hj : P'.length < i := by
        have ho' : t₀.Occ C b₁ P x k y S cb := ho
        rw [ht₀, ← eraseO_erase] at ho'
        obtain ⟨y', S'', c'', ho''⟩ := left_keep K hs hnd (hγ.erase b₁)
          (not_mem_erase_self hγ b₁) hbef ho'
        obtain ⟨j, m, hps⟩ := psideAt_exists K hs hnd hBd hγ hb₁l
        have hps' := hps
        simp only [PSideAt, hb₁, ↓reduceIte] at hps'
        obtain ⟨P₃, x₃, k₃, y₃, S₃, c₃, P₄, z₄, S₄, ho₃, hh₃, rfl, -⟩ := hps'
        obtain ⟨e1, e2, e3', e4, e5, e6⟩ := TState.occ_unique K.ax ho'' ho₃
        subst e1 e2 e3' e4 e5
        have hbd₃ := occ_bound_run K hs hnd hBd (hγ.erase b₁) (not_mem_erase_self hγ b₁) ho₃
        obtain ⟨-, hc'', hfc'', -⟩ := occAux_data _ _ _ ho''
        have e7 : c''.length = cb.length := K.ax.root_length_eq hcb hc''
          (RankCtx.fracPower_core hfcb) (RankCtx.fracPower_core hfc'') hkcb
        rw [e6, e7] at hbd₃
        have := TC.hat_same_start K.ax hcb hfcb hkcb hbd hbd₃ hh hh₃
        rw [this]
        exact hreg _ _ hps
      have hPS : ∃ m, Mx C W P'.length m := by
        obtain ⟨j, m, hps⟩ := psideAt_exists K hs hnd hBd hγ hb₁l
        have hps' := hps
        simp only [PSideAt, hb₁, ↓reduceIte] at hps'
        obtain ⟨P₃, x₃, k₃, y₃, S₃, c₃, P₄, z₄, S₄, ho₃, hh₃, hj₃, -⟩ := hps'
        have ho' : t₀.Occ C b₁ P x k y S cb := ho
        rw [ht₀, ← eraseO_erase] at ho'
        obtain ⟨y', S'', c'', ho''⟩ := left_keep K hs hnd (hγ.erase b₁)
          (not_mem_erase_self hγ b₁) hbef ho'
        obtain ⟨e1, e2, e3', e4, e5, e6⟩ := TState.occ_unique K.ax ho'' ho₃
        subst e1 e2 e3' e4 e5
        have hbd₃ := occ_bound_run K hs hnd hBd (hγ.erase b₁) (not_mem_erase_self hγ b₁) ho₃
        obtain ⟨-, hc'', hfc'', -⟩ := occAux_data _ _ _ ho''
        have e7 : c''.length = cb.length := K.ax.root_length_eq hcb hc''
          (RankCtx.fracPower_core hfcb) (RankCtx.fracPower_core hfc'') hkcb
        rw [e6, e7] at hbd₃
        have := TC.hat_same_start K.ax hcb hfcb hkcb hbd hbd₃ hh hh₃
        refine ⟨m, ?_⟩
        rw [this, ← hj₃]
        exact (psideAt_spec K hs hnd hBd hγ hps).1
      obtain ⟨mP, hMP⟩ := hPS
      obtain ⟨d, hd, hfd⟩ := hMz.1
      have ocH := oc_of hW₂ hd hfd
      have lL := congrArg List.length hL
      have lz := congrArg List.length hz
      have lW₁ := congrArg List.length hW₁
      simp only [List.length_append] at lL lz lW₁ ocH
      have hLt' : Lc ≤ (s.run C (eraseO o₂ γ)).word.length := hLt
      have noov : ∀ q, i ≤ q → q + (C.τ + 1) * c.length ≤ i + l₁ →
          q + (C.τ + 1) * c.length ≤ P'.length + h.length → False := fun q hq h1 h2 =>
        noov_transfer K.ax hM hc hpre hLW hLt ocH hj hMP hl₁l hiLc hq h1 h2
      have hvW : (s.run C (eraseO o₂ γ)).word = (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
        rw [hW₁]
        simp [List.append_assoc]
      have ocv := oc_of hvW (K.ax.root_inv a ha) hfv
      have hbl : (winv C.inv a).length = a.length := winv_length _ _
      simp only [List.length_append] at ocv
      have hp0 : L'.length + D₃.length ≤ i := by
        by_contra hcon'
        by_cases hq : i + l₁ ≤ L'.length + D₃.length + v'.length
        · exact noov i le_rfl (by omega) (by omega)
        · have hca := root_len_of_inside K.ax ocv hc₁ (by omega) (by omega)
            (by rw [hbl]; exact hv')
          rw [hbl] at hca
          exact noov (L'.length + D₃.length) (by omega) (by rw [hca]; omega) (by rw [hca]; omega)
      have hp1 : L'.length + D₃.length + v'.length < i + (C.τ + 1) * c.length := by
        by_contra hcon'
        exact noov i le_rfl (by omega) (by omega)
      have hWE : (s.run C (eraseO o₂ γ)).word = (L' ++ D₃ ++ v') ++ E₃ ++ R' := by
        rw [hW₁]
      have hE3 : L'.length + D₃.length + v'.length + E₃.length < i + l₁ := by
        by_contra hcon'
        have h5 := short_in hWE sE (hc₁.piece (j := max i (L'.length + D₃.length + v'.length))
          (m := i + l₁ - max i (L'.length + D₃.length + v'.length)) (by omega) (by omega))
          (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
        omega
      have hloss : max i (L'.length + D₃.length + v'.length + E₃.length) - i <
          (C.S + C.τ + 1) * c.length := by
        by_cases hie : L'.length + D₃.length + v'.length + E₃.length ≤ i
        · omega
        · have h5 := short_in hWE sE (hc₁.piece (j := max i (L'.length + D₃.length + v'.length))
            (m := L'.length + D₃.length + v'.length + E₃.length -
              max i (L'.length + D₃.length + v'.length)) (by omega) (by omega))
            (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
          omega
      set e := L'.length + D₃.length + v'.length + E₃.length with he
      set X₀ := L' ++ D₁ ++ (x ++ k ++ y) ++ E₂ with hX₀
      have hW₀ : t₀.word = X₀ ++ R' := by
        rw [TState.occ_word ho, hP, hS]
        simp [hX₀, List.append_assoc]
      have hW₁' : (s.run C (eraseO o₂ γ)).word = (L' ++ D₃ ++ v' ++ E₃) ++ R' := hW₁
      have hX₁l : (L' ++ D₃ ++ v' ++ E₃).length = e := by
        simp only [List.length_append]
        omega
      have lX₀ : X₀.length = L'.length + D₁.length + (x ++ k ++ y).length + E₂.length := by
        simp only [hX₀, List.length_append]
      have lW₀ := congrArg List.length hW₀
      rw [List.length_append] at lW₀
      have hcs := seg_common_suffix (X := L' ++ D₃ ++ v' ++ E₃) (X' := X₀) (R := R')
        (i := max i e) (l := i + l₁ - max i e) (by omega)
      refine ⟨max i e - e + X₀.length, i + l₁ - max i e, by omega, ?_, ?_, ?_⟩
      · refine ⟨hc.1, by rw [lW₀]; omega, ?_⟩
        have hpc := (hc₁.piece (j := max i e) (m := i + l₁ - max i e) (by omega) (by omega)).2.2
        rw [hW₁', hcs, hX₁l] at hpc
        rw [hW₀]
        exact hpc
      · intro b hb P₉ x₉ k₉ y₉ S₉ c₉ ho₉
        have hbb : b = b₁ := Option.some.inj hb.symm
        subst hbb
        obtain ⟨e1, e2, e3', e4, -, -⟩ := TState.occ_unique K.ax ho₉ ho
        subst e1 e2 e3' e4
        rw [hP]
        simp only [List.length_append] at lX₀ ⊢
        omega
      · intro b₂ hb₂ P₉ x₉ k₉ y₉ S₉ c₉ ho₉
        have hbef₂ : Before b₁ b₂ t₀.labels :=
          TState.before_run C _ s hb₁n (not_mem_eraseO_erase hγ hb₂) (hbef b₂ hb₂)
        have hne : b₂ ≠ b₁ := (before_ne _ hnd (hbef b₂ hb₂)).symm
        obtain ⟨P₇, x₇, y₇, S₇, c₇, ho₇, hc₇, -, -, -, -⟩ :=
          TState.occ_step K.ax K.S1 K.Sle K.τS hne t₀ ht₀s ho₉
        obtain ⟨P₈, x₈, c₈, ho₈, -⟩ := TC.occ_step_keep_right K ht₀s
          (TState.labels_run_nodup C _ s hnd) hbef₂ ho₉
        obtain ⟨-, -, -, ey, eS, -⟩ := TState.occ_unique K.ax ho₇ ho₈
        rw [ey, eS] at ho₇
        rw [← hrun] at ho₇
        have hLc := hR b₂ hb₂ P₇ x₇ k₉ y₉ S₉ c₇ ho₇
        have hw₇ := TState.occ_word ho₇
        have hw₉ := TState.occ_word ho₉
        have lt₁ := congrArg List.length hw₇
        have lt₀ := congrArg List.length hw₉
        rw [hW₁'] at lt₁
        rw [hW₀] at lt₀
        simp only [List.length_append] at lt₁ lt₀ hX₁l
        obtain ⟨hM₉, hc₉, hfc₉, hkc₉⟩ := occAux_data _ _ _ ho₉
        obtain ⟨hM₇, hc₇', hfc₇, -⟩ := occAux_data _ _ _ ho₇
        have hc₉l := (K.ax.root_primitive c₉ hc₉).length_pos
        have hcs : X₀.length ≤ P₉.length + x₉.length := by
          by_contra hcon'
          omega
        have hP₇ : P₇.length ≤ max P₉.length X₀.length - X₀.length + e := by
          by_contra hcon'
          have oc₉ := (oc_of hw₉ hc₉ hfc₉).piece (j := max P₉.length X₀.length)
            (m := P₉.length + x₉.length + k₉.length - max P₉.length X₀.length) (by omega)
            (by simp only [List.length_append]; omega)
          have hcs' := seg_common_suffix (X := X₀) (X' := L' ++ D₃ ++ v' ++ E₃) (R := R')
            (i := max P₉.length X₀.length)
            (l := P₉.length + x₉.length + k₉.length - max P₉.length X₀.length) (le_max_right _ _)
          have hX₁e : (L' ++ D₃ ++ v' ++ E₃).length = e := by
            simp only [List.length_append]
            omega
          rw [← hW₀, ← hW₁', hX₁e] at hcs'
          have ocY : Oc C (s.run C (eraseO o₂ γ)).word (max P₉.length X₀.length - X₀.length + e)
              (P₉.length + x₉.length + k₉.length - max P₉.length X₀.length) c₉ :=
            ⟨hc₉, by omega, by rw [← hcs']; exact oc₉.2.2⟩
          exact mx_no_left_ext (mx_of hw₇ hM₇) (oc_of hw₇ hc₇' hfc₇) ocY hc₉l hc₇.symm
            (by omega) (by omega)
            (by (try simp only [List.length_append]); omega)
        omega
    ·
      have hb₁ρ : b₁ ∉ eraseO o₂ γ := fun h => hb₁ (eraseO_sub o₂ h)
      have he : eraseO (some b₁) (eraseO o₂ γ) = eraseO o₂ γ := List.erase_of_not_mem hb₁ρ
      rw [he]
      have ht₁ := TState.invG_run K.ax K.S1 K.Sle K.τS (eraseO o₂ γ) s hs
      obtain ⟨P, x, k, y, S, cb, ho⟩ :=
        TState.occ_exists ht₁ (TState.mem_labels_run C _ s hb₁ρ hb₁l)
      obtain ⟨hMo, hcb, hfcb, hkcb⟩ := occAux_data _ _ _ ho
      have hj : P.length < i := by
        obtain ⟨y', S', c', ho'⟩ := left_keep K hs hnd hγ hb₁ hbef ho
        obtain ⟨j, m, hps⟩ := psideAt_exists K hs hnd hBd hγ hb₁l
        have hps' := hps
        simp only [PSideAt, hb₁, ↓reduceIte] at hps'
        obtain ⟨P₃, x₃, k₃, y₃, S₃, c₃, ho₃, rfl, -⟩ := hps'
        rw [(TState.occ_unique K.ax ho' ho₃).1]
        exact hreg _ _ hps
      have hMP : ∃ m, Mx C W P.length m := by
        obtain ⟨y', S', c', ho'⟩ := left_keep K hs hnd hγ hb₁ hbef ho
        obtain ⟨j, m, hps⟩ := psideAt_exists K hs hnd hBd hγ hb₁l
        have hps' := hps
        simp only [PSideAt, hb₁, ↓reduceIte] at hps'
        obtain ⟨P₃, x₃, k₃, y₃, S₃, c₃, ho₃, hj₃, -⟩ := hps'
        refine ⟨m, ?_⟩
        rw [(TState.occ_unique K.ax ho' ho₃).1, ← hj₃]
        exact (psideAt_spec K hs hnd hBd hγ hps).1
      obtain ⟨mP, hMP⟩ := hMP
      have hW := TState.occ_word ho
      have ocZ := oc_of hW hcb hfcb
      have hend : P.length + (x ++ k ++ y).length < i + (C.τ + 1) * c.length := by
        by_contra hcon'
        exact noov_transfer K.ax hM hc hpre hLW hLt ocZ hj hMP hl₁l hiLc le_rfl (by omega)
          (by omega)
      refine ⟨max i (P.length + (x ++ k ++ y).length), i + l₁ - max i (P.length +
        (x ++ k ++ y).length), by omega, hc₁.piece (by omega) (by omega), ?_, ?_⟩
      · intro b hb P₉ x₉ k₉ y₉ S₉ c₉ ho₉
        have hbb : b = b₁ := Option.some.inj hb.symm
        subst hbb
        obtain ⟨e1, e2, e3', e4, -, -⟩ := TState.occ_unique K.ax ho₉ ho
        subst e1 e2 e3' e4
        omega
      · exact rb_same _ _ _ rfl (by omega)

theorem final_gap [DecidableEq ι] (K : TC.Std C) {s : TState ι α} (hs : s.InvG C)
    (hnd : s.labels.Nodup) {θ : ℕ} (hθ : 1 ≤ θ)
    (hclean : ∀ i l c, Oc C s.word i l c →
      (∀ d ∈ s.labels, ∀ P x k y S b, s.Occ C d P x k y S b →
        ¬ (P.length ≤ i ∧ i + l ≤ P.length + (x ++ k ++ y).length)) → l < θ * c.length)
    {o₁ o₂ : Option ι} (hcon : Consec s.labels o₁ o₂) {ρ : List ι}
    (hρo : ∀ ℓ ∈ ρ, o₁ ≠ some ℓ ∧ o₂ ≠ some ℓ) {i₂ l₂ : ℕ} {c : List α}
    (hc : Oc C (s.run C ρ).word i₂ l₂ c)
    (hleft : ∀ b₁, o₁ = some b₁ → ∀ P x k y S c', (s.run C ρ).Occ C b₁ P x k y S c' →
      P.length + (x ++ k ++ y).length ≤ i₂)
    (hright : ∀ b₂, o₂ = some b₂ → ∀ P x k y S c', (s.run C ρ).Occ C b₂ P x k y S c' →
      i₂ + l₂ ≤ max i₂ P.length) :
    l₂ < θ * c.length := by
  have hcl := (K.ax.root_primitive c hc.1).length_pos
  obtain ⟨G, yl, xl, hGs⟩ := gapSeg_exists K hs hnd hcon
  have hGt := gapSeg_run K ρ s hs hnd hGs hcon hρo
  obtain ⟨Q₁, Q₂, hws, hEs, hSs⟩ := hGs
  obtain ⟨T₁, T₂, hwt, hEt, hSt⟩ := hGt
  have hlt := congrArg List.length hwt
  simp only [List.length_append] at hlt
  have hil := hc.2.1
  have hL : T₁.length + yl ≤ i₂ := by
    cases o₁ with
    | none =>
      obtain ⟨h1, h2⟩ := hEt
      subst h1 h2
      simp
    | some b₁ =>
      obtain ⟨P, x, k, y, S, c', ho, rfl, hy⟩ := hEt
      have := hleft b₁ rfl P x k y S c' ho
      simp only [List.length_append] at this ⊢
      omega
  have hRt : xl ≤ T₁.length + G.length ∧ i₂ + l₂ ≤ max i₂ (T₁.length + G.length - xl) := by
    cases o₂ with
    | none =>
      obtain ⟨h1, h2⟩ := hSt
      subst h1 h2
      simp only [List.length_nil, Nat.add_zero] at hlt
      omega
    | some b₂ =>
      obtain ⟨P, x, k, y, S, c', ho, rfl, hx⟩ := hSt
      have hw2 := TState.occ_word ho
      rw [hwt] at hw2
      have l2 := congrArg List.length hw2
      simp only [List.length_append] at l2
      have hr := hright b₂ rfl P x k y S c' ho
      omega
  have hA : min l₂ (T₁.length + G.length - xl - i₂) < θ * c.length := by
    by_cases h0 : min l₂ (T₁.length + G.length - xl - i₂) = 0
    · rw [h0]
      exact Nat.mul_pos (by omega) hcl
    · set lA := min l₂ (T₁.length + G.length - xl - i₂) with hlA
      have hpc := hc.piece (j := i₂) (m := lA) le_rfl (by omega)
      have e1 : seg (s.run C ρ).word i₂ lA = seg G (i₂ - T₁.length) lA := by
        rw [hwt, List.append_assoc, seg_append_right (by omega), seg_append_left (by omega)]
      have e2 : seg s.word (Q₁.length + (i₂ - T₁.length)) lA = seg G (i₂ - T₁.length) lA := by
        rw [hws, List.append_assoc, seg_append_right (by omega), seg_append_left (by omega)]
        congr 1
        omega
      have hls := congrArg List.length hws
      simp only [List.length_append] at hls
      have hoc : Oc C s.word (Q₁.length + (i₂ - T₁.length)) lA c :=
        ⟨hc.1, by omega, by rw [e2, ← e1]; exact hpc.2.2⟩
      exact hclean _ _ _ hoc (gap_not_inside K hs hnd hcon hws hEs hSs (by omega) (by omega)
        (by omega))
  omega

theorem exists_last [DecidableEq ι] (Q : ι → Prop) :
    ∀ l : List ι, l.Nodup → (∃ b ∈ l, Q b) → ∃ b ∈ l, Q b ∧ ∀ d ∈ l, Before b d l → ¬ Q d := by
  intro l
  induction l with
  | nil => intro _ h; simp at h
  | cons a l ih =>
    intro hnd h
    obtain ⟨hal, hl⟩ := List.nodup_cons.mp hnd
    by_cases hex : ∃ b ∈ l, Q b
    · obtain ⟨b, hb, hQ, hlast⟩ := ih hl hex
      have hba : b ≠ a := fun e => hal (e ▸ hb)
      refine ⟨b, List.mem_cons_of_mem _ hb, hQ, fun d hd hbd => ?_⟩
      rw [before_cons_ne (Ne.symm hba)] at hbd
      exact hlast d (before_mem _ hbd).2 hbd
    · have hQa : Q a := by
        obtain ⟨b, hb, hQ⟩ := h
        rcases List.mem_cons.mp hb with e | e
        · rw [← e]; exact hQ
        · exact absurd ⟨b, e, hQ⟩ hex
      refine ⟨a, by simp, hQa, fun d hd had => ?_⟩
      rw [before_cons_self] at had
      exact fun hQd => hex ⟨d, had, hQd⟩

theorem exists_consec [DecidableEq ι] (Q : ι → Prop) (l : List ι) (hnd : l.Nodup) :
    ∃ o₁ o₂, Consec l o₁ o₂ ∧ (∀ b, o₁ = some b → Q b) ∧ (∀ b, o₂ = some b → ¬ Q b) := by
  by_cases hex : ∃ b ∈ l, Q b
  · obtain ⟨b₁, hb₁, hQ, hlast⟩ := exists_last Q l hnd hex
    refine ⟨some b₁, succOf b₁ l, ⟨fun b hb => ?_, fun b hb => succOf_mem _ hb,
      fun b b' hb hb' => ?_, fun d hd h1 h2 => ?_⟩, fun b hb => ?_, fun b hb => ?_⟩
    · rw [← Option.some.inj hb]; exact hb₁
    · rw [← Option.some.inj hb]; exact hb'
    · have hdb : d ≠ b₁ := fun e => h1 (by rw [e])
      rcases before_total l hd hb₁ hdb with e | e
      · exact Or.inl ⟨b₁, rfl, e⟩
      · right
        obtain ⟨q, hq⟩ := TC.exists_succ_of_before l e
        rcases before_of_succOf_before l hnd hq e with e' | e'
        · exact absurd (by rw [hq, e']) h2
        · exact ⟨q, hq, e'⟩
    · rw [← Option.some.inj hb]; exact hQ
    · exact hlast b (succOf_mem _ hb) (before_of_succOf _ hb)
  · refine ⟨none, l.head?, ⟨fun b hb => by simp at hb, fun b hb => List.mem_of_mem_head? hb,
      fun b b' hb => by simp at hb, fun d hd h1 h2 => ?_⟩, fun b hb => by simp at hb,
      fun b _ hQ => hex ⟨b, ?_, hQ⟩⟩
    · cases l with
      | nil => simp at hd
      | cons a t =>
        have hda : d ≠ a := fun e => h2 (by rw [e]; rfl)
        right
        refine ⟨a, rfl, ?_⟩
        rw [before_cons_self]
        rcases List.mem_cons.mp hd with e | e
        · exact absurd e hda
        · exact e
    · exact List.mem_of_mem_head? ‹_›

theorem untracked_bound [DecidableEq ι] (K : TC.Std C) {s : TState ι α} (hs : s.InvG C)
    (hnd : s.labels.Nodup) (hBd : s.Bounded C) {θ : ℕ} (hθ : 1 ≤ θ)
    (hclean : ∀ i l c, Oc C s.word i l c →
      (∀ d ∈ s.labels, ∀ P x k y S b, s.Occ C d P x k y S b →
        ¬ (P.length ≤ i ∧ i + l ≤ P.length + (x ++ k ++ y).length)) → l < θ * c.length)
    {γ : List ι} (hγ : γ.Nodup) {i l : ℕ} {c : List α} (hM : Mx C (s.run C γ).word i l)
    (hc : Oc C (s.run C γ).word i l c) (hlong : (θ + 2 * (C.S + C.τ + 1)) * c.length ≤ l) :
    ∃ b ∈ s.labels, PSideAt C s γ b i l := by
  by_contra hreg
  have hreg' : ∀ b ∈ s.labels, ¬ PSideAt C s γ b i l := fun b hb h => hreg ⟨b, hb, h⟩
  have hcl := (K.ax.root_primitive c hc.1).length_pos
  obtain ⟨o₁, o₂, hcon, hQ1, hQ2⟩ :=
    exists_consec (fun b => ∃ j m, PSideAt C s γ b j m ∧ j ≤ i) s.labels hnd
  have hreg1 : ∀ b₁, o₁ = some b₁ → ∀ j m, PSideAt C s γ b₁ j m → j < i := by
    intro b₁ hb₁ j m hps
    obtain ⟨j₀, m₀, hps₀, hj₀⟩ := hQ1 b₁ hb₁
    obtain ⟨rfl, rfl⟩ := psideAt_unique K hs hnd hBd hγ hps hps₀
    rcases Nat.lt_or_eq_of_le hj₀ with h | h
    · exact h
    · exfalso
      subst h
      have hm := mx_same_start hM (psideAt_spec K hs hnd hBd hγ hps).1
      subst hm
      exact hreg' b₁ (hcon.1 b₁ hb₁) hps
  have ho₂ : ∀ b₂, o₂ = some b₂ → b₂ ∈ s.labels ∧ ∀ j m, PSideAt C s γ b₂ j m → i < j := by
    intro b₂ hb₂
    refine ⟨hcon.2.1 b₂ hb₂, fun j m hps => ?_⟩
    by_contra hji
    exact hQ2 b₂ hb₂ ⟨j, m, hps, by omega⟩
  have e3 : (θ + 2 * (C.S + C.τ + 1)) * c.length =
      θ * c.length + 2 * ((C.S + C.τ + 1) * c.length) := by ring
  have hG : (C.S + C.τ + 1) * c.length ≤ l := by
    have : 0 ≤ θ * c.length := Nat.zero_le _
    omega
  obtain ⟨l₁, Lc, hl₁l, hll₁, hiLc, hLW, hLt, hpre, hc₁, hR⟩ :=
    stepR K hs hnd hBd hγ hM hc hG ho₂
  obtain ⟨i₂, l₂, hl₁₂, hc₂, hleft, hright⟩ := stepL K hs hnd hBd hγ hcon hM hc hreg1 hl₁l
    (by omega) hiLc hLW hLt hpre hc₁ hR
  have hρo : ∀ ℓ ∈ eraseO o₁ (eraseO o₂ γ), o₁ ≠ some ℓ ∧ o₂ ≠ some ℓ := by
    intro ℓ hℓ
    constructor
    · intro e
      exact not_mem_eraseO (eraseO_nodup o₂ hγ) e hℓ
    · intro e
      exact not_mem_eraseO hγ e (eraseO_sub o₁ hℓ)
  have hfin := final_gap K hs hnd hθ hclean hcon hρo hc₂ hleft hright
  omega

end Main

section Lemma519

variable {C : RankCtx α} {θ : ℕ} {A : List α}

theorem clean_ofWord' (hC : C.Axioms) (H : C.WordHyp θ A) :
    ∀ i l c, Oc C (TState.ofWord C θ A).word i l c →
      (∀ d ∈ (TState.ofWord C θ A).labels, ∀ P x k y S b,
        (TState.ofWord C θ A).Occ C d P x k y S b →
          ¬ (P.length ≤ i ∧ i + l ≤ P.length + (x ++ k ++ y).length)) → l < θ * c.length := by
  intro i l c hc hout
  rw [TState.ofWord_word] at hc
  exact clean_ofWord hC H hc hout

theorem untracked_ofWord (hC : C.Axioms) (H : C.WordHyp θ A) {γ : List ℕ} (hγ : γ.Nodup)
    {Pw w Sw c : List α} (hW : ((TState.ofWord C θ A).run C γ).word = Pw ++ w ++ Sw)
    (hM : C.MaxOcc Pw w Sw) (hc : c ∈ C.Root) (hf : FracPower c w)
    (hlong : (θ + 2 * (C.S + C.τ + 1)) * c.length ≤ w.length) :
    ∃ a ∈ (TState.ofWord C θ A).labels, (TState.ofWord C θ A).Side C γ a w c.length := by
  have K : TC.Std C := ⟨hC, H.S_pos, H.S_le, H.τ_le⟩
  have hθ := H.θ_low
  obtain ⟨b, hb, hps⟩ := untracked_bound K (TState.ofWord_invG hC H) (TState.ofWord_nodup hC H)
    (TState.ofWord_bounded hC H) (by omega) (clean_ofWord' hC H) hγ (mx_of hW hM)
    (oc_of hW hc hf) hlong
  obtain ⟨-, B, hside, d, hd, hdB, hfd, hτB⟩ := psideAt_spec K (TState.ofWord_invG hC H)
    (TState.ofWord_nodup hC H) (TState.ofWord_bounded hC H) hγ hps
  rw [seg_eq hW] at hside hfd
  have hcd : c.length = d.length := hC.root_length_eq hd hc hfd hf (by rw [hdB]; exact hτB)
  refine ⟨b, hb, ?_⟩
  rw [hcd, hdB]
  exact hside

theorem _root_.BurnsideOdd.RankCtx.gap519New_of_wordHyp (hC : C.Axioms) (H : C.WordHyp θ A) {G : ℕ}
    (hn : 2 * θ + 4 * C.S + 4 * C.τ + 4 ≤ C.n + G) (lam m : ℕ → ℕ) (tie : ℕ → Bool) :
    C.Gap519New θ G lam m tie A := by
  intro Pw w Sw c hW hM hc hf hbig
  have hcfg := SideSys.canCfg_cfg (TState.sys_ax hC H.S_pos H.S_le H.τ_le
    (TState.ofWord_invG hC H) (TState.ofWord_nodup hC H) (TState.ofWord_bounded hC H)) lam m tie
  have h1 := Nat.mul_le_mul_right c.length hn
  have e1 : (2 * θ + 4 * C.S + 4 * C.τ + 4) * c.length =
      2 * ((θ + 2 * (C.S + C.τ + 1)) * c.length) := by ring
  have e2 : (C.n + G) * c.length = C.n * c.length + G * c.length := by ring
  exact untracked_ofWord hC H hcfg.1 hW hM hc hf (by omega)

theorem _root_.BurnsideOdd.RankCtx.lemma_5_19_word' (hC : C.Axioms) (H : C.WordHyp θ A)
    {lam m : ℕ → ℕ} (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1)) (tie : ℕ → Bool)
    {G : ℕ} (hG : 4 * C.S + 2 * C.τ + 2 ≤ G) (hn : 2 * θ + 4 * C.S + 4 * C.τ + 4 ≤ C.n + G) :
    C.canR θ lam m tie A ∈ C.Can ∧
      ∀ Pw w Sw c, C.canR θ lam m tie A = Pw ++ w ++ Sw → C.MaxOcc Pw w Sw → c ∈ C.Root →
        FracPower c w → 2 * w.length < C.n * c.length + G * c.length :=
  C.lemma_5_19_word hC H hlam tie hG (RankCtx.gap519New_of_wordHyp hC H hn lam m tie)

theorem _root_.BurnsideOdd.RankCtx.canR_mem_SCan (hC : C.Axioms) (H : C.WordHyp θ A)
    {lam m : ℕ → ℕ} (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1)) (tie : ℕ → Bool)
    {G : ℕ} (hG : 4 * C.S + 2 * C.τ + 2 ≤ G) (hn : 2 * θ + 4 * C.S + 4 * C.τ + 4 ≤ C.n + G) :
    C.canR θ lam m tie A ∈ S47.SCan C ((C.n : ℚ) / 2 + (G : ℚ) / 2) := by
  obtain ⟨hcan, hb⟩ := RankCtx.lemma_5_19_word' hC H hlam tie hG hn
  refine ⟨hcan, ?_⟩
  have hκ : (C.τ : ℚ) + 1 ≤ (C.n : ℚ) / 2 + (G : ℚ) / 2 := by
    have : 2 * C.τ + 2 ≤ C.n + G := by omega
    have : (2 * C.τ + 2 : ℚ) ≤ C.n + G := by exact_mod_cast this
    linarith
  rw [S47.bounded_iff_max hC hκ]
  intro P w S hX hM c hc hf
  have h := hb P w S c hX hM hc hf
  have h' : (2 * w.length : ℚ) < C.n * c.length + G * c.length := by
    exact_mod_cast h
  have e : ((C.n : ℚ) / 2 + (G : ℚ) / 2) * c.length =
      ((C.n : ℚ) * c.length + G * c.length) / 2 := by ring
  rw [e]
  linarith

end Lemma519

end L519

end BurnsideOdd
