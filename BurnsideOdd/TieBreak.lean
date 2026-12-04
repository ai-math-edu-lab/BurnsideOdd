import BurnsideOdd.Prop520WordB
import BurnsideOdd.Lemma515

namespace BurnsideOdd

variable {α : Type*}

structure TBCut (α : Type*) where
  u₀ : List α
  v₀ : List α
  c : List α
  d : List α

namespace TBCut

def swap (inv : α → α) (K : TBCut α) : TBCut α :=
  ⟨K.v₀, K.u₀, winv inv K.c, winv inv K.d⟩

def inverse (inv : α → α) (K : TBCut α) : TBCut α :=
  ⟨winv inv K.u₀, winv inv K.v₀, winv inv K.d, winv inv K.c⟩

def IsCut (inv : α → α) (w : List α) (K : TBCut α) : Prop :=
  K.c.length ≤ 1 ∧ K.d.length ≤ 1 ∧ ∃ k, w.rotate k = K.u₀ ++ K.d ++ winv inv K.v₀ ++ K.c

theorem swap_swap {inv : α → α} (h : ∀ x, inv (inv x) = x) (K : TBCut α) :
    (K.swap inv).swap inv = K := by
  unfold swap
  rw [winv_winv h, winv_winv h]

variable [DecidableEq α]

def U (inv : α → α) (K : TBCut α) : Finset (List α) := sideSetU inv K.u₀ K.c K.d

def V (inv : α → α) (K : TBCut α) : Finset (List α) := sideSetV inv K.v₀ K.c K.d

theorem swap_U {inv : α → α} (h : ∀ x, inv (inv x) = x) (K : TBCut α) :
    (K.swap inv).U inv = K.V inv := by
  unfold U V swap sideSetU sideSetV
  simp only [winv_winv h]

theorem swap_V {inv : α → α} (h : ∀ x, inv (inv x) = x) (K : TBCut α) :
    (K.swap inv).V inv = K.U inv := by
  unfold U V swap sideSetU sideSetV
  simp only [winv_winv h]

theorem inverse_U {inv : α → α} (h : ∀ x, inv (inv x) = x) (K : TBCut α) :
    (K.inverse inv).U inv = K.U inv := by
  unfold U inverse sideSetU
  simp only [winv_winv h]
  ext w
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem inverse_V {inv : α → α} (h : ∀ x, inv (inv x) = x) (K : TBCut α) :
    (K.inverse inv).V inv = K.V inv := by
  unfold V inverse sideSetV
  simp only [winv_winv h]
  ext w
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

end TBCut

theorem tb_winv_rotate (inv : α → α) {l : List α} {k : ℕ} (hk : k ≤ l.length) :
    winv inv (l.rotate k) = (winv inv l).rotate (l.length - k) := by
  rw [List.rotate_eq_drop_append_take hk, winv_append]
  have e : winv inv l = winv inv (l.drop k) ++ winv inv (l.take k) := by
    rw [← winv_append, List.take_append_drop]
  have hl : (winv inv (l.drop k)).length = l.length - k := by
    rw [winv_length, List.length_drop]
  rw [e, ← hl, List.rotate_append_length_eq]

namespace TBCut

variable [LinearOrder α]

open Classical in
noncomputable def winsU (inv : α → α) (K : TBCut α) : Bool :=
  decide (SetDeglexLT (K.U inv) (K.V inv))

noncomputable def tieAbs (inv : α → α) (K : TBCut α) : Bool := !K.winsU inv

theorem winsU_swap {inv : α → α} (h : ∀ x, inv (inv x) = x) {K : TBCut α}
    (hne : K.U inv ≠ K.V inv) : (K.swap inv).winsU inv = !K.winsU inv := by
  unfold winsU
  rw [swap_U h, swap_V h]
  rcases setDeglexLT_exactly_one hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, h2]
  · simp [h1, h2]

theorem tieAbs_swap {inv : α → α} (h : ∀ x, inv (inv x) = x) {K : TBCut α}
    (hne : K.U inv ≠ K.V inv) : (K.swap inv).tieAbs inv = !K.tieAbs inv := by
  unfold tieAbs
  rw [winsU_swap h hne]

theorem winsU_inverse {inv : α → α} (h : ∀ x, inv (inv x) = x) (K : TBCut α) :
    (K.inverse inv).winsU inv = K.winsU inv := by
  unfold winsU
  rw [inverse_U h, inverse_V h]

theorem U_ne_V {inv : α → α} (hinv : ∀ x, inv x ≠ x) (h : ∀ x, inv (inv x) = x)
    {a : List α} {n : ℕ} (ha : Primitive a) (hn : n % 2 = 1) (hn3 : 3 ≤ n)
    (hal : 1 < a.length) (hred : L515.CycRed inv a) {K : TBCut α}
    (hK : K.IsCut inv (List.replicate n a).flatten) : K.U inv ≠ K.V inv := by
  obtain ⟨hc, hd, k, hk⟩ := hK
  exact lemma_5_15_cyclic_of_three_le inv hinv h k ha hn hn3 hal hred hc hd hk

end TBCut

def tbCutOf (inv : α → α) (w : List α) (st cl lu dl : ℕ) : TBCut α :=
  let N := w.length
  let W := w.rotate st
  let cl' := min cl (min 1 N)
  let dl' := min dl (min 1 (N - cl'))
  let lu' := min lu (N - cl' - dl')
  ⟨W.take lu', winv inv ((W.drop (lu' + dl')).take (N - lu' - dl' - cl')), W.drop (N - cl'),
    (W.drop lu').take dl'⟩

theorem tb_split (W : List α) {a b c' : ℕ} (h : a + b + c' ≤ W.length) :
    W.take a ++ (W.drop a).take b ++ (W.drop (a + b)).take (W.length - a - b - c') ++
      W.drop (W.length - c') = W := by
  have e : W.drop (W.length - c') = (W.drop (a + b)).drop (W.length - a - b - c') := by
    rw [List.drop_drop]
    congr 1
    omega
  have e2 : W.drop (a + b) = (W.drop a).drop b := by
    rw [List.drop_drop]
  rw [e, List.append_assoc (W.take a ++ (W.drop a).take b), List.take_append_drop, e2,
    List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem tbCutOf_isCut {inv : α → α} (h : ∀ x, inv (inv x) = x) (w : List α)
    (st cl lu dl : ℕ) : (tbCutOf inv w st cl lu dl).IsCut inv w := by
  have hl : (w.rotate st).length = w.length := List.length_rotate _ _
  refine ⟨?_, ?_, st, ?_⟩
  · simp only [tbCutOf, List.length_drop, hl]
    omega
  · simp only [tbCutOf, List.length_take, List.length_drop, hl]
    omega
  · simp only [tbCutOf, winv_winv h]
    rw [← hl]
    exact (tb_split (w.rotate st) (by simp only [hl]; omega)).symm

theorem tbCutOf_of_eq (inv : α → α) {w : List α} {st cl lu dl : ℕ}
    {X₁ X₂ X₃ X₄ : List α} (hW : w.rotate st = X₁ ++ X₂ ++ X₃ ++ X₄) (h1 : X₁.length = lu)
    (h2 : X₂.length = dl) (h4 : X₄.length = cl) (hc : cl ≤ 1) (hd : dl ≤ 1) :
    tbCutOf inv w st cl lu dl = ⟨X₁, winv inv X₃, X₄, X₂⟩ := by
  have hN : w.length = X₁.length + X₂.length + X₃.length + X₄.length := by
    rw [← List.length_rotate w st, hW]
    simp only [List.length_append]
  have ec : min cl (min 1 w.length) = cl := by omega
  have ed : min dl (min 1 (w.length - cl)) = dl := by omega
  have el : min lu (w.length - cl - dl) = lu := by omega
  have hs := tb_split (X₁ ++ X₂ ++ X₃ ++ X₄) (a := lu) (b := dl) (c' := cl)
    (by simp only [List.length_append]; omega)
  have hL : (X₁ ++ X₂ ++ X₃ ++ X₄).length = w.length := by
    simp only [List.length_append]; omega
  rw [hL] at hs
  have l4 : ((X₁ ++ X₂ ++ X₃ ++ X₄).drop (w.length - cl)).length = X₄.length := by
    simp only [List.length_drop, List.length_append]; omega
  obtain ⟨hs, r4⟩ := List.append_inj' hs l4
  have l3 : (((X₁ ++ X₂ ++ X₃ ++ X₄).drop (lu + dl)).take (w.length - lu - dl - cl)).length =
      X₃.length := by
    simp only [List.length_take, List.length_drop, List.length_append]; omega
  obtain ⟨hs, r3⟩ := List.append_inj' hs l3
  have l2 : (((X₁ ++ X₂ ++ X₃ ++ X₄).drop lu).take dl).length = X₂.length := by
    simp only [List.length_take, List.length_drop, List.length_append]; omega
  obtain ⟨r1, r2⟩ := List.append_inj' hs l2
  simp only [tbCutOf]
  rw [ec, ed, el, hW, r1, r2, r3, r4]

theorem tbCutOf_congr (inv : α → α) {w₁ w₂ : List α} {s₁ s₂ : ℕ} (hl : w₁.length = w₂.length)
    (hr : w₁.rotate s₁ = w₂.rotate s₂) (cl lu dl : ℕ) :
    tbCutOf inv w₁ s₁ cl lu dl = tbCutOf inv w₂ s₂ cl lu dl := by
  simp only [tbCutOf]
  rw [hl, hr]

theorem tb_rotate_eq_of_mod (l : List α) {a b : ℕ}
    (h : (a : ℤ) % (l.length : ℤ) = (b : ℤ) % (l.length : ℤ)) : l.rotate a = l.rotate b := by
  rw [← List.rotate_mod l a, ← List.rotate_mod l b]
  congr 1
  exact_mod_cast h

def tbCutOfEnds (inv : α → α) (w : List α) (iu fu iv fv : ℤ) : TBCut α :=
  tbCutOf inv w (((iu + iv) / 2 + (iu + iv) % 2) % (w.length : ℤ)).toNat ((iu + iv) % 2).toNat
    ((fu + fv) / 2 - ((iu + iv) / 2 + (iu + iv) % 2)).toNat ((fu + fv) % 2).toNat

theorem tbCutOfEnds_isCut {inv : α → α} (h : ∀ x, inv (inv x) = x) (w : List α)
    (iu fu iv fv : ℤ) : (tbCutOfEnds inv w iu fu iv fv).IsCut inv w :=
  tbCutOf_isCut h w _ _ _ _

theorem tbCutOfEnds_rotate (inv : α → α) (w : List α) (k : ℕ) (iu fu iv fv : ℤ) :
    tbCutOfEnds inv (w.rotate k) (iu - k) (fu - k) (iv - k) (fv - k) =
      tbCutOfEnds inv w iu fu iv fv := by
  unfold tbCutOfEnds
  have e1 : (iu - k + (iv - k)) % 2 = (iu + iv) % 2 := by omega
  have e2 : (iu - k + (iv - k)) / 2 = (iu + iv) / 2 - k := by omega
  have e3 : (fu - k + (fv - k)) % 2 = (fu + fv) % 2 := by omega
  have e4 : (fu - k + (fv - k)) / 2 = (fu + fv) / 2 - k := by omega
  rw [e1, e2, e3, e4, List.length_rotate]
  have e5 : (fu + fv) / 2 - k - ((iu + iv) / 2 - k + (iu + iv) % 2) =
      (fu + fv) / 2 - ((iu + iv) / 2 + (iu + iv) % 2) := by ring
  rw [e5]
  apply tbCutOf_congr inv (List.length_rotate _ _)
  rw [List.rotate_rotate]
  rcases Nat.eq_zero_or_pos w.length with h0 | hpos
  · have : w = [] := List.length_eq_zero_iff.mp h0
    subst this
    simp
  apply tb_rotate_eq_of_mod
  have hN : (w.length : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
  set P := (iu + iv) / 2 + (iu + iv) % 2 with hP
  have hP' : (iu + iv) / 2 - k + (iu + iv) % 2 = P - k := by rw [hP]; ring
  rw [hP']
  rw [Nat.cast_add, Int.toNat_of_nonneg (Int.emod_nonneg _ hN),
    Int.toNat_of_nonneg (Int.emod_nonneg _ hN)]
  rw [Int.emod_emod_of_dvd _ (dvd_refl _), Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _),
    ← Int.add_emod]
  congr 1
  ring

theorem tbCutOfEnds_compl {inv : α → α} (h : ∀ x, inv (inv x) = x) (w : List α)
    (hN : 0 < w.length) (iu fu iv fv : ℤ)
    (hv1 : (iu + iv) / 2 + (iu + iv) % 2 ≤ (fu + fv) / 2)
    (hv2 : (fu + fv) / 2 + (fu + fv) % 2 - (iu + iv) / 2 ≤ w.length) :
    tbCutOfEnds inv (winv inv w) (-iv) (w.length - fv) (-iu) (w.length - fu) =
      (tbCutOfEnds inv w iu fu iv fv).swap inv := by
  have hNz : (w.length : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNp : (0 : ℤ) < w.length := by exact_mod_cast hN
  unfold tbCutOfEnds
  rw [winv_length]
  have n1 : (-iv + -iu) % 2 = (iu + iv) % 2 := by omega
  have n2 : (-iv + -iu) / 2 + (iu + iv) % 2 = -((iu + iv) / 2) := by omega
  have n3 : ((w.length : ℤ) - fv + (w.length - fu)) % 2 = (fu + fv) % 2 := by omega
  have n4 : ((w.length : ℤ) - fv + (w.length - fu)) / 2 =
      w.length - (fu + fv) / 2 - (fu + fv) % 2 := by omega
  rw [n1, n2, n3, n4]
  generalize hp : iu + iv = p at *
  generalize hq : fu + fv = q at *
  generalize hNN : w.length = N at *
  obtain ⟨cl, hcl⟩ : ∃ cl : ℕ, (cl : ℤ) = p % 2 := ⟨(p % 2).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨dl, hdl⟩ : ∃ dl : ℕ, (dl : ℤ) = q % 2 := ⟨(q % 2).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨lu, hlu⟩ : ∃ lu : ℕ, (lu : ℤ) = q / 2 - (p / 2 + p % 2) :=
    ⟨(q / 2 - (p / 2 + p % 2)).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨st, hst⟩ : ∃ st : ℕ, (st : ℤ) = (p / 2 + p % 2) % N :=
    ⟨((p / 2 + p % 2) % N).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hNz)⟩
  obtain ⟨st', hst'⟩ : ∃ st' : ℕ, (st' : ℤ) = (-(p / 2)) % N :=
    ⟨((-(p / 2)) % N).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hNz)⟩
  have hsum : lu + dl + cl ≤ N := by omega
  have ecl : (p % 2).toNat = cl := by rw [← hcl]; exact Int.toNat_natCast cl
  have edl : (q % 2).toNat = dl := by rw [← hdl]; exact Int.toNat_natCast dl
  have elu : (q / 2 - (p / 2 + p % 2)).toNat = lu := by rw [← hlu]; exact Int.toNat_natCast lu
  have est : ((p / 2 + p % 2) % N).toNat = st := by rw [← hst]; exact Int.toNat_natCast st
  have est' : ((-(p / 2)) % N).toNat = st' := by rw [← hst']; exact Int.toNat_natCast st'
  have elu' : ((N : ℤ) - q / 2 - q % 2 - -(p / 2)).toNat = N - lu - dl - cl := by
    have e : ((N : ℤ) - q / 2 - q % 2 - -(p / 2)) = ((N - lu - dl - cl : ℕ) : ℤ) := by
      push_cast [Nat.sub_sub, Nat.cast_sub hsum]
      omega
    rw [e]
    exact Int.toNat_natCast _
  rw [ecl, edl, elu, est, est', elu']
  have hstN : st < N := by
    have h1 : (p / 2 + p % 2) % N < N := Int.emod_lt_of_pos _ hNp
    omega
  have hc1 : cl ≤ 1 := by omega
  have hd1 : dl ≤ 1 := by omega
  have hWl : (w.rotate st).length = N := by rw [List.length_rotate, hNN]
  obtain ⟨X₁, X₂, X₃, X₄, hW, h1, h2, h3, h4⟩ : ∃ X₁ X₂ X₃ X₄ : List α,
      w.rotate st = X₁ ++ X₂ ++ X₃ ++ X₄ ∧ X₁.length = lu ∧ X₂.length = dl ∧
        X₃.length = N - lu - dl - cl ∧ X₄.length = cl := by
    refine ⟨_, _, _, _, (tb_split (w.rotate st) (a := lu) (b := dl) (c' := cl)
      (by rw [hWl]; exact hsum)).symm, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_take, hWl]; omega
    · simp only [List.length_take, List.length_drop, hWl]; omega
    · simp only [List.length_take, List.length_drop, hWl]; omega
    · simp only [List.length_drop, hWl]; omega
  rw [tbCutOf_of_eq inv hW h1 h2 h4 hc1 hd1]
  have hW' : (winv inv w).rotate st' = winv inv X₃ ++ winv inv X₂ ++ winv inv X₁ ++ winv inv X₄ := by
    have e1 : winv inv (w.rotate st) = (winv inv w).rotate (N - st) := by
      rw [tb_winv_rotate inv (by omega), hNN]
    have e2 : winv inv (w.rotate st) =
        winv inv X₄ ++ (winv inv X₃ ++ winv inv X₂ ++ winv inv X₁) := by
      rw [hW]
      simp [winv_append]
    calc (winv inv w).rotate st' = (winv inv w).rotate (N - st + cl) := by
          apply tb_rotate_eq_of_mod
          rw [winv_length, hNN, Nat.cast_add, Nat.cast_sub hstN.le, hst', hst, hcl,
            Int.emod_emod_of_dvd _ (dvd_refl _)]
          rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
          apply Int.emod_eq_zero_of_dvd
          refine ⟨-(1 + (p / 2 + p % 2) / N), ?_⟩
          rw [Int.emod_def (p / 2 + p % 2) N]
          ring
      _ = ((winv inv w).rotate (N - st)).rotate cl := (List.rotate_rotate _ _ _).symm
      _ = (winv inv X₄ ++ (winv inv X₃ ++ winv inv X₂ ++ winv inv X₁)).rotate
            (winv inv X₄).length := by rw [← e1, e2, winv_length, h4]
      _ = _ := by rw [List.rotate_append_length_eq]
  rw [tbCutOf_of_eq inv hW' (by rw [winv_length, h3]) (by rw [winv_length, h2])
    (by rw [winv_length, h4]) hc1 hd1]
  unfold TBCut.swap
  simp only [winv_winv h]

section Words

variable {C : RankCtx α} {θ : ℕ} {A B : List α}

variable [LinearOrder α]

structure RankCtx.TieRoots (C : RankCtx α) : Prop where
  n_odd : C.n % 2 = 1
  n_three : 3 ≤ C.n
  root_len : ∀ a ∈ C.Root, 1 < a.length
  root_red : ∀ a ∈ C.Root, L515.CycRed C.inv a

end Words

end BurnsideOdd
