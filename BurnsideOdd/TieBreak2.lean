import BurnsideOdd.TieBreak
import BurnsideOdd.MirrorState

set_option linter.style.haveILetI false

namespace BurnsideOdd

variable {α : Type*}

section TieCut

theorem tbCutOfEnds_congr_sum (inv : α → α) (w : List α) {iu fu iv fv iu' fu' iv' fv' : ℤ}
    (h1 : iu + iv = iu' + iv') (h2 : fu + fv = fu' + fv') :
    tbCutOfEnds inv w iu fu iv fv = tbCutOfEnds inv w iu' fu' iv' fv' := by
  unfold tbCutOfEnds
  rw [h1, h2]

def tieCut (inv : α → α) (w : List α) (p : ℤ) : TBCut α :=
  tbCutOfEnds inv w p (p + w.length) 0 0

theorem tieCut_isCut {inv : α → α} (h : ∀ x, inv (inv x) = x) (w : List α) (p : ℤ) :
    (tieCut inv w p).IsCut inv w :=
  tbCutOfEnds_isCut h w _ _ _ _

theorem tieCut_rotate (inv : α → α) (w : List α) (k : ℕ) (x : ℤ) :
    tieCut inv (w.rotate k) x = tieCut inv w (x + 2 * k) := by
  unfold tieCut
  rw [List.length_rotate, ← tbCutOfEnds_rotate inv w k (x + 2 * k) (x + 2 * k + w.length) 0 0]
  apply tbCutOfEnds_congr_sum <;> ring

theorem tieCut_add_two_len (inv : α → α) (w : List α) (x : ℤ) :
    tieCut inv w (x + 2 * w.length) = tieCut inv w x := by
  rw [← tieCut_rotate, List.rotate_length]

theorem tieCut_add_mul_nat (inv : α → α) (w : List α) (x : ℤ) (k : ℕ) :
    tieCut inv w (x + 2 * w.length * k) = tieCut inv w x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : x + 2 * (w.length : ℤ) * ((k + 1 : ℕ) : ℤ) =
        (x + 2 * w.length * (k : ℤ)) + 2 * w.length := by
      push_cast; ring
    rw [e, tieCut_add_two_len, ih]

theorem tieCut_add_mul (inv : α → α) (w : List α) (x : ℤ) (j : ℤ) :
    tieCut inv w (x + 2 * w.length * j) = tieCut inv w x := by
  rcases Int.eq_nat_or_neg j with ⟨k, rfl | rfl⟩
  · exact tieCut_add_mul_nat inv w x k
  · have e : x = (x + 2 * (w.length : ℤ) * -(k : ℤ)) + 2 * w.length * (k : ℤ) := by ring
    conv_rhs => rw [e]
    rw [tieCut_add_mul_nat]

theorem TBCut.inverse_swap (inv : α → α) (K : TBCut α) :
    (K.inverse inv).swap inv = (K.swap inv).inverse inv := rfl

theorem tieCut_shiftN {inv : α → α} (h : ∀ x, inv (inv x) = x) (w : List α)
    (hN : 0 < w.length) (p : ℤ) :
    tieCut inv w (p + w.length) = ((tieCut inv w p).swap inv).inverse inv := by
  have hNz : (w.length : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNp : (0 : ℤ) < w.length := by exact_mod_cast hN
  unfold tieCut tbCutOfEnds
  simp only [add_zero]
  generalize hNN : w.length = N at *
  obtain ⟨cl, hcl⟩ : ∃ cl : ℕ, (cl : ℤ) = p % 2 :=
    ⟨(p % 2).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨dl, hdl⟩ : ∃ dl : ℕ, (dl : ℤ) = (p + N) % 2 :=
    ⟨((p + N) % 2).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨lu, hlu⟩ : ∃ lu : ℕ, (lu : ℤ) = (p + N) / 2 - (p / 2 + p % 2) :=
    ⟨((p + N) / 2 - (p / 2 + p % 2)).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨lu', hlu'⟩ : ∃ lu' : ℕ, (lu' : ℤ) = (p + N + N) / 2 - ((p + N) / 2 + (p + N) % 2) :=
    ⟨((p + N + N) / 2 - ((p + N) / 2 + (p + N) % 2)).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨st, hst⟩ : ∃ st : ℕ, (st : ℤ) = (p / 2 + p % 2) % N :=
    ⟨((p / 2 + p % 2) % N).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hNz)⟩
  obtain ⟨st', hst'⟩ : ∃ st' : ℕ, (st' : ℤ) = ((p + N) / 2 + (p + N) % 2) % N :=
    ⟨(((p + N) / 2 + (p + N) % 2) % N).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hNz)⟩
  have ecl : (p % 2).toNat = cl := by rw [← hcl]; exact Int.toNat_natCast cl
  have edl : ((p + N) % 2).toNat = dl := by rw [← hdl]; exact Int.toNat_natCast dl
  have ecl' : ((p + N + N) % 2).toNat = cl := by
    have : (p + N + N) % 2 = p % 2 := by omega
    rw [this]; exact ecl
  have elu : ((p + N) / 2 - (p / 2 + p % 2)).toNat = lu := by
    rw [← hlu]; exact Int.toNat_natCast lu
  have elu' : ((p + N + N) / 2 - ((p + N) / 2 + (p + N) % 2)).toNat = lu' := by
    rw [← hlu']; exact Int.toNat_natCast lu'
  have est : ((p / 2 + p % 2) % N).toNat = st := by rw [← hst]; exact Int.toNat_natCast st
  have est' : (((p + N) / 2 + (p + N) % 2) % N).toNat = st' := by
    rw [← hst']; exact Int.toNat_natCast st'
  rw [ecl, edl, ecl', elu, elu', est, est']
  have hsum : lu + dl + cl ≤ N := by omega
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
  have hW' : w.rotate st' = X₃ ++ X₄ ++ X₁ ++ X₂ := by
    have e1 : w.rotate st' = w.rotate (st + (lu + dl)) := by
      apply tb_rotate_eq_of_mod
      rw [hNN]
      push_cast
      rw [hst', hst, hlu, hdl, Int.emod_emod_of_dvd _ (dvd_refl _)]
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
      apply Int.emod_eq_zero_of_dvd
      refine ⟨(p / 2 + p % 2) / N, ?_⟩
      rw [Int.emod_def (p / 2 + p % 2) N]
      ring
    rw [e1, ← List.rotate_rotate, hW]
    have e2 : X₁ ++ X₂ ++ X₃ ++ X₄ = (X₁ ++ X₂) ++ (X₃ ++ X₄) := by simp
    have e3 : lu + dl = (X₁ ++ X₂).length := by simp [h1, h2]
    rw [e2, e3, List.rotate_append_length_eq]
    simp
  rw [tbCutOf_of_eq inv hW' (by rw [h3]; omega) h4 h2 hd1 hc1]
  unfold TBCut.swap TBCut.inverse
  simp only [winv_winv h]

theorem tieCut_swap {inv : α → α} (h : ∀ x, inv (inv x) = x) (w : List α)
    (hN : 2 ≤ w.length) (p : ℤ) :
    tieCut inv (winv inv w) (-p) = (tieCut inv w p).swap inv := by
  have hc := tbCutOfEnds_compl h w (by omega) p (p + w.length) 0 0 (by omega) (by omega)
  unfold tieCut
  rw [← hc, winv_length]
  apply tbCutOfEnds_congr_sum <;> ring

theorem tieCut_inverse {inv : α → α} (h : ∀ x, inv (inv x) = x) (w : List α)
    (hN : 2 ≤ w.length) (p : ℤ) :
    tieCut inv (winv inv w) (-p - w.length) = (tieCut inv w p).inverse inv := by
  have e : -p - (w.length : ℤ) = -(p + w.length) := by ring
  rw [e, tieCut_swap h w hN, tieCut_shiftN h w (by omega), TBCut.inverse_swap,
    TBCut.swap_swap h]

theorem tieCut_reflect {inv : α → α} (h : ∀ x, inv (inv x) = x) (w : List α)
    (hN : 2 ≤ w.length) {L : ℕ} (hL : L ≤ w.length) (p : ℤ) :
    tieCut inv (winv inv (w.rotate L)) (2 * L - p - w.length) = (tieCut inv w p).inverse inv := by
  rw [tb_winv_rotate inv hL, tieCut_rotate, ← tieCut_inverse h w hN p]
  have e : 2 * (L : ℤ) - p - w.length + 2 * ((w.length - L : ℕ) : ℤ) =
      (-p - w.length) + 2 * (winv inv w).length * 1 := by
    rw [winv_length, Nat.cast_sub hL]; ring
  rw [e, tieCut_add_mul]

end TieCut

section Analysis

theorem replicate_flatten_rotate_len (a : List α) (n : ℕ) :
    ((List.replicate n a).flatten).rotate a.length = (List.replicate n a).flatten := by
  cases n with
  | zero => simp
  | succ n =>
    have e : (List.replicate n a).flatten ++ a = (List.replicate (n + 1) a).flatten := by
      rw [List.replicate_succ', List.flatten_append]
      simp
    rw [List.replicate_succ, List.flatten_cons, List.rotate_append_length_eq, e,
      List.replicate_succ, List.flatten_cons]

theorem tieCut_pow_add (inv : α → α) (a : List α) (n : ℕ) (x : ℤ) (j : ℕ) :
    tieCut inv (List.replicate n a).flatten (x + 2 * a.length * j) =
      tieCut inv (List.replicate n a).flatten x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : x + 2 * (a.length : ℤ) * ((j + 1 : ℕ) : ℤ) =
        (x + 2 * a.length * (j : ℤ)) + 2 * a.length := by push_cast; ring
    rw [e, ← tieCut_rotate, replicate_flatten_rotate_len, ih]

section Order

variable [LinearOrder α]

theorem TBCut.tieAbs_inverse {inv : α → α} (h : ∀ x, inv (inv x) = x) (K : TBCut α) :
    (K.inverse inv).tieAbs inv = K.tieAbs inv := by
  unfold TBCut.tieAbs
  rw [TBCut.winsU_inverse h]

end Order

end Analysis

section Marks

variable {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']

def SideSys.ResetL (Y : SideSys ι α) (a : ι) (γ γ' : List ι) : Prop :=
  γ'.Nodup ∧ (∀ c ∈ γ', c ∈ Y.labels) ∧ (∀ c, succOf c Y.labels = some a → c ∉ γ') ∧
    ∀ c, succOf c Y.labels ≠ some a → (c ∈ γ' ↔ c ∈ γ)

def SideSys.ResetR (Y : SideSys ι α) (a : ι) (γ γ' : List ι) : Prop :=
  γ'.Nodup ∧ (∀ c ∈ γ', c ∈ Y.labels) ∧ (∀ c, succOf a Y.labels = some c → c ∉ γ') ∧
    ∀ c, succOf a Y.labels ≠ some c → (c ∈ γ' ↔ c ∈ γ)

def SideSys.MarkL (Y : SideSys ι α) (lam m : ℕ → ℕ) (a : ι) (NU NV LU LV : ℕ) : Prop :=
  ∃ (γU γU' γV γV' : List ι) (zU zU' zV zV' : List α) (b₁ b₂ b₃ b₄ : ℕ),
    Y.Adm lam m a γU ∧ Y.Side γU a zU b₁ ∧ zU.length = NU ∧ Y.MinU lam m a NU ∧
    Y.ResetL a γU γU' ∧ Y.Side γU' a zU' b₂ ∧ zU'.length = LU ∧
    Y.Adm lam m a γV ∧ Y.Side (a :: γV) a zV b₃ ∧ zV.length = NV ∧ Y.MinV lam m a NV ∧
    Y.ResetL a γV γV' ∧ Y.Side (a :: γV') a zV' b₄ ∧ zV'.length = LV

def SideSys.MarkR (Y : SideSys ι α) (lam m : ℕ → ℕ) (a : ι) (NU NV RU RV : ℕ) : Prop :=
  ∃ (γU γU' γV γV' : List ι) (zU zU' zV zV' : List α) (b₁ b₂ b₃ b₄ : ℕ),
    Y.Adm lam m a γU ∧ Y.Side γU a zU b₁ ∧ zU.length = NU ∧ Y.MinU lam m a NU ∧
    Y.ResetR a γU γU' ∧ Y.Side γU' a zU' b₂ ∧ zU'.length = RU ∧
    Y.Adm lam m a γV ∧ Y.Side (a :: γV) a zV b₃ ∧ zV.length = NV ∧ Y.MinV lam m a NV ∧
    Y.ResetR a γV γV' ∧ Y.Side (a :: γV') a zV' b₄ ∧ zV'.length = RV

theorem SideSys.resetL_rev_of {Y : SideSys ι α} (hnd : Y.labels.Nodup) {a : ι} {γ γ' : List ι}
    (h : Y.ResetR a γ γ') : Y.rev.ResetL a γ γ' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, fun c hc => SideSys.mem_rev_of_mem (h2 c hc), fun c hc => ?_, fun c hc => ?_⟩
  · exact h3 c ((succOf_reverse hnd).mp hc)
  · exact h4 c (fun e => hc ((succOf_reverse hnd).mpr e))

theorem SideSys.markL_rev_of {Y : SideSys ι α} (hnd : Y.labels.Nodup) {lam m : ℕ → ℕ} {a : ι}
    {NU NV RU RV : ℕ} (h : Y.MarkR lam m a NU NV RU RV) : Y.rev.MarkL lam m a NU NV RU RV := by
  obtain ⟨γU, γU', γV, γV', zU, zU', zV, zV', b₁, b₂, b₃, b₄, hA, hs1, hl1, hmU, hr1, hs2, hl2,
    hA', hs3, hl3, hmV, hr2, hs4, hl4⟩ := h
  exact ⟨γU, γU', γV, γV', zU, zU', zV, zV', b₁, b₂, b₃, b₄, SideSys.adm_rev.mpr hA, hs1, hl1,
    SideSys.minU_rev.mpr hmU, SideSys.resetL_rev_of hnd hr1, hs2, hl2, SideSys.adm_rev.mpr hA',
    hs3, hl3, SideSys.minV_rev.mpr hmV, SideSys.resetL_rev_of hnd hr2, hs4, hl4⟩

namespace RankR.SysIso

variable {Y : SideSys ι α} {Y' : SideSys ι' α} {φ : ι → ι'} {φ' : ι' → ι}
  {ψ ψ' : List α → List α}

theorem resetL (I : RankR.SysIso Y Y' φ φ' ψ ψ') {a : ι} (ha : a ∈ Y.labels)
    {γ γ' : List ι} (hγ : ∀ c ∈ γ, c ∈ Y.labels) (h : Y.ResetL a γ γ') :
    Y'.ResetL (φ a) (γ.map φ) (γ'.map φ) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have sucmap : ∀ c ∈ Y.labels, succOf (φ c) Y'.labels = (succOf c Y.labels).map φ := by
    intro c hc
    rw [I.labels]
    exact I.succOf_map (fun x hx => hx) hc
  refine ⟨(I.nodup_map h2).mpr h1, I.sub_map h2, ?_, ?_⟩
  · intro c' hc' hm
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    have hcL := h2 c hc
    rw [sucmap c hcL] at hc'
    cases hs : succOf c Y.labels with
    | none => rw [hs] at hc'; simp at hc'
    | some a' =>
      rw [hs] at hc'
      simp only [Option.map_some, Option.some.injEq] at hc'
      have ha' : a' ∈ Y.labels := succOf_mem _ hs
      rw [I.inj ha' ha hc'] at hs
      exact h3 c hs hc
  · intro c' hc'
    by_cases hcL' : c' ∈ Y'.labels
    · obtain ⟨hcL, e⟩ := I.right hcL'
      rw [← e]
      rw [I.mem_map h2 hcL, I.mem_map hγ hcL]
      apply h4
      intro hs
      apply hc'
      rw [← e, sucmap _ hcL, hs]
      rfl
    · constructor
      · intro hm; exact absurd (I.sub_map h2 c' hm) hcL'
      · intro hm; exact absurd (I.sub_map hγ c' hm) hcL'

theorem minU_iff (I : RankR.SysIso Y Y' φ φ' ψ ψ') (lam m : ℕ → ℕ) {a : ι} (ha : a ∈ Y.labels)
    (N : ℕ) : Y'.MinU lam m (φ a) N ↔ Y.MinU lam m a N := by
  unfold SideSys.MinU
  rw [I.lenU_eq lam m ha]

theorem minV_iff (I : RankR.SysIso Y Y' φ φ' ψ ψ') (lam m : ℕ → ℕ) {a : ι} (ha : a ∈ Y.labels)
    (N : ℕ) : Y'.MinV lam m (φ a) N ↔ Y.MinV lam m a N := by
  unfold SideSys.MinV
  rw [I.lenV_eq lam m ha]

theorem markL (I : RankR.SysIso Y Y' φ φ' ψ ψ') {lam m : ℕ → ℕ} {a : ι} (ha : a ∈ Y.labels)
    {NU NV LU LV : ℕ} (h : Y.MarkL lam m a NU NV LU LV) :
    Y'.MarkL lam m (φ a) NU NV LU LV := by
  obtain ⟨γU, γU', γV, γV', zU, zU', zV, zV', b₁, b₂, b₃, b₄, hA, hs1, hl1, hmU, hr1, hs2, hl2,
    hA', hs3, hl3, hmV, hr2, hs4, hl4⟩ := h
  have cons_sub : ∀ γ : List ι, (∀ c ∈ γ, c ∈ Y.labels) → ∀ c ∈ a :: γ, c ∈ Y.labels := by
    intro γ hγ c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ha
    · exact hγ c hc
  refine ⟨γU.map φ, γU'.map φ, γV.map φ, γV'.map φ, ψ zU, ψ zU', ψ zV, ψ zV', b₁, b₂, b₃, b₄,
    I.adm ha hA, I.side_of hA.2.1 ha hs1, by rw [I.len, hl1], (I.minU_iff lam m ha NU).mpr hmU,
    I.resetL ha hA.2.1 hr1, I.side_of hr1.2.1 ha hs2, by rw [I.len, hl2], I.adm ha hA',
    I.side_of (cons_sub γV hA'.2.1) ha hs3, by rw [I.len, hl3], (I.minV_iff lam m ha NV).mpr hmV,
    I.resetL ha hA'.2.1 hr2, I.side_of (cons_sub γV' hr2.2.1) ha hs4, by rw [I.len, hl4]⟩

end RankR.SysIso

section Add

variable {ι : Type*} [DecidableEq ι]

theorem SideSys.Ax.len_of_nb {Y : SideSys ι α} (hY : Y.Ax) {a : ι} (ha : a ∈ Y.labels)
    {σ γ : List ι} (nσ : σ.Nodup) (nγ : γ.Nodup) (lσ : ∀ c ∈ σ, c ∈ Y.labels)
    (lγ : ∀ c ∈ γ, c ∈ Y.labels) (h0 : a ∈ σ ↔ a ∈ γ)
    (hL : ∀ c, succOf c Y.labels = some a → (c ∈ σ ↔ c ∈ γ))
    (hR : ∀ c, succOf a Y.labels = some c → (c ∈ σ ↔ c ∈ γ))
    {z₁ z₂ : List α} {B₁ B₂ : ℕ} (s₁ : Y.Side σ a z₁ B₁) (s₂ : Y.Side γ a z₂ B₂) :
    z₁.length = z₂.length :=
  (hY.congr ha nσ nγ lσ lγ h0
    ⟨fun ⟨c, hc, hs⟩ => ⟨c, (hL c hs).mp hc, hs⟩, fun ⟨c, hc, hs⟩ => ⟨c, (hL c hs).mpr hc, hs⟩⟩
    ⟨fun ⟨c, hc, hs⟩ => ⟨c, (hR c hs).mp hc, hs⟩, fun ⟨c, hc, hs⟩ => ⟨c, (hR c hs).mpr hc, hs⟩⟩
    s₁ s₂).2

theorem SideSys.Ax.add_reset {Y : SideSys ι α} (hY : Y.Ax) {a : ι} (ha : a ∈ Y.labels)
    {c₁ c₂ c₃ c₄ : List ι} (n₁ : c₁.Nodup) (n₂ : c₂.Nodup) (n₃ : c₃.Nodup) (n₄ : c₄.Nodup)
    (l₁ : ∀ c ∈ c₁, c ∈ Y.labels) (l₂ : ∀ c ∈ c₂, c ∈ Y.labels) (l₃ : ∀ c ∈ c₃, c ∈ Y.labels)
    (l₄ : ∀ c ∈ c₄, c ∈ Y.labels) (h2 : a ∈ c₁ ↔ a ∈ c₂) (h3 : a ∈ c₁ ↔ a ∈ c₃)
    (h4 : a ∈ c₁ ↔ a ∈ c₄)
    (hL : ∀ x, succOf x Y.labels = some a → x ∉ c₂ ∧ x ∉ c₄ ∧ (x ∈ c₁ ↔ x ∈ c₃))
    (hR : ∀ x, succOf a Y.labels = some x → x ∉ c₃ ∧ x ∉ c₄ ∧ (x ∈ c₁ ↔ x ∈ c₂))
    {z₁ z₂ z₃ z₄ : List α} {B₁ B₂ B₃ B₄ : ℕ} (s₁ : Y.Side c₁ a z₁ B₁) (s₂ : Y.Side c₂ a z₂ B₂)
    (s₃ : Y.Side c₃ a z₃ B₃) (s₄ : Y.Side c₄ a z₄ B₄) :
    z₁.length + z₄.length = z₂.length + z₃.length := by
  by_cases hp : ∃ p, succOf p Y.labels = some a
  · obtain ⟨p, hp⟩ := hp
    cases hq : succOf a Y.labels with
    | some q =>
      obtain ⟨p2, p4, pUpper⟩ := hL p hp
      obtain ⟨q3, q4, q12⟩ := hR q hq
      exact hY.additive hp hq n₁ n₂ n₃ n₄ l₁ l₂ l₃ l₄ h2 h3 h4 pUpper (iff_of_false p2 p4) q12
        (iff_of_false q3 q4) s₁ s₂ s₃ s₄
    | none =>
      have eUpper := hY.len_of_nb ha n₁ n₃ l₁ l₃ h3 (fun c hc => (hL c hc).2.2)
        (fun c hc => by rw [hq] at hc; cases hc) s₁ s₃
      have e24 := hY.len_of_nb ha n₂ n₄ l₂ l₄ (h2.symm.trans h4)
        (fun c hc => iff_of_false (hL c hc).1 (hL c hc).2.1)
        (fun c hc => by rw [hq] at hc; cases hc) s₂ s₄
      omega
  · have hp' : ∀ c, succOf c Y.labels ≠ some a := fun c hc => hp ⟨c, hc⟩
    have e12 := hY.len_of_nb ha n₁ n₂ l₁ l₂ h2 (fun c hc => absurd hc (hp' c))
      (fun c hc => (hR c hc).2.2) s₁ s₂
    have e34 := hY.len_of_nb ha n₃ n₄ l₃ l₄ (h3.symm.trans h4) (fun c hc => absurd hc (hp' c))
      (fun c hc => iff_of_false (hR c hc).1 (hR c hc).2.1) s₃ s₄
    omega

theorem SideSys.Ax.markR_of_markL {Y : SideSys ι α} (hY : Y.Ax) {lam m : ℕ → ℕ} {a : ι}
    (ha : a ∈ Y.labels) {NU NV LU LV : ℕ} (h : Y.MarkL lam m a NU NV LU LV) :
    ∃ (RU RV : ℕ) (zU₀ zV₀ : List α) (B₀ B₀' : ℕ), Y.MarkR lam m a NU NV RU RV ∧
      Y.Side [] a zU₀ B₀ ∧ Y.Side [a] a zV₀ B₀' ∧
      LU + RU = zU₀.length + NU ∧ LV + RV = zV₀.length + NV := by
  obtain ⟨γU, γU', γV, γV', zU, zU', zV, zV', b₁, b₂, b₃, b₄, hA, hs1, hl1, hmU, hr1, hs2, hl2,
    hA', hs3, hl3, hmV, hr2, hs4, hl4⟩ := h
  have hnd := hY.nodup
  let keep : ι → Bool := fun c => decide (succOf a Y.labels ≠ some c)
  have mem_keep : ∀ (γ : List ι) (c : ι), c ∈ γ.filter keep ↔ c ∈ γ ∧ succOf a Y.labels ≠ some c := by
    intro γ c
    simp [keep, List.mem_filter]
  have resR : ∀ γ : List ι, γ.Nodup → (∀ c ∈ γ, c ∈ Y.labels) → Y.ResetR a γ (γ.filter keep) := by
    intro γ nγ lγ
    refine ⟨nγ.filter _, fun c hc => lγ c ((mem_keep γ c).mp hc).1, fun c hc hm => ?_,
      fun c hc => ?_⟩
    · exact ((mem_keep γ c).mp hm).2 hc
    · rw [mem_keep]
      exact ⟨fun h => h.1, fun h => ⟨h, hc⟩⟩
  have hna : succOf a Y.labels ≠ some a := fun e => succOf_ne _ hnd e rfl
  have nU := hA.1
  have lU := hA.2.1
  have aU : a ∉ γU := hA.2.2.1
  have nU' := hr1.1
  have lU' := hr1.2.1
  have aU' : a ∉ γU' := fun hm => aU ((hr1.2.2.2 a hna).mp hm)
  have nUr := (resR γU nU lU).1
  have lUr := (resR γU nU lU).2.1
  have nU0 := (resR γU' nU' lU').1
  have lU0 := (resR γU' nU' lU').2.1
  have aUr : a ∉ γU.filter keep := fun hm => aU ((mem_keep _ _).mp hm).1
  have aU0 : a ∉ γU'.filter keep := fun hm => aU' ((mem_keep _ _).mp hm).1
  obtain ⟨zUr, bUr, sUr⟩ := hY.exists_side ha nUr
  obtain ⟨zU0, bU0, sU0⟩ := hY.exists_side ha nU0
  have addU := hY.add_reset ha nU nU' nUr nU0 lU lU' lUr lU0
    (iff_of_false aU aU') (iff_of_false aU aUr) (iff_of_false aU aU0)
    (fun x hx => ⟨hr1.2.2.1 x hx, fun hm => hr1.2.2.1 x hx ((mem_keep _ _).mp hm).1, by
      rw [mem_keep]
      exact ⟨fun h => ⟨h, succOf_asymm _ hnd hx⟩, fun h => h.1⟩⟩)
    (fun x hx => ⟨fun hm => ((mem_keep _ _).mp hm).2 hx, fun hm => ((mem_keep _ _).mp hm).2 hx,
      (hr1.2.2.2 x (succOf_asymm _ hnd hx)).symm⟩)
    hs1 hs2 sUr sU0
  obtain ⟨zU₀, B₀, sU₀⟩ := hY.exists_side ha (γ := []) List.nodup_nil
  have eU0 := hY.len_of_nb ha nU0 List.nodup_nil lU0 (by simp) (iff_of_false aU0 (by simp))
    (fun c hc => iff_of_false (fun hm => hr1.2.2.1 c hc ((mem_keep _ _).mp hm).1) (by simp))
    (fun c hc => iff_of_false (fun hm => ((mem_keep _ _).mp hm).2 hc) (by simp)) sU0 sU₀
  have nV := hA'.1
  have lV := hA'.2.1
  have aV : a ∉ γV := hA'.2.2.1
  have nV' := hr2.1
  have lV' := hr2.2.1
  have aV' : a ∉ γV' := fun hm => aV ((hr2.2.2.2 a hna).mp hm)
  have nVr := (resR γV nV lV).1
  have lVr := (resR γV nV lV).2.1
  have nV0 := (resR γV' nV' lV').1
  have lV0 := (resR γV' nV' lV').2.1
  have aVr : a ∉ γV.filter keep := fun hm => aV ((mem_keep _ _).mp hm).1
  have aV0 : a ∉ γV'.filter keep := fun hm => aV' ((mem_keep _ _).mp hm).1
  have consL : ∀ γ : List ι, (∀ c ∈ γ, c ∈ Y.labels) → ∀ c ∈ a :: γ, c ∈ Y.labels := by
    intro γ hγ c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ha
    · exact hγ c hc
  obtain ⟨zVr, bVr, sVr⟩ := hY.exists_side ha (List.nodup_cons.mpr ⟨aVr, nVr⟩)
  obtain ⟨zV0, bV0, sV0⟩ := hY.exists_side ha (List.nodup_cons.mpr ⟨aV0, nV0⟩)
  have ne_of_L : ∀ x, succOf x Y.labels = some a → x ≠ a := fun x hx e => by
    subst e; exact hna hx
  have ne_of_R : ∀ x, succOf a Y.labels = some x → x ≠ a := fun x hx e => by
    subst e; exact hna hx
  have addV := hY.add_reset ha (List.nodup_cons.mpr ⟨aV, nV⟩) (List.nodup_cons.mpr ⟨aV', nV'⟩)
    (List.nodup_cons.mpr ⟨aVr, nVr⟩) (List.nodup_cons.mpr ⟨aV0, nV0⟩) (consL _ lV) (consL _ lV')
    (consL _ lVr) (consL _ lV0) (by simp) (by simp) (by simp)
    (fun x hx => by
      have hxa := ne_of_L x hx
      simp only [List.mem_cons, hxa, false_or]
      refine ⟨hr2.2.2.1 x hx, fun hm => hr2.2.2.1 x hx ((mem_keep _ _).mp hm).1, ?_⟩
      rw [mem_keep]
      exact ⟨fun h => ⟨h, succOf_asymm _ hnd hx⟩, fun h => h.1⟩)
    (fun x hx => by
      have hxa := ne_of_R x hx
      simp only [List.mem_cons, hxa, false_or]
      exact ⟨fun hm => ((mem_keep _ _).mp hm).2 hx, fun hm => ((mem_keep _ _).mp hm).2 hx,
        (hr2.2.2.2 x (succOf_asymm _ hnd hx)).symm⟩)
    hs3 hs4 sVr sV0
  obtain ⟨zV₀, B₀', sV₀⟩ := hY.exists_side ha (γ := [a]) (by simp)
  have eV0 := hY.len_of_nb ha (List.nodup_cons.mpr ⟨aV0, nV0⟩) (by simp) (consL _ lV0)
    (consL _ (by simp)) (by simp)
    (fun c hc => by
      have hca := ne_of_L c hc
      simp only [List.mem_cons, hca, false_or, List.not_mem_nil, iff_false]
      exact fun hm => hr2.2.2.1 c hc ((mem_keep _ _).mp hm).1)
    (fun c hc => by
      have hca := ne_of_R c hc
      simp only [List.mem_cons, hca, false_or, List.not_mem_nil, iff_false]
      exact fun hm => ((mem_keep _ _).mp hm).2 hc) sV0 sV₀
  refine ⟨zUr.length, zVr.length, zU₀, zV₀, B₀, B₀', ⟨γU, γU.filter keep, γV, γV.filter keep, zU,
    zUr, zV, zVr, b₁, bUr, b₃, bVr, hA, hs1, hl1, hmU, resR γU nU lU, sUr, rfl, hA', hs3, hl3,
    hmV, resR γV nV lV, sVr, rfl⟩, sU₀, sV₀, ?_, ?_⟩
  · omega
  · omega

end Add

section GapA

variable {ι : Type*} [DecidableEq ι]

theorem SideSys.Ax.add_gen {Y : SideSys ι α} (hY : Y.Ax) {a : ι} (ha : a ∈ Y.labels)
    {c₁ c₂ c₃ c₄ : List ι} (n₁ : c₁.Nodup) (n₂ : c₂.Nodup) (n₃ : c₃.Nodup) (n₄ : c₄.Nodup)
    (l₁ : ∀ c ∈ c₁, c ∈ Y.labels) (l₂ : ∀ c ∈ c₂, c ∈ Y.labels) (l₃ : ∀ c ∈ c₃, c ∈ Y.labels)
    (l₄ : ∀ c ∈ c₄, c ∈ Y.labels) (h2 : a ∈ c₁ ↔ a ∈ c₂) (h3 : a ∈ c₁ ↔ a ∈ c₃)
    (h4 : a ∈ c₁ ↔ a ∈ c₄)
    (hL : ∀ x, succOf x Y.labels = some a → (x ∈ c₁ ↔ x ∈ c₃) ∧ (x ∈ c₂ ↔ x ∈ c₄))
    (hR : ∀ x, succOf a Y.labels = some x → (x ∈ c₁ ↔ x ∈ c₂) ∧ (x ∈ c₃ ↔ x ∈ c₄))
    {z₁ z₂ z₃ z₄ : List α} {B₁ B₂ B₃ B₄ : ℕ} (s₁ : Y.Side c₁ a z₁ B₁) (s₂ : Y.Side c₂ a z₂ B₂)
    (s₃ : Y.Side c₃ a z₃ B₃) (s₄ : Y.Side c₄ a z₄ B₄) :
    z₁.length + z₄.length = z₂.length + z₃.length := by
  by_cases hp : ∃ p, succOf p Y.labels = some a
  · obtain ⟨p, hp⟩ := hp
    cases hq : succOf a Y.labels with
    | some q =>
      exact hY.additive hp hq n₁ n₂ n₃ n₄ l₁ l₂ l₃ l₄ h2 h3 h4 (hL p hp).1 (hL p hp).2
        (hR q hq).1 (hR q hq).2 s₁ s₂ s₃ s₄
    | none =>
      have eUpper := hY.len_of_nb ha n₁ n₃ l₁ l₃ h3 (fun c hc => (hL c hc).1)
        (fun c hc => by rw [hq] at hc; cases hc) s₁ s₃
      have e24 := hY.len_of_nb ha n₂ n₄ l₂ l₄ (h2.symm.trans h4) (fun c hc => (hL c hc).2)
        (fun c hc => by rw [hq] at hc; cases hc) s₂ s₄
      omega
  · have hp' : ∀ c, succOf c Y.labels ≠ some a := fun c hc => hp ⟨c, hc⟩
    have e12 := hY.len_of_nb ha n₁ n₂ l₁ l₂ h2 (fun c hc => absurd hc (hp' c))
      (fun c hc => (hR c hc).1) s₁ s₂
    have e34 := hY.len_of_nb ha n₃ n₄ l₃ l₄ (h3.symm.trans h4) (fun c hc => absurd hc (hp' c))
      (fun c hc => (hR c hc).2) s₃ s₄
    omega

def mixR (L : List ι) (a : ι) (γ δ : List ι) : List ι :=
  γ.filter (fun c => decide (succOf a L ≠ some c)) ++ δ.filter (fun c => decide (succOf a L = some c))

theorem mem_mixR {L : List ι} {a : ι} {γ δ : List ι} {c : ι} :
    c ∈ mixR L a γ δ ↔ (c ∈ γ ∧ succOf a L ≠ some c) ∨ (c ∈ δ ∧ succOf a L = some c) := by
  simp [mixR, List.mem_append, List.mem_filter]

theorem nodup_mixR {L : List ι} {a : ι} {γ δ : List ι} (hγ : γ.Nodup) (hδ : δ.Nodup) :
    (mixR L a γ δ).Nodup := by
  unfold mixR
  refine List.Nodup.append (hγ.filter _) (hδ.filter _) ?_
  intro x h1 h2
  simp only [List.mem_filter, decide_eq_true_eq] at h1 h2
  exact h1.2 h2.2

theorem SideSys.adm_mixR {Y : SideSys ι α} (hnd : Y.labels.Nodup) {lam m : ℕ → ℕ} {a : ι}
    {γ δ : List ι} (hγ : Y.Adm lam m a γ) (hδ : Y.Adm lam m a δ) :
    Y.Adm lam m a (mixR Y.labels a γ δ) := by
  have hna : succOf a Y.labels ≠ some a := fun e => succOf_ne _ hnd e rfl
  refine ⟨nodup_mixR hγ.1 hδ.1, fun c hc => ?_, fun hm => ?_, ?_, ?_⟩
  · rcases mem_mixR.mp hc with h | h
    · exact hγ.2.1 c h.1
    · exact hδ.2.1 c h.1
  · rcases mem_mixR.mp hm with h | h
    · exact hγ.2.2.1 h.1
    · exact hna h.2
  · refine (SideSys.admSide_congr (fun q hq => ?_)).mp hδ.2.2.2.1
    rw [mem_mixR]
    constructor
    · intro hm; exact Or.inr ⟨hm, hq⟩
    · rintro (h | h)
      · exact absurd hq h.2
      · exact h.1
  · refine (SideSys.admSide_congr (fun q hq => ?_)).mp hγ.2.2.2.2
    have hq' : succOf q Y.labels = some a := (succOf_reverse hnd).mp hq
    have hne : succOf a Y.labels ≠ some q := succOf_asymm _ hnd hq'
    rw [mem_mixR]
    constructor
    · intro hm; exact Or.inl ⟨hm, hne⟩
    · rintro (h | h)
      · exact h.1
      · exact absurd h.2 hne

theorem SideSys.Ax.overhang_unique {Y : SideSys ι α} (hY : Y.Ax) {lam m : ℕ → ℕ} {a : ι}
    (ha : a ∈ Y.labels) (F : List ι → List ι)
    (hFn : ∀ γ : List ι, γ.Nodup → a ∉ γ → (F γ).Nodup)
    (hFl : ∀ γ : List ι, (∀ c ∈ γ, c ∈ Y.labels) → ∀ c ∈ F γ, c ∈ Y.labels)
    (hFm : ∀ (γ : List ι) (x : ι), x ≠ a → (x ∈ F γ ↔ x ∈ γ)) (t : Prop)
    (hFa : ∀ γ : List ι, a ∉ γ → (a ∈ F γ ↔ t)) (N : ℕ)
    (hmin : ∀ (γ : List ι) (z : List α) (B : ℕ), Y.Adm lam m a γ → Y.Side (F γ) a z B →
      N ≤ z.length)
    {γ δ γ' δ' : List ι} {z zδ z' zδ' : List α} {B₁ B₂ B₃ B₄ : ℕ}
    (hγ : Y.Adm lam m a γ) (s₁ : Y.Side (F γ) a z B₁) (e₁ : z.length = N)
    (hδ : Y.Adm lam m a δ) (s₂ : Y.Side (F δ) a zδ B₂) (e₂ : zδ.length = N)
    (rγ : Y.ResetL a γ γ') (s₃ : Y.Side (F γ') a z' B₃)
    (rδ : Y.ResetL a δ δ') (s₄ : Y.Side (F δ') a zδ' B₄) :
    z'.length = zδ'.length := by
  have hnd := hY.nodup
  have hna : succOf a Y.labels ≠ some a := fun e => succOf_ne _ hnd e rfl
  have neL : ∀ x, succOf x Y.labels = some a → x ≠ a := fun x hx e => by subst e; exact hna hx
  have neR : ∀ x, succOf a Y.labels = some x → x ≠ a := fun x hx e => by subst e; exact hna hx
  have hμ := SideSys.adm_mixR hnd hγ hδ
  have hμ' := SideSys.adm_mixR hnd hδ hγ
  set μ := mixR Y.labels a γ δ with hμdef
  set μ' := mixR Y.labels a δ γ with hμ'def
  have aγ' : a ∉ γ' := fun hm => hγ.2.2.1 ((rγ.2.2.2 a hna).mp hm)
  have aδ' : a ∉ δ' := fun hm => hδ.2.2.1 ((rδ.2.2.2 a hna).mp hm)
  obtain ⟨zμ, Bμ, sμ⟩ := hY.exists_side ha (hFn μ hμ.1 hμ.2.2.1)
  obtain ⟨zμ', Bμ', sμ'⟩ := hY.exists_side ha (hFn μ' hμ'.1 hμ'.2.2.1)
  have add1 := hY.add_gen ha (hFn γ hγ.1 hγ.2.2.1) (hFn μ' hμ'.1 hμ'.2.2.1)
    (hFn μ hμ.1 hμ.2.2.1) (hFn δ hδ.1 hδ.2.2.1) (hFl γ hγ.2.1) (hFl μ' hμ'.2.1) (hFl μ hμ.2.1)
    (hFl δ hδ.2.1) ((hFa γ hγ.2.2.1).trans (hFa μ' hμ'.2.2.1).symm)
    ((hFa γ hγ.2.2.1).trans (hFa μ hμ.2.2.1).symm) ((hFa γ hγ.2.2.1).trans (hFa δ hδ.2.2.1).symm)
    (fun x hx => by
      have hne : succOf a Y.labels ≠ some x := succOf_asymm _ hnd hx
      rw [hFm _ _ (neL x hx), hFm _ _ (neL x hx), hFm _ _ (neL x hx), hFm _ _ (neL x hx),
        hμdef, hμ'def, mem_mixR, mem_mixR]
      constructor
      · constructor
        · intro h; exact Or.inl ⟨h, hne⟩
        · rintro (h | h)
          · exact h.1
          · exact absurd h.2 hne
      · constructor
        · rintro (h | h)
          · exact h.1
          · exact absurd h.2 hne
        · intro h; exact Or.inl ⟨h, hne⟩)
    (fun x hx => by
      rw [hFm _ _ (neR x hx), hFm _ _ (neR x hx), hFm _ _ (neR x hx), hFm _ _ (neR x hx),
        hμdef, hμ'def, mem_mixR, mem_mixR]
      constructor
      · constructor
        · intro h; exact Or.inr ⟨h, hx⟩
        · rintro (h | h)
          · exact absurd hx h.2
          · exact h.1
      · constructor
        · rintro (h | h)
          · exact absurd hx h.2
          · exact h.1
        · intro h; exact Or.inr ⟨h, hx⟩)
    s₁ sμ' sμ s₂
  have m1 := hmin μ zμ Bμ hμ sμ
  have m2 := hmin μ' zμ' Bμ' hμ' sμ'
  have eμ : zμ.length = N := by omega
  let keepL : ι → Bool := fun c => decide (succOf c Y.labels ≠ some a)
  have mem_keepL : ∀ c, c ∈ μ.filter keepL ↔ c ∈ μ ∧ succOf c Y.labels ≠ some a := by
    intro c; simp [keepL, List.mem_filter]
  have nν : (μ.filter keepL).Nodup := hμ.1.filter _
  have lν : ∀ c ∈ μ.filter keepL, c ∈ Y.labels := fun c hc => hμ.2.1 c ((mem_keepL c).mp hc).1
  have aν : a ∉ μ.filter keepL := fun hm => hμ.2.2.1 ((mem_keepL a).mp hm).1
  obtain ⟨zν, Bν, sν⟩ := hY.exists_side ha (hFn _ nν aν)
  have add2 := hY.add_gen ha (hFn γ hγ.1 hγ.2.2.1) (hFn γ' rγ.1 aγ') (hFn μ hμ.1 hμ.2.2.1)
    (hFn _ nν aν) (hFl γ hγ.2.1) (hFl γ' rγ.2.1) (hFl μ hμ.2.1) (hFl _ lν)
    ((hFa γ hγ.2.2.1).trans (hFa γ' aγ').symm) ((hFa γ hγ.2.2.1).trans (hFa μ hμ.2.2.1).symm)
    ((hFa γ hγ.2.2.1).trans (hFa _ aν).symm)
    (fun x hx => by
      have hne : succOf a Y.labels ≠ some x := succOf_asymm _ hnd hx
      rw [hFm _ _ (neL x hx), hFm _ _ (neL x hx), hFm _ _ (neL x hx), hFm _ _ (neL x hx),
        mem_keepL, hμdef, mem_mixR]
      constructor
      · constructor
        · intro h; exact Or.inl ⟨h, hne⟩
        · rintro (h | h)
          · exact h.1
          · exact absurd h.2 hne
      · exact iff_of_false (rγ.2.2.1 x hx) (fun h => h.2 hx))
    (fun x hx => by
      have hne : succOf x Y.labels ≠ some a := succOf_asymm _ hnd hx
      rw [hFm _ _ (neR x hx), hFm _ _ (neR x hx), hFm _ _ (neR x hx), hFm _ _ (neR x hx),
        mem_keepL]
      exact ⟨(rγ.2.2.2 x hne).symm, ⟨fun h => ⟨h, hne⟩, fun h => h.1⟩⟩)
    s₁ s₃ sμ sν
  have e3 := hY.len_of_nb ha (hFn _ nν aν) (hFn δ' rδ.1 aδ') (hFl _ lν) (hFl δ' rδ.2.1)
    ((hFa _ aν).trans (hFa δ' aδ').symm)
    (fun x hx => by
      rw [hFm _ _ (neL x hx), hFm _ _ (neL x hx), mem_keepL]
      exact iff_of_false (fun h => h.2 hx) (rδ.2.2.1 x hx))
    (fun x hx => by
      have hne : succOf x Y.labels ≠ some a := succOf_asymm _ hnd hx
      rw [hFm _ _ (neR x hx), hFm _ _ (neR x hx), mem_keepL, hμdef, mem_mixR,
        rδ.2.2.2 x hne]
      constructor
      · rintro ⟨h | h, -⟩
        · exact absurd hx h.2
        · exact h.1
      · intro h; exact ⟨Or.inr ⟨h, hx⟩, hne⟩)
    sν s₄
  omega

theorem SideSys.Ax.markL_unique {Y : SideSys ι α} (hY : Y.Ax) {lam m : ℕ → ℕ} {a : ι}
    (ha : a ∈ Y.labels) {NU NV LU LV NU' NV' LU' LV' : ℕ}
    (h : Y.MarkL lam m a NU NV LU LV) (h' : Y.MarkL lam m a NU' NV' LU' LV') :
    NU' = NU ∧ NV' = NV ∧ LU' = LU ∧ LV' = LV := by
  obtain ⟨γU, γU', γV, γV', zU, zU', zV, zV', b₁, b₂, b₃, b₄, hA, hs1, hl1, hmU, hr1, hs2, hl2,
    hA', hs3, hl3, hmV, hr2, hs4, hl4⟩ := h
  obtain ⟨δU, δU', δV, δV', yU, yU', yV, yV', c₁, c₂, c₃, c₄, hB, ht1, hk1, hmU', hq1, ht2, hk2,
    hB', ht3, hk3, hmV', hq2, ht4, hk4⟩ := h'
  have eU : NU' = NU := LeastOf.unique hmU' hmU
  have eV : NV' = NV := LeastOf.unique hmV' hmV
  subst eU eV
  refine ⟨rfl, rfl, ?_, ?_⟩
  · have e := hY.overhang_unique ha id (fun γ h _ => h) (fun γ h => h) (fun _ _ _ => Iff.rfl)
      False (fun γ hγ => iff_false_intro hγ) NU'
      (fun γ z B hA0 hs0 => hmU.2 _ ⟨γ, z, B, hA0, hs0, rfl⟩)
      hA hs1 hl1 hB ht1 hk1 hr1 hs2 hq1 ht2
    rw [← hl2, ← hk2]; exact e.symm
  · have consL : ∀ γ : List ι, (∀ c ∈ γ, c ∈ Y.labels) → ∀ c ∈ a :: γ, c ∈ Y.labels := by
      intro γ hγ c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ha
      · exact hγ c hc
    have e := hY.overhang_unique ha (fun γ => a :: γ)
      (fun γ h haγ => List.nodup_cons.mpr ⟨haγ, h⟩) consL
      (fun γ x hx => by simp [hx]) True (fun γ _ => iff_true_intro List.mem_cons_self) NV'
      (fun γ z B hA0 hs0 => hmV.2 _ ⟨γ, z, B, hA0, hs0, rfl⟩)
      hA' hs3 hl3 hB' ht3 hk3 hr2 hs4 hq2 ht4
    rw [← hl4, ← hk4]; exact e.symm

end GapA

end Marks

section Word

variable {C : RankCtx α}

abbrev RankCtx.rel (C : RankCtx α) (r : List α) : List α := (List.replicate C.n r).flatten

def RankCtx.TieData (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (X : List α) (ℓ : ℕ)
    (r : List α) (p : ℤ) (NU NV : ℕ) : Prop :=
  ∃ (P u S v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' x₁ w₁ P' S' : List α) (LU LV : ℕ),
    C.LongOcc θ X P u S ∧ P.length = ℓ ∧
    r ∈ C.Root ∧ C.IsCompl r u v ∧ C.Type2 P S v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' ∧
    L' ++ D₃ = P' ++ x₁ ∧ E₃ ++ R' = w₁ ++ S' ∧ C.MaxOcc P' (x₁ ++ v' ++ w₁) S' ∧
    ((TState.ofWord C θ X).sys C).MarkL lam m ℓ NU NV LU LV ∧
    p = (LU : ℤ) - NU + x₁.length - D₂.length + NV - LV

open Classical in
noncomputable def RankCtx.tieC [LinearOrder α] (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ)
    (X : List α) (ℓ : ℕ) : Bool :=
  decide (∃ r p NU NV, C.TieData θ lam m X ℓ r p NU NV ∧
    (NV < NU ∨ (NU = NV ∧ (tieCut C.inv (C.rel r) p).tieAbs C.inv = true)))

theorem RankCtx.side_nil_eq (hC : C.Axioms) {θ : ℕ} {X : List α} (H : C.WordHyp θ X)
    {P u S : List α} (h : C.LongOcc θ X P u S) {z : List α} {B : ℕ}
    (hz : (TState.ofWord C θ X).Side C [] P.length z B) : z = u := by
  rw [TState.side_of_not_mem (by simp)] at hz
  obtain ⟨P₀, x, k, y, S₀, b, ho, rfl, -⟩ := hz
  obtain ⟨hl, hlong⟩ := TState.ofWord_occ hC H ho
  exact (C.maxOcc_eq_of_start hlong.1 h.1 hlong.2.1 h.2.1 (by rw [hl])).2.1

theorem RankCtx.side_self_eq (hC : C.Axioms) {θ : ℕ} {X : List α} (H : C.WordHyp θ X)
    {P u S P' w S' : List α} (h : C.LongOcc θ X P u S) (hh : C.HatOcc P u S P' w S')
    {z : List α} {B : ℕ} (hz : (TState.ofWord C θ X).Side C [P.length] P.length z B) :
    z = w := by
  rw [TState.side_of_mem (by simp)] at hz
  obtain ⟨P₀, x, k, y, S₀, b, P'', S'', ho, hh', -⟩ := hz
  have e : [P.length].erase P.length = [] := by simp
  rw [e] at ho
  obtain ⟨hl, hlong⟩ := TState.ofWord_occ hC H ho
  obtain ⟨e1, e2, e3⟩ := C.maxOcc_eq_of_start hlong.1 h.1 hlong.2.1 h.2.1 (by rw [hl])
  rw [e1, e2, e3] at hh'
  obtain ⟨a, ha, hfa, hθa⟩ := h.2.2
  have hb := H.semi' P u S a h.1 h.2.1 ha hfa hθa
  have l1 : (C.τ + 1) * a.length ≤ θ * a.length := Nat.mul_le_mul_right _ (by have := H.θ_low; omega)
  have l2 : (2 * C.S + C.τ + 1) * a.length ≤ (4 * C.S + 3 * C.τ + 4) * a.length :=
    Nat.mul_le_mul_right _ (by omega)
  exact hC.hatOcc_unique ha hfa (by omega) (by omega) hh' hh

theorem RankCtx.Type2.winv' (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    {P S v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α} (T : C.Type2 P S v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') :
    C.Type2 (winv C.inv S) (winv C.inv P) (winv C.inv v) (winv C.inv R') (winv C.inv E₂)
      (winv C.inv E₁) (winv C.inv E₃) (winv C.inv v') (winv C.inv D₂) (winv C.inv D₁)
      (winv C.inv D₃) (winv C.inv L') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, htri _ _ _ T.triE, htri _ _ _ T.triD⟩
  · rw [T.hR, winv_append]
  · rw [T.hL, winv_append]
  · rw [T.hv]
    simp only [winv_append, List.append_assoc]
  · have e : winv C.inv S ++ winv C.inv v ++ winv C.inv P = winv C.inv (P ++ v ++ S) := by
      simp only [winv_append, List.append_assoc]
    rw [e, hcan, T.hres]
    simp only [winv_append, List.append_assoc]
  · intro e
    apply T.hne
    have := congrArg List.length e
    rw [winv_length, List.length_nil] at this
    exact List.eq_nil_of_length_eq_zero this

theorem RankCtx.TieData.mirror (hC : C.Axioms)
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    (h2n : 2 ≤ C.n) {θ : ℕ} {lam m : ℕ → ℕ} {X X' : List α} (H : C.WordHyp θ X)
    (hX' : X' = winv C.inv X) {φ φ' : ℕ → ℕ} {ψ ψ' : List α → List α}
    (I : RankR.SysIso ((TState.ofWord C θ X).sys C).rev ((TState.ofWord C θ X').sys C) φ φ' ψ ψ')
    (hφ : ∀ P u S, C.LongOcc θ X P u S → φ P.length = S.length)
    {ℓ : ℕ} {r : List α} {p : ℤ} {NU NV : ℕ} (hd : C.TieData θ lam m X ℓ r p NU NV) :
    ∃ r' p', C.TieData θ lam m X' (φ ℓ) r' p' NU NV ∧
      (NU = NV → tieCut C.inv (C.rel r') p' = (tieCut C.inv (C.rel r) p).inverse C.inv) := by
  subst hX'
  obtain ⟨P, u, S, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, P', S', LU, LV, hlong, hP, hr,
    hv, T, hL, hR, hM, hmark, hp⟩ := hd
  have hY := H.sysAx hC
  have hℓ : ℓ ∈ (TState.ofWord C θ X).labels := by
    rw [← hP]; exact (TState.ofWord_occ_of_long hC H hlong).1
  obtain ⟨RU, RV, zU₀, zV₀, B₀, B₀', hmR, sU₀, sV₀, eU, eV⟩ := hY.markR_of_markL hℓ hmark
  have zu : zU₀ = u := C.side_nil_eq hC H hlong (by rw [hP]; exact sU₀)
  have hh : C.HatOcc P u S P' (x₁ ++ v' ++ w₁) S' :=
    ⟨r, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, hr, hv, T, hL, hR, rfl, hM⟩
  have zv : zV₀ = x₁ ++ v' ++ w₁ := C.side_self_eq hC H hlong hh (by rw [hP]; exact sV₀)
  have hmL' := I.markL (List.mem_reverse.mpr hℓ) (SideSys.markL_rev_of hY.nodup hmR)
  have hlong' := RankR.longOcc_winv hC hlong
  have hrl := (hC.root_primitive r hr).length_pos
  obtain ⟨-, -, hrel'⟩ := RankCtx.IsCompl.rotate_pow hv hrl
  obtain ⟨wv, hwv, hvw⟩ := hv
  refine ⟨winv C.inv (r.rotate u.length),
    (RU : ℤ) - NU + w₁.length - E₁.length + NV - RV,
    ⟨winv C.inv S, winv C.inv u, winv C.inv P, winv C.inv v, winv C.inv R', winv C.inv E₂,
      winv C.inv E₁, winv C.inv E₃, winv C.inv v', winv C.inv D₂, winv C.inv D₁, winv C.inv D₃,
      winv C.inv L', winv C.inv w₁, winv C.inv x₁, winv C.inv S', winv C.inv P', RU, RV,
      hlong', ?_, hC.root_inv _ (hC.root_rotate r hr _), ⟨v, hrel'.symm ▸ rfl, rfl⟩,
      T.winv' hcan htri, ?_, ?_, ?_, hmL', ?_⟩, ?_⟩
  · rw [winv_length, ← hφ P u S hlong, hP]
  · have := congrArg (winv C.inv) hR
    simpa only [winv_append] using this
  · have := congrArg (winv C.inv) hL
    simpa only [winv_append] using this
  · have := hC.maxOcc_winv hM
    simpa only [winv_append, List.append_assoc] using this
  · simp only [winv_length]
  · intro htie
    have hN : (C.rel r).length = u.length + v.length := by
      show ((List.replicate C.n r).flatten).length = _
      rw [← hwv, hvw, List.length_append, winv_length]
    have hrelr : C.rel (winv C.inv (r.rotate u.length)) = winv C.inv ((C.rel r).rotate u.length) := by
      show (List.replicate C.n (winv C.inv (r.rotate u.length))).flatten = _
      rw [← hrel', hvw]
      show winv C.inv u ++ winv C.inv wv = winv C.inv (((List.replicate C.n r).flatten).rotate u.length)
      rw [← hwv, List.rotate_append_length_eq, winv_append]
    have hNlen : 2 ≤ (C.rel r).length := by
      show 2 ≤ ((List.replicate C.n r).flatten).length
      simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
      nlinarith
    have hLle : u.length ≤ (C.rel r).length := by rw [hN]; omega
    have hvlen : v.length = D₂.length + v'.length + E₁.length := by
      rw [T.hv]; simp only [List.length_append]
    have eU' : LU + RU = u.length + NU := by rw [eU, zu]
    have eV' : LV + RV = x₁.length + v'.length + w₁.length + NV := by
      rw [eV, zv]; simp only [List.length_append]
    rw [hrelr, ← tieCut_reflect hC.inv_inv (C.rel r) hNlen hLle p]
    congr 1
    rw [hp, hN]
    push_cast
    have eU'' : (LU : ℤ) + RU = u.length + NU := by exact_mod_cast eU'
    have eV'' : (LV : ℤ) + RV = x₁.length + v'.length + w₁.length + NV := by exact_mod_cast eV'
    have hv'' : (v.length : ℤ) = D₂.length + v'.length + E₁.length := by exact_mod_cast hvlen
    rw [hv'', htie] at *
    linarith

end Word

section Periodic

theorem tieCut_pow_add_int (inv : α → α) (a : List α) (n : ℕ) (x : ℤ) (j : ℤ) :
    tieCut inv (List.replicate n a).flatten (x + 2 * a.length * j) =
      tieCut inv (List.replicate n a).flatten x := by
  rcases Int.eq_nat_or_neg j with ⟨k, rfl | rfl⟩
  · exact tieCut_pow_add inv a n x k
  · have e : x = (x + 2 * (a.length : ℤ) * -(k : ℤ)) + 2 * a.length * (k : ℤ) := by ring
    conv_rhs => rw [e]
    rw [tieCut_pow_add]

end Periodic

section DataFacts

variable {C : RankCtx α}

theorem RankCtx.rel_length (C : RankCtx α) (r : List α) : (C.rel r).length = C.n * r.length := by
  simp [RankCtx.rel, List.length_flatten, List.map_replicate, List.sum_replicate]

theorem RankCtx.TieData.minUV {θ : ℕ} {lam m : ℕ → ℕ} {X : List α} {ℓ : ℕ} {r : List α} {p : ℤ}
    {NU NV : ℕ} (h : C.TieData θ lam m X ℓ r p NU NV) :
    ((TState.ofWord C θ X).sys C).MinU lam m ℓ NU ∧
      ((TState.ofWord C θ X).sys C).MinV lam m ℓ NV ∧ r ∈ C.Root := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr, _, _, _, _, _,
    hmark, _⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmU, _, _, _, _, _, _, hmV, _⟩ := hmark
  exact ⟨hmU, hmV, hr⟩

def RankCtx.HatOff (C : RankCtx α) (P u S r : List α) (q : ℤ) : Prop :=
  ∃ (v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' x₁ w₁ P' S' : List α), r ∈ C.Root ∧ C.IsCompl r u v ∧
    C.Type2 P S v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' ∧ L' ++ D₃ = P' ++ x₁ ∧ E₃ ++ R' = w₁ ++ S' ∧
    C.MaxOcc P' (x₁ ++ v' ++ w₁) S' ∧ q = (x₁.length : ℤ) - D₂.length

theorem RankCtx.root_eq_of_compl (hC : C.Axioms) {θ : ℕ} {X P u S : List α}
    (H : C.WordHyp θ X) (h : C.LongOcc θ X P u S) {r r' v v' : List α} (hr : r ∈ C.Root)
    (hr' : r' ∈ C.Root) (hv : C.IsCompl r u v) (hv' : C.IsCompl r' u v') : r' = r := by
  obtain ⟨a, ha, hfa, hθa⟩ := h.2.2
  have hθ := H.θ_low
  have hθ1 : (C.τ + 1) * a.length ≤ u.length :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hθa
  have hal := (hC.root_primitive a ha).length_pos
  have l1 : r.length = a.length := hC.root_length_eq ha hr hfa (RankCtx.IsCompl.fracPower hv) hθ1
  have l2 : r'.length = a.length :=
    hC.root_length_eq ha hr' hfa (RankCtx.IsCompl.fracPower hv') hθ1
  have hle : a.length ≤ u.length := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hθ1
  have key : ∀ b w : List α, C.IsCompl b u w → b.length = a.length → b = u.take b.length := by
    intro b w hw hb
    obtain ⟨w', hw', -⟩ := hw
    have e1 : (u ++ w').take b.length = u.take b.length :=
      List.take_append_of_le_length (by omega)
    rw [hw'] at e1
    rw [← e1]
    cases hn : C.n with
    | zero =>
      rw [hn] at hw'
      have := congrArg List.length hw'
      simp only [List.length_append, List.replicate_zero, List.flatten_nil, List.length_nil] at this
      omega
    | succ k =>
      rw [List.replicate_succ, List.flatten_cons, List.take_left' rfl]
  rw [key r' v' hv' l2, key r v hv l1, l1, l2]

theorem RankCtx.TieData.compare (hC : C.Axioms) {θ : ℕ} {lam m : ℕ → ℕ} {X : List α}
    (H : C.WordHyp θ X) {ℓ : ℕ} {r r' : List α} {p p' : ℤ} {NU NV NU' NV' : ℕ}
    (h : C.TieData θ lam m X ℓ r p NU NV) (h' : C.TieData θ lam m X ℓ r' p' NU' NV') :
    ∃ (P u S : List α) (q q' : ℤ), C.LongOcc θ X P u S ∧ C.HatOff P u S r q ∧
      C.HatOff P u S r q' ∧ r' = r ∧ NU' = NU ∧ NV' = NV ∧ p' = p + (q' - q) := by
  obtain ⟨P, u, S, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, P', S', LU, LV, hlong, hP, hr,
    hv, T, hL, hR, hM, hmark, hp⟩ := h
  obtain ⟨P₂, u₂, S₂, v₂, L'₂, D₁₂, D₂₂, D₃₂, v'₂, E₁₂, E₂₂, E₃₂, R'₂, x₁₂, w₁₂, P'₂, S'₂, LU₂,
    LV₂, hlong₂, hP₂, hr₂, hv₂, T₂, hL₂, hR₂, hM₂, hmark₂, hp₂⟩ := h'
  obtain ⟨e1, e2, e3⟩ := C.maxOcc_eq_of_start hlong.1 hlong₂.1 hlong.2.1 hlong₂.2.1
    (by rw [hP, hP₂])
  subst e1 e2 e3
  have hY := H.sysAx hC
  have hℓ : ℓ ∈ (TState.ofWord C θ X).labels := by
    rw [← hP]; exact (TState.ofWord_occ_of_long hC H hlong).1
  obtain ⟨eU, eV, eLU, eLV⟩ := hY.markL_unique hℓ hmark hmark₂
  have hrr := C.root_eq_of_compl hC H hlong hr hr₂ hv hv₂
  subst hrr
  refine ⟨P, u, S, (x₁.length : ℤ) - D₂.length, (x₁₂.length : ℤ) - D₂₂.length, hlong,
    ⟨v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, P', S', hr, hv, T, hL, hR, hM, rfl⟩,
    ⟨v₂, L'₂, D₁₂, D₂₂, D₃₂, v'₂, E₁₂, E₂₂, E₃₂, R'₂, x₁₂, w₁₂, P'₂, S'₂, hr₂, hv₂, T₂, hL₂,
      hR₂, hM₂, rfl⟩, rfl, eU, eV, ?_⟩
  rw [hp, hp₂, eU, eV, eLU, eLV]
  ring

theorem SideSys.exists_markL {ι : Type*} [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {n E K : ℕ} (hQ : Y.Quant n E K) {lam m : ℕ → ℕ} (hlam : n + K + 4 * E ≤ lam (m 1)) {a : ι}
    (ha : a ∈ Y.labels) : ∃ NU NV LU LV, Y.MarkL lam m a NU NV LU LV := by
  obtain ⟨NU, hU⟩ := SideSys.exists_minU hY hQ hlam ha
  obtain ⟨NV, hV⟩ := SideSys.exists_minV hY hQ hlam ha
  obtain ⟨γ, z, B, hA, hs, hl⟩ := hU.1
  obtain ⟨γ', z', B', hA', hs', hl'⟩ := hV.1
  let keepL : ι → Bool := fun c => decide (succOf c Y.labels ≠ some a)
  have mem_keepL : ∀ (δ : List ι) (c : ι), c ∈ δ.filter keepL ↔ c ∈ δ ∧ succOf c Y.labels ≠ some a := by
    intro δ c; simp [keepL, List.mem_filter]
  have resL : ∀ δ : List ι, δ.Nodup → (∀ c ∈ δ, c ∈ Y.labels) → Y.ResetL a δ (δ.filter keepL) := by
    intro δ nδ lδ
    refine ⟨nδ.filter _, fun c hc => lδ c ((mem_keepL δ c).mp hc).1,
      fun c hc hm => ((mem_keepL δ c).mp hm).2 hc, fun c hc => ?_⟩
    rw [mem_keepL]
    exact ⟨fun h => h.1, fun h => ⟨h, hc⟩⟩
  have r1 := resL γ hA.1 hA.2.1
  have r2 := resL γ' hA'.1 hA'.2.1
  have a2 : a ∉ γ'.filter keepL := fun hm => hA'.2.2.1 ((mem_keepL _ _).mp hm).1
  obtain ⟨zl, Bl, hsl⟩ := hY.exists_side ha r1.1
  obtain ⟨zl', Bl', hsl'⟩ := hY.exists_side ha (List.nodup_cons.mpr ⟨a2, r2.1⟩)
  exact ⟨NU, NV, zl.length, zl'.length, γ, γ.filter keepL, γ', γ'.filter keepL, z, zl, z', zl',
    B, Bl, B', Bl', hA, hs, hl, hl ▸ hU, r1, hsl, rfl, hA', hs', hl', hl' ▸ hV, r2, hsl', rfl⟩

theorem RankCtx.tieData_exists (hC : C.Axioms) {θ : ℕ} {X : List α} (H : C.WordHyp θ X)
    {lam m : ℕ → ℕ}
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1)) {ℓ : ℕ} (hℓ : ℓ ∈ (TState.ofWord C θ X).labels) :
    ∃ r p NU NV, C.TieData θ lam m X ℓ r p NU NV := by
  obtain ⟨P, u, S, hlong, hP⟩ := RankR.ofWord_label_occ hC H hℓ
  obtain ⟨b, hb, hfb, hθb⟩ := hlong.2.2
  have hsemi := H.semi' P u S b hlong.1 hlong.2.1 hb hfb hθb
  have hθ := H.θ_low
  have hA' : P ++ u ++ S ∈ C.Can := by rw [← hlong.1]; exact H.can
  have l1 : (C.τ + 1) * b.length ≤ θ * b.length := Nat.mul_le_mul_right _ (by omega)
  have l2 : 2 * (C.τ * b.length) ≤ (4 * C.S + 3 * C.τ + 4) * b.length := by
    have : (2 * C.τ) * b.length ≤ (4 * C.S + 3 * C.τ + 4) * b.length :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_assoc] at this
    exact this
  obtain ⟨P', w, S', hh⟩ := hC.hatOcc_exists hA' hlong.2.1 hb hfb (by omega) (by omega)
  obtain ⟨r, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, hr, hv, T2, hL, hR, hw, hM⟩ := hh
  obtain ⟨NU, NV, LU, LV, hmark⟩ :=
    SideSys.exists_markL (H.sysAx hC) (H.sysQuant hC) hlam hℓ
  rw [hw] at hM
  exact ⟨r, _, NU, NV, P, u, S, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, P', S', LU, LV,
    hlong, hP, hr, hv, T2, hL, hR, hM, hmark, rfl⟩

end DataFacts

namespace RankR

variable {m n τ k : ℕ}

theorem fb_inj (m : ℕ) :
    Function.Injective (fun x : Fin m × Bool => 2 * x.1.val + (if x.2 then 1 else 0)) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only at h
  have hb : b = b' := by
    cases b <;> cases b' <;> simp at h ⊢ <;> omega
  subst hb
  have ha : a.val = a'.val := by cases b <;> simp at h <;> omega
  rw [Fin.ext ha]

@[instance_reducible] def fbOrd (m : ℕ) : LinearOrder (Fin m × Bool) := LinearOrder.lift' _ (fb_inj m)

variable (T : TowerFull m n τ 0 (k : ℕ∞))

noncomputable def tieCR : Wd m → ℕ → Bool :=
  @RankCtx.tieC _ (fbOrd m) (ctxR T) (5 * τ + 3) (thr n τ) mSeq

theorem tieCR_inv (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) : TieInv T (tieCR T) := by
  letI := fbOrd m
  intro Y hY P u S h
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have hw : ∀ X : Wd m, winv (ctxR T).inv X = FreeGroup.invRev X := ctxR_winv T
  have H := wordHyp_of_lam T (by omega) (by omega) hY
  have H' : (ctxR T).WordHyp (5 * τ + 3) (FreeGroup.invRev Y) := by
    rw [← hw]; exact wordHyp_inv T hτ hn hY
  have hY' : FreeGroup.invRev Y ∈ S47.SCan (ctxR T) ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1) :=
    f_scan_inv T (fun _ _ => false) (by omega) (by omega) _ Y hY
  have I := mirror_iso T (mirrorAt_of T hτ hn hY)
  have I' := mirror_iso T (mirrorAt_of T hτ hn hY')
  rw [FreeGroup.invRev_invRev] at I'
  have hcan := ctxR_can_winv T
  have htri := ctxR_tri_winv T
  have h2n : 2 ≤ (ctxR T).n := by rw [ctxR_n]; omega
  have hlabS : mirLab (ctxR T) (5 * τ + 3) Y P.length = S.length := mirLab_eq h
  have hlong' := longOcc_winv hC h
  simp only [hw] at hlong'
  have hlabP : mirLab (ctxR T) (5 * τ + 3) (FreeGroup.invRev Y) S.length = P.length := by
    have := mirLab_eq hlong'
    rwa [FreeGroup.invRev_length, FreeGroup.invRev_length] at this
  unfold tieCR RankCtx.tieC
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨r, p, NU, NV, hd, hwin⟩
    obtain ⟨r', p', hd', hc⟩ := hd.mirror hC hcan htri h2n H'
      (by rw [hw, FreeGroup.invRev_invRev]) I' (fun P u S h => mirLab_eq h)
    rw [hlabP] at hd'
    refine ⟨r', p', NU, NV, hd', ?_⟩
    rcases hwin with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · refine Or.inr ⟨h1, ?_⟩
      rw [hc h1, TBCut.tieAbs_inverse hC.inv_inv]
      exact h2
  · rintro ⟨r, p, NU, NV, hd, hwin⟩
    obtain ⟨r', p', hd', hc⟩ := hd.mirror hC hcan htri h2n H (hw Y).symm I
      (fun P u S h => mirLab_eq h)
    rw [hlabS] at hd'
    refine ⟨r', p', NU, NV, hd', ?_⟩
    rcases hwin with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · refine Or.inr ⟨h1, ?_⟩
      rw [hc h1, TBCut.tieAbs_inverse hC.inv_inv]
      exact h2

noncomputable def tieT (r : Wd m) (p : ℤ) : Bool :=
  @TBCut.tieAbs _ (fbOrd m) (ctxR T).inv (tieCut (ctxR T).inv ((ctxR T).rel r) p)

open Classical in
noncomputable def tieVal (r : Wd m) (p : ℤ) (NU NV : ℕ) : Bool :=
  decide (NV < NU ∨ (NU = NV ∧ tieT T r p = true))

theorem tieVal_true {r : Wd m} {p : ℤ} {NU NV : ℕ} :
    tieVal T r p NU NV = true ↔ (NV < NU ∨ (NU = NV ∧ tieT T r p = true)) := by
  unfold tieVal; exact decide_eq_true_iff

theorem tieVal_false {r : Wd m} {p : ℤ} {NU NV : ℕ} :
    tieVal T r p NU NV = false ↔ ¬ (NV < NU ∨ (NU = NV ∧ tieT T r p = true)) := by
  unfold tieVal; exact decide_eq_false_iff_not

def WDAt (X : Wd m) : Prop :=
  ∀ (ℓ : ℕ) (r r' : Wd m) (p p' : ℤ) (NU NV NU' NV' : ℕ),
    (ctxR T).TieData (5 * τ + 3) (thr n τ) mSeq X ℓ r p NU NV →
    (ctxR T).TieData (5 * τ + 3) (thr n τ) mSeq X ℓ r' p' NU' NV' → NU = NV →
      r' = r ∧ ∃ j : ℤ, p' = p + 2 * r.length * j

def PosAt (A B : Wd m) (u : ℕ) (e : ℕ ≃ ℕ) (Down : List ℕ) : Prop :=
  ∀ a ∈ (TState.ofWord (ctxR T) (5 * τ + 3) A).labels, a ∉ Down →
    ∃ (r r' : Wd m) (p p' : ℤ) (NU NV NU' NV' : ℕ),
      (ctxR T).TieData (5 * τ + 3) (thr n τ) mSeq A a r p NU NV ∧
      (ctxR T).TieData (5 * τ + 3) (thr n τ) mSeq B (e a) r' p' NU' NV' ∧
      (if a = u then NU' = NV ∧ NV' = NU ∧ (NU = NV → ∃ (k : ℕ) (j : ℤ),
          (ctxR T).rel r' = (winv (ctxR T).inv ((ctxR T).rel r)).rotate k ∧
          p' + 2 * k = -p + 2 * ((ctxR T).rel r).length * j)
       else NU' = NU ∧ NV' = NV ∧ (NU = NV → ∃ (k : ℕ) (j : ℤ),
          (ctxR T).rel r' = ((ctxR T).rel r).rotate k ∧
          p' + 2 * k = p + 2 * ((ctxR T).rel r).length * j))

theorem tieCR_eq {X : Wd m} (hWD : WDAt T X) {ℓ : ℕ} {r : Wd m} {p : ℤ} {NU NV : ℕ}
    (hd : (ctxR T).TieData (5 * τ + 3) (thr n τ) mSeq X ℓ r p NU NV) :
    tieCR T X ℓ = tieVal T r p NU NV := by
  unfold tieCR RankCtx.tieC tieVal
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨r', p', NU', NV', hd', hw'⟩
    obtain ⟨hU, hV, -⟩ := hd.minUV
    obtain ⟨hU', hV', -⟩ := hd'.minUV
    have e1 : NU' = NU := LeastOf.unique hU' hU
    have e2 : NV' = NV := LeastOf.unique hV' hV
    subst e1 e2
    rcases hw' with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · refine Or.inr ⟨h1, ?_⟩
      obtain ⟨hrr, j, hpp⟩ := hWD ℓ r r' p p' NU' NV' NU' NV' hd hd' h1
      rw [hrr, hpp] at h2
      have e := tieCut_pow_add_int (ctxR T).inv r (ctxR T).n p j
      unfold tieT
      rw [← e]
      exact h2
  · rintro hw
    exact ⟨r, p, NU, NV, hd, hw⟩

def TieRootsAt (X : Wd m) : Prop :=
  ∀ (ℓ : ℕ) (r : Wd m) (p : ℤ) (N : ℕ),
    (ctxR T).TieData (5 * τ + 3) (thr n τ) mSeq X ℓ r p N N →
      1 < r.length ∧ L515.CycRed (ctxR T).inv r

theorem tieRootsAt_of (hR : (ctxR T).TieRoots) (X : Wd m) : TieRootsAt T X := by
  intro ℓ r p N hd
  have hr := hd.minUV.2.2
  exact ⟨hR.root_len r hr, hR.root_red r hr⟩

theorem tieCR_corr_at (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) (hodd : n % 2 = 1)
    {A B : Wd m} {u : ℕ} {e : ℕ ≃ ℕ} {Down : List ℕ} (hRA : TieRootsAt T A)
    (hWDA : WDAt T A) (hWDB : WDAt T B) (hP : PosAt T A B u e Down) :
    ∀ a ∈ (TState.ofWord (ctxR T) (5 * τ + 3) A).labels, a ∉ Down →
      tieCR T B (e a) = (if a = u then !tieCR T A a else tieCR T A a) := by
  letI := fbOrd m
  intro a ha haD
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨r, r', p, p', NU, NV, NU', NV', hdA, hdB, hrel⟩ := hP a ha haD
  rw [tieCR_eq T hWDA hdA, tieCR_eq T hWDB hdB]
  have hr := hdA.minUV.2.2
  have n3 : 3 ≤ (ctxR T).n := by rw [ctxR_n]; omega
  by_cases hau : a = u
  · simp only [hau, ↓reduceIte] at hrel ⊢
    obtain ⟨e1, e2, hcut⟩ := hrel
    rw [e1, e2]
    have key : NU = NV → tieT T r' p' = !tieT T r p := by
      intro htie
      obtain ⟨hlen, hred⟩ := hRA a r p NU (by rw [← htie] at hdA; exact hdA)
      have hUV := TBCut.U_ne_V hC.inv_ne hC.inv_inv (hC.root_primitive r hr) hodd n3 hlen hred
        (tieCut_isCut hC.inv_inv ((ctxR T).rel r) p)
      have hNlen : 2 ≤ ((ctxR T).rel r).length := by
        rw [RankCtx.rel_length]
        have : 3 * 2 ≤ (ctxR T).n * r.length := Nat.mul_le_mul n3 hlen
        omega
      obtain ⟨k, j, hrr, hpp⟩ := hcut htie
      unfold tieT
      rw [hrr, tieCut_rotate, hpp, ← winv_length (ctxR T).inv ((ctxR T).rel r), tieCut_add_mul,
        tieCut_swap hC.inv_inv _ hNlen, TBCut.tieAbs_swap hC.inv_inv hUV]
    cases hb : tieVal T r p NU NV
    · rw [tieVal_false] at hb
      show tieVal T r' p' NV NU = true
      rw [tieVal_true]
      rcases lt_trichotomy NU NV with h | h | h
      · exact Or.inl h
      · subst h
        refine Or.inr ⟨rfl, ?_⟩
        rw [key rfl]
        cases ht : tieT T r p
        · rfl
        · exact absurd (Or.inr ⟨rfl, ht⟩) hb
      · exact absurd (Or.inl h) hb
    · rw [tieVal_true] at hb
      show tieVal T r' p' NV NU = false
      rw [tieVal_false]
      rintro (h | ⟨h1, h2⟩)
      · rcases hb with hb | ⟨hb1, -⟩
        · omega
        · omega
      · subst h1
        rw [key rfl] at h2
        rcases hb with hb | ⟨-, hb2⟩
        · omega
        · rw [hb2] at h2; exact absurd h2 (by decide)
  · simp only [hau, ↓reduceIte] at hrel ⊢
    obtain ⟨e1, e2, hcut⟩ := hrel
    rw [e1, e2]
    unfold tieVal
    apply decide_eq_decide.mpr
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · refine Or.inr ⟨h1, ?_⟩
        obtain ⟨k, j, hrr, hpp⟩ := hcut h1
        unfold tieT at h2 ⊢
        rw [hrr, tieCut_rotate, hpp, tieCut_add_mul] at h2
        exact h2
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · refine Or.inr ⟨h1, ?_⟩
        obtain ⟨k, j, hrr, hpp⟩ := hcut h1
        unfold tieT at h2 ⊢
        rw [hrr, tieCut_rotate, hpp, tieCut_add_mul]
        exact h2

def Type2WD : Prop :=
  ∀ X : Wd m, (ctxR T).WordHyp (5 * τ + 3) X → ∀ (P u S r : Wd m) (q q' : ℤ),
    (ctxR T).LongOcc (5 * τ + 3) X P u S → (ctxR T).HatOff P u S r q →
      (ctxR T).HatOff P u S r q' → ∃ j : ℤ, q' = q + 2 * r.length * j

theorem wdAt_of_type2WD (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) (h : Type2WD T) :
    ∀ X : Wd m, (ctxR T).WordHyp (5 * τ + 3) X → WDAt T X := by
  intro X H ℓ r r' p p' NU NV NU' NV' hd hd' _
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨P, u, S, q, q', hlong, hq, hq', hrr, -, -, hpp⟩ := hd.compare hC H hd'
  obtain ⟨j, hj⟩ := h X H P u S r q q' hlong hq hq'
  exact ⟨hrr, j, by rw [hpp, hj]; ring⟩

theorem ctxR_tieRoots (hn : 36 * τ + 14 ≤ n) (hodd : n % 2 = 1)
    (hlen : ∀ a ∈ (ctxR T).Root, 1 < a.length)
    (hred : ∀ a ∈ (ctxR T).Root, L515.CycRed (ctxR T).inv a) : (ctxR T).TieRoots :=
  ⟨by rw [ctxR_n]; exact hodd, by rw [ctxR_n]; omega, hlen, hred⟩

end RankR

end BurnsideOdd
