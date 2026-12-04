import BurnsideOdd.Rank2M

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Rank2

open Low RankR Ind RankCtx S71 S71b S71c

variable {m n τ : ℕ}

theorem cyc_of_short {α : Type*} {X w : List α} (hw : FracPower X w) (hl : w.length ≤ X.length) :
    ∃ k, w <:+: X.rotate k := by
  rcases Nat.eq_zero_or_pos X.length with h0 | hXl
  · have : w = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨0, by rw [this]; exact List.nil_infix⟩
  obtain ⟨r, hr⟩ := hw.letters
  refine ⟨r, infix_of_getElem (o := 0) (by rw [List.length_rotate]; omega) (fun i hi => ?_)⟩
  rw [Nat.zero_add, hr i hi, ← pw_of_lt (by rw [List.length_rotate]; omega),
    BurnsideOdd.pw_rotate hXl]

section Inside

variable (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞))

theorem no_occ_inside (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n) {θ : ℕ} (hθ : 5 * τ + 3 ≤ θ)
    {X : Wd m} {d : Fin m × Bool} {kd : ℕ} (hd : List.replicate τ d <:+: X.rotate kd)
    (hno : ∀ c ∈ (ctxR T).Root, ¬ CycContains X (List.replicate τ c).flatten)
    {W Pre R : Wd m} {N : ℕ} (hW : W = Pre ++ (List.replicate N X).flatten ++ R)
    {a : ℕ} {u : Wd m} (ho : OccAt (ctxR T) θ W a u) (h1 : Pre.length ≤ a)
    (h2 : a + u.length ≤ Pre.length + N * X.length) : False := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨c, hc, hfc, hθc⟩ := ho.root
  have hcl := (hC.root_primitive c hc).length_pos
  have hWl := pow_len hW
  have hXN : win W Pre.length (N * X.length) = (List.replicate N X).flatten := by
    have := win_of_eq hW
    rwa [length_flatten_replicate] at this
  have huX : FracPower X u := by
    refine ⟨N, ?_⟩
    rw [← hXN, ← ho.win]
    exact win_sub W h1 h2 (by omega)
  have hshort : u.length + 1 < X.length + τ := by
    by_contra hcon
    exact root_no_letter T (by omega) hc hfc d (rep_infix_of_frac hd huX (by omega))
  have hθc' : θ * c.length ≤ u.length := hθc
  have k1 : (5 * τ + 3) * c.length ≤ θ * c.length := Nat.mul_le_mul_right _ hθ
  have k2 : τ * c.length + 4 * τ ≤ (5 * τ + 3) * c.length := by nlinarith
  have hcτ : τ * c.length ≤ X.length := by omega
  set q := u.take (τ * c.length) with hq
  have hqi : q <+: u := List.take_prefix _ _
  have hql : q.length = τ * c.length := by rw [hq, List.length_take]; omega
  obtain ⟨c', hc', hpre⟩ := hC.pow_prefix_of_frac hc (S71.fracPower_infix hfc hqi.isInfix)
    (N := τ) (by rw [hql])
  have hfX : FracPower X (List.replicate τ c').flatten :=
    S71.fracPower_infix huX (hpre.trans hqi).isInfix
  obtain ⟨k, hk⟩ := cyc_of_short hfX (by have := hpre.length_le; omega)
  exact hno c' hc' ⟨k, hk⟩

end Inside

theorem lblock_of_frac (hτ1 : 1 ≤ τ) {X G : Wd m} {d : Fin m × Bool} {kd : ℕ} (hXr : CycRed X)
    (hd : List.replicate τ d <:+: X.rotate kd) (hnd : ∃ z ∈ X, z ≠ d) (hG : FracPower X G)
    (hGl : 3 * X.length ≤ G.length) (A B : Wd m) : LBlock τ (A ++ G ++ B) := by
  have hXl : 0 < X.length := by
    obtain ⟨z, hz, -⟩ := hnd
    exact List.length_pos_of_mem hz
  obtain ⟨r, hr⟩ := hG.letters
  obtain ⟨s, s', hss⟩ := hd
  have hl := congrArg List.length hss
  simp only [List.length_append, List.length_replicate, List.length_rotate] at hl
  have hdj : ∀ j, j < τ → pw X (kd + s.length + j) = some d := by
    intro j hj
    have e1 : (X.rotate kd)[s.length + j]? = some d := by
      rw [← hss, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp; omega)]
      simp [hj]
    rw [← pw_of_lt (by rw [List.length_rotate]; omega), BurnsideOdd.pw_rotate hXl] at e1
    rw [Nat.add_assoc]; exact e1
  obtain ⟨i, hi, hmod⟩ := exists_shift hXl r (kd + s.length)
  set j := i + X.length with hj
  have hGd : ∀ t, t < τ → G[j + t]? = some d := by
    intro t ht
    rw [hr (j + t) (by omega), show r + (j + t) = (r + i) + (t + X.length) by omega,
      pw_shift hmod, show kd + s.length + (t + X.length) = (kd + s.length + t) + 1 * X.length by
      omega, pw_add_mul, hdj t ht]
  have hlenG : j + τ ≤ G.length := by omega
  have hmid : (G.drop j).take τ = List.replicate τ d := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp only [List.length_take, List.length_drop]; omega, fun y hy => ?_⟩
    obtain ⟨q, hq, e⟩ := List.getElem_of_mem hy
    have hq' : q < τ := by simp only [List.length_take, List.length_drop] at hq; omega
    have h2 : ((G.drop j).take τ)[q]? = some d := by
      rw [List.getElem?_take_of_lt hq', List.getElem?_drop]; exact hGd q hq'
    rw [List.getElem?_eq_getElem hq, e] at h2
    exact Option.some.inj h2
  have hGsplit : G = G.take j ++ List.replicate τ d ++ G.drop (j + τ) := by
    have hdd : G.drop (j + τ) = (G.drop j).drop τ := by simp [List.drop_drop, Nat.add_comm]
    rw [← hmid, hdd, List.append_assoc, List.take_append_drop, List.take_append_drop]
  obtain ⟨L', a, hL', hLl⟩ := exists_run_suffix d (G.take j)
  obtain ⟨b, R', hR', hRh⟩ := exists_run_prefix d (G.drop (j + τ))
  have hGred : FreeGroup.IsReduced G := by
    obtain ⟨N, hN⟩ := hG
    exact FreeGroup.IsReduced.infix (S41.cycRed_pow_isReduced hXr N) hN
  obtain ⟨z, hzX, hzd⟩ := hnd
  obtain ⟨pz, hpz, hXz⟩ : ∃ p, p < X.length ∧ X[p]? = some z := by
    obtain ⟨p, hp, e⟩ := List.getElem_of_mem hzX
    exact ⟨p, hp, by rw [List.getElem?_eq_getElem hp, e]⟩
  obtain ⟨t, ht, htmod⟩ := exists_shift hXl r pz
  have hGt : G[t]? = some z := by
    rw [hr t (by omega)]
    unfold pw
    rw [htmod, Nat.mod_eq_of_lt hpz, hXz]
  obtain ⟨t', ht', hpw'⟩ : ∃ t', τ + t' < X.length ∧ pw X (kd + s.length + τ + t') = some z := by
    have hzrot : z ∈ X.rotate kd := (List.rotate_perm X kd).symm.subset hzX |> fun h => by
      exact (List.rotate_perm X kd).mem_iff.mpr hzX
    rw [← hss] at hzrot
    simp only [List.mem_append, List.mem_replicate] at hzrot
    rcases hzrot with (hzs | ⟨-, hzd'⟩) | hzs'
    · obtain ⟨q, hq, eq⟩ := List.getElem_of_mem hzs
      refine ⟨s'.length + q, by omega, ?_⟩
      have e1 : (X.rotate kd)[q]? = some z := by
        rw [← hss, List.append_assoc, List.getElem?_append_left hq, List.getElem?_eq_getElem hq, eq]
      rw [← pw_of_lt (by rw [List.length_rotate]; omega), BurnsideOdd.pw_rotate hXl] at e1
      rw [show kd + s.length + τ + (s'.length + q) = (kd + q) + 1 * X.length by omega,
        pw_add_mul]
      exact e1
    · exact absurd hzd' hzd
    · obtain ⟨q, hq, eq⟩ := List.getElem_of_mem hzs'
      refine ⟨q, by omega, ?_⟩
      have e1 : (X.rotate kd)[s.length + τ + q]? = some z := by
        rw [← hss, List.getElem?_append_right
          (by simp only [List.length_append, List.length_replicate]; omega)]
        simp only [List.length_append, List.length_replicate]
        rw [show s.length + τ + q - (s.length + τ) = q by omega, List.getElem?_eq_getElem hq, eq]
      rw [← pw_of_lt (by rw [List.length_rotate]; omega), BurnsideOdd.pw_rotate hXl] at e1
      rw [show kd + s.length + τ + q = kd + (s.length + τ + q) by omega]
      exact e1
  have hGt' : G[j + τ + t']? = some z := by
    rw [hr (j + τ + t') (by omega), show r + (j + τ + t') = (r + i) + (τ + t' + X.length) by omega,
      pw_shift hmod, show kd + s.length + (τ + t' + X.length) = (kd + s.length + τ + t') + 1 * X.length
      by omega, pw_add_mul, hpw']
  obtain ⟨L', a, hL', hLl⟩ := exists_run_suffix d (G.take j)
  obtain ⟨b, R', hR', hRh⟩ := exists_run_prefix d (G.drop (j + τ))
  have hGform : G = L' ++ List.replicate (a + τ + b) d ++ R' := by
    conv_lhs => rw [hGsplit, hL', hR']
    rw [List.replicate_add, List.replicate_add]
    simp only [List.append_assoc]
  have hL'0 : L' ≠ [] := by
    rintro rfl
    have : z ∈ G.take j := by
      have := List.mem_of_getElem? (show (G.take j)[t]? = some z by
        rw [List.getElem?_take_of_lt (by omega)]; exact hGt)
      exact this
    rw [hL', List.nil_append] at this
    exact hzd (eq_of_mem_rep this)
  have hR'0 : R' ≠ [] := by
    rintro rfl
    have : z ∈ G.drop (j + τ) := by
      exact List.mem_of_getElem? (show (G.drop (j + τ))[t']? = some z by
        rw [List.getElem?_drop]; exact hGt')
    rw [hR', List.append_nil] at this
    exact hzd (eq_of_mem_rep this)
  refine ⟨A ++ L', R' ++ B, d, a + τ + b, by rw [hGform]; simp [List.append_assoc], by omega,
    by simp [hL'0], by simp [hR'0], fun y hy => ?_, fun y hy => ?_⟩
  · rw [List.getLast?_append_of_ne_nil _ hL'0] at hy
    intro e'
    have hyd : y ≠ d := fun h => hLl (by rw [← h]; exact hy)
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, a + τ + b = k₀ + 1 := ⟨a + τ + b - 1, by omega⟩
    have hred : FreeGroup.IsReduced (L'.dropLast ++ y :: d :: (List.replicate k₀ d ++ R')) := by
      have e1 := (List.dropLast_append_getLast? y hy).symm
      rw [hGform, hk₀, List.replicate_succ, e1] at hGred
      simpa [List.append_assoc] using hGred
    exact hyd (adj_eq hred e')
  · rw [List.head?_append, show R'.head? = R'.head? from rfl] at hy
    obtain ⟨y', R'', rfl⟩ : ∃ y' R'', R' = y' :: R'' := by
      cases R' with
      | nil => exact absurd rfl hR'0
      | cons y' R'' => exact ⟨y', R'', rfl⟩
    simp at hy
    subst hy
    intro e'
    have hyd : y' ≠ d := fun h => hRh (by rw [h]; rfl)
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, a + τ + b = k₀ + 1 := ⟨a + τ + b - 1, by omega⟩
    have hred : FreeGroup.IsReduced ((L' ++ List.replicate k₀ d) ++ d :: y' :: R'') := by
      rw [hGform, hk₀, List.replicate_succ'] at hGred
      simpa [List.append_assoc] using hGred
    exact hyd (adj_eq hred e'.symm).symm

end Rank2

end BurnsideOdd
