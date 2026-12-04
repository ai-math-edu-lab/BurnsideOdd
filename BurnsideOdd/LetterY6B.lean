import BurnsideOdd.LetterY6
import BurnsideOdd.Rank2Q

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

namespace BurnsideOdd

namespace LetterY6

open Low RankR Ind RankCtx S71 S71b S71c L510 Thin Rank2 Blk

section Words

variable {α : Type*}

theorem dphase {τ : ℕ} {X : List α} {d : α} {kd : ℕ} (hXl : 0 < X.length)
    (hd : List.replicate τ d <:+: X.rotate kd) :
    ∃ t, t < X.length ∧ ∀ i, i < τ → pw X (t + i) = some d := by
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
  refine ⟨(kd + s.length) % X.length, Nat.mod_lt _ hXl, fun i hi => ?_⟩
  rw [Rank2.pw_shift (b := kd + s.length) (by rw [Nat.mod_mod]) i]
  exact hdj i hi

theorem win_get {W : List α} {q L k : ℕ} (hk : k < L) : (win W q L)[k]? = W[q + k]? := by
  unfold win
  rw [List.getElem?_take_of_lt hk, List.getElem?_drop]

theorem win_letter {X Pre R₀ W : List α} {N k : ℕ}
    (hW : W = Pre ++ (List.replicate N X).flatten ++ R₀) (hk : k < N * X.length) :
    W[Pre.length + k]? = pw X k := by
  have h1 := getElem?_power_prefix (a := X) (a₁ := []) N List.nil_prefix (i := k)
    (by simpa using hk)
  rw [List.append_nil] at h1
  rw [hW, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [length_flatten_replicate]; exact hk), h1]

end Words

section Block

variable {m : ℕ}

theorem lblock_at {τ : ℕ} (hτ1 : 1 ≤ τ) {X G : Wd m} {d : Fin m × Bool} (hXr : CycRed X)
    (hnd : ∃ z ∈ X, z ≠ d) (hG : FracPower X G) {j : ℕ}
    (hGd : ∀ i, i < τ → G[j + i]? = some d) (hj1 : X.length ≤ j + τ)
    (hj2 : j + X.length ≤ G.length) (A B : Wd m) : LBlock τ (A ++ G ++ B) := by
  have hXl : 0 < X.length := by
    obtain ⟨z, hz, -⟩ := hnd
    exact List.length_pos_of_mem hz
  obtain ⟨r, hr⟩ := hG.letters
  have hlenG : j + τ ≤ G.length := by
    have h := hGd (τ - 1) (by omega)
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    simp at h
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
  have hGred : FreeGroup.IsReduced G := by
    obtain ⟨N, hN⟩ := hG
    exact FreeGroup.IsReduced.infix (S41.cycRed_pow_isReduced hXr N) hN
  obtain ⟨z, hzX, hzd⟩ := hnd
  obtain ⟨pz, hpz, hXz⟩ : ∃ p, p < X.length ∧ X[p]? = some z := by
    obtain ⟨p, hp, e⟩ := List.getElem_of_mem hzX
    exact ⟨p, hp, by rw [List.getElem?_eq_getElem hp, e]⟩
  have hGz : ∀ i, i < G.length → (r + i) % X.length = pz % X.length → G[i]? = some z := by
    intro i hi hmod
    rw [hr i hi]
    unfold pw
    rw [hmod, Nat.mod_eq_of_lt hpz, hXz]
  have hnotd : ∀ i, i < τ → G[j + i]? ≠ some z := by
    intro i hi h
    rw [hGd i hi] at h
    exact hzd (Option.some.inj h).symm
  obtain ⟨i1, hi1, hm1⟩ := exists_shift hXl (r + (j + τ - X.length)) pz
  have hz1 : G[j + τ - X.length + i1]? = some z :=
    hGz _ (by omega) (by rw [← hm1]; congr 1; omega)
  have h1j : j + τ - X.length + i1 < j := by
    by_contra hc
    exact hnotd (j + τ - X.length + i1 - j) (by omega)
      (by rw [show j + (j + τ - X.length + i1 - j) = j + τ - X.length + i1 by omega]; exact hz1)
  obtain ⟨i2, hi2, hm2⟩ := exists_shift hXl (r + j) pz
  have hz2 : G[j + i2]? = some z := hGz _ (by omega) (by rw [← hm2]; congr 1; omega)
  have h2j : τ ≤ i2 := by
    by_contra hc
    exact hnotd i2 (by omega) hz2
  obtain ⟨L', a, hL', hLl⟩ := exists_run_suffix d (G.take j)
  obtain ⟨b, R', hR', hRh⟩ := exists_run_prefix d (G.drop (j + τ))
  have hGform : G = L' ++ List.replicate (a + τ + b) d ++ R' := by
    conv_lhs => rw [hGsplit, hL', hR']
    rw [List.replicate_add, List.replicate_add]
    simp only [List.append_assoc]
  have hL'0 : L' ≠ [] := by
    rintro rfl
    have : z ∈ G.take j := List.mem_of_getElem?
      (show (G.take j)[j + τ - X.length + i1]? = some z by
        rw [List.getElem?_take_of_lt h1j]; exact hz1)
    rw [hL', List.nil_append] at this
    exact hzd (eq_of_mem_rep this)
  have hR'0 : R' ≠ [] := by
    rintro rfl
    have : z ∈ G.drop (j + τ) := List.mem_of_getElem?
      (show (G.drop (j + τ))[i2 - τ]? = some z by
        rw [List.getElem?_drop, show j + τ + (i2 - τ) = j + i2 by omega]; exact hz2)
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

theorem gap4 {τ : ℕ} (hτ1 : 1 ≤ τ) {X : Wd m} {d : Fin m × Bool} (hXr : CycRed X)
    (hnd : ∃ z ∈ X, z ≠ d) {t : ℕ} (ht : t < X.length)
    (htd : ∀ i, i < τ → pw X (t + i) = some d) (hXτ : τ ≤ X.length)
    {W Pre R₀ : Wd m} (hW : W = Pre ++ (List.replicate 4 X).flatten ++ R₀) {q q' : ℕ}
    (hq : q ≤ Pre.length + t + τ) (hq' : Pre.length + t + 2 * X.length ≤ q')
    (hqW : q' ≤ W.length) : LBlock τ (win W q (q' - q)) := by
  have hWl := pow_len hW
  obtain ⟨q₀, h01, h02, h03⟩ : ∃ q₀, q ≤ q₀ ∧ Pre.length ≤ q₀ ∧ q₀ ≤ Pre.length + t + τ :=
    ⟨q + (Pre.length - q), by omega, by omega, by omega⟩
  obtain ⟨e, he1, he2, he3⟩ : ∃ e, e ≤ q' ∧ e ≤ Pre.length + 4 * X.length ∧
      Pre.length + t + 2 * X.length ≤ e :=
    ⟨q' - (q' - (Pre.length + 4 * X.length)), by omega, by omega, by omega⟩
  have hsplit : win W q (q' - q) = win W q (q₀ - q) ++ win W q₀ (e - q₀) ++ win W e (q' - e) := by
    have a1 := win_add W q (q₀ - q) (e - q₀)
    have a2 := win_add W q ((q₀ - q) + (e - q₀)) (q' - e)
    rw [show q + (q₀ - q) = q₀ by omega] at a1
    rw [show q + ((q₀ - q) + (e - q₀)) = e by omega,
      show (q₀ - q) + (e - q₀) + (q' - e) = q' - q by omega, a1] at a2
    exact a2
  rw [hsplit]
  have hX4 : 4 * X.length = (List.replicate 4 X).flatten.length := (length_flatten_replicate _ _).symm
  have hfr : FracPower X (win W q₀ (e - q₀)) := by
    refine ⟨4, ?_⟩
    have h4 := pow_win hW (p := 0) (w := 4) (by norm_num)
    simp only [Nat.zero_mul, Nat.add_zero] at h4
    rw [← h4]
    exact win_sub W (by omega) (by omega) (by omega)
  have hGl : (win W q₀ (e - q₀)).length = e - q₀ := win_length (by omega)
  refine lblock_at hτ1 hXr hnd hfr (j := Pre.length + t + X.length - q₀) ?_ (by omega)
    (by rw [hGl]; omega) _ _
  intro i hi
  have hk : t + i + 1 * X.length < 4 * X.length := by omega
  rw [win_get (by omega), show q₀ + (Pre.length + t + X.length - q₀ + i) =
    Pre.length + (t + i + 1 * X.length) by omega, win_letter hW hk, pw_add_mul, htd i hi]

end Block

section Occ

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞))

theorem occ_noD (hn1 : 1 ≤ n) {θ : ℕ} {W : Wd m} {a p : ℕ} {v : Wd m} {d : Fin m × Bool}
    (ho : OccAt (ctxR T) θ W a v) (h1 : a ≤ p) (h2 : p + τ ≤ a + v.length)
    (hd : ∀ i, i < τ → W[p + i]? = some d) : False := by
  obtain ⟨c, hc, hfc, -⟩ := ho.root
  apply root_no_letter T hn1 hc hfc d
  have hv := ho.win
  apply infix_of_getElem (o := p - a) (by rw [List.length_replicate]; omega)
  intro i hi
  rw [List.length_replicate] at hi
  rw [← hv, win_get (by omega), show a + (p - a + i) = p + i by omega, hd i hi]
  simp [hi]

theorem classify4 (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n) {θ : ℕ} (hθ : 5 * τ + 3 ≤ θ)
    {X : Wd m} {d : Fin m × Bool} {kd : ℕ} (hd : List.replicate τ d <:+: X.rotate kd)
    (hno : ∀ c ∈ (ctxR T).Root, ¬ CycContains X (List.replicate τ c).flatten)
    {t : ℕ} (ht : t < X.length) (htd : ∀ i, i < τ → pw X (t + i) = some d)
    {W Pre R₀ : Wd m} (hW : W = Pre ++ (List.replicate 4 X).flatten ++ R₀)
    {a : ℕ} {v : Wd m} (ho : OccAt (ctxR T) θ W a v) :
    (a < Pre.length ∧ a + v.length < Pre.length + t + τ) ∨
      Pre.length + t + 2 * X.length < a := by
  have hXτ : τ ≤ X.length := by
    have := hd.length_le
    simp only [List.length_replicate, List.length_rotate] at this
    exact this
  have hdW : ∀ k i, k ≤ 2 → i < τ → W[Pre.length + t + k * X.length + i]? = some d := by
    intro k i hk hi
    have hk' : k * X.length ≤ 2 * X.length := Nat.mul_le_mul_right _ hk
    rw [show Pre.length + t + k * X.length + i = Pre.length + ((t + i) + k * X.length) by omega,
      win_letter hW (by omega), pw_add_mul, htd i hi]
  by_cases h1 : a < Pre.length
  · left
    refine ⟨h1, ?_⟩
    by_contra hc
    exact occ_noD T (by omega) ho (p := Pre.length + t) (by omega) (by omega)
      (fun i hi => by simpa using hdW 0 i (by omega) hi)
  · right
    by_contra h2
    by_cases h3 : a + v.length ≤ Pre.length + 4 * X.length
    · exact no_occ_inside T hτ hτn hθ hd hno hW ho (by omega) h3
    · exact occ_noD T (by omega) ho (p := Pre.length + t + 2 * X.length) (by omega) (by omega)
        (fun i hi => hdW 2 i le_rfl hi)

end Occ

section C712

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)

include hT hcan1 in
theorem right712_letter4 (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n) {θ : ℕ}
    (hθ : 5 * τ + 3 ≤ θ) {lam mm : ℕ → ℕ} {lo hi : ℕ}
    {X : Wd m} {d : Fin m × Bool} {kd : ℕ} (hXr : CycRed X)
    (hd : List.replicate τ d <:+: X.rotate kd) (hnd : ∃ z ∈ X, z ≠ d)
    (hno : ∀ c ∈ (ctxR T).Root, ¬ CycContains X (List.replicate τ c).flatten) :
    Right712At (ctxR T) θ lam mm lo hi X 4 := by
  intro P u M R Pre H hlong hmeas hreg hpre
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hXl : 0 < X.length := by
    obtain ⟨z, hz, -⟩ := hnd
    exact List.length_pos_of_mem hz
  have hXτ : τ ≤ X.length := by
    have := hd.length_le
    simp only [List.length_replicate, List.length_rotate] at this
    exact this
  obtain ⟨t, ht, htd⟩ := dphase hXl hd
  set W := P ++ u ++ (M ++ R) with hWdef
  have hWl4 : (List.replicate 4 X).flatten.length = 4 * X.length := length_flatten_replicate _ _
  have hPuM : (P ++ u ++ M).length = Pre.length + 4 * X.length := by
    rw [← hreg, List.length_append, hWl4]
  have eA : ∀ R₀ : Wd m, P ++ u ++ (M ++ R₀) = Pre ++ (List.replicate 4 X).flatten ++ R₀ := by
    intro R₀; rw [← List.append_assoc, hreg]
  have eB : ∀ R₀ : Wd m, P ++ u ++ (M ++ R₀) = (P ++ u ++ M) ++ R₀ := fun R₀ => by
    simp [List.append_assoc]
  have hW : W = Pre ++ (List.replicate 4 X).flatten ++ R := eA R
  refine ⟨hlong, hmeas, fun kind seq σ hc h0 => ?_⟩
  have hpos : 0 < seq.length := by have := hc.common.two; omega
  have hpt0 : pt seq 0 = P.length := pt_of_get h0
  have hnli := noLetterIso_of_cand T hT hcan1 hodd hτ hτn H hc
  have hmem : ∀ j, j < seq.length → ∃ v, OccAt (ctxR T) θ W (pt seq j) v ∧
      pt seq j < Pre.length ∧ pt seq j + v.length < Pre.length + t + τ := by
    intro j
    induction j with
    | zero =>
      intro _
      have ho : OccAt (ctxR T) θ W (pt seq 0) u := ⟨P, M ++ R, hlong, hpt0.symm⟩
      refine ⟨u, ho, ?_⟩
      rcases classify4 T hτ hτn hθ hd hno ht htd hW ho with h | h
      · exact h
      · rw [hpt0] at h; omega
    | succ j ih =>
      intro hj
      obtain ⟨v, hov, hv1, hv2⟩ := ih (by omega)
      obtain ⟨v', hov'⟩ := OccAt.of_label hC H
        (hc.common.consecutive.subset (pt_mem (show j + 1 < seq.length by omega)))
      refine ⟨v', hov', ?_⟩
      rcases classify4 T hτ hτn hθ hd hno ht htd hW hov' with h | h
      · exact h
      · exfalso
        have hle : pt seq j + v.length ≤ pt seq (j + 1) := by omega
        exact hnli j hj v hov (gap4 (by omega) hXr hnd ht htd hXτ hW (by omega) (by omega)
          (by have := hov'.end_le; omega))
  refine ⟨fun i hi => ?_, fun R' H' => ?_⟩
  · obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp hi
    have hpj : pt seq j = i := by rw [pt_eq hj, hji]
    obtain ⟨v, hov, -, hend⟩ := hmem j hj
    rw [hpj] at hov hend
    obtain ⟨P', S', hl', hP'⟩ := hov
    refine ⟨v, S', ?_, by omega⟩
    rw [← hP', hl'.prefix_eq]
    exact hl'
  ·
    have H₀ : (ctxR T).WordHyp θ ((P ++ u ++ M) ++ R) := by rw [← eB]; exact H
    have H₀' : (ctxR T).WordHyp θ ((P ++ u ++ M) ++ R') := by rw [← eB]; exact H'
    have hc₀ : (TState.ofWord (ctxR T) θ ((P ++ u ++ M) ++ R)).Cand (ctxR T) lam mm kind seq σ := by
      rw [← eB]; exact hc
    set ul := pt seq (seq.length - 1) with hul
    have hlast : seq.getLast? = some ul := by
      rw [List.getLast?_eq_getElem?]
      exact get_pt (by omega)
    have hW₀ : (P ++ u ++ M) ++ R = Pre ++ (List.replicate 4 X).flatten ++ R := by
      rw [← eB]; exact eA R
    have hW₀' : (P ++ u ++ M) ++ R' = Pre ++ (List.replicate 4 X).flatten ++ R' := by
      rw [← eB]; exact eA R'
    have hends : ∀ i ∈ seq, ∃ v, OccAt (ctxR T) θ ((P ++ u ++ M) ++ R) i v ∧
        i + v.length ≤ Pre.length + t + τ := by
      intro i hi
      obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp hi
      have hpj : pt seq j = i := by rw [pt_eq hj, hji]
      obtain ⟨v, hov, -, hend⟩ := hmem j hj
      rw [hpj] at hov hend
      exact ⟨v, by rw [← eB]; exact hov, by omega⟩
    have hiso : LBlock τ (win ((P ++ u ++ M) ++ R) (Pre.length + t + τ)
        ((P ++ u ++ M).length - (Pre.length + t + τ))) := by
      rw [hPuM]
      exact gap4 (by omega) hXr hnd ht htd hXτ hW₀ le_rfl (by omega)
        (by have := pow_len hW₀; omega)
    have hut : ul < Pre.length := by
      obtain ⟨-, -, h, -⟩ := hmem (seq.length - 1) (by omega)
      exact h
    have hsucc : ∀ q', succOf ul (TState.ofWord (ctxR T) θ ((P ++ u ++ M) ++ R')).labels = some q' →
        ¬ InX (ctxR T) θ ((P ++ u ++ M) ++ R') (P ++ u ++ M) q' →
        ∀ v, OccAt (ctxR T) θ ((P ++ u ++ M) ++ R') ul v →
        LBlock τ (win ((P ++ u ++ M) ++ R') (ul + v.length) (q' - (ul + v.length))) := by
      intro q' hq' hqX v hv
      have hv1 : ul + v.length < Pre.length + t + τ := by
        rcases classify4 T hτ hτn hθ hd hno ht htd hW₀' hv with h | h
        · exact h.2
        · omega
      obtain ⟨w', how'⟩ := OccAt.of_label hC H₀' (succOf_mem _ hq')
      have hend' : (P ++ u ++ M).length ≤ q' + w'.length := by
        by_contra hcon
        exact hqX (inX_of_occAt hC H₀' how' (by omega))
      have hq5 : Pre.length + t + 2 * X.length < q' := by
        rcases classify4 T hτ hτn hθ hd hno ht htd hW₀' how' with h | h
        · omega
        · exact h
      exact gap4 (by omega) hXr hnd ht htd hXτ hW₀' (by omega) (by omega)
        (by have := how'.end_le; omega)
    rw [eB]
    exact cand_transfer_letter T hT hcan1 hodd hτ hτn H₀ H₀' hc₀ hlast hends (by omega) hiso hsucc

include hT hcan1 in
theorem thinData4_letter (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n)
    {X : Wd m} {d : Fin m × Bool} {kd : ℕ} (hXr : CycRed X)
    (hd : List.replicate τ d <:+: X.rotate kd) (hnd : ∃ z ∈ X, z ≠ d)
    (hno : ∀ c ∈ (ctxR T).Root, ¬ CycContains X (List.replicate τ c).flatten) :
    ∃ B, ThinDataN (ctxR T) (5 * τ + 3) X (LetterBlk τ) 4 B := by
  have hXl : 0 < X.length := by
    obtain ⟨z, hz, -⟩ := hnd
    exact List.length_pos_of_mem hz
  have hXτ : τ ≤ X.length := by
    have := hd.length_le
    simp only [List.length_replicate, List.length_rotate] at this
    exact this
  obtain ⟨t, ht, htd⟩ := dphase hXl hd
  refine ⟨t + τ, ⟨hXl, by omega, ?_, ?_, ?_, ?_⟩⟩
  · intro W Pre R₀ b v hW ho hb
    rcases classify4 T hτ hτn le_rfl hd hno ht htd hW ho with h | h
    · omega
    · omega
  · intro W Pre R₀ b v hW ho hb hend
    exact no_occ_inside T hτ hτn le_rfl hd hno hW ho (by omega) (by omega)
  · intro Pre e he
    have hW₀ : Pre ++ (List.replicate 4 X).flatten = Pre ++ (List.replicate 4 X).flatten ++ [] := by
      simp
    have hl4 : (Pre ++ (List.replicate 4 X).flatten).length = Pre.length + 4 * X.length := by
      rw [List.length_append, length_flatten_replicate]
    obtain ⟨M₁, M₂, x, e', hW, he', hM₁, -, hl, -⟩ := gap4 (by omega) hXr hnd ht htd hXτ hW₀
      (q := e) (q' := Pre.length + 4 * X.length) (by omega) (by omega) (by rw [hl4])
    refine ⟨M₁ ++ List.replicate e' x, M₂, ⟨M₁, x, e', rfl, he', hM₁, hl⟩, fun Q => ?_⟩
    have hdrop : (Pre ++ (List.replicate 4 X).flatten).drop e =
        win (Pre ++ (List.replicate 4 X).flatten) e (Pre.length + 4 * X.length - e) := by
      unfold win
      rw [List.take_of_length_le (by simp only [List.length_drop]; omega)]
    rw [List.drop_append_of_le_length (by omega), hdrop, hW]
    simp [List.append_assoc]
  · intro s t' hs hnd' ht' hndt hBs D Z h γ hγ hγD mm hm hmγ hbefγ P₀ x₀ k₀ y₀ S₀ b₀ x₀' k₀' y₀'
      S₀' b₀' ho₀ ho₀' Bk Z₁ Z₂ hBk hS₀ hS₀' P x k y S b x' k' y' S' b' ho ho' hu P₁ w₁ S₁ P₂ w₂
      S₂ H₁ H₂
    obtain ⟨N₁, x0, e, rfl, he, hN₁, hl⟩ := hBk
    exact hat_transfer_letter T hT hcan1 hodd hτ hτn hs hnd' ht' hndt hBs h hγ hγD hm hmγ hbefγ
      ho₀ ho₀' he hN₁ hl hS₀ hS₀' ho ho' hu H₁ H₂

include hT hcan1 in
theorem letter_tools4 (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {X : Wd m}
    (hX : Rank2.LetterWord T X) :
    Right712At (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) X 4 ∧
    Left712At (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) X 4 ∧
    ThinRN (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) X 4 (tieCR T) ∧
    ThinLN (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) X 4 (tieCR T) := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hLWi := letterWord_inv T hC hX
  obtain ⟨hp, hc, -, ⟨d, kd, hd⟩, hno⟩ := hX
  have hXr : CycRed X := hc
  have hnd := not_rep_of_letter hτ hp hd
  obtain ⟨hpi, hci, -, ⟨di, kdi, hdi⟩, hnoi⟩ := hLWi
  have hndi := not_rep_of_letter hτ hpi hdi
  obtain ⟨B, D⟩ := thinData4_letter T hT hcan1 hodd hτ hn hXr hd hnd hno
  obtain ⟨Bi, Di⟩ := thinData4_letter T hT hcan1 hodd hτ hn hci hdi hndi hnoi
  have Di' : ThinDataN (ctxR T) (5 * τ + 3) (winv (ctxR T).inv X) (LetterBlk τ) 4 Bi := by
    rw [ctxR_winv]; exact Di
  letI := fbOrd m
  obtain ⟨h1, -, -⟩ := thr_ok (by omega : 4 ≤ τ) (by omega : 32 * τ + 14 ≤ n)
  have K₀ := ctxR_std T (by omega) (by omega)
  have hRi := right712_letter4 T hT hcan1 hodd hτ hn le_rfl (lam := thr n τ) (mm := mSeq)
    (lo := 0) (hi := 2 * (ctxR T).n + 1) hci hdi hndi hnoi
  refine ⟨right712_letter4 T hT hcan1 hodd hτ hn le_rfl hXr hd hnd hno,
    L510.left712At_of_right K₀ (ctxR_can_winv T) (ctxR_tri_winv T) ?_, ?_, ?_⟩
  · rw [ctxR_winv]; exact hRi
  · exact thinR_tieC_gN (ctxR_std T (by omega) (by omega)) (by rw [ctxR_S, ctxR_τ]) D
      (by rw [ctxR_n, ctxR_S, ctxR_τ]; exact h1) _ _
  · exact thinL_tieC_gN (ctxR_std T (by omega) (by omega)) (by rw [ctxR_S, ctxR_τ]) Di'
      (by rw [ctxR_n, ctxR_S, ctxR_τ]; exact h1) (ctxR_can_winv T) (ctxR_tri_winv T)
      (by rw [ctxR_n]; omega) _ _

end C712

end LetterY6

end BurnsideOdd
