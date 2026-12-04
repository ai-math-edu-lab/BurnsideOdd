import BurnsideOdd.GapLongB
import BurnsideOdd.GapLongG
import BurnsideOdd.HatCount
import BurnsideOdd.Lemma56Full
import BurnsideOdd.Interval

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace S71c

open S71 S71b

section Pred

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {A : List α}

theorem side_toggle_pred (hC : C.Axioms) (H : C.WordHyp θ A) {p a q : ℕ}
    (hpa : succOf p (TState.ofWord C θ A).labels = some a)
    (haq : succOf a (TState.ofWord C θ A).labels = some q)
    {σ : List ℕ} (hσ : σ.Nodup) (hσl : ∀ c ∈ σ, c ∈ (TState.ofWord C θ A).labels)
    {P x k y S b : List α} (ho : (TState.ofWord C θ A).Occ C a P x k y S b)
    {z z' : List α} {B B' : ℕ} (h : (TState.ofWord C θ A).Side C σ a z B)
    (h' : (TState.ofWord C θ A).Side C (toggle p σ) a z' B') :
    z'.length < z.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
      z.length < z'.length + (C.S * b.length + (C.τ + 1) * b.length) := by
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hBd := TState.ofWord_bounded hC H
  have hpa_ne : p ≠ a := succOf_ne _ hnd hpa
  have haq_ne : a ≠ q := succOf_ne _ hnd haq
  have hpq : p ≠ q := by
    intro e
    rw [← e] at haq
    exact succOf_asymm _ hnd hpa haq
  have hal : a ∈ (TState.ofWord C θ A).labels := succOf_mem _ hpa
  have hpl : p ∈ (TState.ofWord C θ A).labels := succOf_mem_self _ hpa
  have hμ := hBd a hal P x k y S b ho
  have hN := TState.nbBound_of_bounded hBd a
  have hσt : (toggle p σ).Nodup := toggle_nodup hσ
  have hσtl : ∀ c ∈ toggle p σ, c ∈ (TState.ofWord C θ A).labels := by
    intro c hc
    by_cases e : c = p
    · rw [e]; exact hpl
    · exact hσl c ((mem_toggle_of_ne e).mp hc)
  by_cases ha : a ∈ σ
  ·
    have ha' : a ∈ toggle p σ := (mem_toggle_of_ne (Ne.symm hpa_ne)).mpr ha
    rw [TState.side_of_mem ha] at h
    rw [TState.side_of_mem ha'] at h'
    obtain ⟨P1, x1, k1, y1, S1, b1, P1', S1', ho1, hh1, -⟩ := h
    obtain ⟨P2, x2, k2, y2, S2, b2, P2', S2', ho2, hh2, -⟩ := h'
    have hw1 : (TState.ofWord C θ A).HatAt C a (σ.erase a) z := ⟨P1, x1, k1, y1, S1, b1, P1', S1', ho1, hh1⟩
    have hw2 : (TState.ofWord C θ A).HatAt C a ((toggle p σ).erase a) z' :=
      ⟨P2, x2, k2, y2, S2, b2, P2', S2', ho2, hh2⟩
    have hR : (∃ m ∈ σ.erase a, succOf a (TState.ofWord C θ A).labels = some m) ↔
        (∃ m ∈ (toggle p σ).erase a, succOf a (TState.ofWord C θ A).labels = some m) := by
      rw [exists_succ_iff haq, exists_succ_iff haq, List.mem_erase_of_ne (Ne.symm haq_ne),
        List.mem_erase_of_ne (Ne.symm haq_ne), mem_toggle_of_ne (Ne.symm hpq)]
    have := TState.hatAt_near_of_R hC H.S_pos H.S_le H.τ_le hs hnd (hσ.erase a)
      (not_mem_erase_self hσ a) (fun c hc => hσl c (List.mem_of_mem_erase hc)) (hσt.erase a)
      (not_mem_erase_self hσt a) (fun c hc => hσtl c (List.mem_of_mem_erase hc)) hR ho hμ hN hw1 hw2
    exact ⟨this.2, this.1⟩
  ·
    have ha' : a ∉ toggle p σ := fun hm => ha ((mem_toggle_of_ne (Ne.symm hpa_ne)).mp hm)
    have h0 : (TState.ofWord C θ A).Side C [] a (x ++ k ++ y) b.length := by
      rw [TState.side_of_not_mem (by simp)]
      exact ⟨P, x, k, y, S, b, ho, rfl, rfl⟩
    obtain ⟨P', x', y', S', b', ho', hb', hnear⟩ :=
      TState.occ_step_total hC H.S_pos H.S_le H.τ_le (Ne.symm hpa_ne) _ hs hnd ho
    have h1 : (TState.ofWord C θ A).Side C [p] a (x' ++ k ++ y') b'.length := by
      rw [TState.side_of_not_mem (by simp [Ne.symm hpa_ne])]
      exact ⟨P', x', k, y', S', b', ho', rfl, rfl⟩
    have nn : ([] : List ℕ).Nodup := List.nodup_nil
    have n1 : [p].Nodup := List.nodup_singleton p
    have ln : ∀ c ∈ ([] : List ℕ), c ∈ (TState.ofWord C θ A).labels := fun c hc => by simp at hc
    have l1 : ∀ c ∈ [p], c ∈ (TState.ofWord C θ A).labels := fun c hc => by
      rw [List.mem_singleton.mp hc]; exact hpl
    have hnp : p ∉ ([] : List ℕ) := by simp
    have hp1 : p ∈ [p] := by simp
    have hq0 : q ∉ ([] : List ℕ) := by simp
    have hq1 : q ∉ [p] := by simp [Ne.symm hpq]
    have ha0 : a ∉ ([] : List ℕ) := by simp
    have ha1 : a ∉ [p] := by simp [Ne.symm hpa_ne]
    have htq : q ∈ σ ↔ q ∈ toggle p σ := (mem_toggle_of_ne (Ne.symm hpq)).symm
    have htp : p ∈ toggle p σ ↔ p ∉ σ := mem_toggle_self hσ
    by_cases hp : p ∈ σ
    · have hadd := TState.side_additive hC H.S_pos H.S_le H.τ_le hs hnd hBd hpa haq hσ hσt n1 nn
        hσl hσtl l1 ln (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) htq (by tauto)
        h h' h1 h0
      have e1 : (x ++ k ++ y).length = x.length + k.length + y.length := by simp only [List.length_append]
      have e2 : (x' ++ k ++ y').length = x'.length + k.length + y'.length := by simp only [List.length_append]
      rw [e1, e2] at hadd
      rw [e1, e2] at hnear
      obtain ⟨n1', n2'⟩ := hnear
      constructor <;> omega
    · have hadd := TState.side_additive hC H.S_pos H.S_le H.τ_le hs hnd hBd hpa haq hσ hσt nn n1
        hσl hσtl ln l1 (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) htq (by tauto)
        h h' h0 h1
      have e1 : (x ++ k ++ y).length = x.length + k.length + y.length := by simp only [List.length_append]
      have e2 : (x' ++ k ++ y').length = x'.length + k.length + y'.length := by simp only [List.length_append]
      rw [e1, e2] at hadd
      rw [e1, e2] at hnear
      obtain ⟨n1', n2'⟩ := hnear
      constructor <;> omega

end Pred

section Five

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {A : List α} {seq : List ℕ} {Pre X : List α}
  {N : ℕ}

theorem run_of_shifts (hC : C.Axioms) (H : C.WordHyp θ A) (R : Reg C θ A seq Pre X N)
    {q J : ℕ} {u : List α} (hq : q < seq.length) (hJ : 1 ≤ J)
    (ho : OccAt C θ A (pt seq q) u) (h1 : Pre.length < pt seq q)
    (h2 : pt seq q + J * X.length + u.length < Pre.length + N * X.length)
    (hshifts : ∀ s, s ≤ J → ∃ i, i < seq.length ∧ pt seq i = pt seq q + s * X.length) :
    ∃ k, 1 ≤ k ∧ (∀ s, s ≤ J → q + s * k < seq.length ∧
        pt seq (q + s * k) = pt seq q + s * X.length) ∧
      ∀ d, d + k ≤ J * k → PZ C θ A seq Pre X N (q + d) ∧
        pt seq (q + d + k) = pt seq (q + d) + X.length := by
  obtain ⟨Post, hA⟩ := R.word
  have hs := R.sorted hC H
  have hXl := R.prim.length_pos
  have hJl : 1 * X.length ≤ J * X.length := Nat.mul_le_mul_right _ hJ
  have hPZq : PZ C θ A seq Pre X N q := ⟨hq, u, ho, h1, by omega⟩
  obtain ⟨iJ1, hiJ1, hpiJ1⟩ := hshifts (J - 1) (by omega)
  have eJ : J * X.length = (J - 1) * X.length + X.length := by
    rw [← Nat.succ_mul, show (J - 1).succ = J by omega]
  have hshJ1 : OccAt C θ A (pt seq q + (J - 1) * X.length) u := by
    apply ho.shift hA h1 (by omega) (by omega) (by omega)
    rw [Nat.add_mul_mod_self_right]
  have hPZJ1 : PZ C θ A seq Pre X N iJ1 :=
    ⟨hiJ1, u, by rw [hpiJ1]; exact hshJ1, by rw [hpiJ1]; omega, by rw [hpiJ1]; omega⟩
  have hqJ1 : q ≤ iJ1 := by
    by_contra hc'
    have := pt_lt hs (show iJ1 < q by omega) hq
    have : 0 ≤ (J - 1) * X.length := Nat.zero_le _
    omega
  have hPZ : ∀ d, d ≤ iJ1 - q → PZ C θ A seq Pre X N (q + d) :=
    fun d hd => R.pz_between hC H hPZq hPZJ1 (by omega) (by omega)
  obtain ⟨q₁, hqq₁, hq₁, hpq₁, -⟩ := R.fwd hC H hq ho h1 (by omega)
  have hk0 : q + (q₁ - q) < seq.length := by omega
  have hk : pt seq (q + (q₁ - q)) = pt seq q + X.length := by
    rw [show q + (q₁ - q) = q₁ by omega]
    exact hpq₁
  have hrun := R.run hC H hk0 hk hPZ
  have claim : ∀ s, s ≤ J → q + s * (q₁ - q) < seq.length ∧
      pt seq (q + s * (q₁ - q)) = pt seq q + s * X.length := by
    intro s
    induction s with
    | zero =>
      intro _
      simpa using hq
    | succ s ih =>
      intro hsJ
      obtain ⟨hl, hp⟩ := ih (by omega)
      have hsl : s * X.length ≤ (J - 1) * X.length := Nat.mul_le_mul_right _ (by omega)
      have hle : q + s * (q₁ - q) ≤ iJ1 := by
        by_contra hc'
        have := pt_lt hs (show iJ1 < q + s * (q₁ - q) by omega) hl
        omega
      have hr := hrun (s * (q₁ - q)) (by omega)
      have e1 : (s + 1) * (q₁ - q) = s * (q₁ - q) + (q₁ - q) := by ring
      have e2 : (s + 1) * X.length = s * X.length + X.length := by ring
      rw [e1, e2, ← Nat.add_assoc, hr.2, hp]
      exact ⟨hr.1, by ring⟩
  have hJ1' := claim (J - 1) (by omega)
  have eK : q + (J - 1) * (q₁ - q) = iJ1 := eq_of_pt_eq hs hJ1'.1 hiJ1 (by rw [hJ1'.2, hpiJ1])
  have eJk : J * (q₁ - q) = (J - 1) * (q₁ - q) + (q₁ - q) := by
    rw [← Nat.succ_mul, show (J - 1).succ = J by omega]
  exact ⟨q₁ - q, by omega, claim, fun d hd => ⟨hPZ d (by omega), (hrun d (by omega)).2⟩⟩

theorem shift_side_eq (hC : C.Axioms) (H : C.WordHyp θ A) (hSτ : C.S ≤ C.τ)
    {lam m : ℕ → ℕ} {kind : Bool} {σc : List ℕ}
    (hc : (TState.ofWord C θ A).Cand C lam m kind seq σc)
    {Post : List α} (hA : A = Pre ++ (List.replicate N X).flatten ++ Post)
    {i₀ i₁ i₂ i₃ : ℕ} {u : List α} (h01 : i₁ = i₀ + 1) (h12 : i₂ = i₁ + 1) (h23 : i₃ = i₂ + 1)
    (hj : i₃ < seq.length)
    (e0 : pt seq i₀ + X.length = pt seq i₁) (e1 : pt seq i₁ + X.length = pt seq i₂)
    (e2 : pt seq i₂ + X.length = pt seq i₃)
    (o0 : OccAt C θ A (pt seq i₀) u) (o1 : OccAt C θ A (pt seq i₁) u)
    (o2 : OccAt C θ A (pt seq i₂) u) (o3 : OccAt C θ A (pt seq i₃) u)
    (hlo : Pre.length < pt seq i₀) (hhi : pt seq i₃ + u.length < Pre.length + N * X.length)
    {σ₁ σ₂ : List ℕ} (n₁ : σ₁.Nodup) (n₂ : σ₂.Nodup)
    (l₁ : ∀ c ∈ σ₁, c ∈ (TState.ofWord C θ A).labels)
    (l₂ : ∀ c ∈ σ₂, c ∈ (TState.ofWord C θ A).labels)
    (c0 : pt seq i₀ ∈ σ₁ ↔ pt seq i₁ ∈ σ₂) (c1 : pt seq i₁ ∈ σ₁ ↔ pt seq i₂ ∈ σ₂)
    (c2 : pt seq i₂ ∈ σ₁ ↔ pt seq i₃ ∈ σ₂)
    {z z' : List α} {B B' : ℕ} (h₁ : (TState.ofWord C θ A).Side C σ₁ (pt seq i₁) z B)
    (h₂ : (TState.ofWord C θ A).Side C σ₂ (pt seq i₂) z' B') : z.length = z'.length := by
  subst h01 h12 h23
  have s0 := succ_cand hC H hc (j := i₀) (by omega)
  have s1 := succ_cand hC H hc (j := i₀ + 1) (by omega)
  have s2 := succ_cand hC H hc (j := i₀ + 1 + 1) (by omega)
  apply sideShift2_holds hC H hSτ ⟨Post, hA⟩ σ₁ σ₂ n₁ n₂ l₁ l₂ (pt seq i₀) (pt seq (i₀ + 1))
    (pt seq (i₀ + 1 + 1)) u u u s0 s1 (by rw [e0, e1]; exact s1) (by rw [e1, e2]; exact s2) o0 o1 o2
    (by rw [e0]; exact o1) (by rw [e1]; exact o2) (by rw [e2]; exact o3) hlo
    (by rw [e2]; exact hhi) (by rw [e0]; exact c0) (by rw [e1]; exact c1) (by rw [e2]; exact c2)
    z z' B B' h₁ (by rw [e1]; exact h₂)

end Five

end S71c

end BurnsideOdd
