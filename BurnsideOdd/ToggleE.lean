import BurnsideOdd.ToggleD
import BurnsideOdd.L718C

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

variable {α ι : Type*}

theorem TState.CertCommon.interval_eq [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    {lam m : ℕ → ℕ} {seq σ : List ι} (h : s.CertCommon C lam m seq σ) {p : ℕ} {a a' : ι}
    (hp : 1 ≤ p) (ha : seq[p]? = some a) (ha' : seq[p + 1]? = some a')
    {P x k y S b : List α} (ho : s.Occ C a P x k y S b)
    (hμ : (x ++ k ++ y).length + (4 * C.S + 3 * C.τ + 3) * b.length ≤ C.n * b.length)
    {z : List α} {B : ℕ} (hside : s.Side C σ a z B)
    (hbb : ∀ P₂ x₂ k₂ y₂ S₂ b₂, s.Occ C a' P₂ x₂ k₂ y₂ S₂ b₂ → b₂.length = b.length) :
    B = b.length ∧
      lam (m p) * b.length < 2 * z.length + 2 * (C.S * b.length + b.length) := by
  obtain ⟨d, hd⟩ := getElem?_of_infix h.consecutive
  have hd' := hd (p + 1) a' ha'
  rw [← Nat.add_assoc] at hd'
  have hij : succOf a s.labels = some a' :=
    succOf_of_getElem? s.labels (d + p) hnd (hd p a ha) hd'
  obtain ⟨z', B', hside', hgt⟩ := h.c4 (p + 1) a' a (by omega) ha' (by simpa using ha)
  have e : p + 1 - 1 = p := by omega
  rw [e] at hgt
  obtain ⟨hB, hB', -, hn2⟩ :=
    TState.side_toggle_succ_eq hC hS1 hSle hτS s hs hnd hij h.nodup ho hμ hbb hside hside'
  rw [hB'] at hgt
  exact ⟨hB, by omega⟩

namespace S71c

open S71 S71b

section SameWord

variable {C : RankCtx α} {θ : ℕ} {A : List α}

theorem sameWord_rootLen (hC : C.Axioms) (H : C.WordHyp θ A) {c c' : ℕ} {u : List α}
    (o : OccAt C θ A c u) (o' : OccAt C θ A c' u)
    {P x k y S b P' x' k' y' S' b' : List α}
    (ho : (TState.ofWord C θ A).Occ C c P x k y S b)
    (ho' : (TState.ofWord C θ A).Occ C c' P' x' k' y' S' b') : b'.length = b.length := by
  obtain ⟨P1, x1, k1, y1, S1, b1, -, hoc1, hb1, hfb1, hl1⟩ := o.state hC H
  obtain ⟨P2, x2, k2, y2, S2, b2, -, hoc2, hb2, hfb2, -⟩ := o'.state hC H
  have e1 := (TState.occ_unique hC ho hoc1).2.2.2.2.2
  have e2 := (TState.occ_unique hC ho' hoc2).2.2.2.2.2
  have e3 : b2.length = b1.length := hC.root_length_eq hb1 hb2 hfb1 hfb2 hl1
  omega

end SameWord

section Five

variable {C : RankCtx α} {θ : ℕ} {A : List α} {seq : List ℕ} {Pre X : List α}
  {N : ℕ}

theorem five_k1S (hC : C.Axioms) (H : C.WordHyp θ A) {lam m : ℕ → ℕ}
    (hm : ∀ p, m p = 1 ∨ m p = 2) (h21 : lam 2 ≤ lam 1)
    (hlam : C.n + (6 * C.S + 4 * C.τ + 6) ≤ lam 2 + 2)
    (hgapS : lam 2 + 4 * (C.S + 1) ≤ lam 1) (hτS1 : C.τ ≤ C.S + 1)
    (hbbb : ∀ i p, 0 < p → ¬ ∀ j, j ≤ p → m (i + j) = m (i + j + p))
    {kind : Bool} {σ : List ℕ} (hc : (TState.ofWord C θ A).Cand C lam m kind seq σ)
    (hSτ : C.S ≤ C.τ) {Post : List α} (hA : A = Pre ++ (List.replicate N X).flatten ++ Post)
    {q : ℕ} {u : List α} (hlen : q + 4 < seq.length)
    (e0 : pt seq q + X.length = pt seq (q + 1)) (e1 : pt seq (q + 1) + X.length = pt seq (q + 2))
    (e2 : pt seq (q + 2) + X.length = pt seq (q + 3))
    (e3 : pt seq (q + 3) + X.length = pt seq (q + 4))
    (o0 : OccAt C θ A (pt seq q) u) (o1 : OccAt C θ A (pt seq (q + 1)) u)
    (o2 : OccAt C θ A (pt seq (q + 2)) u) (o3 : OccAt C θ A (pt seq (q + 3)) u)
    (o4 : OccAt C θ A (pt seq (q + 4)) u) (h1 : Pre.length < pt seq q)
    (hhi4 : pt seq (q + 4) + u.length < Pre.length + N * X.length) : False := by
  have hgap : lam 2 + 2 * (C.S + C.τ + 1) ≤ lam 1 := by omega
  have hcc := hc.common
  have hs : seq.Pairwise (· < ·) := (TState.ofWord_sorted hC H).sublist hcc.consecutive.sublist
  have hsnd := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hBd := TState.ofWord_bounded hC H
  have hσl : ∀ c ∈ σ, c ∈ (TState.ofWord C θ A).labels :=
    fun c hcσ => hcc.consecutive.subset (hcc.sub c hcσ)
  have tl : ∀ c, c ∈ (TState.ofWord C θ A).labels →
      ∀ x ∈ toggle c σ, x ∈ (TState.ofWord C θ A).labels := by
    intro c hcl x hx
    by_cases e : x = c
    · rw [e]; exact hcl
    · exact hσl x ((mem_toggle_of_ne e).mp hx)
  have l01 := pt_lt hs (show q < q + 1 by omega) (by omega)
  have l12 := pt_lt hs (show q + 1 < q + 2 by omega) (by omega)
  have l23 := pt_lt hs (show q + 2 < q + 3 by omega) (by omega)
  have l34 := pt_lt hs (show q + 3 < q + 4 by omega) hlen
  have hhi3 : pt seq (q + 3) + u.length < Pre.length + N * X.length := by omega
  have ch1 : pt seq (q + 1) ∈ σ ↔ pt seq (q + 2) ∈ σ :=
    choice_eq hC H hm h21 hlam hc (p := q + 1) (q := q + 2) (by omega) (by omega) (by omega)
      (by omega) o1 o2
  have ch2 : pt seq (q + 2) ∈ σ ↔ pt seq (q + 3) ∈ σ :=
    choice_eq hC H hm h21 hlam hc (p := q + 2) (q := q + 3) (by omega) (by omega) (by omega)
      (by omega) o2 o3
  by_cases ch3 : (pt seq (q + 3) ∈ σ ↔ pt seq (q + 4) ∈ σ)
  swap
  ·
    have g2 : seq[q + 3 - 1]? = some (pt seq (q + 2)) := by
      rw [show q + 3 - 1 = q + 2 by omega]; exact get_pt (by omega)
    have g3' : seq[q + 4 - 1]? = some (pt seq (q + 3)) := by
      rw [show q + 4 - 1 = q + 3 by omega]; exact get_pt (by omega)
    obtain ⟨z, B, hz, hzl⟩ := hcc.c4 (q + 3) (pt seq (q + 3)) (pt seq (q + 2)) (by omega)
      (get_pt (by omega)) g2
    obtain ⟨z', B', hz', hz'l⟩ := hcc.c4 (q + 4) (pt seq (q + 4)) (pt seq (q + 3)) (by omega)
      (get_pt hlen) g3'
    rw [show q + 3 - 1 = q + 2 by omega] at hzl
    rw [show q + 4 - 1 = q + 3 by omega] at hz'l
    obtain ⟨w2, B2, hw2, hw2l⟩ := hc.c2 (q + 2) (pt seq (q + 2)) (by omega) (by omega)
      (get_pt (by omega))
    obtain ⟨w3, B3, hw3, hw3l⟩ := hc.c2 (q + 3) (pt seq (q + 3)) (by omega) (by omega)
      (get_pt (by omega))
    obtain ⟨P2, x2, k2, y2, S2, b2, hu2, hoc2, hb2, hfb2, hl2⟩ := o2.state hC H
    obtain ⟨P3, x3, k3, y3, S3, b3, hu3, hoc3, hb3, hfb3, -⟩ := o3.state hC H
    have hbl : b3.length = b2.length := hC.root_length_eq hb2 hb3 hfb2 hfb3 hl2
    have eB : B = b2.length := side_B hC H (toggle_nodup hcc.nodup) hoc2 hz
    have eB' : B' = b2.length := by rw [side_B hC H (toggle_nodup hcc.nodup) hoc3 hz', hbl]
    have eB2 : B2 = b2.length := side_B hC H hcc.nodup hoc2 hw2
    have eB3 : B3 = b2.length := by rw [side_B hC H hcc.nodup hoc3 hw3, hbl]
    have hneUpper : pt seq (q + 1) ≠ pt seq (q + 3) := by omega
    have hne23 : pt seq (q + 2) ≠ pt seq (q + 3) := by omega
    have hne24 : pt seq (q + 2) ≠ pt seq (q + 4) := by omega
    have hne34 : pt seq (q + 3) ≠ pt seq (q + 4) := by omega
    have lab3 := o3.mem_labels hC H
    have lab4 := o4.mem_labels hC H
    have hzw3 : z.length = w3.length :=
      shift_side_eq hC H hSτ hc hA (i₀ := q + 1) (i₁ := q + 2) (i₂ := q + 3) (i₃ := q + 4) rfl rfl
        rfl hlen e1 e2 e3 o1 o2 o3 o4 (by omega) hhi4 (toggle_nodup hcc.nodup) hcc.nodup
        (tl _ lab3) hσl (by rw [mem_toggle_of_ne hneUpper]; exact ch1)
        (by rw [mem_toggle_of_ne hne23]; exact ch2)
        (by rw [mem_toggle_self hcc.nodup]; tauto) hz hw3
    have hw2z' : w2.length = z'.length :=
      shift_side_eq hC H hSτ hc hA (i₀ := q + 1) (i₁ := q + 2) (i₂ := q + 3) (i₃ := q + 4) rfl rfl
        rfl hlen e1 e2 e3 o1 o2 o3 o4 (by omega) hhi4 hcc.nodup (toggle_nodup hcc.nodup)
        hσl (tl _ lab4) (by rw [mem_toggle_of_ne hne24]; exact ch1)
        (by rw [mem_toggle_of_ne hne34]; exact ch2)
        (by rw [mem_toggle_self hcc.nodup]; tauto) hw2 hz'
    rw [eB] at hzl
    rw [eB'] at hz'l
    rw [eB2] at hw2l
    rw [eB3] at hw3l
    omega
  have m23 : m (q + 2) = m (q + 3) :=
    label_eq_side hC H hm hgap hc (p := q + 2) (q := q + 3) (by omega) (by omega) (by omega)
      (by omega) o2 o3 (fun z z' B B' hz hz' =>
        shift_side_eq hC H hSτ hc hA (i₀ := q + 1) (i₁ := q + 2) (i₂ := q + 3) (i₃ := q + 4) rfl
          rfl rfl hlen e1 e2 e3 o1 o2 o3 o4 (by omega) hhi4 hcc.nodup hcc.nodup hσl hσl ch1 ch2
          ch3 hz hz')
  have m12ne : m (q + 1) ≠ m (q + 2) := by
    intro e
    apply hbbb (q + 1) 1 (by norm_num)
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact e
    · exact m23
  by_cases hA0 : (pt seq q ∈ σ ↔ pt seq (q + 1) ∈ σ)
  ·
    apply m12ne
    exact label_eq_side hC H hm hgap hc (p := q + 1) (q := q + 2) (by omega) (by omega)
      (by omega) (by omega) o1 o2 (fun z z' B B' hz hz' =>
        shift_side_eq hC H hSτ hc hA (i₀ := q) (i₁ := q + 1) (i₂ := q + 2) (i₃ := q + 3) rfl rfl
          rfl (by omega) e0 e1 e2 o0 o1 o2 o3 h1 hhi3 hcc.nodup hcc.nodup hσl hσl hA0 ch1 ch2
          hz hz')
  ·
    have hq0 : q = 0 := by
      by_contra hq0
      exact hA0 (choice_eq hC H hm h21 hlam hc (p := q) (q := q + 1) (by omega) (by omega)
        (by omega) (by omega) o0 o1)
    have g0 : seq[0]? = some (pt seq q) := by rw [hq0]; exact get_pt (by omega)
    have g1 : seq[1]? = some (pt seq (q + 1)) := by rw [hq0]; exact get_pt (by omega)
    obtain ⟨z, z', B, B', hz, hz', hle, -⟩ := hcc.c3 (pt seq q) (pt seq (q + 1)) g0 g1
    obtain ⟨P1, x1, k1, y1, S1, b1, hu1, hoc1, hb1, hfb1, hl1⟩ := o1.state hC H
    obtain ⟨P2, x2, k2, y2, S2, b2, hu2, hoc2, hb2, hfb2, -⟩ := o2.state hC H
    have hbl : b2.length = b1.length := hC.root_length_eq hb1 hb2 hfb1 hfb2 hl1
    have hβ : 0 < b1.length := (hC.root_primitive b1 hb1).length_pos
    have hB : B = b1.length := side_B hC H hcc.nodup hoc1 hz
    have hB' : B' = b1.length := side_B hC H (toggle_nodup hcc.nodup) hoc1 hz'
    rw [hB, hB'] at hle
    have hzz' : z.length ≤ z'.length := Nat.le_of_mul_le_mul_right hle hβ
    have hs01 := succ_cand hC H hc (j := q) (by omega)
    have hs12 := succ_cand hC H hc (j := q + 1) (by omega)
    have hpred := (side_toggle_pred_eq hC H hs01 hs12 hcc.nodup hσl hoc1 hz hz'
      (fun _ _ _ _ _ _ h2 => sameWord_rootLen hC H o1 o0 hoc1 h2)).1
    obtain ⟨z1, B1, hz1, hz1u⟩ := hc.c2 (q + 1) (pt seq (q + 1)) (by omega) (by omega)
      (get_pt (by omega))
    obtain ⟨w, B2, hw, hwu⟩ := hc.c2 (q + 2) (pt seq (q + 2)) (by omega) (by omega)
      (get_pt (by omega))
    have hlab1 := o1.mem_labels hC H
    have hlab2 := o2.mem_labels hC H
    obtain ⟨hB1, hI1⟩ := hcc.interval_eq hC H.S_pos H.S_le H.τ_le hsnd hnd (p := q + 1) (by omega)
      (get_pt (by omega)) (get_pt (show q + 1 + 1 < seq.length by omega)) hoc1
      (hBd _ hlab1 _ _ _ _ _ _ hoc1) hz1 (fun _ _ _ _ _ _ h2 => sameWord_rootLen hC H o1 o2 hoc1 h2)
    obtain ⟨hB2, hI2⟩ := hcc.interval_eq hC H.S_pos H.S_le H.τ_le hsnd hnd (p := q + 2) (by omega)
      (get_pt (by omega)) (get_pt (show q + 2 + 1 < seq.length by omega)) hoc2
      (hBd _ hlab2 _ _ _ _ _ _ hoc2) hw (fun _ _ _ _ _ _ h2 => sameWord_rootLen hC H o2 o3 hoc2 h2)
    rw [hB1] at hz1u
    rw [hB2, hbl] at hwu
    rw [hbl] at hI2
    have hz1z : z1.length = z.length :=
      (TState.side_congr' hC H.S_pos H.S_le H.τ_le hsnd hnd hBd hs01 hcc.nodup hcc.nodup hσl hσl
        Iff.rfl Iff.rfl Iff.rfl hz1 hz).2
    have hz'w : z'.length = w.length := by
      have hp0 : pt seq q ∈ toggle (pt seq q) σ ↔ pt seq q ∉ σ := mem_toggle_self hcc.nodup
      have hne1 : pt seq (q + 1) ≠ pt seq q := by omega
      have hne2 : pt seq (q + 2) ≠ pt seq q := by omega
      exact shift_side_eq hC H hSτ hc hA (i₀ := q) (i₁ := q + 1) (i₂ := q + 2) (i₃ := q + 3) rfl
        rfl rfl (by omega) e0 e1 e2 o0 o1 o2 o3 h1 hhi3 (toggle_nodup hcc.nodup) hcc.nodup
        (tl _ (o0.mem_labels hC H)) hσl (by rw [hp0]; tauto)
        (by rw [mem_toggle_of_ne hne1]; exact ch1) (by rw [mem_toggle_of_ne hne2]; exact ch2) hz' hw
    have eμ : C.S * b1.length + (C.τ + 1) * b1.length =
        C.S * b1.length + C.τ * b1.length + b1.length := by ring
    have hg := Nat.mul_le_mul_right b1.length hgapS
    have eg : (lam 2 + 4 * (C.S + 1)) * b1.length =
        lam 2 * b1.length + 4 * (C.S * b1.length) + 4 * b1.length := by
      ring
    rw [eg] at hg
    rcases hm (q + 1) with h1m | h1m <;> rcases hm (q + 2) with h2m | h2m
    · exact m12ne (by rw [h1m, h2m])
    · rw [h1m] at hI1 hz1u
      rw [h2m] at hI2 hwu
      omega
    · rw [h1m] at hI1 hz1u
      rw [h2m] at hI2 hwu
      omega
    · exact m12ne (by rw [h1m, h2m])

theorem five_shiftsS (hC : C.Axioms) (H : C.WordHyp θ A) {lam m : ℕ → ℕ}
    (hm : ∀ p, m p = 1 ∨ m p = 2) (h21 : lam 2 ≤ lam 1)
    (hlam : C.n + (6 * C.S + 4 * C.τ + 6) ≤ lam 2 + 2)
    (hgapS : lam 2 + 4 * (C.S + 1) ≤ lam 1) (hτS1 : C.τ ≤ C.S + 1)
    (hbbb : ∀ i p, 0 < p → ¬ ∀ j, j ≤ p → m (i + j) = m (i + j + p))
    {kind : Bool} {σ : List ℕ} (hc : (TState.ofWord C θ A).Cand C lam m kind seq σ)
    (R : Reg C θ A seq Pre X N) (hSτ : C.S ≤ C.τ)
    {q : ℕ} {u : List α} (hq : q < seq.length)
    (ho : OccAt C θ A (pt seq q) u) (h1 : Pre.length < pt seq q)
    (h2 : pt seq q + 4 * X.length + u.length < Pre.length + N * X.length)
    (hshifts : ∀ s, s ≤ 4 → ∃ i, i < seq.length ∧ pt seq i = pt seq q + s * X.length)
    (hlast : ∃ i, i + 1 < seq.length ∧ pt seq i = pt seq q + 4 * X.length) : False := by
  have hgap : lam 2 + 2 * (C.S + C.τ + 1) ≤ lam 1 := by omega
  obtain ⟨Post, hA⟩ := R.word
  have hs := R.sorted hC H
  obtain ⟨k, hk, hcl, hrn⟩ := run_of_shifts hC H R hq (J := 4) (by norm_num) ho h1 h2 hshifts
  obtain ⟨iL, hiL, hpiL⟩ := hlast
  have h4 := hcl 4 le_rfl
  have eL : iL = q + 4 * k := eq_of_pt_eq hs (by omega) h4.1 (by rw [hpiL, h4.2])
  have hk1 : k = 1 := by
    by_contra hk2
    have hbd := run_bound hC H hm h21 hlam hgap hbbb hc R (sideShift_holds hC H hSτ)
      (b := q + 1) (k := k) (K := 3 * k - 1) hk (by omega) (by omega)
      (fun d hd => by
        have := hrn (d + 1) (by omega)
        rwa [show q + (d + 1) = q + 1 + d by omega] at this)
    omega
  subst hk1
  have p1 : pt seq (q + 1) = pt seq q + X.length := by simpa using (hcl 1 (by norm_num)).2
  have p2 : pt seq (q + 2) = pt seq q + 2 * X.length := by simpa using (hcl 2 (by norm_num)).2
  have p3 : pt seq (q + 3) = pt seq q + 3 * X.length := by simpa using (hcl 3 (by norm_num)).2
  have p4 : pt seq (q + 4) = pt seq q + 4 * X.length := by simpa using (hcl 4 (by norm_num)).2
  have hsh : ∀ s, s ≤ 4 → OccAt C θ A (pt seq q + s * X.length) u := by
    intro s hs4
    have : s * X.length ≤ 4 * X.length := Nat.mul_le_mul_right _ hs4
    apply ho.shift hA h1 (by omega) (by omega) (by omega)
    rw [Nat.add_mul_mod_self_right]
  exact five_k1S hC H hm h21 hlam hgapS hτS1 hbbb hc hSτ hA (q := q) (u := u) (by omega)
    (by omega) (by omega) (by omega) (by omega) ho
    (by rw [p1]; simpa using hsh 1 (by norm_num)) (by rw [p2]; exact hsh 2 (by norm_num))
    (by rw [p3]; exact hsh 3 (by norm_num)) (by rw [p4]; exact hsh 4 (by norm_num)) h1
    (by omega)

end Five

end S71c

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510

section Run4S

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem thr_gapS (hn : 36 * τ + 18 ≤ n) :
    RankR.thr n τ 2 + 4 * ((RankR.ctxR T).S + 1) ≤ RankR.thr n τ 1 := by
  show RankR.thr n τ 2 + 4 * (τ + 1) ≤ RankR.thr n τ 1
  unfold RankR.thr
  simp only [show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true]
  omega

theorem cover_le4S (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) (hn : 36 * τ + 18 ≤ n)
    {W Y u : Wd m} {p K : ℕ} (h : Cover T W Y u p K) : K ≤ 4 := by
  obtain ⟨Pre, Post, Nw, kind, seq, σ, hW, hprim, hnr, hPre, hend, hocc, H, hc, h0, hlast,
    hfree⟩ := h
  obtain ⟨hC, -, hSτ⟩ := RankR.hyps T hn1 hτ hτn
  obtain ⟨hm, h21, hlam, -, hbbb⟩ := params T (by omega : 36 * τ + 16 ≤ n)
  have hgapS := thr_gapS T hn
  have hτS1 : (RankR.ctxR T).τ ≤ (RankR.ctxR T).S + 1 := by
    show τ ≤ τ + 1
    omega
  by_contra hK
  have hYl := hprim.length_pos
  have hs := TState.ofWord_sorted hC H
  have hcons := hc.common.consecutive
  have h2 := hc.common.two
  have hK4 : 5 * Y.length ≤ K * Y.length := Nat.mul_le_mul_right _ (by omega)
  have hmem : ∀ s, s ≤ K → ∃ i, i < seq.length ∧ pt seq i = p + s * Y.length := by
    intro s hsK
    have : s * Y.length ≤ K * Y.length := Nat.mul_le_mul_right _ hsK
    exact exists_pt_of_between hcons hs (by omega) (occAt_mem hC H (hocc s hsK)) (by omega)
      (by omega)
  obtain ⟨ul, hol⟩ := OccAt.of_label hC H (hcons.subset (pt_mem (l := seq) (i := seq.length - 1)
    (by omega)))
  have hendl : p + 5 * Y.length + u.length ≤ pt seq (seq.length - 1) + ul.length := by
    obtain ⟨P₁, S₁, hl₁, hP₁⟩ := hocc 5 (by omega)
    obtain ⟨P₂, S₂, hl₂, hP₂⟩ := hol
    have := end_mono hl₁ hl₂ (by omega)
    omega
  obtain ⟨d, hd⟩ : ∃ d, d = p + 4 * Y.length + u.length - Pre.length := ⟨_, rfl⟩
  have hdm := Nat.mod_add_div d Y.length
  have hdlt := Nat.mod_lt d hYl
  obtain ⟨i, hi⟩ : ∃ i, i = d / Y.length + 1 := ⟨_, rfl⟩
  have hiY : i * Y.length = Y.length * (d / Y.length) + Y.length := by
    rw [hi, Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  have hiN : i ≤ Nw := by
    by_contra hc'
    have : Nw * Y.length ≤ i * Y.length := Nat.mul_le_mul_right _ (by omega)
    omega
  have hword : W = Pre ++ pw Y i ++ (pw Y (Nw - i) ++ Post) := by
    rw [hW, show Nw = i + (Nw - i) by omega, pw_add, Nat.add_sub_cancel_left]
    simp only [List.append_assoc]
  have R : Reg (RankR.ctxR T) (5 * τ + 3) W seq Pre Y i :=
    ⟨⟨_, hword⟩, hprim, hnr, hcons, by omega, ⟨ul, hol, by omega⟩, hfree⟩
  obtain ⟨q, hq, hpq⟩ := hmem 0 (by omega)
  rw [Nat.zero_mul, Nat.add_zero] at hpq
  have ho0 : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq q) u := by
    rw [hpq]; simpa using hocc 0 (by omega)
  obtain ⟨i4, hi4, hp4⟩ := hmem 4 (by omega)
  obtain ⟨i5, hi5, hp5⟩ := hmem 5 (by omega)
  have h45 : i4 < i5 := lt_of_pt_lt (R.sorted hC H) hi4 (by rw [hp4, hp5]; omega)
  exact five_shiftsS hC H hm h21 hlam hgapS hτS1 hbbb hc R hSτ hq ho0 (by omega) (by omega)
    (fun s hs' => by
      obtain ⟨j, hj, e⟩ := hmem s (by omega)
      exact ⟨j, hj, by rw [e, hpq]⟩)
    ⟨i4, by omega, by rw [hp4, hpq]⟩

end Run4S

end GapMid

namespace L718

open RankCtx Ind S71 S71b S71c S71d L510 TurnProp GapMid

section ChainS

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem remBoundL4S (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) (hn : 36 * τ + 18 ≤ n) {d b : ℕ}
    (HC : CoverSplitL T dec d b) {A B A'' E B'' V a₀ a₁ X₁ X L₀ Mm R₀ : Wd m} {kr mm : ℕ}
    (hI : Inst T (RankR.tieCR T) dec A B A'' E B'') (hV : NonRoot T V)
    (hR : R78Data T V a₀ a₁ X₁ kr mm) {N : ℕ} {L₁ R₁ : Wd m}
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L₁ ++ GapMid.pw V N ++ R₁)
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - d)) (hanc : AnchorD T d A'' E B'' X L₀ Mm R₀)
    (hWX : (RankR.ctxR T).WordHyp (5 * τ + 3) X)
    (hcZ : cZ T (RankR.tieCR T) dec A'' E B'' = RankR.canRw T (RankR.tieCR T) X)
    (hrem : LongIn T (cZ T (RankR.tieCR T) dec A'' E B'')
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length)
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length)) : N ≤ b + 10 := by
  by_contra hN
  obtain ⟨p, u, hF⟩ := family_of_long T (RankR.tieCR T) dec hn1 hτ hτn hV hR (by omega) hw
    hrem
  obtain ⟨i₀, j₀, h0, h1, h2, hL, hR'⟩ :=
    HC A B A'' E B'' hI V hV N L₁ R₁ hw X L₀ Mm R₀ hX hanc hWX ⟨a₀, a₁, X₁, kr, mm, hR⟩ hcZ hrem
      p (N - 2) u (by omega) hF
  have hi : i₀ ≤ 4 := by
    rcases Nat.eq_zero_or_pos i₀ with h | h
    · omega
    · exact cover_le4S T hn1 hτ hτn hn (hL h)
  have hj : N - 2 - j₀ ≤ 4 := by
    rcases Nat.lt_or_ge j₀ (N - 2) with h | h
    · obtain ⟨Y', u', p', hc⟩ := hR' h
      exact cover_le4S T hn1 hτ hτn hn hc
    · omega
  omega

end ChainS

end L718

end BurnsideOdd
