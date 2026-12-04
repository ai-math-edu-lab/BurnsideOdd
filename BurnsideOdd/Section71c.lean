import BurnsideOdd.Section71b
import BurnsideOdd.Lemma74
import BurnsideOdd.Prop520WordB

namespace BurnsideOdd

namespace S71c

variable {α : Type*}

open S71 S71b

section Sorted

def pt (l : List ℕ) (i : ℕ) : ℕ := (l[i]?).getD 0

theorem get_pt {l : List ℕ} {i : ℕ} (h : i < l.length) : l[i]? = some (pt l i) := by
  unfold pt
  rw [List.getElem?_eq_getElem h]
  rfl

theorem pt_eq {l : List ℕ} {i : ℕ} (h : i < l.length) : pt l i = l[i] := by
  unfold pt
  rw [List.getElem?_eq_getElem h]
  rfl

theorem pt_of_get {l : List ℕ} {i a : ℕ} (h : l[i]? = some a) : pt l i = a := by
  unfold pt
  rw [h]
  rfl

theorem pt_mem {l : List ℕ} {i : ℕ} (h : i < l.length) : pt l i ∈ l := by
  rw [pt_eq h]
  exact List.getElem_mem h

theorem pt_lt {l : List ℕ} (hs : l.Pairwise (· < ·)) {i j : ℕ} (hij : i < j)
    (hj : j < l.length) : pt l i < pt l j := by
  rw [pt_eq (by omega), pt_eq hj]
  exact List.pairwise_iff_getElem.mp hs i j (by omega) hj hij

theorem pt_le {l : List ℕ} (hs : l.Pairwise (· < ·)) {i j : ℕ} (hij : i ≤ j)
    (hj : j < l.length) : pt l i ≤ pt l j := by
  rcases Nat.eq_or_lt_of_le hij with h | h
  · rw [h]
  · exact Nat.le_of_lt (pt_lt hs h hj)

theorem lt_of_pt_lt {l : List ℕ} (hs : l.Pairwise (· < ·)) {i j : ℕ} (hi : i < l.length)
    (h : pt l i < pt l j) : i < j := by
  by_contra hc
  have := pt_le hs (show j ≤ i by omega) hi
  omega

theorem eq_of_pt_eq {l : List ℕ} (hs : l.Pairwise (· < ·)) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : pt l i = pt l j) : i = j := by
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · have := pt_lt hs h1 hj
    omega
  · exact h1
  · have := pt_lt hs h1 hi
    omega

theorem exists_pt_of_between {seq lbl : List ℕ} (hsub : seq <:+: lbl)
    (hlab : lbl.Pairwise (· < ·)) (hne : 0 < seq.length) {c : ℕ} (hc : c ∈ lbl)
    (h0 : pt seq 0 ≤ c) (h1 : c ≤ pt seq (seq.length - 1)) :
    ∃ j, j < seq.length ∧ pt seq j = c := by
  obtain ⟨l₁, l₂, rfl⟩ := hsub
  rw [List.pairwise_append, List.pairwise_append] at hlab
  obtain ⟨⟨-, -, h12⟩, -, h3⟩ := hlab
  have hm0 := pt_mem (l := seq) (i := 0) hne
  have hml := pt_mem (l := seq) (i := seq.length - 1) (by omega)
  rcases List.mem_append.mp hc with hc' | hc'
  · rcases List.mem_append.mp hc' with hc'' | hc''
    · have := h12 c hc'' _ hm0
      omega
    · obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hc''
      exact ⟨j, hj, by rw [pt_eq hj, e]⟩
  · have := h3 _ (List.mem_append_right l₁ hml) c hc'
    omega

end Sorted

section Occ

variable {C : RankCtx α}

def OccAt (C : RankCtx α) (θ : ℕ) (A : List α) (c : ℕ) (u : List α) : Prop :=
  ∃ P S, C.LongOcc θ A P u S ∧ P.length = c

variable {θ : ℕ} {A : List α}

theorem OccAt.root {c : ℕ} {u : List α} (h : OccAt C θ A c u) :
    ∃ a ∈ C.Root, FracPower a u ∧ θ * a.length ≤ u.length := by
  obtain ⟨P, S, hl, -⟩ := h
  exact hl.2.2

theorem OccAt.unique {c : ℕ} {u u' : List α} (h : OccAt C θ A c u) (h' : OccAt C θ A c u') :
    u = u' := by
  obtain ⟨P, S, hl, hP⟩ := h
  obtain ⟨P', S', hl', hP'⟩ := h'
  exact (C.maxOcc_eq_of_start hl.1 hl'.1 hl.2.1 hl'.2.1 (by rw [hP, hP'])).2.1

theorem OccAt.end_le {c : ℕ} {u : List α} (h : OccAt C θ A c u) : c + u.length ≤ A.length := by
  obtain ⟨P, S, hl, rfl⟩ := h
  have := congrArg List.length hl.1
  simp only [List.length_append] at this
  omega

theorem OccAt.mem_labels (hC : C.Axioms) (H : C.WordHyp θ A) {c : ℕ} {u : List α}
    (h : OccAt C θ A c u) : c ∈ (TState.ofWord C θ A).labels := by
  obtain ⟨P, S, hl, rfl⟩ := h
  exact (TState.ofWord_occ_of_long hC H hl).1

theorem OccAt.of_label (hC : C.Axioms) (H : C.WordHyp θ A) {c : ℕ}
    (hc : c ∈ (TState.ofWord C θ A).labels) : ∃ u, OccAt C θ A c u := by
  rw [TState.ofWord_labels hC H, RankCtx.mem_longStarts] at hc
  obtain ⟨hcA, u, S, hl⟩ := hc
  exact ⟨u, A.take c, S, hl, by rw [List.length_take]; omega⟩

theorem OccAt.overlap (hC : C.Axioms) {c c' : ℕ} {u u' a a' : List α}
    (h : OccAt C θ A c u) (h' : OccAt C θ A c' u') (hlt : c < c') (ha : a ∈ C.Root)
    (hf : FracPower a u) (ha' : a' ∈ C.Root) (hf' : FracPower a' u') :
    c + u.length < c' + (C.τ + 1) * min a.length a'.length := by
  obtain ⟨P, S, hl, rfl⟩ := h
  obtain ⟨P', S', hl', rfl⟩ := h'
  exact hC.occ_overlap (hl.1.symm.trans hl'.1) hl.2.1 ha hf hl'.2.1 ha' hf' hlt

theorem OccAt.lt_end (hC : C.Axioms) (hθ : C.τ + 1 ≤ θ) {c c' : ℕ} {u u' : List α}
    (h : OccAt C θ A c u) (h' : OccAt C θ A c' u') (hlt : c < c') :
    c + u.length < c' + u'.length := by
  obtain ⟨a, ha, hf, -⟩ := h.root
  obtain ⟨a', ha', hf', hθa'⟩ := h'.root
  have h1 := h.overlap hC h' hlt ha hf ha' hf'
  have h2 : (C.τ + 1) * min a.length a'.length ≤ (C.τ + 1) * a'.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  have h3 : (C.τ + 1) * a'.length ≤ θ * a'.length := Nat.mul_le_mul_right _ hθ
  omega

theorem split_mid {A Pre W Post P u S : List α} (h1 : A = Pre ++ W ++ Post)
    (h2 : A = P ++ u ++ S) (hlo : Pre.length ≤ P.length)
    (hhi : P.length + u.length ≤ Pre.length + W.length) :
    ∃ S0 T0, W = S0 ++ u ++ T0 ∧ P = Pre ++ S0 ∧ S = T0 ++ Post := by
  have h : Pre ++ (W ++ Post) = P ++ (u ++ S) := by
    rw [← List.append_assoc, ← h1, h2, List.append_assoc]
  rcases List.append_eq_append_iff.mp h with ⟨a', hP, hrest⟩ | ⟨c', hPre, hrest⟩
  · have hrest' : W ++ Post = (a' ++ u) ++ S := by rw [hrest, List.append_assoc]
    have hPl := congrArg List.length hP
    simp only [List.length_append] at hPl
    rcases List.append_eq_append_iff.mp hrest' with ⟨x, hx, hPost⟩ | ⟨y, hW, hS⟩
    · have hxl := congrArg List.length hx
      simp only [List.length_append] at hxl
      have hx0 : x = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hx0
      refine ⟨a', [], ?_, hP, ?_⟩
      · rw [hx]
        simp
      · rw [hPost]
        simp
    · exact ⟨a', y, hW, hP, hS⟩
  · have hl := congrArg List.length hPre
    simp only [List.length_append] at hl
    have hc0 : c' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc0
    rw [List.append_nil] at hPre
    rw [List.nil_append] at hrest
    rcases List.append_eq_append_iff.mp hrest with ⟨a', hW, hS⟩ | ⟨c'', hu, hPost⟩
    · exact ⟨[], a', by rw [hW]; simp, by rw [hPre]; simp, hS⟩
    · have hul := congrArg List.length hu
      simp only [List.length_append] at hul
      have hc0 : c'' = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hc0
      refine ⟨[], [], by rw [hu]; simp, by rw [hPre]; simp, ?_⟩
      rw [hPost]
      simp

theorem OccAt.shift {Pre X Post : List α} {N c c' : ℕ} {u : List α}
    (hA : A = Pre ++ (List.replicate N X).flatten ++ Post) (h : OccAt C θ A c u)
    (h1 : Pre.length < c) (h2 : c + u.length < Pre.length + N * X.length)
    (h1' : Pre.length < c') (h2' : c' + u.length < Pre.length + N * X.length)
    (hmod : c' % X.length = c % X.length) : OccAt C θ A c' u := by
  obtain ⟨P, S, hl, hP⟩ := h
  have hWl : (List.replicate N X).flatten.length = N * X.length := length_flatten_replicate N X
  obtain ⟨S0, T0, hW, hPe, hSe⟩ := split_mid hA hl.1 (by omega) (by rw [hWl]; omega)
  have hS0l : S0.length = c - Pre.length := by
    have := congrArg List.length hPe
    simp only [List.length_append] at this
    omega
  have hWl2 := congrArg List.length hW
  simp only [List.length_append] at hWl2
  have hmod' : (c' - Pre.length) % X.length = S0.length % X.length := by
    rw [hS0l]
    apply Nat.ModEq.add_right_cancel' Pre.length
    show (c' - Pre.length + Pre.length) % X.length = (c - Pre.length + Pre.length) % X.length
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
    exact hmod
  obtain ⟨S0', T0', hW', hS0'l⟩ := periodic_shift hW hmod' (by rw [← hWl] at h2'; omega)
  have hWl3 := congrArg List.length hW'
  simp only [List.length_append] at hWl3
  have hne : ∀ l : List α, 0 < l.length → l ≠ [] := fun l hl => List.length_pos_iff.mp hl
  have hmax := RankCtx.maxOcc_periodic_shift (C := C) (L := Pre) (R := Post) hW hW'
    (hne S0 (by omega)) (hne T0 (by omega)) (hne S0' (by omega)) (hne T0' (by omega))
    (by rw [hS0'l]; exact hmod') (by rw [← hPe, ← hSe]; exact hl.2.1)
  refine ⟨Pre ++ S0', T0' ++ Post, ⟨?_, hmax, hl.2.2⟩, ?_⟩
  · rw [hA, hW']
    simp only [List.append_assoc]
  · simp only [List.length_append]
    omega

theorem OccAt.len_lt_two (hC : C.Axioms) (hθ : 2 ≤ θ) {Pre X Post : List α} {N c : ℕ}
    {u : List α} (hA : A = Pre ++ (List.replicate N X).flatten ++ Post) (hX : Primitive X)
    (hXR : X ∉ C.Root) (h : OccAt C θ A c u) (h1 : Pre.length ≤ c)
    (h2 : c + u.length ≤ Pre.length + N * X.length) : u.length < 2 * X.length := by
  obtain ⟨P, S, hl, hP⟩ := h
  have hWl : (List.replicate N X).flatten.length = N * X.length := length_flatten_replicate N X
  obtain ⟨S0, T0, hW, -, -⟩ := split_mid hA hl.1 (by omega) (by rw [hWl]; omega)
  obtain ⟨a, ha, hfa, hθa⟩ := hl.2.2
  have h2a : 2 * a.length ≤ u.length := le_trans (Nat.mul_le_mul_right _ hθ) hθa
  have hne : ∀ k, a ≠ X.rotate k := by
    intro k hk
    apply hXR
    rw [rotate_back hX.length_pos hk]
    exact hC.root_rotate a ha _
  exact (remark_7_2_shifts hX (hC.root_primitive a ha) hne hW hfa h2a).1

end Occ

section Members

variable {C : RankCtx α} {θ : ℕ} {A : List α}

structure Reg (C : RankCtx α) (θ : ℕ) (A : List α) (seq : List ℕ) (Pre X : List α) (N : ℕ) :
    Prop where
  word : ∃ Post, A = Pre ++ (List.replicate N X).flatten ++ Post
  prim : Primitive X
  notRoot : X ∉ C.Root
  sub : seq <:+: (TState.ofWord C θ A).labels
  pos : 0 < seq.length
  last : ∃ u, OccAt C θ A (pt seq (seq.length - 1)) u ∧
    Pre.length + N * X.length ≤ pt seq (seq.length - 1) + u.length
  free : Pre.length < pt seq 0 →
    C.TauFree ((A.drop Pre.length).take (pt seq 0 - Pre.length))

def PZ (C : RankCtx α) (θ : ℕ) (A : List α) (seq : List ℕ) (Pre X : List α) (N q : ℕ) : Prop :=
  q < seq.length ∧ ∃ u, OccAt C θ A (pt seq q) u ∧ Pre.length < pt seq q ∧
    pt seq q + X.length + u.length < Pre.length + N * X.length

theorem θ_ge (H : C.WordHyp θ A) : 2 * C.τ + 5 ≤ θ := by
  have := H.θ_low
  have := H.S_pos
  omega

variable {seq : List ℕ} {Pre X : List α} {N : ℕ}

theorem Reg.sorted (hC : C.Axioms) (H : C.WordHyp θ A) (R : Reg C θ A seq Pre X N) :
    seq.Pairwise (· < ·) :=
  (TState.ofWord_sorted hC H).sublist R.sub.sublist

theorem Reg.occ (hC : C.Axioms) (H : C.WordHyp θ A) (R : Reg C θ A seq Pre X N) {q : ℕ}
    (hq : q < seq.length) : ∃ u, OccAt C θ A (pt seq q) u :=
  OccAt.of_label hC H (R.sub.subset (pt_mem hq))

theorem Reg.no_long_before (hC : C.Axioms) (H : C.WordHyp θ A) (R : Reg C θ A seq Pre X N)
    {c : ℕ} {u : List α} (ho : OccAt C θ A c u) (h1 : Pre.length < c) (h2 : c < pt seq 0) :
    False := by
  have hD := R.free (by omega)
  obtain ⟨u0, ho0⟩ := R.occ hC H R.pos
  obtain ⟨a, ha, hfa, hθa⟩ := ho.root
  obtain ⟨a0, ha0, hfa0, -⟩ := ho0.root
  have hov := ho.overlap hC ho0 h2 ha hfa ha0 hfa0
  have hmin : (C.τ + 1) * min a.length a0.length ≤ (C.τ + 1) * a.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  have hθ := θ_ge H
  have e1 : (C.τ + 1) * a.length = C.τ * a.length + a.length := by ring
  have h3 : (2 * C.τ + 1) * a.length ≤ θ * a.length := Nat.mul_le_mul_right _ (by omega)
  have e3 : (2 * C.τ + 1) * a.length = 2 * (C.τ * a.length) + a.length := by ring
  obtain ⟨P, S, hl, hP⟩ := ho
  obtain ⟨X', w, Y', hAw, hX', hw, hfw⟩ := ofWord_frac_piece hl.1 hfa (x := c)
    (y := min (c + u.length) (pt seq 0)) (by omega) (by omega) (by omega)
  have hwD : w <:+: (A.drop Pre.length).take (pt seq 0 - Pre.length) :=
    ofWord_infix_window hAw (by omega) (by omega)
  have hb := hC.frac_lt_of_tauFree hD ha hfw hwD
  omega

theorem Reg.fwd (hC : C.Axioms) (H : C.WordHyp θ A) (R : Reg C θ A seq Pre X N) {q : ℕ}
    {u : List α} (hq : q < seq.length) (ho : OccAt C θ A (pt seq q) u)
    (h1 : Pre.length < pt seq q)
    (h2 : pt seq q + X.length + u.length < Pre.length + N * X.length) :
    ∃ q', q < q' ∧ q' < seq.length ∧ pt seq q' = pt seq q + X.length ∧
      OccAt C θ A (pt seq q + X.length) u := by
  obtain ⟨Post, hA⟩ := R.word
  have hs := R.sorted hC H
  have hθ := θ_ge H
  have ho' : OccAt C θ A (pt seq q + X.length) u :=
    ho.shift hA h1 (by omega) (by omega) h2 (Nat.add_mod_right _ _)
  have hlab := ho'.mem_labels hC H
  obtain ⟨ut, hot, hlast⟩ := R.last
  have hle : pt seq q + X.length ≤ pt seq (seq.length - 1) := by
    by_contra hc
    have := hot.lt_end hC (by omega) ho' (by omega)
    omega
  have h0 : pt seq 0 ≤ pt seq q + X.length := by
    have := pt_le hs (Nat.zero_le q) hq
    omega
  obtain ⟨j, hj, hpj⟩ :=
    exists_pt_of_between R.sub (TState.ofWord_sorted hC H) R.pos hlab h0 hle
  have hXl := R.prim.length_pos
  exact ⟨j, lt_of_pt_lt hs hq (by omega), hj, hpj, ho'⟩

theorem Reg.bwd (hC : C.Axioms) (H : C.WordHyp θ A) (R : Reg C θ A seq Pre X N) {q : ℕ}
    {u : List α} (hq : q < seq.length) (ho : OccAt C θ A (pt seq q) u)
    (h1 : Pre.length + X.length < pt seq q)
    (h2 : pt seq q + u.length < Pre.length + N * X.length) :
    ∃ q', q' < q ∧ pt seq q' = pt seq q - X.length ∧
      OccAt C θ A (pt seq q - X.length) u := by
  obtain ⟨Post, hA⟩ := R.word
  have hs := R.sorted hC H
  have hXl := R.prim.length_pos
  have hmod : (pt seq q - X.length) % X.length = pt seq q % X.length := by
    rw [← Nat.add_mod_right (pt seq q - X.length) X.length, Nat.sub_add_cancel (by omega)]
  have ho' : OccAt C θ A (pt seq q - X.length) u :=
    ho.shift hA (by omega) h2 (by omega) (by omega) hmod
  have hlab := ho'.mem_labels hC H
  have hge : pt seq 0 ≤ pt seq q - X.length := by
    by_contra hlt
    exact R.no_long_before hC H ho' (by omega) (by omega)
  have hle : pt seq q - X.length ≤ pt seq (seq.length - 1) := by
    have := pt_le hs (show q ≤ seq.length - 1 by omega) (by omega)
    omega
  obtain ⟨j, hj, hpj⟩ :=
    exists_pt_of_between R.sub (TState.ofWord_sorted hC H) R.pos hlab hge hle
  exact ⟨j, lt_of_pt_lt hs hj (by omega), hpj, ho'⟩

theorem Reg.img_succ (hC : C.Axioms) (H : C.WordHyp θ A) (R : Reg C θ A seq Pre X N)
    {q q₁ q₂ : ℕ} (hq : q + 1 < seq.length) (hq₁ : q₁ < seq.length) (hq₂ : q₂ < seq.length)
    (h₁ : pt seq q₁ = pt seq q + X.length) (h₂ : pt seq q₂ = pt seq (q + 1) + X.length)
    (hlo : Pre.length < pt seq q) {u₂ : List α} (ho₂ : OccAt C θ A (pt seq q₂) u₂)
    (hhi : pt seq q₂ + u₂.length < Pre.length + N * X.length) : q₂ = q₁ + 1 := by
  have hs := R.sorted hC H
  have hθ := θ_ge H
  have hXl := R.prim.length_pos
  have hqq := pt_lt hs (show q < q + 1 by omega) hq
  have h12 : q₁ < q₂ := lt_of_pt_lt hs hq₁ (by omega)
  by_contra hne
  have hj : q₁ + 1 < q₂ := by omega
  have hp1 := pt_lt hs (show q₁ < q₁ + 1 by omega) (show q₁ + 1 < seq.length by omega)
  have hp2 := pt_lt hs hj hq₂
  obtain ⟨w, how⟩ := R.occ hC H (show q₁ + 1 < seq.length by omega)
  have hend := how.lt_end hC (by omega) ho₂ hp2
  obtain ⟨j', hj', hpj', -⟩ := R.bwd hC H (show q₁ + 1 < seq.length by omega) how
    (by omega) (by omega)
  have a1 : q < j' := lt_of_pt_lt hs (by omega) (by omega)
  have a2 : j' < q + 1 := lt_of_pt_lt hs (by omega) (by omega)
  omega

theorem Reg.pz_between (hC : C.Axioms) (H : C.WordHyp θ A) (R : Reg C θ A seq Pre X N)
    {q₁ q₂ q₃ : ℕ} (h₁ : PZ C θ A seq Pre X N q₁) (h₃ : PZ C θ A seq Pre X N q₃)
    (h12 : q₁ ≤ q₂) (h23 : q₂ ≤ q₃) : PZ C θ A seq Pre X N q₂ := by
  have hs := R.sorted hC H
  have hθ := θ_ge H
  obtain ⟨hq₁, u₁, ho₁, hlo₁, -⟩ := h₁
  obtain ⟨hq₃, u₃, ho₃, -, hhi₃⟩ := h₃
  obtain ⟨w, how⟩ := R.occ hC H (show q₂ < seq.length by omega)
  refine ⟨by omega, w, how, ?_, ?_⟩
  · have := pt_le hs h12 (by omega)
    omega
  · rcases Nat.eq_or_lt_of_le h23 with e | hlt
    · rw [e] at how
      rw [e, how.unique ho₃]
      exact hhi₃
    · have := how.lt_end hC (by omega) ho₃ (pt_lt hs hlt hq₃)
      omega

theorem Reg.run (hC : C.Axioms) (H : C.WordHyp θ A) (R : Reg C θ A seq Pre X N)
    {b k K : ℕ} (hk0 : b + k < seq.length) (hk : pt seq (b + k) = pt seq b + X.length)
    (hPZ : ∀ d, d ≤ K → PZ C θ A seq Pre X N (b + d)) :
    ∀ d, d ≤ K → b + d + k < seq.length ∧ pt seq (b + d + k) = pt seq (b + d) + X.length := by
  intro d
  induction d with
  | zero =>
    intro _
    simpa using And.intro hk0 hk
  | succ d ih =>
    intro hd
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨hq, u, ho, hlo, hhi⟩ := hPZ (d + 1) hd
    obtain ⟨-, -, -, hlo', -⟩ := hPZ d (by omega)
    obtain ⟨q₂, -, hq₂, hpq₂, ho₂⟩ := R.fwd hC H hq ho hlo hhi
    have e : b + (d + 1) = b + d + 1 := rfl
    rw [e] at hpq₂ ho₂ hhi
    have hq2 := R.img_succ hC H (q := b + d) (by omega) h1 hq₂ h2 hpq₂ hlo'
      (u₂ := u) (by rw [hpq₂]; exact ho₂) (by rw [hpq₂]; omega)
    have e2 : b + (d + 1) + k = q₂ := by omega
    rw [e2, e]
    exact ⟨hq₂, hpq₂⟩

theorem Reg.member_run (hC : C.Axioms) (H : C.WordHyp θ A) (R : Reg C θ A seq Pre X N)
    (hN : 4 ≤ N) {q₀ : ℕ} {u₀ : List α} (hq₀ : q₀ < seq.length)
    (ho₀ : OccAt C θ A (pt seq q₀) u₀) (h1 : Pre.length < pt seq q₀)
    (h2 : pt seq q₀ + u₀.length < Pre.length + N * X.length) :
    ∃ b k, 1 ≤ k ∧ b + (N - 4) * k + k + 1 < seq.length ∧ PZ C θ A seq Pre X N b ∧
      ∀ d, d ≤ (N - 4) * k → PZ C θ A seq Pre X N (b + d) ∧
        b + d + k < seq.length ∧ pt seq (b + d + k) = pt seq (b + d) + X.length := by
  obtain ⟨Post, hA⟩ := R.word
  have hs := R.sorted hC H
  have hθ := θ_ge H
  have hXl := R.prim.length_pos
  have hlt2 : ∀ {c : ℕ} {u : List α}, OccAt C θ A c u → Pre.length ≤ c →
      c + u.length ≤ Pre.length + N * X.length → u.length < 2 * X.length :=
    fun ho h1 h2 => ho.len_lt_two hC (by omega) hA R.prim R.notRoot h1 h2
  have hN4 : 4 * X.length ≤ N * X.length := Nat.mul_le_mul_right _ hN
  have hex : ∃ q, PZ C θ A seq Pre X N q := by
    by_cases hin : pt seq q₀ + X.length + u₀.length < Pre.length + N * X.length
    · exact ⟨q₀, hq₀, u₀, ho₀, h1, hin⟩
    · have hl := hlt2 ho₀ (by omega) (by omega)
      obtain ⟨q', hq'q, hpq', ho'⟩ := R.bwd hC H hq₀ ho₀ (by omega) h2
      refine ⟨q', by omega, u₀, by rw [hpq']; exact ho', by omega, by omega⟩
  classical
  let b := Nat.find hex
  have hb : PZ C θ A seq Pre X N b := Nat.find_spec hex
  have hbmin : ∀ q, q < b → ¬ PZ C θ A seq Pre X N q := fun q hq => Nat.find_min hex hq
  obtain ⟨hbl, ub, hob, hblo, hbhi⟩ := hb
  have hub := hlt2 hob (by omega) (by omega)
  have hbfirst : pt seq b ≤ Pre.length + X.length := by
    by_contra hc
    obtain ⟨q', hq'b, hpq', ho'⟩ := R.bwd hC H hbl hob (by omega) (by omega)
    exact hbmin q' hq'b ⟨by omega, ub, by rw [hpq']; exact ho', by omega, by omega⟩
  obtain ⟨q₁, hbq₁, hq₁, hpq₁, -⟩ := R.fwd hC H hbl hob hblo hbhi
  refine ⟨b, q₁ - b, by omega, ?_⟩
  have hk0 : b + (q₁ - b) < seq.length := by omega
  have hk : pt seq (b + (q₁ - b)) = pt seq b + X.length := by
    rw [show b + (q₁ - b) = q₁ by omega]
    exact hpq₁
  have claim : ∀ j, j ≤ N - 4 → (∀ d, d ≤ j * (q₁ - b) → PZ C θ A seq Pre X N (b + d)) ∧
      pt seq (b + j * (q₁ - b)) = pt seq b + j * X.length := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun d hd => ?_, by simp⟩
      have : d = 0 := by simpa using hd
      subst this
      exact ⟨hbl, ub, hob, hblo, hbhi⟩
    | succ j ih =>
      intro hj
      obtain ⟨hPZj, hptj⟩ := ih (by omega)
      have hr := (R.run hC H hk0 hk hPZj) (j * (q₁ - b)) le_rfl
      have e1 : (j + 1) * (q₁ - b) = j * (q₁ - b) + (q₁ - b) := by ring
      have e2 : (j + 1) * X.length = j * X.length + X.length := by ring
      have hpt : pt seq (b + (j + 1) * (q₁ - b)) = pt seq b + (j + 1) * X.length := by
        rw [e1, ← Nat.add_assoc, hr.2, hptj, e2]
        ring
      have hj5 : (j + 5) * X.length ≤ N * X.length := Nat.mul_le_mul_right _ (by omega)
      have e5 : (j + 5) * X.length = j * X.length + 5 * X.length := by ring
      have hshift : OccAt C θ A (pt seq b + (j + 1) * X.length) ub := by
        apply hob.shift hA hblo (by omega) (by omega) (by omega)
        rw [e2, ← Nat.add_assoc, Nat.add_mod_right, Nat.add_mul_mod_self_right]
      have hPZn : PZ C θ A seq Pre X N (b + (j + 1) * (q₁ - b)) :=
        ⟨by rw [e1, ← Nat.add_assoc]; exact hr.1, ub, by rw [hpt]; exact hshift,
          by rw [hpt]; omega, by rw [hpt]; omega⟩
      refine ⟨fun d hd => ?_, hpt⟩
      rcases Nat.lt_or_ge (j * (q₁ - b)) d with hlt | hle
      · exact R.pz_between hC H (hPZj (j * (q₁ - b)) le_rfl) hPZn (by omega) (by omega)
      · exact hPZj d hle
  obtain ⟨hPZall, hptN⟩ := claim (N - 4) le_rfl
  have hrun := R.run hC H hk0 hk hPZall
  refine ⟨?_, ⟨hbl, ub, hob, hblo, hbhi⟩, fun d hd => ⟨hPZall d hd, hrun d hd⟩⟩
  have hrN := hrun ((N - 4) * (q₁ - b)) le_rfl
  have eN : N * X.length = (N - 4) * X.length + 4 * X.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hN]
  have hshift : OccAt C θ A (pt seq b + ((N - 4) * X.length + X.length)) ub := by
    apply hob.shift hA hblo (by omega) (by omega) (by omega)
    rw [← Nat.add_assoc, Nat.add_mod_right, Nat.add_mul_mod_self_right]
  obtain ⟨ut, hot, hlast⟩ := R.last
  by_contra hcon
  have heq : b + (N - 4) * (q₁ - b) + (q₁ - b) = seq.length - 1 := by omega
  have hp : pt seq (seq.length - 1) = pt seq b + ((N - 4) * X.length + X.length) := by
    rw [← heq, hrN.2, hptN, Nat.add_assoc]
  rw [hp] at hot hlast
  have := hot.unique hshift
  subst this
  omega

end Members

section Core

variable {C : RankCtx α} {θ : ℕ} {A : List α}

theorem OccAt.state (hC : C.Axioms) (H : C.WordHyp θ A) {c : ℕ} {u : List α}
    (h : OccAt C θ A c u) : ∃ P x k y S b, u = x ++ k ++ y ∧
      (TState.ofWord C θ A).Occ C c P x k y S b ∧ b ∈ C.Root ∧ FracPower b u ∧
      (C.τ + 1) * b.length ≤ u.length := by
  obtain ⟨P, S, hl, rfl⟩ := h
  obtain ⟨-, x, k, y, b, hu, ho⟩ := TState.ofWord_occ_of_long hC H hl
  obtain ⟨-, hb, hfb, hkb⟩ := occAux_data _ _ _ ho
  refine ⟨P, x, k, y, S, b, hu, ho, hb, by rw [hu]; exact hfb, ?_⟩
  rw [hu]
  simp only [List.length_append]
  omega

def SideShift (C : RankCtx α) (θ : ℕ) (A Pre X : List α) (N : ℕ) : Prop :=
  (∃ Post, A = Pre ++ (List.replicate N X).flatten ++ Post) →
  ∀ σ : List ℕ, σ.Nodup → (∀ c ∈ σ, c ∈ (TState.ofWord C θ A).labels) →
  ∀ (p a q : ℕ) (up ua uq : List α),
    succOf p (TState.ofWord C θ A).labels = some a →
    succOf a (TState.ofWord C θ A).labels = some q →
    succOf (p + X.length) (TState.ofWord C θ A).labels = some (a + X.length) →
    succOf (a + X.length) (TState.ofWord C θ A).labels = some (q + X.length) →
    OccAt C θ A p up → OccAt C θ A a ua → OccAt C θ A q uq →
    OccAt C θ A (p + X.length) up → OccAt C θ A (a + X.length) ua →
    OccAt C θ A (q + X.length) uq →
    Pre.length < p → q + X.length + uq.length < Pre.length + N * X.length →
    (p ∈ σ ↔ p + X.length ∈ σ) → (a ∈ σ ↔ a + X.length ∈ σ) → (q ∈ σ ↔ q + X.length ∈ σ) →
    ∀ (z z' : List α) (B B' : ℕ), (TState.ofWord C θ A).Side C σ a z B →
      (TState.ofWord C θ A).Side C σ (a + X.length) z' B' → z.length = z'.length

theorem core (hC : C.Axioms) (H : C.WordHyp θ A) {lam m : ℕ → ℕ}
    (hm : ∀ p, m p = 1 ∨ m p = 2) (h21 : lam 2 ≤ lam 1)
    (hlam : C.n + (6 * C.S + 4 * C.τ + 6) ≤ lam 2 + 2)
    (hgap : lam 2 + 2 * (C.S + C.τ + 1) ≤ lam 1)
    (hbbb : ∀ i p, 0 < p → ¬ ∀ j, j ≤ p → m (i + j) = m (i + j + p))
    {kind : Bool} {seq σ : List ℕ} (hc : (TState.ofWord C θ A).Cand C lam m kind seq σ)
    {b k K ℓ : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) (hlen : b + K + k + 1 < seq.length)
    (hrun : ∀ q, b ≤ q → q ≤ b + K → ∃ u, OccAt C θ A (pt seq q) u ∧
      OccAt C θ A (pt seq q + ℓ) u ∧ pt seq (q + k) = pt seq q + ℓ)
    (hside : ∀ q, b + 1 ≤ q → q + 1 ≤ b + K →
      (∀ j, q - 1 ≤ j → j ≤ q + 1 → (pt seq j ∈ σ ↔ pt seq j + ℓ ∈ σ)) →
      ∀ (z z' : List α) (B B' : ℕ), (TState.ofWord C θ A).Side C σ (pt seq q) z B →
        (TState.ofWord C θ A).Side C σ (pt seq q + ℓ) z' B' → z.length = z'.length) :
    K ≤ k + 1 := by
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hBd := TState.ofWord_bounded hC H
  have hcc := hc.common
  have hch : ∀ q, b ≤ q → q ≤ b + K → (pt seq q ∈ σ ↔ pt seq q + ℓ ∈ σ) := by
    intro q hq1 hq2
    obtain ⟨u, ho, ho', hpk⟩ := hrun q hq1 hq2
    obtain ⟨P1, x1, k1, y1, S1, b1, hu1, hoc1, hb1, hfb1, hl1⟩ := ho.state hC H
    obtain ⟨P2, x2, k2, y2, S2, b2, hu2, hoc2, hb2, hfb2, -⟩ := ho'.state hC H
    have hbl : b2.length = b1.length := hC.root_length_eq hb1 hb2 hfb1 hfb2 hl1
    exact hcc.lemma_7_4 hC H.S_pos H.S_le H.τ_le hs hnd hm h21 hlam (i := q) (j := q + k)
      (by omega) (by omega) (get_pt (by omega))
      (by rw [← hpk]; exact get_pt (by omega)) hoc1 hoc2
      (by rw [← hu1, ← hu2, hbl]) (fun h => absurd h (by omega))
  have hmeq : ∀ q, b + 1 ≤ q → q + 1 ≤ b + K → m q = m (q + k) := by
    intro q hq1 hq2
    obtain ⟨u, ho, ho', hpk⟩ := hrun q (by omega) (by omega)
    obtain ⟨P1, x1, k1, y1, S1, b1, hu1, hoc1, hb1, hfb1, hl1⟩ := ho.state hC H
    obtain ⟨P2, x2, k2, y2, S2, b2, hu2, hoc2, hb2, hfb2, -⟩ := ho'.state hC H
    have hbl : b2.length = b1.length := hC.root_length_eq hb1 hb2 hfb1 hfb2 hl1
    obtain ⟨z, B, hz, hz2⟩ := hc.c2 q (pt seq q) (by omega) (by omega) (get_pt (by omega))
    obtain ⟨z', B', hz', hz2'⟩ := hc.c2 (q + k) (pt seq q + ℓ) (by omega) (by omega)
      (by rw [← hpk]; exact get_pt (by omega))
    have hzz := hside q hq1 hq2 (fun j hj1 hj2 => hch j (by omega) (by omega)) z z' B B' hz hz'
    have hlab1 := ho.mem_labels hC H
    have hlab2 := ho'.mem_labels hC H
    obtain ⟨hB1, hI1⟩ := hcc.interval hC H.S_pos H.S_le H.τ_le hs hnd (p := q) (by omega)
      (get_pt (by omega)) (get_pt (show q + 1 < seq.length by omega)) hoc1
      (hBd _ hlab1 _ _ _ _ _ _ hoc1) hz
    obtain ⟨hB2, hI2⟩ := hcc.interval hC H.S_pos H.S_le H.τ_le hs hnd (p := q + k) (by omega)
      (by rw [← hpk]; exact get_pt (by omega)) (get_pt (show q + k + 1 < seq.length by omega))
      hoc2 (hBd _ hlab2 _ _ _ _ _ _ hoc2) hz'
    subst hB1 hB2
    have e1 : C.S * b1.length + (C.τ + 1) * b1.length = (C.S + C.τ + 1) * b1.length := by ring
    have e2 : C.S * b2.length + (C.τ + 1) * b2.length = (C.S + C.τ + 1) * b2.length := by ring
    rw [e1] at hI1
    rw [e2] at hI2
    exact label_eq_of_interval (μ := C.S + C.τ + 1) hm hgap
      (hC.root_primitive b1 hb1).length_pos (hC.root_primitive b2 hb2).length_pos
      hI1 hz2 hI2 hz2' (by rw [hzz, hbl])
  by_contra hK
  apply hbbb (b + 1) k (by omega)
  intro j hj
  exact hmeq (b + 1 + j) (by omega) (by omega)

end Core

section L710

variable {C : RankCtx α} {θ : ℕ} {A : List α} {seq : List ℕ} {Pre X : List α} {N : ℕ}

theorem Reg.succ_pt (hC : C.Axioms) (H : C.WordHyp θ A) (R : Reg C θ A seq Pre X N) {j : ℕ}
    (hj : j + 1 < seq.length) :
    succOf (pt seq j) (TState.ofWord C θ A).labels = some (pt seq (j + 1)) := by
  obtain ⟨d, hd⟩ := getElem?_of_infix R.sub
  have h1 := hd j (pt seq j) (get_pt (by omega))
  have h2 := hd (j + 1) (pt seq (j + 1)) (get_pt hj)
  rw [← Nat.add_assoc] at h2
  exact succOf_of_getElem? _ (d + j) (TState.ofWord_nodup hC H) h1 h2

theorem run_bound (hC : C.Axioms) (H : C.WordHyp θ A) {lam m : ℕ → ℕ}
    (hm : ∀ p, m p = 1 ∨ m p = 2) (h21 : lam 2 ≤ lam 1)
    (hlam : C.n + (6 * C.S + 4 * C.τ + 6) ≤ lam 2 + 2)
    (hgap : lam 2 + 2 * (C.S + C.τ + 1) ≤ lam 1)
    (hbbb : ∀ i p, 0 < p → ¬ ∀ j, j ≤ p → m (i + j) = m (i + j + p))
    {kind : Bool} {σ : List ℕ} (hc : (TState.ofWord C θ A).Cand C lam m kind seq σ)
    (R : Reg C θ A seq Pre X N) (hsh : SideShift C θ A Pre X N)
    {b k K : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) (hlen : b + K + k + 1 < seq.length)
    (hall : ∀ d, d ≤ K → PZ C θ A seq Pre X N (b + d) ∧
      pt seq (b + d + k) = pt seq (b + d) + X.length) :
    K ≤ k + 1 := by
  have hall' : ∀ q, b ≤ q → q ≤ b + K → PZ C θ A seq Pre X N q ∧
      pt seq (q + k) = pt seq q + X.length := by
    intro q h1 h2
    have := hall (q - b) (by omega)
    rwa [show b + (q - b) = q by omega] at this
  have hocc : ∀ q, b ≤ q → q ≤ b + K → ∃ u, OccAt C θ A (pt seq q) u ∧
      OccAt C θ A (pt seq q + X.length) u ∧ pt seq (q + k) = pt seq q + X.length ∧
      Pre.length < pt seq q ∧ pt seq q + X.length + u.length < Pre.length + N * X.length := by
    intro q h1 h2
    obtain ⟨⟨hq, u, ho, hlo, hhi⟩, hpk⟩ := hall' q h1 h2
    obtain ⟨-, -, -, -, ho'⟩ := R.fwd hC H hq ho hlo hhi
    exact ⟨u, ho, ho', hpk, hlo, hhi⟩
  apply core hC H hm h21 hlam hgap hbbb hc hk hb hlen
    (fun q h1 h2 => by
      obtain ⟨u, ho, ho', hpk, -⟩ := hocc q h1 h2
      exact ⟨u, ho, ho', hpk⟩)
  intro q hq1 hq2 hch z z' B B' hz hz'
  obtain ⟨up, hop, hop', hpkp, hlop, -⟩ := hocc (q - 1) (by omega) (by omega)
  obtain ⟨ua, hoa, hoa', hpka, -, -⟩ := hocc q (by omega) (by omega)
  obtain ⟨uq, hoq, hoq', hpkq, -, hhiq⟩ := hocc (q + 1) (by omega) (by omega)
  have eq1 : q - 1 + 1 = q := by omega
  have hs1 := R.succ_pt hC H (j := q - 1) (by omega)
  have hs2 := R.succ_pt hC H (j := q) (by omega)
  have hs3 := R.succ_pt hC H (j := q - 1 + k) (by omega)
  have hs4 := R.succ_pt hC H (j := q + k) (by omega)
  rw [eq1] at hs1
  rw [show q - 1 + k + 1 = q + k by omega, hpkp, hpka] at hs3
  rw [show q + k + 1 = q + 1 + k by omega, hpka, hpkq] at hs4
  have hσl : ∀ c ∈ σ, c ∈ (TState.ofWord C θ A).labels :=
    fun c hcσ => R.sub.subset (hc.common.sub c hcσ)
  exact hsh R.word σ hc.common.nodup hσl (pt seq (q - 1)) (pt seq q) (pt seq (q + 1)) up ua uq
    hs1 hs2 hs3 hs4 hop hoa hoq hop' hoa' hoq' hlop hhiq
    (hch (q - 1) le_rfl (by omega)) (hch q (by omega) (by omega))
    (hch (q + 1) (by omega) le_rfl) z z' B B' hz hz'

theorem lemma_7_10_member (hC : C.Axioms) (H : C.WordHyp θ A) {lam m : ℕ → ℕ}
    (hm : ∀ p, m p = 1 ∨ m p = 2) (h21 : lam 2 ≤ lam 1)
    (hlam : C.n + (6 * C.S + 4 * C.τ + 6) ≤ lam 2 + 2)
    (hgap : lam 2 + 2 * (C.S + C.τ + 1) ≤ lam 1)
    (hbbb : ∀ i p, 0 < p → ¬ ∀ j, j ≤ p → m (i + j) = m (i + j + p))
    {kind : Bool} {σ : List ℕ} (hc : (TState.ofWord C θ A).Cand C lam m kind seq σ)
    (R : Reg C θ A seq Pre X N) (hsh : SideShift C θ A Pre X N)
    {q₀ : ℕ} {u₀ : List α} (hq₀ : q₀ < seq.length) (ho₀ : OccAt C θ A (pt seq q₀) u₀)
    (h1 : Pre.length < pt seq q₀) (h2 : pt seq q₀ + u₀.length < Pre.length + N * X.length) :
    N ≤ 7 ∧ (¬ PZ C θ A seq Pre X N 0 → N ≤ 6) := by
  by_cases hN : N ≤ 4
  · exact ⟨by omega, fun _ => by omega⟩
  obtain ⟨b, k, hk, hlen, hPZb, hall⟩ := R.member_run hC H (by omega) hq₀ ho₀ h1 h2
  have hall2 : ∀ d, d ≤ (N - 4) * k → PZ C θ A seq Pre X N (b + d) ∧
      pt seq (b + d + k) = pt seq (b + d) + X.length :=
    fun d hd => ⟨(hall d hd).1, (hall d hd).2.2⟩
  rcases Nat.eq_zero_or_pos b with hb0 | hb1
  ·
    subst hb0
    have hK1 : 1 ≤ (N - 4) * k := Nat.mul_pos (by omega) hk
    have hbd := run_bound hC H hm h21 hlam hgap hbbb hc R hsh (b := 1) (K := (N - 4) * k - 1)
      hk le_rfl (by omega) (fun d hd => by
        have := hall2 (d + 1) (by omega)
        rwa [show 0 + (d + 1) = 1 + d by omega] at this)
    refine ⟨?_, fun h => absurd hPZb h⟩
    by_contra h8
    have : 4 * k ≤ (N - 4) * k := Nat.mul_le_mul_right _ (by omega)
    omega
  · have hbd := run_bound hC H hm h21 hlam hgap hbbb hc R hsh hk hb1 hlen hall2
    have h6 : N ≤ 6 := by
      by_contra h7
      have : 3 * k ≤ (N - 4) * k := Nat.mul_le_mul_right _ (by omega)
      omega
    exact ⟨by omega, fun _ => h6⟩

theorem win_add (W : List α) (i l l' : ℕ) : win W i (l + l') = win W i l ++ win W (i + l) l' := by
  unfold win
  rw [List.take_add, List.drop_drop]

theorem win_of_eq {W P w S : List α} (h : W = P ++ w ++ S) : win W P.length w.length = w := by
  subst h
  simp [win, List.append_assoc]

theorem win_sub (W : List α) {i l j m : ℕ} (hij : i ≤ j) (hjl : j + m ≤ i + l)
    (hl : i + l ≤ W.length) : win W j m <:+: win W i l := by
  have hl1 : (win W j m).length = m := win_length (by omega)
  apply infix_of_getElem (o := j - i) (by rw [hl1, win_length hl]; omega)
  intro t ht
  rw [hl1] at ht
  rw [win_get ht, win_get (by omega)]
  congr 1
  omega

theorem OccAt.win {C : RankCtx α} {θ : ℕ} {A : List α} {c : ℕ} {u : List α}
    (h : OccAt C θ A c u) : win A c u.length = u := by
  obtain ⟨P, S, hl, rfl⟩ := h
  exact win_of_eq hl.1

theorem not_hasGap_nil {C : RankCtx α} (hC : C.Axioms) (hτ : 1 ≤ C.τ) : ¬ HasGap C [] := by
  rintro ⟨a, ha, b, hb, c, hc, M₁, M₂, h⟩
  have h1 := h.length_le
  simp only [List.length_append, length_flatten_replicate, List.length_nil] at h1
  have := (hC.root_primitive a ha).length_pos
  have : 1 * a.length ≤ C.τ * a.length := Nat.mul_le_mul_right _ hτ
  omega

def R78 (C : RankCtx α) (X : List α) : Prop :=
  ∃ (a₀ a₁ X₁ : List α) (kr mm : ℕ), a₀ ++ a₁ ∈ C.Root ∧ a₁ ≠ [] ∧ C.τ ≤ mm ∧
    X.rotate kr = (List.replicate mm (a₀ ++ a₁)).flatten ++ a₀ ++ X₁ ∧
    (X₁ = [] ∨ MaxIn (FracPower (a₀ ++ a₁)) X₁ ((List.replicate mm (a₀ ++ a₁)).flatten ++ a₀) X₁)

def NoIso (C : RankCtx α) (θ : ℕ) (A : List α) (seq : List ℕ) : Prop :=
  ∀ q, q + 1 < seq.length → ∀ u, OccAt C θ A (pt seq q) u →
    ¬ C.StrongIsoIn (win A (pt seq q + u.length) (pt seq (q + 1) - (pt seq q + u.length)))

theorem lemma_7_10_no_member_word (hC : C.Axioms) (H : C.WordHyp θ A)
    (R : Reg C θ A seq Pre X N) (hτ4 : 4 ≤ C.τ) (h78 : R78 C X) (hiso : NoIso C θ A seq)
    (hno : ∀ q, q < seq.length → ∀ u, OccAt C θ A (pt seq q) u → Pre.length < pt seq q →
      Pre.length + N * X.length ≤ pt seq q + u.length) : N ≤ 6 := by
  obtain ⟨Post, hA⟩ := R.word
  obtain ⟨a₀, a₁, X₁, kr, mm, ha, ha₁, hmm, hrot, hmax⟩ := h78
  have hs := R.sorted hC H
  have hWl : (List.replicate N X).flatten.length = N * X.length := length_flatten_replicate N X
  have hXN : win A Pre.length (N * X.length) = (List.replicate N X).flatten := by
    have := win_of_eq hA
    rwa [hWl] at this
  have hAl : Pre.length + N * X.length ≤ A.length := by
    rw [hA]
    simp only [List.length_append]
    omega
  have hsubW : ∀ s e, s ≤ Pre.length → Pre.length + N * X.length ≤ e → e ≤ A.length →
      (List.replicate N X).flatten <:+: win A s (e - s) := by
    intro s e h1 h2 h3
    rw [← hXN]
    exact win_sub A h1 (by omega) (by omega)
  have hfr : ∀ (B : List α), FracPower B [] := fun B => ⟨0, List.nil_infix⟩
  by_cases h0 : Pre.length < pt seq 0
  · obtain ⟨u0, ho0⟩ := R.occ hC H R.pos
    obtain ⟨B, hB, hfB, -⟩ := ho0.root
    have hle := hno 0 R.pos u0 ho0 h0
    have hend := ho0.end_le
    have hsub := hsubW Pre.length (pt seq 0 + u0.length) le_rfl hle hend
    rw [show pt seq 0 + u0.length - Pre.length = (pt seq 0 - Pre.length) + u0.length by omega,
      win_add, show Pre.length + (pt seq 0 - Pre.length) = pt seq 0 by omega, ho0.win] at hsub
    have := lemma_7_10_free (u := []) (M := win A Pre.length (pt seq 0 - Pre.length)) hC hτ4
      R.prim R.notRoot ha ha₁ hmm hrot hmax hB (hfr B) hB hfB (by simpa using hsub)
      (R.free h0)
    omega
  · classical
    let i := Nat.findGreatest (fun j => pt seq j ≤ Pre.length) (seq.length - 1)
    have hi : pt seq i ≤ Pre.length :=
      Nat.findGreatest_spec (P := fun j => pt seq j ≤ Pre.length) (Nat.zero_le _) (by omega)
    have hile : i ≤ seq.length - 1 := Nat.findGreatest_le _
    obtain ⟨ui, hoi⟩ := R.occ hC H (show i < seq.length by have := R.pos; omega)
    obtain ⟨Bi, hBi, hfBi, -⟩ := hoi.root
    by_cases hlast : i + 1 < seq.length
    · have hnext : Pre.length < pt seq (i + 1) := by
        by_contra hc
        have := Nat.findGreatest_is_greatest (P := fun j => pt seq j ≤ Pre.length)
          (n := seq.length - 1) (k := i + 1) (by omega) (by omega)
        exact this (by omega)
      obtain ⟨uz, hoz⟩ := R.occ hC H hlast
      obtain ⟨Bz, hBz, hfBz, -⟩ := hoz.root
      have hle := hno (i + 1) hlast uz hoz hnext
      have hend := hoz.end_le
      have hii := pt_lt hs (show i < i + 1 by omega) hlast
      have hsub := hsubW (pt seq i) (pt seq (i + 1) + uz.length) hi hle hend
      set l' := min ui.length (pt seq (i + 1) - pt seq i) with hl'
      have hl'1 : l' ≤ ui.length := Nat.min_le_left _ _
      have hl'2 : l' ≤ pt seq (i + 1) - pt seq i := Nat.min_le_right _ _
      rw [show pt seq (i + 1) + uz.length - pt seq i =
          (l' + (pt seq (i + 1) - (pt seq i + l'))) + uz.length by omega,
        win_add, win_add, show pt seq i + (l' + (pt seq (i + 1) - (pt seq i + l'))) =
          pt seq (i + 1) by omega, hoz.win] at hsub
      have hfu : FracPower Bi (win A (pt seq i) l') := by
        apply S71.fracPower_infix hfBi
        rw [← hoi.win]
        exact win_sub A le_rfl (by omega) hoi.end_le
      apply lemma_7_10_no_member hC hτ4 R.prim R.notRoot ha ha₁ hmm hrot hmax hBi hfu hBz hfBz
        hsub
      by_cases hgap : ui.length ≤ pt seq (i + 1) - pt seq i
      · have e : l' = ui.length := by omega
        rw [e]
        exact hiso i hlast ui hoi
      · rw [show pt seq (i + 1) - (pt seq i + l') = 0 by omega]
        unfold win
        rw [List.take_zero]
        exact not_hasGap_nil hC (by omega)
    · have hit : i = seq.length - 1 := by omega
      obtain ⟨ut, hot, hlt⟩ := R.last
      rw [← hit] at hot hlt
      have := hot.unique hoi
      subst this
      have hsub := hsubW (pt seq i) (pt seq i + ut.length) hi hlt hot.end_le
      rw [Nat.add_sub_cancel_left, hot.win] at hsub
      exact lemma_7_10_no_member (M := []) (z := []) hC hτ4 R.prim R.notRoot ha ha₁ hmm hrot hmax
        hBi hfBi hBi (hfr Bi) (by simpa using hsub) (not_hasGap_nil hC (by omega))

theorem lemma_7_10 (hC : C.Axioms) (H : C.WordHyp θ A) {lam m : ℕ → ℕ}
    (hm : ∀ p, m p = 1 ∨ m p = 2) (h21 : lam 2 ≤ lam 1)
    (hlam : C.n + (6 * C.S + 4 * C.τ + 6) ≤ lam 2 + 2)
    (hgap : lam 2 + 2 * (C.S + C.τ + 1) ≤ lam 1)
    (hbbb : ∀ i p, 0 < p → ¬ ∀ j, j ≤ p → m (i + j) = m (i + j + p))
    {kind : Bool} {σ : List ℕ} (hc : (TState.ofWord C θ A).Cand C lam m kind seq σ)
    (R : Reg C θ A seq Pre X N) (hsh : SideShift C θ A Pre X N) (hτ4 : 4 ≤ C.τ)
    (h78 : R78 C X) (hiso : NoIso C θ A seq) :
    N ≤ 7 ∧ (¬ PZ C θ A seq Pre X N 0 → N ≤ 6) := by
  by_cases hmem : ∃ q, q < seq.length ∧ ∃ u, OccAt C θ A (pt seq q) u ∧ Pre.length < pt seq q ∧
      pt seq q + u.length < Pre.length + N * X.length
  · obtain ⟨q, hq, u, ho, h1, h2⟩ := hmem
    exact lemma_7_10_member hC H hm h21 hlam hgap hbbb hc R hsh hq ho h1 h2
  · have hno : ∀ q, q < seq.length → ∀ u, OccAt C θ A (pt seq q) u → Pre.length < pt seq q →
        Pre.length + N * X.length ≤ pt seq q + u.length := by
      intro q hq u ho h1
      by_contra h2
      exact hmem ⟨q, hq, u, ho, h1, by omega⟩
    have := lemma_7_10_no_member_word hC H R hτ4 h78 hiso hno
    exact ⟨by omega, fun _ => this⟩

theorem lemma_7_10_after (hC : C.Axioms) (H : C.WordHyp θ A) {lam m : ℕ → ℕ}
    (hm : ∀ p, m p = 1 ∨ m p = 2) (h21 : lam 2 ≤ lam 1)
    (hlam : C.n + (6 * C.S + 4 * C.τ + 6) ≤ lam 2 + 2)
    (hgap : lam 2 + 2 * (C.S + C.τ + 1) ≤ lam 1)
    (hbbb : ∀ i p, 0 < p → ¬ ∀ j, j ≤ p → m (i + j) = m (i + j + p))
    {kind : Bool} {σ : List ℕ} (hc : (TState.ofWord C θ A).Cand C lam m kind seq σ)
    (R : Reg C θ A seq Pre X N) (hsh : SideShift C θ A Pre X N) (hτ4 : 4 ≤ C.τ)
    (h78 : R78 C X) (hiso : NoIso C θ A seq) (h0 : pt seq 0 ≤ Pre.length) : N ≤ 6 :=
  (lemma_7_10 hC H hm h21 hlam hgap hbbb hc R hsh hτ4 h78 hiso).2
    (fun h => by obtain ⟨-, -, -, h1, -⟩ := h; omega)

end L710

section C712

variable {C : RankCtx α}

theorem strongIso_mono {w Q : List α} (h : C.StrongIsoIn w) (hw : w <:+: Q) :
    C.StrongIsoIn Q := by
  obtain ⟨a, ha, b, hb, d, hd, M₁, M₂, h⟩ := h
  exact ⟨a, ha, b, hb, d, hd, M₁, M₂, h.trans hw⟩

theorem strongIso_of_frac (hC : C.Axioms) {c w : List α} (hc : c ∈ C.Root) (hw : FracPower c w)
    (hl : 3 * (C.τ * c.length) ≤ w.length) : C.StrongIsoIn w := by
  have e : 3 * (C.τ * c.length) = (C.τ + C.τ + C.τ) * c.length := by ring
  obtain ⟨c', hc', hp⟩ := hC.pow_prefix_of_frac hc hw (N := C.τ + C.τ + C.τ) (by omega)
  refine ⟨c', hc', c', hc', c', hc', [], [], ?_⟩
  have e2 : (List.replicate C.τ c').flatten ++ [] ++ (List.replicate C.τ c').flatten ++ [] ++
      (List.replicate C.τ c').flatten = (List.replicate (C.τ + C.τ + C.τ) c').flatten := by
    rw [flatten_replicate_add, flatten_replicate_add]
    simp
  rw [e2]
  exact hp.isInfix

end C712

end S71c

end BurnsideOdd
