import BurnsideOdd.Cert

namespace BurnsideOdd

variable {α ι : Type*}

theorem nodup_getElem?_inj {a : ι} :
    ∀ (l : List ι) (p q : ℕ), l.Nodup → l[p]? = some a → l[q]? = some a → p = q := by
  intro l
  induction l with
  | nil =>
    intro p q _ h
    simp at h
  | cons c l ih =>
    intro p q hnd hp hq
    obtain ⟨hc, hl⟩ := List.nodup_cons.mp hnd
    cases p with
    | zero =>
      cases q with
      | zero => rfl
      | succ q =>
        exfalso
        have hca : c = a := by simpa using hp
        have h1 : l[q]? = some a := by simpa using hq
        exact hc (by rw [hca]; exact List.mem_of_getElem? h1)
    | succ p =>
      cases q with
      | zero =>
        exfalso
        have hca : c = a := by simpa using hq
        have h1 : l[p]? = some a := by simpa using hp
        exact hc (by rw [hca]; exact List.mem_of_getElem? h1)
      | succ q =>
        have h1 : l[p]? = some a := by simpa using hp
        have h2 : l[q]? = some a := by simpa using hq
        rw [ih p q hl h1 h2]

theorem succOf_eq_getElem? [DecidableEq ι] {a : ι} :
    ∀ (l : List ι) (q : ℕ), l.Nodup → l[q]? = some a → succOf a l = l[q + 1]? := by
  intro l
  induction l with
  | nil =>
    intro q _ h
    simp at h
  | cons c l ih =>
    intro q hnd h
    obtain ⟨hc, hl⟩ := List.nodup_cons.mp hnd
    cases q with
    | zero =>
      have hca : c = a := by simpa using h
      cases l with
      | nil => simp [succOf, hca]
      | cons d l => simp [succOf, hca]
    | succ q =>
      have h1 : l[q]? = some a := by simpa using h
      have hca : c ≠ a := by
        intro e
        apply hc
        rw [e]
        exact List.mem_of_getElem? h1
      simp only [succOf, hca, ↓reduceIte]
      simpa using ih q hl h1

theorem lt_length_of_getElem? {l : List ι} {p : ℕ} {a : ι} (h : l[p]? = some a) :
    p < l.length := by
  by_contra hcon
  have hnone : l[p]? = none := List.getElem?_eq_none (by omega)
  rw [hnone] at h
  exact absurd h (by simp)

theorem getLast?_of_getElem? {l : List ι} {p : ℕ} {a : ι} (h : l[p]? = some a)
    (hp : p + 1 = l.length) : l.getLast? = some a := by
  rw [List.getLast?_eq_getElem?, show l.length - 1 = p by omega]
  exact h

theorem arith_7_4 {lamI lamJ lam2 n G H Ui Uj bi bj : ℕ} (hbi : 0 < bi) (hbj : 0 < bj)
    (hI : lamI * bi < 2 * Ui + 2 * (G * bi))
    (hJ : lamJ * bj + 2 * Uj + 4 * bj < 2 * (n * bj) + 2 * (H * bj))
    (heq : Ui * bj = Uj * bi) (h2I : lam2 ≤ lamI) (h2J : lam2 ≤ lamJ)
    (hlam : n + G + H ≤ lam2 + 2) : False := by
  have a1 := mul_lt_mul_of_pos_right hI hbj
  have a2 := mul_lt_mul_of_pos_right hJ hbi
  have a3 := Nat.mul_le_mul_right (bi * bj) h2I
  have a4 := Nat.mul_le_mul_right (bi * bj) h2J
  have a5 := Nat.mul_le_mul_right (bi * bj) hlam
  have e1 : lamI * bi * bj = lamI * (bi * bj) := by ring
  have e2 : (2 * Ui + 2 * (G * bi)) * bj = 2 * (Ui * bj) + 2 * (G * (bi * bj)) := by ring
  have e3 : (lamJ * bj + 2 * Uj + 4 * bj) * bi =
      lamJ * (bi * bj) + 2 * (Ui * bj) + 4 * (bi * bj) := by
    rw [heq]
    ring
  have e4 : (2 * (n * bj) + 2 * (H * bj)) * bi =
      2 * (n * (bi * bj)) + 2 * (H * (bi * bj)) := by ring
  have e5 : (n + G + H) * (bi * bj) = n * (bi * bj) + G * (bi * bj) + H * (bi * bj) := by ring
  have e6 : (lam2 + 2) * (bi * bj) = lam2 * (bi * bj) + 2 * (bi * bj) := by ring
  rw [e1, e2] at a1
  rw [e3, e4] at a2
  rw [e5, e6] at a5
  omega

theorem TState.side_u_bound [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    (s : TState ι α) (hs : s.InvG C) {a : ι} {ρ : List ι} (hρ : ρ.Nodup) (ha : a ∉ ρ)
    {P x k y S b : List α} (ho : s.Occ C a P x k y S b) {z : List α} {B : ℕ}
    (h : s.Side C ρ a z B) :
    B = b.length ∧
      z.length < (x ++ k ++ y).length + 2 * (C.S * b.length + (C.τ + 1) * b.length) ∧
      ((∀ ℓ ∈ ρ, succOf a s.labels ≠ some ℓ) →
        z.length < (x ++ k ++ y).length + (C.S * b.length + (C.τ + 1) * b.length)) := by
  rw [TState.side_of_not_mem ha] at h
  obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, ho₁, rfl, rfl⟩ := h
  obtain ⟨P', x', y', S', b', ho', hb', ⟨-, hx2⟩, ⟨-, hy2⟩, -, hy⟩ :=
    TState.occ_run hC hS1 hSle hτS hρ ha s hs ho
  obtain ⟨-, hx, hk, hyy, -, hbl⟩ := TState.occ_unique hC ho' ho₁
  refine ⟨by rw [hbl, hb'], ?_, ?_⟩
  · rw [← hx, ← hk, ← hyy]
    simp only [List.length_append]
    omega
  · intro hsucc
    have hyl := hy hsucc
    rw [← hx, ← hk, ← hyy]
    simp only [List.length_append]
    omega

theorem TState.side_v_bound [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    (s : TState ι α) (hs : s.InvG C) {a : ι} {ρ : List ι} (hρ : ρ.Nodup) (ha : a ∈ ρ)
    {P x k y S b : List α} (ho : s.Occ C a P x k y S b) {z : List α} {B : ℕ}
    (h : s.Side C ρ a z B) :
    B = b.length ∧
      z.length + (x ++ k ++ y).length + 2 * b.length <
        C.n * b.length + (4 * C.S + 2 * C.τ + 4) * b.length ∧
      ((∀ ℓ ∈ ρ, succOf a s.labels ≠ some ℓ) →
        z.length + (x ++ k ++ y).length + 2 * b.length <
          C.n * b.length + (3 * C.S + C.τ + 3) * b.length) := by
  have e1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  have e4 : (4 * C.S + 2 * C.τ + 4) * b.length =
      4 * (C.S * b.length) + 2 * (C.τ * b.length) + 4 * b.length := by ring
  have e5 : (3 * C.S + C.τ + 3) * b.length =
      3 * (C.S * b.length) + C.τ * b.length + 3 * b.length := by ring
  rw [TState.side_of_mem ha] at h
  obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, P', S', ho₁, hhat, rfl⟩ := h
  obtain ⟨Pr, xr, yr, Sr, br, hor, hbr', ⟨hx1, -⟩, ⟨hy1, -⟩, -, hy⟩ :=
    TState.occ_run hC hS1 hSle hτS (hρ.erase a) (not_mem_erase_self hρ a) s hs ho
  obtain ⟨-, hx, hk, hyy, -, hbl⟩ := TState.occ_unique hC hor ho₁
  have hs₁ := TState.invG_run hC hS1 hSle hτS (ρ.erase a) s hs
  obtain ⟨hM₁, hb₁, hfb₁, hkb₁⟩ := occAux_data _ _ _ ho₁
  have hbud := TState.occ_budget hC hs₁ ho₁
  have hA₁ : P₁ ++ (x₁ ++ k₁ ++ y₁) ++ S₁ ∈ C.Can := by
    rw [← TState.occ_word ho₁]
    exact hs₁.1
  have hu₁ : (x₁ ++ k₁ ++ y₁).length = x₁.length + k₁.length + y₁.length := by
    simp only [List.length_append]
  have e1₁ : (C.τ + 1) * b₁.length = C.τ * b₁.length + b₁.length := by ring
  obtain ⟨-, hup⟩ := hC.hatOcc_length hA₁ hM₁ hb₁ hfb₁ (by omega) (budget_le (by omega) hbud) hhat
  have hb₁l : b₁.length = b.length := by rw [hbl, hbr']
  rw [hb₁l, ← hx, ← hk, ← hyy] at hup
  simp only [List.length_append] at hup
  refine ⟨hb₁l, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · intro hsucc
    have hyl := hy (fun ℓ hℓ => hsucc ℓ (List.mem_of_mem_erase hℓ))
    simp only [List.length_append]
    omega

theorem TState.CertCommon.last_succ [DecidableEq ι] {C : RankCtx α} {s : TState ι α}
    (hnd : s.labels.Nodup) {lam m : ℕ → ℕ} {seq σ : List ι} (h : s.CertCommon C lam m seq σ)
    {i : ℕ} {a : ι} (ha : seq[i]? = some a) (hi : i + 1 = seq.length) :
    ∀ ℓ ∈ σ, succOf a s.labels ≠ some ℓ := by
  obtain ⟨d, hd⟩ := getElem?_of_infix h.consecutive
  intro ℓ hℓ hsucc
  rw [succOf_eq_getElem? s.labels (d + i) hnd (hd i a ha)] at hsucc
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp (h.sub ℓ hℓ)
  have hlt := lt_length_of_getElem? hp
  have h1 := nodup_getElem?_inj s.labels (d + p) (d + i + 1) hnd (hd p ℓ hp) hsucc
  omega

theorem TState.CertCommon.lemma_7_4_aux [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    {lam m : ℕ → ℕ} {seq σ : List ι} (h : s.CertCommon C lam m seq σ)
    (hm : ∀ p, m p = 1 ∨ m p = 2) (h21 : lam 2 ≤ lam 1)
    (hlam : C.n + (6 * C.S + 4 * C.τ + 6) ≤ lam 2 + 2) {i j : ℕ} {ai aj : ι} (hi1 : 1 ≤ i)
    (hj1 : 1 ≤ j) (hai : seq[i]? = some ai) (haj : seq[j]? = some aj)
    {Pi xi ki yi Si bi Pj xj kj yj Sj bj : List α}
    (hoi : s.Occ C ai Pi xi ki yi Si bi) (hoj : s.Occ C aj Pj xj kj yj Sj bj)
    (heq : (xi ++ ki ++ yi).length * bj.length = (xj ++ kj ++ yj).length * bi.length)
    (hprov : i + 1 = seq.length ∨ j + 1 = seq.length → ∀ a, seq.getLast? = some a →
      ∃ z B, s.Side C σ a z B ∧
        lam (m (seq.length - 1)) * B < 2 * z.length + 2 * (C.S * B + (C.τ + 1) * B))
    (hiσ : ai ∉ σ) (hjσ : aj ∈ σ) : False := by
  have hlamp : ∀ p, lam 2 ≤ lam (m p) := by
    intro p
    rcases hm p with h1 | h1
    · rw [h1]
      exact h21
    · rw [h1]
  obtain ⟨d, hd⟩ := getElem?_of_infix h.consecutive
  have hbi := (hC.root_primitive bi (occAux_root _ _ _ hoi)).length_pos
  have hbj := (hC.root_primitive bj (occAux_root _ _ _ hoj)).length_pos
  have eI : (2 * C.S + 2 * C.τ + 2) * bi.length =
      2 * (C.S * bi.length + (C.τ + 1) * bi.length) := by ring
  have eJ : (4 * C.S + 2 * C.τ + 4) * bj.length =
      4 * (C.S * bj.length) + 2 * (C.τ * bj.length) + 4 * bj.length := by ring
  have eJ' : (3 * C.S + C.τ + 3) * bj.length =
      3 * (C.S * bj.length) + C.τ * bj.length + 3 * bj.length := by ring
  have eJ1 : (C.τ + 1) * bj.length = C.τ * bj.length + bj.length := by ring
  have hI : lam (m i) * bi.length <
      2 * (xi ++ ki ++ yi).length + 2 * ((2 * C.S + 2 * C.τ + 2) * bi.length) := by
    cases hnext : seq[i + 1]? with
    | some a' =>
      have hne : ai ≠ a' := by
        intro e
        have hd' := hd (i + 1) a' hnext
        rw [← e] at hd'
        have h1 := nodup_getElem?_inj s.labels (d + i) (d + (i + 1)) hnd (hd i ai hai) hd'
        omega
      obtain ⟨z, B, hside, hgt⟩ := h.c4 (i + 1) a' ai (by omega) hnext (by simpa using hai)
      rw [show i + 1 - 1 = i by omega] at hgt
      have hnot : ai ∉ toggle a' σ := fun hmem => hiσ ((mem_toggle_of_ne hne).mp hmem)
      obtain ⟨hB, hz, -⟩ :=
        TState.side_u_bound hC hS1 hSle hτS s hs (toggle_nodup h.nodup) hnot hoi hside
      rw [hB] at hgt
      omega
    | none =>
      have hlt := lt_length_of_getElem? hai
      have hlen : i + 1 = seq.length := by
        have h1 : seq.length ≤ i + 1 := by
          by_contra hcon
          have h2 : i + 1 < seq.length := by omega
          rw [List.getElem?_eq_getElem h2] at hnext
          exact absurd hnext (by simp)
        omega
      obtain ⟨z, B, hside, hgt⟩ := hprov (Or.inl hlen) ai (getLast?_of_getElem? hai hlen)
      rw [show seq.length - 1 = i by omega] at hgt
      obtain ⟨hB, -, hz⟩ := TState.side_u_bound hC hS1 hSle hτS s hs h.nodup hiσ hoi hside
      have hz' := hz (h.last_succ hnd hai hlen)
      rw [hB] at hgt
      omega
  have hJ : lam (m j) * bj.length + 2 * (xj ++ kj ++ yj).length + 4 * bj.length <
      2 * (C.n * bj.length) + 2 * ((4 * C.S + 2 * C.τ + 4) * bj.length) := by
    cases hnext : seq[j + 1]? with
    | some a' =>
      have hne : aj ≠ a' := by
        intro e
        have hd' := hd (j + 1) a' hnext
        rw [← e] at hd'
        have h1 := nodup_getElem?_inj s.labels (d + j) (d + (j + 1)) hnd (hd j aj haj) hd'
        omega
      obtain ⟨z, B, hside, hgt⟩ := h.c4 (j + 1) a' aj (by omega) hnext (by simpa using haj)
      rw [show j + 1 - 1 = j by omega] at hgt
      have hmem : aj ∈ toggle a' σ := (mem_toggle_of_ne hne).mpr hjσ
      obtain ⟨hB, hz, -⟩ :=
        TState.side_v_bound hC hS1 hSle hτS s hs (toggle_nodup h.nodup) hmem hoj hside
      rw [hB] at hgt
      omega
    | none =>
      have hlt := lt_length_of_getElem? haj
      have hlen : j + 1 = seq.length := by
        have h1 : seq.length ≤ j + 1 := by
          by_contra hcon
          have h2 : j + 1 < seq.length := by omega
          rw [List.getElem?_eq_getElem h2] at hnext
          exact absurd hnext (by simp)
        omega
      obtain ⟨z, B, hside, hgt⟩ := hprov (Or.inr hlen) aj (getLast?_of_getElem? haj hlen)
      rw [show seq.length - 1 = j by omega] at hgt
      obtain ⟨hB, -, hz⟩ := TState.side_v_bound hC hS1 hSle hτS s hs h.nodup hjσ hoj hside
      have hz' := hz (h.last_succ hnd haj hlen)
      rw [hB] at hgt
      omega
  exact arith_7_4 hbi hbj hI hJ heq (hlamp i) (hlamp j) (by omega)

theorem TState.CertCommon.lemma_7_4 [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    {lam m : ℕ → ℕ} {seq σ : List ι} (h : s.CertCommon C lam m seq σ)
    (hm : ∀ p, m p = 1 ∨ m p = 2) (h21 : lam 2 ≤ lam 1)
    (hlam : C.n + (6 * C.S + 4 * C.τ + 6) ≤ lam 2 + 2) {i j : ℕ} {ai aj : ι} (hi1 : 1 ≤ i)
    (hj1 : 1 ≤ j) (hai : seq[i]? = some ai) (haj : seq[j]? = some aj)
    {Pi xi ki yi Si bi Pj xj kj yj Sj bj : List α}
    (hoi : s.Occ C ai Pi xi ki yi Si bi) (hoj : s.Occ C aj Pj xj kj yj Sj bj)
    (heq : (xi ++ ki ++ yi).length * bj.length = (xj ++ kj ++ yj).length * bi.length)
    (hprov : i + 1 = seq.length ∨ j + 1 = seq.length → ∀ a, seq.getLast? = some a →
      ∃ z B, s.Side C σ a z B ∧
        lam (m (seq.length - 1)) * B < 2 * z.length + 2 * (C.S * B + (C.τ + 1) * B)) :
    ai ∈ σ ↔ aj ∈ σ := by
  constructor
  · intro hiσ
    by_contra hjσ
    exact h.lemma_7_4_aux hC hS1 hSle hτS hs hnd hm h21 hlam hj1 hi1 haj hai hoj hoi heq.symm
      (fun hh => hprov hh.symm) hjσ hiσ
  · intro hjσ
    by_contra hiσ
    exact h.lemma_7_4_aux hC hS1 hSle hτS hs hnd hm h21 hlam hi1 hj1 hai haj hoi hoj heq hprov hiσ hjσ

end BurnsideOdd
