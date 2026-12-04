import BurnsideOdd.Frame

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace BurnsideOdd

namespace LemF12

theorem arith {nB τB B U L1 L2 Lr1 Lr2 Lr3 : ℕ} {A Z V : Bool → Bool → Bool → ℕ}
    {sw s0 s1 s2 s3 : Bool} (hB : 0 < B)
    (hn : 36 * τB + 17 * B ≤ nB)
    (hL1 : L1 + 22 * τB + 10 * B = 2 * nB)
    (hL2 : L2 = nB + 10 * τB + 4 * B)
    (hlab : (Lr1 = L1 ∧ Lr2 = L2) ∨ (Lr1 = L2 ∧ Lr2 = L1))
    (hlab3 : Lr3 = L1 ∨ Lr3 = L2)
    (hU : 2 * U ≤ nB + 6 * τB + 2 * B)
    (bA : A false false false = U) (bZ : Z false false false = U) (bV : V false false false = U)
    (gZ : ∀ z, Z true false z < Z false false z + (2 * τB + B))
    (eA : ∀ y z, A true y z < A false y z + (τB + B))
    (sAl : ∀ z, 2 * A true false z < 2 * A false false z + (2 * τB + B))
    (sAl' : ∀ z, 2 * A false true z < 2 * A true true z + (2 * τB + B))
    (sAr : ∀ x, 2 * A x false true < 2 * A x false false + (2 * τB + B))
    (sAr' : ∀ x, 2 * A x true false < 2 * A x true true + (2 * τB + B))
    (sVl : ∀ z, 2 * V true false z < 2 * V false false z + (2 * τB + B))
    (sVr : ∀ x, 2 * V x false true < 2 * V x false false + (2 * τB + B))
    (sZr : ∀ x, 2 * Z x false true < 2 * Z x false false + (2 * τB + B))
    (sZr' : ∀ x, 2 * Z x true false < 2 * Z x true true + (2 * τB + B))
    (cA : ∀ x z, nB < A x false z + A x true z + 2 * τB)
    (cZ : ∀ x z, nB < Z x false z + Z x true z + 2 * τB)
    (cBroader : 2 * Z sw s0 s1 ≤ Lr1) (c21 : 2 * A s0 s1 s2 ≤ Lr2)
    (c40 : Lr1 < 2 * Z sw s0 (!s1)) (c41 : Lr2 < 2 * A s0 s1 (!s2))
    (c42 : Lr3 < 2 * V s1 s2 (!s3)) :
    s0 = true ∧ s1 = true ∧ s2 = true ∧ 8 * τB + 4 * B < U ∧
      Z sw true true ≠ A false true true ∧ Z sw true true ≠ A true true true := by
  have hL12 : L2 ≤ L1 := by omega
  have hr1 : L2 ≤ Lr1 := by omega
  have hr2 : L2 ≤ Lr2 := by omega
  have hr3 : L2 ≤ Lr3 := by omega
  have hAun : ∀ x z, 2 * A x false z < 2 * U + 2 * (2 * τB + B) := by
    intro x z
    cases x <;> cases z
    · omega
    · have := sAr false; omega
    · have := sAl false; omega
    · have := sAr true; have := sAl false; omega
  have hVun : ∀ x z, 2 * V x false z < 2 * U + 2 * (2 * τB + B) := by
    intro x z
    cases x <;> cases z
    · omega
    · have := sVr false; omega
    · have := sVl false; omega
    · have := sVr true; have := sVl false; omega
  have hZun : ∀ x, 2 * Z x false false < 2 * U + 2 * (2 * τB + B) := by
    intro x
    cases x
    · omega
    · have := gZ false; omega
  have h1 : s1 = true := by
    by_contra h
    simp only [Bool.not_eq_true] at h
    subst h
    have := hAun s0 (!s2)
    omega
  subst h1
  have h2 : s2 = true := by
    by_contra h
    simp only [Bool.not_eq_true] at h
    subst h
    have := hVun true (!s3)
    omega
  subst h2
  have h0 : s0 = true := by
    by_contra h
    simp only [Bool.not_eq_true] at h
    subst h
    have := hZun sw
    simp only [Bool.not_true] at c40
    omega
  subst h0
  simp only [Bool.not_true] at c40 c41
  have d0 := sZr' sw
  have d1 := sAr' true
  have hgap : Z sw true true > A true true true + (τB + B) ∨
      A true true true > Z sw true true + (τB + B) := by
    rcases hlab with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  ·
    by_contra hU'
    have k1 := cA true true
    have k2 := hAun true true
    have k3 := cZ sw true
    have k4 := sZr sw
    have k5 := hZun sw
    rcases hlab with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
  ·
    intro e
    have := sAl' true
    have := eA true true
    omega
  ·
    intro e
    omega

variable {α : Type*}

def c3 (p g q : ℕ) (x y z : Bool) : List ℕ :=
  (if x then [p] else []) ++ (if y then [g] else []) ++ (if z then [q] else [])

theorem mem_c3 {p g q c : ℕ} {x y z : Bool} :
    c ∈ c3 p g q x y z ↔ (x = true ∧ c = p) ∨ (y = true ∧ c = g) ∨ (z = true ∧ c = q) := by
  cases x <;> cases y <;> cases z <;> simp [c3]

theorem c3_nodup {p g q : ℕ} (hpg : p ≠ g) (hpq : p ≠ q) (hgq : g ≠ q) (x y z : Bool) :
    (c3 p g q x y z).Nodup := by
  cases x <;> cases y <;> cases z <;> simp [c3, hpg, hpq, hgq]

theorem c3_cfg {Y : SideSys ℕ α} {p g q : ℕ} (hp : p ∈ Y.labels) (hg : g ∈ Y.labels)
    (hq : q ∈ Y.labels) (hpg : p ≠ g) (hpq : p ≠ q) (hgq : g ≠ q) (x y z : Bool) :
    Y.Cfg (c3 p g q x y z) := by
  refine ⟨c3_nodup hpg hpq hgq x y z, fun c hc => ?_⟩
  rcases mem_c3.mp hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact hp
  · exact hg
  · exact hq

theorem cfg_erase {Y : SideSys ℕ α} {γ : List ℕ} (h : Y.Cfg γ) (a : ℕ) : Y.Cfg (γ.erase a) :=
  ⟨h.1.erase a, fun c hc => h.2 c (List.mem_of_mem_erase hc)⟩

theorem slen3 {Y : SideSys ℕ α} (hY : Y.Ax) {p g q : ℕ} (hpg : succOf p Y.labels = some g)
    (hgq : succOf g Y.labels = some q) {γ γ' : List ℕ} (hγ : Y.Cfg γ) (hγ' : Y.Cfg γ')
    (ep : p ∈ γ ↔ p ∈ γ') (eg : g ∈ γ ↔ g ∈ γ') (eq : q ∈ γ ↔ q ∈ γ') :
    Y.slen g γ = Y.slen g γ' := by
  refine SideSys.slen_congr hY (succOf_mem _ hpg) hγ hγ' eg (fun p' hp' => ?_) (fun q' hq' => ?_)
  · rw [succOf_inj _ hY.nodup hp' hpg]
    exact ep
  · have e : q' = q := by rw [hgq] at hq'; exact (Option.some.inj hq').symm
    rw [e]
    exact eq

theorem ne_two {l : List ℕ} (hnd : l.Nodup) {a b c : ℕ} (hab : succOf a l = some b)
    (hbc : succOf b l = some c) : a ≠ c := by
  intro e
  rw [← e] at hbc
  exact succOf_asymm _ hnd hab hbc

def SgnPair (Y : SideSys ℕ α) (g g' E : ℕ) : Prop :=
  (∀ γ, Y.Cfg γ → g' ∉ γ →
    (g ∉ γ → 2 * Y.slen g (g' :: γ) < 2 * Y.slen g γ + E) ∧
    (g ∈ γ → 2 * Y.slen g γ < 2 * Y.slen g (g' :: γ) + E)) ∧
  (∀ γ, Y.Cfg γ → g ∉ γ →
    (g' ∉ γ → 2 * Y.slen g' (g :: γ) < 2 * Y.slen g' γ + E) ∧
    (g' ∈ γ → 2 * Y.slen g' γ < 2 * Y.slen g' (g :: γ) + E))

theorem core {Y : SideSys ℕ α} (hY : Y.Ax) {lam m : ℕ → ℕ} {n τ U B E' : ℕ} {kind : Bool}
    {seq σ : List ℕ} {r w g0 g1 g2 g3 : ℕ}
    (hc : Y.Cand lam m kind seq σ) (hr : r + 4 < seq.length)
    (e0 : seq[r + 1]? = some g0) (e1 : seq[r + 2]? = some g1)
    (e2 : seq[r + 3]? = some g2) (e3 : seq[r + 4]? = some g3)
    (sw0 : succOf w Y.labels = some g0) (s01 : succOf g0 Y.labels = some g1)
    (s12 : succOf g1 Y.labels = some g2) (s23 : succOf g2 Y.labels = some g3)
    (hn : 36 * τ + 17 ≤ n)
    (hlab : (lam (m (r + 1)) = 2 * n - (22 * τ + 10) ∧ lam (m (r + 2)) = n + 10 * τ + 4) ∨
      (lam (m (r + 1)) = n + 10 * τ + 4 ∧ lam (m (r + 2)) = 2 * n - (22 * τ + 10)))
    (hlab3 : lam (m (r + 3)) = 2 * n - (22 * τ + 10) ∨ lam (m (r + 3)) = n + 10 * τ + 4)
    (rB0 : Y.rootOf g0 = B) (rB1 : Y.rootOf g1 = B) (rB2 : Y.rootOf g2 = B)
    (hU : 2 * U ≤ (n + 6 * τ + 2) * B)
    (b0 : Y.slen g0 [] = U) (b1 : Y.slen g1 [] = U) (b2 : Y.slen g2 [] = U)
    (gen : ∀ γ, Y.Cfg γ → Y.slen g0 (toggle w γ) < Y.slen g0 γ + (2 * τ + 1) * B)
    (eq1 : ∀ γ, Y.Cfg γ → Y.slen g1 (toggle g0 γ) < Y.slen g1 γ + (τ + 1) * B)
    (sg01 : SgnPair Y g0 g1 ((2 * τ + 1) * B)) (sg12 : SgnPair Y g1 g2 ((2 * τ + 1) * B))
    (sg23 : SgnPair Y g2 g3 ((2 * τ + 1) * B))
    (hQ : Y.Quant n E' (2 * τ)) :
    g0 ∈ σ ∧ g1 ∈ σ ∧ g2 ∈ σ ∧ (8 * τ + 4) * B < U ∧
      Y.slen g0 σ ≠ Y.slen g1 [g1, g2] ∧ Y.slen g0 σ ≠ Y.slen g1 [g0, g1, g2] := by
  have hnd := hY.nodup
  have lw : w ∈ Y.labels := succOf_mem_self _ sw0
  have l0 : g0 ∈ Y.labels := succOf_mem _ sw0
  have l1 : g1 ∈ Y.labels := succOf_mem _ s01
  have l2 : g2 ∈ Y.labels := succOf_mem _ s12
  have l3 : g3 ∈ Y.labels := succOf_mem _ s23
  have nw1 : w ≠ g1 := ne_two hnd sw0 s01
  have n01 : g0 ≠ g1 := succOf_ne _ hnd s01
  have n02 : g0 ≠ g2 := ne_two hnd s01 s12
  have n12 : g1 ≠ g2 := succOf_ne _ hnd s12
  have nUpper : g1 ≠ g3 := ne_two hnd s12 s23
  have n23 : g2 ≠ g3 := succOf_ne _ hnd s23
  have hBpos : 0 < B := by rw [← rB0]; exact SideSys.root_pos hY l0
  have hσ : Y.Cfg σ := by
    refine ⟨hc.common.nodup, fun c hc' => ?_⟩
    obtain ⟨l₁, l₂, e⟩ := hc.common.consecutive
    rw [← e]
    exact List.mem_append_left _ (List.mem_append_right _ (hc.common.sub c hc'))
  obtain ⟨Z, hZ⟩ : ∃ Z : Bool → Bool → Bool → ℕ, ∀ x y z, Z x y z = Y.slen g0 (c3 w g0 g1 x y z) :=
    ⟨fun x y z => Y.slen g0 (c3 w g0 g1 x y z), fun _ _ _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Bool → Bool → Bool → ℕ, ∀ x y z, A x y z = Y.slen g1 (c3 g0 g1 g2 x y z) :=
    ⟨fun x y z => Y.slen g1 (c3 g0 g1 g2 x y z), fun _ _ _ => rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Bool → Bool → Bool → ℕ, ∀ x y z, V x y z = Y.slen g2 (c3 g1 g2 g3 x y z) :=
    ⟨fun x y z => Y.slen g2 (c3 g1 g2 g3 x y z), fun _ _ _ => rfl⟩
  have rd : ∀ {Fn : Bool → Bool → Bool → ℕ} {p g q : ℕ}, succOf p Y.labels = some g →
      succOf g Y.labels = some q → p ≠ q → (∀ x y z, Fn x y z = Y.slen g (c3 p g q x y z)) →
      ∀ γ, Y.Cfg γ → ∀ x y z, (p ∈ γ ↔ x = true) → (g ∈ γ ↔ y = true) → (q ∈ γ ↔ z = true) →
        Y.slen g γ = Fn x y z := by
    intro Fn p g q hpg hgq hpq hF γ hγ x y z hx hy hz
    have npg := succOf_ne _ hnd hpg
    have ngq := succOf_ne _ hnd hgq
    rw [hF]
    refine slen3 hY hpg hgq hγ (c3_cfg (succOf_mem_self _ hpg) (succOf_mem _ hpg)
      (succOf_mem _ hgq) npg hpq ngq x y z) ?_ ?_ ?_
    · rw [hx, mem_c3]; simp [npg, hpq]
    · rw [hy, mem_c3]; simp [npg.symm, ngq]
    · rw [hz, mem_c3]; simp [hpq.symm, ngq.symm]
  have tg : ∀ {Fn : Bool → Bool → Bool → ℕ} {p g q K : ℕ}, succOf p Y.labels = some g →
      succOf g Y.labels = some q → p ≠ q → (∀ x y z, Fn x y z = Y.slen g (c3 p g q x y z)) →
      (∀ γ, Y.Cfg γ → Y.slen g (toggle p γ) < Y.slen g γ + K) →
      ∀ y z, Fn true y z < Fn false y z + K := by
    intro Fn p g q K hpg hgq hpq hF hK y z
    have lp := succOf_mem_self _ hpg
    have npg := succOf_ne _ hnd hpg
    have ngq := succOf_ne _ hnd hgq
    have hγ := c3_cfg lp (succOf_mem _ hpg) (succOf_mem _ hgq) npg hpq ngq false y z
    have hnd3 := c3_nodup npg hpq ngq false y z
    have h := hK _ hγ
    rw [rd hpg hgq hpq hF _ (hγ.tog lp) true y z
        (by simp [mem_toggle_self hnd3, mem_c3, npg, hpq])
        (by cases y <;> simp [mem_toggle_of_ne npg.symm, mem_c3, npg.symm, ngq])
        (by cases z <;> simp [mem_toggle_of_ne hpq.symm, mem_c3, hpq.symm, ngq.symm]),
      rd hpg hgq hpq hF _ hγ false y z (by simp [mem_c3, npg, hpq])
        (by cases y <;> simp [mem_c3, npg.symm, ngq])
        (by cases z <;> simp [mem_c3, hpq.symm, ngq.symm])] at h
    exact h
  have sR : ∀ {Fn : Bool → Bool → Bool → ℕ} {p g g' : ℕ}, succOf p Y.labels = some g →
      succOf g Y.labels = some g' → p ≠ g' → (∀ x y z, Fn x y z = Y.slen g (c3 p g g' x y z)) →
      SgnPair Y g g' ((2 * τ + 1) * B) →
      (∀ x, 2 * Fn x false true < 2 * Fn x false false + (2 * τ + 1) * B) ∧
      (∀ x, 2 * Fn x true false < 2 * Fn x true true + (2 * τ + 1) * B) := by
    intro Fn p g g' hpg hgg' hpg' hF sg
    have lp := succOf_mem_self _ hpg
    have lg := succOf_mem _ hpg
    have lg' := succOf_mem _ hgg'
    have npg := succOf_ne _ hnd hpg
    have ngg := succOf_ne _ hnd hgg'
    have R := rd hpg hgg' hpg' hF
    constructor
    · intro x
      have hγ := c3_cfg lp lg lg' npg hpg' ngg x false false
      have hn1 : g' ∉ c3 p g g' x false false := by simp [mem_c3, hpg'.symm, ngg.symm]
      have hγ' := hγ.cons lg' hn1
      have h := (sg.1 _ hγ hn1).1 (by simp [mem_c3, npg.symm, ngg])
      rw [R _ hγ' x false true (by cases x <;> simp [mem_c3, hpg', npg])
          (by simp [mem_c3, ngg, npg.symm]) (by simp),
        R _ hγ x false false (by cases x <;> simp [mem_c3, npg, hpg'])
          (by simp [mem_c3, npg.symm, ngg]) (by simp [mem_c3, hpg'.symm, ngg.symm])] at h
      exact h
    · intro x
      have hγ := c3_cfg lp lg lg' npg hpg' ngg x true false
      have hn1 : g' ∉ c3 p g g' x true false := by simp [mem_c3, hpg'.symm, ngg.symm]
      have hγ' := hγ.cons lg' hn1
      have h := (sg.1 _ hγ hn1).2 (by simp [mem_c3])
      rw [R _ hγ' x true true (by cases x <;> simp [mem_c3, hpg', npg])
          (by simp [mem_c3]) (by simp),
        R _ hγ x true false (by cases x <;> simp [mem_c3, npg, hpg'])
          (by simp [mem_c3]) (by simp [mem_c3, hpg'.symm, ngg.symm])] at h
      exact h
  have sL : ∀ {Fn : Bool → Bool → Bool → ℕ} {g g' q : ℕ}, succOf g Y.labels = some g' →
      succOf g' Y.labels = some q → g ≠ q → (∀ x y z, Fn x y z = Y.slen g' (c3 g g' q x y z)) →
      SgnPair Y g g' ((2 * τ + 1) * B) →
      (∀ z, 2 * Fn true false z < 2 * Fn false false z + (2 * τ + 1) * B) ∧
      (∀ z, 2 * Fn false true z < 2 * Fn true true z + (2 * τ + 1) * B) := by
    intro Fn g g' q hgg' hg'q hgq hF sg
    have lg := succOf_mem_self _ hgg'
    have lg' := succOf_mem _ hgg'
    have lq := succOf_mem _ hg'q
    have ngg := succOf_ne _ hnd hgg'
    have ng'q := succOf_ne _ hnd hg'q
    have R := rd hgg' hg'q hgq hF
    constructor
    · intro z
      have hγ := c3_cfg lg lg' lq ngg hgq ng'q false false z
      have hn1 : g ∉ c3 g g' q false false z := by simp [mem_c3, ngg, hgq]
      have hγ' := hγ.cons lg hn1
      have h := (sg.2 _ hγ hn1).1 (by simp [mem_c3, ng'q])
      rw [R _ hγ' true false z (by simp) (by simp [mem_c3, ngg.symm, ng'q])
          (by cases z <;> simp [mem_c3, hgq.symm, ng'q.symm]),
        R _ hγ false false z (by simp [mem_c3, ngg, hgq]) (by simp [mem_c3, ng'q])
          (by cases z <;> simp [mem_c3, hgq.symm, ng'q.symm])] at h
      exact h
    · intro z
      have hγ := c3_cfg lg lg' lq ngg hgq ng'q false true z
      have hn1 : g ∉ c3 g g' q false true z := by simp [mem_c3, ngg, hgq]
      have hγ' := hγ.cons lg hn1
      have h := (sg.2 _ hγ hn1).2 (by simp [mem_c3])
      rw [R _ hγ' true true z (by simp) (by simp [mem_c3])
          (by cases z <;> simp [mem_c3, hgq.symm, ng'q.symm]),
        R _ hγ false true z (by simp [mem_c3, ngg, hgq]) (by simp [mem_c3])
          (by cases z <;> simp [mem_c3, hgq.symm, ng'q.symm])] at h
      exact h
  have cpl : ∀ {Fn : Bool → Bool → Bool → ℕ} {p g q : ℕ}, succOf p Y.labels = some g →
      succOf g Y.labels = some q → p ≠ q → Y.rootOf g = B →
      (∀ x y z, Fn x y z = Y.slen g (c3 p g q x y z)) →
      ∀ x z, n * B < Fn x false z + Fn x true z + 2 * τ * B := by
    intro Fn p g q hpg hgq hpq rB hF x z
    have lp := succOf_mem_self _ hpg
    have lg := succOf_mem _ hpg
    have lq := succOf_mem _ hgq
    have npg := succOf_ne _ hnd hpg
    have ngq := succOf_ne _ hnd hgq
    have hρ : Y.Cfg (c3 p g q x true z) := c3_cfg lp lg lq npg hpq ngq x true z
    have hnd3 := c3_nodup npg hpq ngq x true z
    have hgρ : g ∈ c3 p g q x true z := by simp [mem_c3]
    obtain ⟨zz, Bz, hz⟩ := hY.exists_side lg hρ.1
    obtain ⟨uu, Bu, hu⟩ := hY.exists_side lg (cfg_erase hρ g).1
    have h := (hQ.compl lg hρ.1 hρ.2 hgρ hz hu).1
    have R := rd hpg hgq hpq hF
    rw [← SideSys.slen_eq hY lg hρ hz, ← SideSys.slen_eq hY lg (cfg_erase hρ g) hu,
      ← SideSys.root_eq hY lg hρ hz, rB,
      R _ hρ x true z (by cases x <;> simp [mem_c3, npg, hpq]) (by simp [mem_c3])
        (by cases z <;> simp [mem_c3, hpq.symm, ngq.symm]),
      R _ (cfg_erase hρ g) x false z (by cases x <;> simp [hnd3.mem_erase_iff, mem_c3, npg, hpq])
        (by simp [hnd3.mem_erase_iff])
        (by cases z <;> simp [hnd3.mem_erase_iff, mem_c3, hpq.symm, ngq.symm])] at h
    exact h
  have kE : (2 * τ + 1) * B = 2 * (τ * B) + B := by ring
  have kF : (τ + 1) * B = τ * B + B := by ring
  have kK : 2 * τ * B = 2 * (τ * B) := by ring
  have bA : A false false false = U := by rw [hA]; simpa [c3] using b1
  have bZ : Z false false false = U := by rw [hZ]; simpa [c3] using b0
  have bV : V false false false = U := by rw [hV]; simpa [c3] using b2
  have gZ : ∀ z, Z true false z < Z false false z + (2 * (τ * B) + B) := by
    intro z
    have := tg sw0 s01 nw1 hZ gen false z
    rwa [kE] at this
  have eA : ∀ y z, A true y z < A false y z + (τ * B + B) := by
    intro y z
    have := tg s01 s12 n02 hA eq1 y z
    rwa [kF] at this
  obtain ⟨sZr, sZr'⟩ := sR sw0 s01 nw1 hZ sg01
  obtain ⟨sAr, sAr'⟩ := sR s01 s12 n02 hA sg12
  obtain ⟨sVr, -⟩ := sR s12 s23 nUpper hV sg23
  obtain ⟨sAl, sAl'⟩ := sL s01 s12 n02 hA sg01
  obtain ⟨sVl, -⟩ := sL s12 s23 nUpper hV sg12
  rw [kE] at sZr sZr' sAr sAr' sVr sAl sAl' sVl
  have cA : ∀ x z, n * B < A x false z + A x true z + 2 * (τ * B) := by
    intro x z
    have := cpl s01 s12 n02 rB1 hA x z
    rwa [kK] at this
  have cZ : ∀ x z, n * B < Z x false z + Z x true z + 2 * (τ * B) := by
    intro x z
    have := cpl sw0 s01 nw1 rB0 hZ x z
    rwa [kK] at this
  have hr2 : r + 1 + 1 < seq.length := by omega
  have hr3 : r + 2 + 1 < seq.length := by omega
  have cBroader : 2 * Y.slen g0 σ ≤ lam (m (r + 1)) * B := by
    have := SideSys.of_ex hY l0 hσ (fun a b => 2 * a ≤ lam (m (r + 1)) * b)
      (hc.c2 (r + 1) g0 (by omega) hr2 e0)
    rw [rB0] at this
    exact this
  have c21 : 2 * Y.slen g1 σ ≤ lam (m (r + 2)) * B := by
    have := SideSys.of_ex hY l1 hσ (fun a b => 2 * a ≤ lam (m (r + 2)) * b)
      (hc.c2 (r + 2) g1 (by omega) hr3 e1)
    rw [rB1] at this
    exact this
  have c40 : lam (m (r + 1)) * B < 2 * Y.slen g0 (toggle g1 σ) := by
    have h4 := hc.common.c4 (r + 2) g1 g0 (by omega) e1
      (by rw [show r + 2 - 1 = r + 1 by omega]; exact e0)
    have := SideSys.of_ex hY l0 (hσ.tog l1) (fun a b => lam (m (r + 2 - 1)) * b < 2 * a) h4
    rw [rB0, show r + 2 - 1 = r + 1 by omega] at this
    exact this
  have c41 : lam (m (r + 2)) * B < 2 * Y.slen g1 (toggle g2 σ) := by
    have h4 := hc.common.c4 (r + 3) g2 g1 (by omega) e2
      (by rw [show r + 3 - 1 = r + 2 by omega]; exact e1)
    have := SideSys.of_ex hY l1 (hσ.tog l2) (fun a b => lam (m (r + 3 - 1)) * b < 2 * a) h4
    rw [rB1, show r + 3 - 1 = r + 2 by omega] at this
    exact this
  have c42 : lam (m (r + 3)) * B < 2 * Y.slen g2 (toggle g3 σ) := by
    have h4 := hc.common.c4 (r + 4) g3 g2 (by omega) e3
      (by rw [show r + 4 - 1 = r + 3 by omega]; exact e2)
    have := SideSys.of_ex hY l2 (hσ.tog l3) (fun a b => lam (m (r + 4 - 1)) * b < 2 * a) h4
    rw [rB2, show r + 4 - 1 = r + 3 by omega] at this
    exact this
  have ma : ∀ {a : ℕ}, (a ∈ σ ↔ decide (a ∈ σ) = true) := by intro a; simp
  have mt : ∀ {a j : ℕ}, a ≠ j → (a ∈ toggle j σ ↔ decide (a ∈ σ) = true) := by
    intro a j h; rw [mem_toggle_of_ne h]; simp
  have ms : ∀ {j : ℕ}, (j ∈ toggle j σ ↔ (!decide (j ∈ σ)) = true) := by
    intro j; rw [mem_toggle_self hσ.1]; simp
  rw [rd sw0 s01 nw1 hZ _ hσ _ _ _ ma ma ma] at cBroader
  rw [rd s01 s12 n02 hA _ hσ _ _ _ ma ma ma] at c21
  rw [rd sw0 s01 nw1 hZ _ (hσ.tog l1) _ _ _ (mt nw1) (mt n01) ms] at c40
  rw [rd s01 s12 n02 hA _ (hσ.tog l2) _ _ _ (mt n02) (mt n12) ms] at c41
  rw [rd s12 s23 nUpper hV _ (hσ.tog l3) _ _ _ (mt nUpper) (mt n23) ms] at c42
  have hsub : (2 * n - (22 * τ + 10)) * B + 22 * (τ * B) + 10 * B = 2 * (n * B) := by
    have h1 : (2 * n - (22 * τ + 10)) * B + (22 * τ + 10) * B = 2 * n * B := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (show 22 * τ + 10 ≤ 2 * n by omega)]
    have k1 : (22 * τ + 10) * B = 22 * (τ * B) + 10 * B := by ring
    have k2 : 2 * n * B = 2 * (n * B) := by ring
    rw [k1, k2] at h1
    omega
  have hL2 : (n + 10 * τ + 4) * B = n * B + 10 * (τ * B) + 4 * B := by ring
  have hU' : 2 * U ≤ n * B + 6 * (τ * B) + 2 * B := by
    have e : (n + 6 * τ + 2) * B = n * B + 6 * (τ * B) + 2 * B := by ring
    rw [← e]; exact hU
  have hn' : 36 * (τ * B) + 17 * B ≤ n * B := by
    have h := Nat.mul_le_mul_right B hn
    have e : (36 * τ + 17) * B = 36 * (τ * B) + 17 * B := by ring
    rw [e] at h
    exact h
  have hlab' : (lam (m (r + 1)) * B = (2 * n - (22 * τ + 10)) * B ∧
        lam (m (r + 2)) * B = (n + 10 * τ + 4) * B) ∨
      (lam (m (r + 1)) * B = (n + 10 * τ + 4) * B ∧
        lam (m (r + 2)) * B = (2 * n - (22 * τ + 10)) * B) := by
    rcases hlab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
    · exact Or.inr ⟨by rw [h1], by rw [h2]⟩
  have hlab3' : lam (m (r + 3)) * B = (2 * n - (22 * τ + 10)) * B ∨
      lam (m (r + 3)) * B = (n + 10 * τ + 4) * B := by
    rcases hlab3 with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])
  obtain ⟨h0, h1, h2, hUU, hne0, hne1⟩ := arith (A := A) (Z := Z) (V := V) hBpos hn' hsub hL2
    hlab' hlab3' hU' bA bZ bV gZ eA sAl sAl' sAr sAr' sVl sVr sZr sZr' cA cZ cBroader c21 c40 c41 c42
  have m0 : g0 ∈ σ := of_decide_eq_true h0
  have m1 : g1 ∈ σ := of_decide_eq_true h1
  have m2 : g2 ∈ σ := of_decide_eq_true h2
  refine ⟨m0, m1, m2, ?_, ?_, ?_⟩
  · have e : (8 * τ + 4) * B = 8 * (τ * B) + 4 * B := by ring
    rw [e]; exact hUU
  · have hc1 : Y.Cfg [g1, g2] := ⟨by simp [n12], by simp [l1, l2]⟩
    rw [rd sw0 s01 nw1 hZ _ hσ _ _ _ ma ma ma,
      rd s01 s12 n02 hA _ hc1 false true true (by simp [n01, n02]) (by simp) (by simp), h0, h1]
    exact hne0
  · have hc1 : Y.Cfg [g0, g1, g2] := ⟨by simp [n01, n02, n12], by simp [l0, l1, l2]⟩
    rw [rd sw0 s01 nw1 hZ _ hσ _ _ _ ma ma ma,
      rd s01 s12 n02 hA _ hc1 true true true (by simp) (by simp) (by simp), h0, h1]
    exact hne1

end LemF12

end BurnsideOdd
