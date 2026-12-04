import BurnsideOdd.Seam69D

namespace BurnsideOdd

namespace Cut34

open Classical S47 S47h Seam69

theorem split_left {α : Type*} {A₁ X A' Y : List α} (h : A₁ ++ X = A' ++ Y) :
    ∃ P₁ e M, A₁ = P₁ ++ e ∧ A' = P₁ ++ M ∧ e <+: Y := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hA', -⟩ | ⟨c', hA₁, hY⟩
  · exact ⟨A₁, [], a', by simp, hA', List.nil_prefix⟩
  · exact ⟨A', c', [], hA₁, by simp, ⟨X, hY.symm⟩⟩

theorem split_right {α : Type*} {s Rr W B : List α} (h : s ++ Rr = W ++ B) :
    ∃ T₂ S₁ M₂, Rr = T₂ ++ S₁ ∧ B = M₂ ++ S₁ ∧ T₂ <:+ W := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hW, hR⟩ | ⟨c', -, hB⟩
  · exact ⟨a', B, [], hR, by simp, ⟨s, hW.symm⟩⟩
  · exact ⟨[], Rr, c', by simp, hB, List.nil_suffix⟩

variable {m n τ δ : ℕ} {R : ℕ∞}

theorem lemma_4_25_cut (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i + 1)) (hS : T.toTower.SideFree i) (hτn : τ ≤ n)
    {a L u Rr v : Wd m} {N : ℕ}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1)) (hA : L ++ u ++ Rr ∈ T.Can i)
    (hmL : ∀ (L₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → ¬ FracPower a ([c] ++ u))
    (hmR : ∀ (R₀ : Wd m) (c : Fin m × Bool), Rr = [c] ++ R₀ → ¬ FracPower a (u ++ [c]))
    (hu : u <+: (List.replicate N a).flatten) (hτu : τ * a.length ≤ u.length)
    (hv : TurnCompl n a u v) :
    ∃ P₁ e T₂ S₁ M x D₁ D₂ D₃ E₁ E₂ E₃ : Wd m,
      L = P₁ ++ e ++ D₁ ∧ Rr = T₂ ++ S₁ ∧ T.can i (L ++ v ++ Rr) = P₁ ++ M ++ S₁ ∧
      T.toTower.Tri i D₁ D₂ D₃ ∧ T.toTower.Tri i E₁ E₂ E₃ ∧
      e <+: E₁ ++ x ∧ T₂ <:+ FreeGroup.invRev x ++ E₂ ∧
      (x = [] ∨ ∃ s, s <:+ u ∧ s.length + n * a.length < u.length + τ * a.length ∧
        FreeGroup.invRev x <+: s ++ Rr) := by
  obtain ⟨hal, -, -, -, -⟩ := T.toTower.root_facts h3 ha
  have hul : u.length ≤ N * a.length := by
    have h := hu.length_le
    rw [length_flatten_replicate] at h
    exact h
  have hτN : τ ≤ N := Nat.le_of_mul_le_mul_right (by omega) hal
  have hpre : (List.replicate τ a).flatten <+: u :=
    List.prefix_of_prefix_length_le (TowerFull.pow_prefix_le hτN) hu
      (by rw [length_flatten_replicate]; exact hτu)
  have hcanv := T.can_turn_eq hi (L := L) (Rr := Rr) hv
  have hmL' : ∀ (L₀ a₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → a ≠ a₀ ++ [c] := by
    intro L₀ a₀ c hL hac
    apply hmL L₀ c hL
    obtain ⟨t, ht⟩ := hu
    refine ⟨N + 1, a₀, t, ?_⟩
    rw [List.replicate_succ, List.flatten_cons, ← ht, hac]
    simp only [List.append_assoc]
  obtain ⟨u₁, hu₁⟩ := hpre
  have hLw : L ++ (List.replicate τ a).flatten ++ (u₁ ++ Rr) ∈ T.Can i := by
    rw [← hu₁] at hA
    simpa only [List.append_assoc] using hA
  have hpre : (List.replicate τ a).flatten <+: u := ⟨u₁, hu₁⟩
  obtain ⟨A₁, D₁, D₂, D₃, v₀, Y, P⟩ := T.turnP1_exists hi h3 hS hτn ha hLw hmL'
  have hlen := P.len
  have hD₂ := P.hD₂
  rcases Nat.lt_or_ge u.length v₀.length with hlt | hge
  ·
    have hpu : u <+: FreeGroup.invRev v₀ :=
      S44b.prefix_pow_comparable hu P.inv_v₀ (by rw [FreeGroup.invRev_length]; omega)
    obtain ⟨t, ht⟩ := hpu
    have htl : u.length + t.length = v₀.length := by
      have := congrArg List.length ht
      rw [List.length_append, FreeGroup.invRev_length] at this
      exact this
    have htne : t ≠ [] := by
      intro e
      rw [e] at htl
      simp only [List.length_nil] at htl
      omega
    obtain ⟨A', E₁, E₂, E₃, B', triE, hRE, hPE, hc⟩ := P.caseA hi hpre hA hmR ht htne
    have hres : T.can i (L ++ v ++ Rr) = A' ++ E₃ ++ B' := hcanv.trans hc
    obtain ⟨P₁, e, M, hA₁, hA', he⟩ := split_left (A₁ := A₁) (X := D₃ ++ FreeGroup.invRev t)
      (A' := A') (Y := E₁) (by rw [← List.append_assoc]; exact hPE)
    refine ⟨P₁, e, E₂, B', M ++ E₃, [], D₁, D₂, D₃, E₁, E₂, E₃, ?_, hRE, ?_, P.tri, triE,
      by rw [List.append_nil]; exact he, by simp [FreeGroup.invRev], Or.inl rfl⟩
    · rw [P.hL, hA₁]
    · rw [hres, hA']
      simp only [List.append_assoc]
  ·
    have hpv : FreeGroup.invRev v₀ <+: u :=
      S44b.prefix_pow_comparable P.inv_v₀ hu (by rw [FreeGroup.invRev_length]; omega)
    obtain ⟨s, hs⟩ := hpv
    have hsl : v₀.length + s.length = u.length := by
      have := congrArg List.length hs
      rw [List.length_append, FreeGroup.invRev_length] at this
      exact this
    obtain ⟨x, A', E₁, E₂, E₃, B', triE, hPE, hQE, hc⟩ := P.caseB hi hpre hA hs.symm
    have hres : T.can i (L ++ v ++ Rr) = A' ++ E₃ ++ B' := hcanv.trans hc
    obtain ⟨P₁, e, M, hA₁, hA', he⟩ := split_left (A₁ := A₁) (X := D₃) (A' := A')
      (Y := E₁ ++ x) (by rw [hPE, List.append_assoc])
    obtain ⟨T₂, S₁, M₂, hR₂, hB', hT₂⟩ := split_right (s := s) (Rr := Rr)
      (W := FreeGroup.invRev x ++ E₂) (B := B') hQE
    refine ⟨P₁, e, T₂, S₁, M ++ E₃ ++ M₂, x, D₁, D₂, D₃, E₁, E₂, E₃, ?_, hR₂, ?_, P.tri, triE,
      he, hT₂, Or.inr ⟨s, ⟨_, hs⟩, by omega, ⟨E₂ ++ B', ?_⟩⟩⟩
    · rw [P.hL, hA₁]
    · rw [hres, hA', hB']
      simp only [List.append_assoc]
    · rw [hQE]
      simp only [List.append_assoc]

theorem side_shortT (T : TowerFull m n τ 0 R) {i S : ℕ} (h3 : T.toTower.IH3At (i + 1))
    {D : Wd m} (hD : (T.toTower.ctxS (i + 1) S).Side D) :
    Short (T.toTower.ctxS (i + 1) S) τ D := by
  obtain ⟨D₁, D₂, D₃, tri, hD⟩ := hD
  have hF := T.toTower.sideFree_zero i h3 D₁ D₂ D₃ tri
  intro c hc x hx hf
  rcases hD with rfl | rfl | rfl
  · exact Tower.Free.short T.toTower h3 hF.1 hc hf hx
  · exact Tower.Free.short T.toTower h3 hF.2.1 hc hf hx
  · exact Tower.Free.short T.toTower h3 hF.2.2 hc hf hx

theorem cuts_ctx (T : TowerFull m n τ 0 R) (r S : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (h3 : T.toTower.IH3At r) (hτn : τ ≤ n)
    {X Z P w Sw b v : Wd m} (t : TurnG (T.toTower.ctxS r S) X Z P w Sw b v)
    (hτw : τ * b.length ≤ w.length) :
    ∃ P₁ e T₂ S₁ M x D₁ E₁ E₂ : Wd m,
      P = P₁ ++ e ++ D₁ ∧ Sw = T₂ ++ S₁ ∧ Z = P₁ ++ M ++ S₁ ∧
      (T.toTower.ctxS r S).Side D₁ ∧ (T.toTower.ctxS r S).Side E₁ ∧
      (T.toTower.ctxS r S).Side E₂ ∧
      e <+: E₁ ++ x ∧ T₂ <:+ FreeGroup.invRev x ++ E₂ ∧
      (x = [] ∨ ∃ s, s <:+ w ∧ s.length + n * b.length < w.length + τ * b.length ∧
        FreeGroup.invRev x <+: s ++ Sw) := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  have hi : (i : ℕ∞) ≤ R := by simpa using hR
  have hS : T.toTower.SideFree i := T.toTower.sideFree_zero i h3
  have ha' : (List.replicate n b).flatten ∈ T.Rel (i + 1) := t.root
  have hmL : ∀ (L₀ : Wd m) (c : Fin m × Bool), P = L₀ ++ [c] → ¬ FracPower b ([c] ++ w) := by
    intro L₀ c hL hf
    have h := (t.max.2 [c] [] L₀ Sw hL (by simp) ⟨b, t.root, by simpa using hf⟩).1
    exact List.cons_ne_nil _ _ h
  have hmR : ∀ (R₀ : Wd m) (c : Fin m × Bool), Sw = [c] ++ R₀ → ¬ FracPower b (w ++ [c]) := by
    intro R₀ c hR hf
    have h := (t.max.2 [] [c] P R₀ (by simp) hR ⟨b, t.root, by simpa using hf⟩).2
    exact List.cons_ne_nil _ _ h
  have hA' : P ++ w ++ Sw ∈ T.Can i := by
    have h := t.can
    rw [t.hA] at h
    exact h
  obtain ⟨N, hpreN⟩ := compl_prefix t.compl
  have hcompl : TurnCompl n b w v := by
    rcases t.compl with ⟨w', hw', hv'⟩ | h
    · left
      have hvw : v = FreeGroup.invRev w' := hv'.trans (TowerGlue.winv_linv w')
      rw [hvw, FreeGroup.invRev_invRev]
      exact hw'
    · exact Or.inr h.1
  obtain ⟨P₁, e, T₂, S₁, M, x, D₁, D₂, D₃, E₁, E₂, E₃, h1, h2, h3', tD, tE, he, hT, hx⟩ :=
    lemma_4_25_cut T hi h3 hS hτn ha' hA' hmL hmR hpreN hτw hcompl
  refine ⟨P₁, e, T₂, S₁, M, x, D₁, E₁, E₂, h1, h2, ?_, ⟨D₁, D₂, D₃, tD, Or.inl rfl⟩,
    ⟨E₁, E₂, E₃, tE, Or.inl rfl⟩, ⟨E₁, E₂, E₃, tE, Or.inr (Or.inl rfl)⟩, he, hT, hx⟩
  rw [t.hB]
  exact h3'

theorem cuts_low (T : TowerFull m n τ 0 R) (r S : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (h3 : T.toTower.IH3At r) (hτn : τ ≤ n)
    {X Z P w Sw b v : Wd m} (t : TurnG (T.toTower.ctxS r S) X Z P w Sw b v)
    (hτw : τ * b.length ≤ w.length) (hlow : w.length + τ * b.length ≤ n * b.length) :
    CutsOf (T.toTower.ctxS r S) (2 * τ) P Sw Z := by
  obtain ⟨P₁, e, T₂, S₁, M, x, D₁, E₁, E₂, h1, h2, h3', sD, sE₁, sE₂, he, hT, hx⟩ :=
    cuts_ctx T r S hr hR h3 hτn t hτw
  have hx0 : x = [] := by
    rcases hx with hx | ⟨s, -, hs, -⟩
    · exact hx
    · omega
  subst hx0
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  rw [List.append_nil] at he
  have hT' : T₂ <:+ E₂ := by simpa [FreeGroup.invRev] using hT
  have se : Short (T.toTower.ctxS (i + 1) S) τ e := (side_shortT T h3 sE₁).infix he.isInfix
  have sT : Short (T.toTower.ctxS (i + 1) S) τ T₂ := (side_shortT T h3 sE₂).infix hT'.isInfix
  refine ⟨P₁, e ++ D₁, T₂, S₁, M, by rw [h1, List.append_assoc], h2, h3', ?_, sT.mono (by omega)⟩
  exact (se.append (side_shortT T h3 sD)).mono (by omega)

theorem short_nilT (T : TowerFull m n τ 0 R) {i S k : ℕ} (h3 : T.toTower.IH3At (i + 1))
    (hk : 1 ≤ k) : Short (T.toTower.ctxS (i + 1) S) k [] := by
  intro c hc x hx _
  obtain ⟨hcl, -⟩ := T.toTower.root_facts h3 hc
  have h0 := hx.length_le
  simp only [List.length_nil] at h0
  have : 1 * c.length ≤ k * c.length := Nat.mul_le_mul_right _ hk
  omega

theorem cuts_outside (T : TowerFull m n τ 0 R) (r S : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (h3 : T.toTower.IH3At r) (hτ : 1 ≤ τ) (hτn : τ ≤ n)
    {X Z P w Sw b v : Wd m} (t : TurnG (T.toTower.ctxS r S) X Z P w Sw b v)
    (hτw : τ * b.length ≤ w.length)
    (hout : w.length + τ * b.length ≤ n * b.length ∨ (n + τ + 1) * b.length ≤ w.length) :
    CutsOf (T.toTower.ctxS r S) (2 * τ) P Sw Z := by
  rcases hout with hlow | hhigh
  · exact cuts_low T r S hr hR h3 hτn t hτw hlow
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  have hch : ClassifHigh (T.toTower.ctxS (i + 1) S) :=
    T.classifHigh_zero (i + 1) S (by omega) hR h3 hτn
  have e1 : (n + τ + 1) * b.length = n * b.length + τ * b.length + b.length := by ring
  have hvh := compl_high_of_ge t.compl (C := T.toTower.ctxS (i + 1) S) (by
    show n * b.length ≤ w.length
    omega)
  have hX : P ++ w ++ Sw ∈ (T.toTower.ctxS (i + 1) S).Can := t.hA ▸ t.can
  have hZ := (hch b t.root P w Sw v hX t.max hvh).1 (by
    show (n + τ) * b.length ≤ w.length
    have : (n + τ) * b.length = n * b.length + τ * b.length := by ring
    omega)
  exact ⟨P, [], [], Sw, v, by simp, by simp, by rw [t.hB, hZ], short_nilT T h3 (by omega),
    short_nilT T h3 (by omega)⟩

open RankR Ind

theorem cuts_outside_ctxR {k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (hn : 1 ≤ n) (hτ : 1 ≤ τ)
    (hτn : τ ≤ n) {X Z P w S b v : Wd m} (t : TurnG (ctxR T) X Z P w S b v)
    (hτw : τ * b.length ≤ w.length)
    (hout : w.length + τ * b.length ≤ n * b.length ∨ (n + τ + 1) * b.length ≤ w.length) :
    CutsOf (ctxR T) (2 * (ctxR T).S) P S Z :=
  cuts_outside (setData T (D0 T)) (k + 1) τ (by omega) (sub_cast k) (ih3 T hn) hτ hτn t hτw hout

def GapAnchorOut {α : Type*} (C : RankCtx α) (K : ℚ) : Prop :=
  ∀ X Y Z L u R a v P w S b vw : List α, TurnG C X Y L u R a v → TurnG C X Z P w S b vw →
    ¬ (L = P ∧ u = w) → C.τ * a.length ≤ u.length →
    u.length + 2 * (C.τ * a.length) ≤ C.n * a.length →
    (K + eps C) * b.length < w.length →
    (4 * C.τ + 2) * a.length ≤ u.length → (3 * C.τ + 2) * b.length ≤ w.length →
    (w.length + C.τ * b.length ≤ C.n * b.length ∨ (C.n + C.τ + 1) * b.length ≤ w.length) →
    AnchorL (3 * C.τ + 1) (2 * C.τ + 1) X Y Z L u a P w b ∨
    AnchorL (2 * C.τ + 1) (3 * C.τ + 1) X Z Y P w b L u a

theorem gapAnchorOut_of {α : Type*} {C : RankCtx α} (hC : C.Axioms) (hS : C.S ≤ C.τ)
    (hS1 : 1 ≤ C.S)
    (hcut : ∀ X Z P w S b v : List α, TurnG C X Z P w S b v → C.τ * b.length ≤ w.length →
      (w.length + C.τ * b.length ≤ C.n * b.length ∨ (C.n + C.τ + 1) * b.length ≤ w.length) →
      CutsOf C (2 * C.S) P S Z) (K : ℚ) : GapAnchorOut C K := by
  intro X Y Z L u R a v P w S b vw tu tw hne hτu hr _ hu4 hw3 hout
  have hal := root_pos hC tu.root
  have hτa : 0 < C.τ * a.length := Nat.mul_pos (hC.tau_pos tu.root) hal
  have hvl : C.IsCompl a u v := by
    rcases tu.compl with h | h
    · exact h
    · have := h.length; omega
  obtain ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T⟩ :=
    hC.lemma_4_25 a tu.root L u R v (tu.hA ▸ tu.can) tu.max hvl hτu hr
  have hY : Y = L' ++ (D₃ ++ v' ++ E₃) ++ R' := by
    rw [tu.hB, T.hres]; simp only [List.append_assoc]
  have sD₁ : Short C C.S D₁ := side_short hC ⟨D₁, D₂, D₃, T.triD, Or.inl rfl⟩
  have sE₂ : Short C C.S E₂ := side_short hC ⟨E₁, E₂, E₃, T.triE, Or.inr (Or.inl rfl)⟩
  have hτw : C.τ * b.length ≤ w.length :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hw3
  obtain ⟨P₁, T₁, T₂, S₁, Mw, hP₁, hS₁, hZ, sT₁, sT₂⟩ := hcut X Z P w S b vw tw hτw hout
  have hfa := compl_fracPower tu.compl
  have hfb := compl_fracPower tw.compl
  have hlu : (C.τ + 1 + 2 * C.S) * a.length ≤ u.length :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hu4
  have hlw : (C.τ + 1 + C.S) * b.length ≤ w.length :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hw3
  rcases lt_trichotomy L.length P.length with hlt | heq | hgt
  · obtain ⟨y, c, q, M, hu, hw, hP, hR, hca, hcb⟩ :=
      two_occ hC tu.hA tw.hA hlt tu.max tw.max tu.root hfa tw.root hfb
    left
    exact (anchor_of_cuts_left (k₁ := 2 * C.S) (k₂ := C.S) tw.hA hu hw hP hR hca hcb hfa hfb
      tu.root tw.root T.hR hY sE₂ hP₁ (by rw [hZ, List.append_assoc]) sT₁ hlu hlw).mono
      (by omega) (by omega)
  · exfalso
    have e : L ++ (u ++ R) = P ++ (w ++ S) := by
      rw [← List.append_assoc, ← tu.hA, tw.hA, List.append_assoc]
    obtain ⟨hLP, he⟩ := List.append_inj e heq
    subst hLP
    rcases List.append_eq_append_iff.mp he with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · have := (tu.max.2 [] a' L S (by simp) h2 ⟨b, tw.root, by
        rw [List.nil_append, ← h1]; exact hfb⟩).2
      subst this
      exact hne ⟨rfl, by rw [h1, List.append_nil]⟩
    · have := (tw.max.2 [] c' L R (by simp) h2 ⟨a, tu.root, by
        rw [List.nil_append, ← h1]; exact hfa⟩).2
      subst this
      exact hne ⟨rfl, by rw [h1, List.append_nil]⟩
  · obtain ⟨y, c, q, M, hw, hu, hL, hS, hcb, hca⟩ :=
      two_occ hC tw.hA tu.hA hgt tw.max tu.max tw.root hfb tu.root hfa
    right
    exact (anchor_of_cuts_left (k₁ := C.S) (k₂ := 2 * C.S) tu.hA hw hu hL hS hcb hca hfb hfa
      tw.root tu.root hS₁ (by rw [hZ]) sT₂ T.hL (by rw [hY, List.append_assoc]) sD₁ hlw hlu).mono
      (by omega) (by omega)

theorem gapAnchorOut_ctxR {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 2 ≤ τ)
    (hτn : τ ≤ n) (K : ℚ) : GapAnchorOut (ctxR T) K := by
  have H := hyps T (by omega) hτ hτn
  exact gapAnchorOut_of H.1 H.2.2 (show 1 ≤ τ by omega)
    (fun _ _ _ _ _ _ _ t hτw hout =>
      cuts_outside_ctxR T (by omega) (by omega) hτn t hτw hout) K

end Cut34

end BurnsideOdd
