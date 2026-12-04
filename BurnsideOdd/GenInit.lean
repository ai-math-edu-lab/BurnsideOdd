import BurnsideOdd.GenProp454

namespace BurnsideOdd

variable {α ι : Type*}

namespace RankCtx

variable {C : RankCtx α}

theorem Axioms.pair_sep (hC : C.Axioms) {P up y S N₁ N₂ x' k' rest a a' : List α}
    (hM : C.MaxOcc P (up ++ y) S) (hS : S = N₁ ++ (k' ++ rest))
    (ha : a ∈ C.Root) (hfa : FracPower a (up ++ y))
    (hy : C.S * a.length + (C.τ + 1) * a.length ≤ y.length)
    (ha' : a' ∈ C.Root) (hfa' : FracPower a' (x' ++ k')) (hk' : k' ≠ [])
    (hx' : C.S * a'.length + (C.τ + 1) * a'.length ≤ x'.length) (hG : y ++ N₁ = N₂ ++ x') :
    C.Sep N₁ ∧ C.Sep N₂ := by
  obtain ⟨na, hna⟩ := hfa
  obtain ⟨na', hna'⟩ := hfa'
  rcases List.append_eq_append_iff.mp hG with ⟨m, hN₂, hN₁⟩ | ⟨c, hyc, hxc⟩
  · constructor
    · have i1 : x' <:+: x' ++ k' := ⟨[], k', by simp⟩
      exact ⟨x', a', ha', ⟨na', i1.trans hna'⟩, ⟨m, [], by rw [hN₁]; simp⟩, by omega⟩
    · have i1 : y <:+: up ++ y := ⟨up, [], by simp⟩
      exact ⟨y, a, ha, ⟨na, i1.trans hna⟩, ⟨[], m, by rw [hN₂]; simp⟩, by omega⟩
  · have eu : (up ++ N₂) ++ c = up ++ y := by
      rw [hyc]
      simp [List.append_assoc]
    have ex : c ++ (N₁ ++ k') = x' ++ k' := by
      rw [hxc]
      simp [List.append_assoc]
    have hM' : C.MaxOcc P ((up ++ N₂) ++ c) ((N₁ ++ k') ++ rest) := by
      have e' : (N₁ ++ k') ++ rest = S := by
        rw [hS]
        simp [List.append_assoc]
      rw [eu, e']
      exact hM
    have hza : FracPower a ((up ++ N₂) ++ c) := by
      rw [eu]
      exact ⟨na, hna⟩
    have hub : FracPower a' (c ++ (N₁ ++ k')) := by
      rw [ex]
      exact ⟨na', hna'⟩
    have hov := (hC.overlap_lt hM' (by simp [hk']) ha hza ha' hub).2
    have h4 : (C.τ + 1) * min a.length a'.length ≤ (C.τ + 1) * a.length :=
      Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
    have h5 : (C.τ + 1) * min a.length a'.length ≤ (C.τ + 1) * a'.length :=
      Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
    have hly := congrArg List.length hyc
    have hlx := congrArg List.length hxc
    rw [List.length_append] at hly hlx
    constructor
    · have i1 : N₁ <:+: x' ++ k' := ⟨c, k', by rw [hxc]⟩
      exact ⟨N₁, a', ha', ⟨na', i1.trans hna'⟩, List.infix_refl _, by omega⟩
    · have i1 : N₂ <:+: up ++ y := ⟨up, c, by rw [hyc]; simp [List.append_assoc]⟩
      exact ⟨N₂, a, ha, ⟨na, i1.trans hna⟩, List.infix_refl _, by omega⟩

theorem Axioms.core_ne_nil (hC : C.Axioms) {a k : List α} (ha : a ∈ C.Root)
    (hk : (C.τ + 1) * a.length ≤ k.length) : k ≠ [] := by
  have hal := (hC.root_primitive a ha).length_pos
  intro h0
  rw [h0, List.length_nil] at hk
  have h2 : a.length ≤ (C.τ + 1) * a.length := Nat.le_mul_of_pos_left _ (by omega)
  omega

end RankCtx

def InitG (C : RankCtx α) : List α → List α → List (ι × List α × List α) → Prop
  | _, _, [] => True
  | pre, g, (_, k, G) :: t =>
    (∃ x y P₁ S₁ a v, pre ++ g = P₁ ++ x ∧ G ++ flat t = y ++ S₁ ∧
      C.MaxOcc P₁ (x ++ k ++ y) S₁ ∧ a ∈ C.Root ∧ C.IsCompl a (x ++ k ++ y) v ∧
      (C.τ + 1) * a.length ≤ k.length ∧
      (x ++ k ++ y).length + (4 * C.S + 3 * C.τ + 4) * a.length ≤ C.n * a.length ∧
      (pre ≠ [] → C.S * a.length + (C.τ + 1) * a.length ≤ x.length ∧ x <:+ g) ∧
      (t ≠ [] → C.S * a.length + (C.τ + 1) * a.length ≤ y.length ∧ y <+: G)) ∧
    InitG C (pre ++ g ++ k) G t

def PrevM (C : RankCtx α) (g yp W : List α) : Prop :=
  ∃ Pp up b Sp, C.MaxOcc Pp (up ++ yp) Sp ∧ W = yp ++ Sp ∧ b ∈ C.Root ∧
    FracPower b (up ++ yp) ∧ C.S * b.length + (C.τ + 1) * b.length ≤ yp.length ∧ yp <+: g

theorem invG_of_initG {C : RankCtx α} (hC : C.Axioms) :
    ∀ (t : List (ι × List α × List α)) (pre g yp : List α) (cl : Bool), InitG C pre g t →
      (pre ≠ [] → cl = true ∧ PrevM C g yp (g ++ flat t)) → InvG C pre g yp cl t := by
  intro t
  induction t with
  | nil =>
    intro pre g yp cl _ _
    simp only [InvG]
  | cons p t ih =>
    obtain ⟨ℓ, k, G⟩ := p
    intro pre g yp cl hinit hprev
    simp only [InitG] at hinit
    obtain ⟨⟨x, y, P₁, S₁, a, v, hP, hS, hM, ha, hv, hk, hbud, hx, hy⟩, hrest⟩ := hinit
    have hfu := RankCtx.IsCompl.fracPower hv
    have hkne := hC.core_ne_nil ha hk
    have hcoreG : ∀ cr : Bool, C.CoreG (pre ++ g) k (G ++ flat t) x y (cl.toNat + cr.toNat) := by
      intro cr
      have h1 : cl.toNat + cr.toNat ≤ 2 := by cases cl <;> cases cr <;> decide
      have h2 := Nat.mul_le_mul_right (C.S * a.length + (C.τ + 1) * a.length) h1
      have e : (4 * C.S + 3 * C.τ + 4) * a.length = 2 * (C.S * a.length + (C.τ + 1) * a.length) +
          (2 * (C.S * a.length) + (C.τ + 2) * a.length) := by ring
      exact ⟨P₁, S₁, a, v, hP, hS, hM, ha, hv, hk, by omega⟩
    have hN₂c : pre ≠ [] → ∃ N₂, g = N₂ ++ x ∧ C.Sep N₂ := by
      intro hp
      obtain ⟨-, Pp, up, b, Sp, hMp, hW, hb, hfb, hypl, N₁p, hgp⟩ := hprev hp
      obtain ⟨hxl, N₂, hgN⟩ := hx hp
      have hSp : Sp = N₁p ++ (k ++ (G ++ flat t)) := by
        have h3 : yp ++ (N₁p ++ (k ++ (G ++ flat t))) = yp ++ Sp := by
          rw [← hW, ← hgp]
          simp [flat, List.append_assoc]
        exact (List.append_cancel_left h3).symm
      have hfxk : FracPower a (x ++ k) := by
        obtain ⟨nu, hnu⟩ := hfu
        have i1 : x ++ k <:+: x ++ k ++ y := ⟨[], y, by simp⟩
        exact ⟨nu, i1.trans hnu⟩
      exact ⟨N₂, hgN.symm,
        (hC.pair_sep hMp hSp hb hfb hypl ha hfxk hkne hxl (hgp.trans hgN.symm)).2⟩
    have hMc : pre ≠ [] → cl = false → ∃ M, g = yp ++ M ++ x ∧ C.Sep M := by
      intro hp hcl
      exact Bool.noConfusion (hcl.symm.trans (hprev hp).1)
    simp only [InvG]
    cases t with
    | nil =>
      exact ⟨x, y, false, hcoreG false, hN₂c, hMc, fun h => absurd rfl h, fun _ => rfl,
        by simp only [InvG]⟩
    | cons p' t' =>
      obtain ⟨ℓ', k', G'⟩ := p'
      obtain ⟨hyl, N₁, hGN⟩ := hy (by simp)
      have hrest0 := hrest
      simp only [InitG] at hrest
      obtain ⟨⟨x', y', P₁', S₁', a', v', hP', hS', hM', ha', hv', hk', -, hx', -⟩, -⟩ := hrest
      obtain ⟨hxl', N₂', hGN'⟩ := hx' (by simp [hkne])
      have hS₁ : S₁ = N₁ ++ (k' ++ (G' ++ flat t')) := by
        have h3 : y ++ (N₁ ++ (k' ++ (G' ++ flat t'))) = y ++ S₁ := by
          rw [← hS, ← hGN]
          simp [flat, List.append_assoc]
        exact (List.append_cancel_left h3).symm
      have hfxk' : FracPower a' (x' ++ k') := by
        obtain ⟨nu, hnu⟩ := RankCtx.IsCompl.fracPower hv'
        have i1 : x' ++ k' <:+: x' ++ k' ++ y' := ⟨[], y', by simp⟩
        exact ⟨nu, i1.trans hnu⟩
      have hM2 : C.MaxOcc P₁ ((x ++ k) ++ y) S₁ := hM
      have hsN₁ := (hC.pair_sep hM2 hS₁ ha hfu hyl ha' hfxk' (hC.core_ne_nil ha' hk') hxl'
        (hGN.trans hGN'.symm)).1
      refine ⟨x, y, true, hcoreG true, hN₂c, hMc, fun _ => ⟨N₁, hGN.symm, hsN₁⟩,
        fun h => absurd h (by simp), ?_⟩
      exact ih (pre ++ g ++ k) G y true hrest0
        (fun _ => ⟨rfl, P₁, x ++ k, a, S₁, hM2, hS, ha, hfu, hyl, ⟨N₁, hGN⟩⟩)

def TState.InitG (C : RankCtx α) (s : TState ι α) : Prop :=
  s.word ∈ C.Can ∧ BurnsideOdd.InitG C [] s.head s.tail

theorem TState.invG_of_initG {C : RankCtx α} (hC : C.Axioms) (s : TState ι α)
    (h : s.InitG C) : s.InvG C :=
  ⟨h.1, [], false, BurnsideOdd.invG_of_initG hC s.tail [] s.head [] false h.2
    (fun hp => absurd rfl hp)⟩

theorem TState.run_perm_of_initG [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {l₁ l₂ : List ι} (h : l₁.Perm l₂) (hnd : l₁.Nodup) (s : TState ι α)
    (hs : s.InitG C) : s.run C l₁ = s.run C l₂ :=
  TState.run_perm_of_invG hC hS1 hSle hτS h hnd s (s.invG_of_initG hC hs)

end BurnsideOdd
