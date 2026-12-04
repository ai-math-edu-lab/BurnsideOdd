import BurnsideOdd.GenTurn
import BurnsideOdd.Prop454

namespace BurnsideOdd

variable {α ι : Type*}

open RankCtx in
theorem invG_turn_right {C : RankCtx α} (hC : C.Axioms)
    {a L u R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α} (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {Q y N₁ : List α} {cr : Bool}
    {t : List (ι × List α × List α)} (ht : t ≠ []) (hQ : Q ≠ [])
    (hQy : Q ++ y = L ++ u) (hR : R = N₁ ++ flat t) (hsep : C.Sep N₁)
    (hi : InvG C Q (y ++ N₁) y cr t) (hSle : C.S ≤ C.τ + 1) :
    ∃ Mr, Mr ≠ [] ∧ N₁ = E₂ ++ Mr ∧ R' = Mr ++ flat t ∧ ∃ x' A qj cj,
      v' = qj ++ cj ∧ cj ++ E₃ ++ Mr = A ++ x' ∧
      cj.length < (C.τ + 1) * (winv C.inv a).length ∧ (cr = false → cj = []) ∧
      ∀ pre H yp', pre ++ H = (L' ++ D₃ ++ v' ++ E₃) ++ Mr →
        (pre ≠ [] → ∃ M, H = yp' ++ M ++ x' ∧ C.Sep M) → InvG C pre H yp' false t := by
  cases t with
  | nil => exact absurd rfl ht
  | cons p t =>
    obtain ⟨ℓj, kj, Gj⟩ := p
    simp only [InvG] at hi
    obtain ⟨xj, yj, crj, hcore, hN₂, hM, hN₁j, hcrj, hij⟩ := hi
    have hcore' : C.CoreG ((L ++ u) ++ N₁) kj (Gj ++ flat t) xj yj (crj.toNat + cr.toNat) := by
      have e : (L ++ u) ++ N₁ = Q ++ (y ++ N₁) := by
        rw [← hQy]
        simp [List.append_assoc]
      rw [e, Nat.add_comm]
      exact hcore
    have hiso : cr = false → ∃ M, N₁ = M ++ xj ∧ C.Sep M := by
      intro hcr
      obtain ⟨M, hyM, hsM⟩ := hM hQ hcr
      refine ⟨M, ?_, hsM⟩
      have h3 : y ++ N₁ = y ++ (M ++ xj) := by
        rw [hyM]
        simp [List.append_assoc]
      exact List.append_cancel_left h3
    have hR2 : R = N₁ ++ (kj ++ (Gj ++ flat t)) := by
      rw [hR]
      simp [flat, List.append_assoc]
    obtain ⟨Mr, hMr, hN₁E, hR', x', A, qj, cj, hcoren, hvq, hdec, hcj, hcj0⟩ :=
      hC.turnG_right ha hA hmax hv h1 h2 T hv' hR2 hsep hcore' hiso hSle
    refine ⟨Mr, hMr, hN₁E, by rw [hR']; simp [flat, List.append_assoc], x', A, qj, cj, hvq,
      hdec, hcj, hcj0, ?_⟩
    intro pre H yp' hpH hsepM
    simp only [InvG]
    have e0 : false.toNat + crj.toNat = crj.toNat := by simp
    refine ⟨x', yj, crj, ?_, ?_, fun hp _ => hsepM hp, hN₁j, hcrj, ?_⟩
    · rw [hpH, e0]
      exact hcoren
    · intro hp
      obtain ⟨M, hH, hsM⟩ := hsepM hp
      exact ⟨yp' ++ M, hH, hsM.mono ⟨yp', [], by simp⟩⟩
    · exact invG_change_left C t (Q ++ (y ++ N₁) ++ kj) (pre ++ H ++ kj) Gj yj
        (Q ++ (y ++ N₁)) (pre ++ H) kj crj (hC.coreG_ne_nil hcore) rfl rfl hij

open RankCtx in
theorem invG_step_head {C : RankCtx α} (hC : C.Axioms) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {pre g yp k G pp kp xp : List α} {cl : Bool} {c : ℕ} (ℓ : ι)
    {t : List (ι × List α × List α)}
    (hcan : pre ++ g ++ flat ((ℓ, k, G) :: t) ∈ C.Can)
    (hinv : InvG C pre g yp cl ((ℓ, k, G) :: t))
    (hprev : pre ≠ [] → pre = pp ++ kp ∧
      C.CoreG pp kp (g ++ flat ((ℓ, k, G) :: t)) xp yp (c + cl.toNat)) :
    ∃ H, C.turnAt (pre ++ g) k (G ++ flat t) = pre ++ H ++ flat t ∧
      C.turnAt (pre ++ g) k (G ++ flat t) ∈ C.Can ∧
      ∃ yp', InvG C pre H yp' false t ∧
        (pre ≠ [] → C.CoreG pp kp (H ++ flat t) xp yp' c ∧
          (t ≠ [] → ∃ N₁', H = yp' ++ N₁' ∧ C.Sep N₁')) := by
  simp only [InvG] at hinv
  obtain ⟨x, y, cr, hcore, hN₂, hM, hN₁, hcr, hi⟩ := hinv
  have hA : (pre ++ g) ++ k ++ (G ++ flat t) ∈ C.Can := by
    rw [flat_cons_assoc pre g k G ℓ t]
    exact hcan
  obtain ⟨P₁, S₁, a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', hP, hS, hA', hmax, ha, hv, h1,
    h2, T, hres, hcanres, hfv', hvlong, hv'⟩ := hC.turnG hτS hA hcore
  have hc₀ := hC.root_inv a ha
  have hkne := hC.coreG_ne_nil hcore
  have hleft : ∃ Ml, L' = pre ++ Ml ∧ (pre ≠ [] → ∃ y' A ch qh,
      C.CoreG pp kp (Ml ++ (D₃ ++ v' ++ E₃ ++ R')) xp y' c ∧ v' = ch ++ qh ∧
      Ml ++ D₃ ++ ch = y' ++ A ∧ ch.length < (C.τ + 1) * (winv C.inv a).length ∧
      (cl = false → ch = [])) := by
    by_cases hpre : pre = []
    · exact ⟨L', by simp [hpre], fun h => absurd hpre h⟩
    · obtain ⟨N₂, hg, hsep⟩ := hN₂ hpre
      obtain ⟨hppk, hcp⟩ := hprev hpre
      have hP₁ : P₁ = (pp ++ kp) ++ N₂ := by
        have h3 : ((pp ++ kp) ++ N₂) ++ x = P₁ ++ x := by
          rw [← hP, hg, hppk]
          simp [List.append_assoc]
        exact (List.append_cancel_right h3).symm
      have hcp' : C.CoreG pp kp (N₂ ++ ((x ++ k ++ y) ++ S₁)) xp yp (c + cl.toNat) := by
        have e : N₂ ++ ((x ++ k ++ y) ++ S₁) = g ++ flat ((ℓ, k, G) :: t) := by
          have e2 : flat ((ℓ, k, G) :: t) = k ++ (G ++ flat t) := by
            simp [flat, List.append_assoc]
          rw [e2, hS, hg]
          simp [List.append_assoc]
        rw [e]
        exact hcp
      have hiso : cl = false → ∃ M, N₂ = yp ++ M ∧ C.Sep M := by
        intro hcl
        obtain ⟨M, hgM, hsM⟩ := hM hpre hcl
        refine ⟨M, ?_, hsM⟩
        have h3 : N₂ ++ x = (yp ++ M) ++ x := by rw [← hg, hgM]
        exact List.append_cancel_right h3
      obtain ⟨Ml, hMl, hN₂D, hL', y', A, ch, qh, hcn, hvch, hdec, hch, hch0⟩ :=
        hC.turnG_left ha hA' hmax hv h1 h2 T hv' hP₁ hsep hcp' hiso hSle
      exact ⟨Ml, by rw [hL', hppk], fun _ => ⟨y', A, ch, qh, hcn, hvch, hdec, hch, hch0⟩⟩
  have hright : ∃ Mr, R' = Mr ++ flat t ∧ (t ≠ [] → ∃ x' A qj cj,
      v' = qj ++ cj ∧ cj ++ E₃ ++ Mr = A ++ x' ∧
      cj.length < (C.τ + 1) * (winv C.inv a).length ∧ (cr = false → cj = []) ∧
      ∀ pre₀ H yp', pre₀ ++ H = (L' ++ D₃ ++ v' ++ E₃) ++ Mr →
        (pre₀ ≠ [] → ∃ M, H = yp' ++ M ++ x' ∧ C.Sep M) → InvG C pre₀ H yp' false t) := by
    by_cases ht : t = []
    · exact ⟨R', by simp [ht, flat], fun h => absurd ht h⟩
    · obtain ⟨N₁, hG, hsep⟩ := hN₁ ht
      have hS₁ : S₁ = N₁ ++ flat t := by
        have h3 : y ++ (N₁ ++ flat t) = y ++ S₁ := by
          rw [← hS, hG]
          simp [List.append_assoc]
        exact (List.append_cancel_left h3).symm
      rw [hG] at hi
      have hQy : (pre ++ g ++ k) ++ y = P₁ ++ (x ++ k ++ y) := by
        rw [hP]
        simp [List.append_assoc]
      obtain ⟨Mr, -, -, hR', x', A, qj, cj, hvq, hdec, hcj, hcj0, hall⟩ :=
        invG_turn_right hC ha hA' hmax hv h1 h2 T hv' ht (by simp [hkne]) hQy hS₁ hsep hi hSle
      exact ⟨Mr, hR', fun _ => ⟨x', A, qj, cj, hvq, hdec, hcj, hcj0, hall⟩⟩
  obtain ⟨Ml, hL', hl⟩ := hleft
  obtain ⟨Mr, hR', hr⟩ := hright
  refine ⟨Ml ++ D₃ ++ v' ++ E₃ ++ Mr, by rw [hres, hL', hR']; simp [List.append_assoc],
    by rw [hcanres]; exact hC.can_mem _, ?_⟩
  have hpH : pre ++ (Ml ++ D₃ ++ v' ++ E₃ ++ Mr) = (L' ++ D₃ ++ v' ++ E₃) ++ Mr := by
    rw [hL']
    simp [List.append_assoc]
  by_cases hpre : pre = []
  · refine ⟨[], ?_, fun h => absurd hpre h⟩
    by_cases ht : t = []
    · subst ht
      simp only [InvG]
    · obtain ⟨x', A', qj, cj, -, -, -, -, hall⟩ := hr ht
      exact hall pre _ [] hpH (fun h => absurd hpre h)
  · obtain ⟨y', A, ch, qh, hcn, hvch, hdec, hch, hch0⟩ := hl hpre
    have hcn' : C.CoreG pp kp ((Ml ++ D₃ ++ v' ++ E₃ ++ Mr) ++ flat t) xp y' c := by
      have e : (Ml ++ D₃ ++ v' ++ E₃ ++ Mr) ++ flat t = Ml ++ (D₃ ++ v' ++ E₃ ++ R') := by
        rw [hR']
        simp [List.append_assoc]
      rw [e]
      exact hcn
    by_cases ht : t = []
    · subst ht
      exact ⟨y', by simp only [InvG], fun _ => ⟨hcn', fun h => absurd rfl h⟩⟩
    · obtain ⟨x', A', qj, cj, hvq, hdecr, hcj, hcj0, hall⟩ := hr ht
      have hwla : (winv C.inv a).length = a.length := winv_length _ _
      have e1 : (C.τ + 1) * a.length = C.τ * a.length + a.length := by ring
      have hB : C.S * a.length ≤ C.τ * a.length + 2 * a.length := by
        have h0 := Nat.mul_le_mul_right a.length hSle
        have e : (C.τ + 1) * a.length = C.τ * a.length + a.length := by ring
        omega
      rw [hwla, e1] at hch hcj
      rw [e1] at hvlong
      have hbudget : ch.length + cj.length + C.S * (winv C.inv a).length ≤ v'.length := by
        rw [hwla]
        exact sep_budget cl cr hB hch (fun h => by rw [hch0 h]; rfl) hcj
          (fun h => by rw [hcj0 h]; rfl) hvlong
      obtain ⟨w, hqh, hwf, hwl⟩ := hC.sep_in_remainder hc₀ hfv' hbudget hvch hvq
      have hH : Ml ++ D₃ ++ v' ++ E₃ ++ Mr = y' ++ (A ++ w ++ A') ++ x' := by
        have e1 : Ml ++ D₃ ++ v' ++ E₃ ++ Mr = (Ml ++ D₃ ++ ch) ++ w ++ (cj ++ E₃ ++ Mr) := by
          rw [hvch, hqh]
          simp [List.append_assoc]
        rw [e1, hdec, hdecr]
        simp [List.append_assoc]
      have hsM : C.Sep (A ++ w ++ A') := ⟨w, winv C.inv a, hc₀, hwf, ⟨A, A', rfl⟩, hwl⟩
      exact ⟨y', hall pre _ y' hpH (fun _ => ⟨A ++ w ++ A', hH, hsM⟩), fun _ => ⟨hcn', fun _ =>
        ⟨(A ++ w ++ A') ++ x', by rw [hH]; simp [List.append_assoc],
          hsM.mono ⟨[], x', by simp⟩⟩⟩⟩

def Prev (C : RankCtx α) (pre g yp : List α) (cl : Bool) (t : List (ι × List α × List α))
    (pp kp xp : List α) (c : ℕ) : Prop :=
  pre ≠ [] → pre = pp ++ kp ∧ C.CoreG pp kp (g ++ flat t) xp yp (c + cl.toNat) ∧
    (t ≠ [] → ∃ N₁, g = yp ++ N₁ ∧ C.Sep N₁)

theorem invG_step [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S)
    (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2) (ℓ : ι) :
    ∀ (t : List (ι × List α × List α)) (pre g yp pp kp xp : List α) (cl : Bool) (c : ℕ),
      pre ++ g ++ flat t ∈ C.Can → InvG C pre g yp cl t → Prev C pre g yp cl t pp kp xp c →
      Shape C ℓ pre g t ∧ turnWord C ℓ pre g t ∈ C.Can ∧
      ∃ yp' cl', InvG C pre (stepAux C ℓ pre g t).1 yp' cl' (stepAux C ℓ pre g t).2 ∧
        ((stepAux C ℓ pre g t).2 = [] → cl' = false) ∧
        Prev C pre (stepAux C ℓ pre g t).1 yp' cl' (stepAux C ℓ pre g t).2 pp kp xp c := by
  intro t
  induction t with
  | nil =>
    intro pre g yp pp kp xp cl c hcan _ hprev
    refine ⟨by simp only [Shape], by simpa [turnWord, flat] using hcan, yp, false, trivial,
      fun _ => rfl, ?_⟩
    intro hp
    obtain ⟨h1, h2, -⟩ := hprev hp
    exact ⟨h1, h2.mono (by simp), fun h => absurd rfl h⟩
  | cons p t ih =>
    obtain ⟨ℓ', k, G⟩ := p
    intro pre g yp pp kp xp cl c hcan hinv hprev
    by_cases hℓ : ℓ' = ℓ
    · subst hℓ
      obtain ⟨H, hH, hmem, yp', hInv, hpr⟩ := invG_step_head hC hSle hτS ℓ' hcan hinv
        (fun hp => ⟨(hprev hp).1, (hprev hp).2.1⟩)
      have hgap : gapOf C pre g k G t = H := by
        unfold gapOf
        rw [hH, drop_take_mid]
      rw [stepAux_head, hgap]
      refine ⟨by simp only [Shape, ↓reduceIte]; exact ⟨H, hH⟩,
        by simp only [turnWord, ↓reduceIte]; exact hmem, yp', false, hInv, fun _ => rfl, ?_⟩
      intro hp
      obtain ⟨h1, h2⟩ := hpr hp
      exact ⟨(hprev hp).1, h1.mono (by simp), h2⟩
    · simp only [InvG] at hinv
      obtain ⟨x, y, cr, hcore, hN₂, hM, hN₁, hcr, hi⟩ := hinv
      have hkne := hC.coreG_ne_nil hcore
      have hne : pre ++ g ++ k ≠ [] := by simp [hkne]
      have hcan' : (pre ++ g ++ k) ++ G ++ flat t ∈ C.Can := by
        rw [flat_cons_assoc' pre g k G ℓ' t]
        exact hcan
      obtain ⟨hshape, hmem, y'', cr', hInv', hnil', hprevout⟩ :=
        ih (pre ++ g ++ k) G y (pre ++ g) k x cr cl.toNat hcan' hi (fun _ => ⟨rfl, hcore, hN₁⟩)
      obtain ⟨-, hcore'', hN₁''⟩ := hprevout hne
      rw [stepAux_tail C hℓ]
      refine ⟨by simp only [Shape, hℓ, ↓reduceIte]; exact hshape,
        by simp only [turnWord, hℓ, ↓reduceIte]; exact hmem, yp, cl, ?_,
        fun h => absurd h (by simp), ?_⟩
      · simp only [InvG]
        exact ⟨x, y'', cr', hcore'', hN₂, hM, hN₁'', hnil', hInv'⟩
      · intro hp
        obtain ⟨hppk, hcp, hN₁h⟩ := hprev hp
        obtain ⟨Nh, hg, hsNh⟩ := hN₁h (by simp)
        refine ⟨hppk, ?_, fun _ => ⟨Nh, hg, hsNh⟩⟩
        have hcp2 : C.CoreG pp kp (yp ++ Nh ++ flat ((ℓ', k, G) :: t)) xp yp (c + cl.toNat) := by
          rw [← hg]
          exact hcp
        have hcp3 := hcp2.change_right (X' := flat ((ℓ', k, (stepAux C ℓ (pre ++ g ++ k) G t).1) ::
          (stepAux C ℓ (pre ++ g ++ k) G t).2)) (hC.sep_ne_nil hS1 hsNh)
        rw [← hg] at hcp3
        exact hcp3

def TState.InvG (C : RankCtx α) (s : TState ι α) : Prop :=
  s.word ∈ C.Can ∧ ∃ yp cl, BurnsideOdd.InvG C [] s.head yp cl s.tail

theorem TState.invG_step [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S)
    (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2)
    (ℓ : ι) (s : TState ι α) (h : s.InvG C) : (s.step C ℓ).InvG C := by
  obtain ⟨hw, yp, cl, hi⟩ := h
  have hcan : [] ++ s.head ++ flat s.tail ∈ C.Can := by simpa [TState.word] using hw
  obtain ⟨hshape, hmem, yp', cl', hInv', -, -⟩ :=
    BurnsideOdd.invG_step hC hS1 hSle hτS ℓ s.tail [] s.head yp [] [] [] cl 0 hcan hi (fun h => absurd rfl h)
  constructor
  · rw [TState.step_word C ℓ s hshape]
    exact hmem
  · exact ⟨yp', cl', hInv'⟩

theorem TState.invG_run [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S)
    (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2)
    (σ : List ι) : ∀ s : TState ι α, s.InvG C → (s.run C σ).InvG C := by
  induction σ with
  | nil =>
    intro s h
    exact h
  | cons i σ ih =>
    intro s h
    exact ih (s.step C i) (TState.invG_step hC hS1 hSle hτS i s h)

end BurnsideOdd
