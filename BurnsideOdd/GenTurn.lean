import BurnsideOdd.GenInv

namespace BurnsideOdd

variable {α ι : Type*}

namespace RankCtx

variable {C : RankCtx α} {a L u R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem Axioms.turnG (hC : C.Axioms) (hτS : C.τ ≤ 2 * C.S + 2) {P k S x y : List α} {c : ℕ}
    (hA : P ++ k ++ S ∈ C.Can) (h : C.CoreG P k S x y c) :
    ∃ P₁ S₁ a v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', P = P₁ ++ x ∧ S = y ++ S₁ ∧
      P₁ ++ (x ++ k ++ y) ++ S₁ ∈ C.Can ∧ C.MaxOcc P₁ (x ++ k ++ y) S₁ ∧ a ∈ C.Root ∧
      C.IsCompl a (x ++ k ++ y) v ∧
      C.τ * a.length ≤ (x ++ k ++ y).length ∧ (x ++ k ++ y).length < C.n * a.length ∧
      C.Type2 P₁ S₁ v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' ∧
      C.turnAt P k S = L' ++ D₃ ++ v' ++ E₃ ++ R' ∧
      C.turnAt P k S = C.can (P₁ ++ v ++ S₁) ∧
      FracPower (winv C.inv a) v' ∧
      c * (C.S * a.length + (C.τ + 1) * a.length) + C.τ * a.length + 2 * a.length <
        v'.length ∧
      (C.τ + 1) * a.length ≤ v'.length := by
  obtain ⟨P₁, S₁, a, v, hP, hS, hM, ha, hv, hk, hbud⟩ := h
  have hτ := hC.tau_pos ha
  have hal := (hC.root_primitive a ha).length_pos
  have hTm : a.length ≤ C.τ * a.length := Nat.le_mul_of_pos_left _ hτ
  have e1 : (C.τ + 1) * a.length = C.τ * a.length + a.length := by ring
  have e2 : (C.τ + 2) * a.length = C.τ * a.length + 2 * a.length := by ring
  have hτS' : C.τ * a.length ≤ 2 * (C.S * a.length) + 2 * a.length := by
    have h0 := Nat.mul_le_mul_right a.length hτS
    have e : (2 * C.S + 2) * a.length = 2 * (C.S * a.length) + 2 * a.length := by ring
    omega
  have hul : k.length ≤ (x ++ k ++ y).length := by
    simp only [List.length_append]
    omega
  have hA' : P₁ ++ (x ++ k ++ y) ++ S₁ ∈ C.Can := by
    have e : P₁ ++ (x ++ k ++ y) ++ S₁ = P ++ k ++ S := by
      rw [hP, hS]
      simp [List.append_assoc]
    rw [e]
    exact hA
  have h25a : C.τ * a.length ≤ (x ++ k ++ y).length := by omega
  have h25b : (x ++ k ++ y).length + 2 * (C.τ * a.length) ≤ C.n * a.length := by omega
  obtain ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T⟩ :=
    hC.lemma_4_25 a ha P₁ (x ++ k ++ y) S₁ v hA' hM hv h25a h25b
  have hfu := IsCompl.fracPower hv
  have et : C.turnAt P k S = C.can (P₁ ++ v ++ S₁) := by
    rw [hP, hS]
    exact hC.turnAt_of_maxOcc ha (fracPower_core hfu) hk hM ha hv
  have hcost := hC.cost_remainder ha hv T
  have hlenv := hv.length
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  refine ⟨P₁, S₁, a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', hP, hS, hA', hM, ha, hv, h25a,
    by omega, T, ?_, et, ⟨C.n, hv'v.trans hvb.isInfix⟩, by omega, by omega⟩
  rw [et, T.hres]

theorem Axioms.turnG_left (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {pp kp xp yp N₂ : List α} {c : ℕ} {cl : Bool}
    (hL : L = (pp ++ kp) ++ N₂) (hsep : C.Sep N₂)
    (hcore : C.CoreG pp kp (N₂ ++ (u ++ R)) xp yp (c + cl.toNat))
    (hiso : cl = false → ∃ M, N₂ = yp ++ M ∧ C.Sep M) (hSle : C.S ≤ C.τ + 1) :
    ∃ Ml, Ml ≠ [] ∧ N₂ = Ml ++ D₁ ∧ L' = (pp ++ kp) ++ Ml ∧
      ∃ y' A ch qh, C.CoreG pp kp (Ml ++ (D₃ ++ v' ++ E₃ ++ R')) xp y' c ∧
        v' = ch ++ qh ∧ Ml ++ D₃ ++ ch = y' ++ A ∧
        ch.length < (C.τ + 1) * (winv C.inv a).length ∧ (cl = false → ch = []) := by
  have hc₀pos : 0 < (C.τ + 1) * (winv C.inv a).length :=
    Nat.mul_pos (by omega) (hC.root_primitive _ (hC.root_inv a ha)).length_pos
  obtain ⟨Ph, Sh, b, vb, hpp, hS, hMo, hb, hvb, hk, hbud⟩ := hcore
  subst hpp
  cases cl with
  | true =>
    have hbud' : (xp ++ kp ++ yp).length + (c + 1) * (C.S * b.length + (C.τ + 1) * b.length) +
        (2 * (C.S * b.length) + (C.τ + 2) * b.length) ≤ C.n * b.length := by
      simpa only [Bool.toNat_true] using hbud
    obtain ⟨Ml, hMl, hN₂, hL', y', S', A, ch, qh, hB, hMn, hlen, hvch, hdec, hch⟩ :=
      hC.after_left ha hA hmax hv h1 h2 T hv' hL hsep hMo hS.symm hb
        (IsCompl.fracPower hvb) hk hSle
    refine ⟨Ml, hMl, hN₂, hL', y', A, ch, qh, ?_, hvch, hdec, hch, fun h => Bool.noConfusion h⟩
    exact hC.coreG_grow hb hvb hk hbud' rfl hB hMn (by
      simp only [List.length_append]
      omega)
  | false =>
    have hbud' : (xp ++ kp ++ yp).length + c * (C.S * b.length + (C.τ + 1) * b.length) +
        (2 * (C.S * b.length) + (C.τ + 2) * b.length) ≤ C.n * b.length := by
      simpa only [Bool.toNat_false, Nat.add_zero] using hbud
    obtain ⟨M, hN₂M, hsepM⟩ := hiso rfl
    subst hN₂M
    subst hL
    have e : (Ph ++ xp ++ kp) ++ (yp ++ M) = (Ph ++ xp ++ kp ++ yp) ++ M := by
      simp [List.append_assoc]
    rw [e] at T
    obtain ⟨w, b', hb', hw, hwM, hwl⟩ := hsepM
    obtain ⟨M', hM', hMM, hL'⟩ := hC.isolated_left T hb' hw hwM hwl
    have hSh : Sh = M ++ (u ++ R) := by
      have h3 : yp ++ (M ++ (u ++ R)) = yp ++ Sh := by
        rw [← hS]
        simp [List.append_assoc]
      exact (List.append_cancel_left h3).symm
    rw [hSh] at hMo
    have hMo2 : C.MaxOcc Ph (xp ++ kp ++ yp) (M' ++ (D₁ ++ (u ++ R))) := by
      have e2 : M' ++ (D₁ ++ (u ++ R)) = M ++ (u ++ R) := by
        rw [hMM]
        simp [List.append_assoc]
      rw [e2]
      exact hMo
    have hMo3 : C.MaxOcc Ph (xp ++ kp ++ yp) (M' ++ (D₃ ++ v' ++ E₃ ++ R')) :=
      hMo2.change_right hM'
    refine ⟨yp ++ M', by simp [hM'], by rw [hMM]; simp [List.append_assoc],
      by rw [hL']; simp [List.append_assoc], yp, M' ++ D₃, [], v', ?_, by simp,
      by simp [List.append_assoc], by simpa using hc₀pos, fun _ => rfl⟩
    exact ⟨Ph, M' ++ (D₃ ++ v' ++ E₃ ++ R'), b, vb, rfl, by simp [List.append_assoc], hMo3,
      hb, hvb, hk, hbud'⟩

theorem Axioms.turnG_right (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {kj Sj xj yj N₁ : List α} {c : ℕ} {cr : Bool}
    (hR : R = N₁ ++ (kj ++ Sj)) (hsep : C.Sep N₁)
    (hcore : C.CoreG ((L ++ u) ++ N₁) kj Sj xj yj (c + cr.toNat))
    (hiso : cr = false → ∃ M, N₁ = M ++ xj ∧ C.Sep M) (hSle : C.S ≤ C.τ + 1) :
    ∃ Mr, Mr ≠ [] ∧ N₁ = E₂ ++ Mr ∧ R' = Mr ++ (kj ++ Sj) ∧
      ∃ x' A qj cj, C.CoreG ((L' ++ D₃ ++ v' ++ E₃) ++ Mr) kj Sj x' yj c ∧
        v' = qj ++ cj ∧ cj ++ E₃ ++ Mr = A ++ x' ∧
        cj.length < (C.τ + 1) * (winv C.inv a).length ∧ (cr = false → cj = []) := by
  have hc₀pos : 0 < (C.τ + 1) * (winv C.inv a).length :=
    Nat.mul_pos (by omega) (hC.root_primitive _ (hC.root_inv a ha)).length_pos
  obtain ⟨Pj, Sj', b, vb, hP, hS, hMo, hb, hvb, hk, hbud⟩ := hcore
  subst hS
  cases cr with
  | true =>
    have hbud' : (xj ++ kj ++ yj).length + (c + 1) * (C.S * b.length + (C.τ + 1) * b.length) +
        (2 * (C.S * b.length) + (C.τ + 2) * b.length) ≤ C.n * b.length := by
      simpa only [Bool.toNat_true] using hbud
    have hR2 : R = N₁ ++ (kj ++ yj ++ Sj') := by
      rw [hR]
      simp [List.append_assoc]
    obtain ⟨Mr, hMr, hN₁, hR', P', x', A, qj, cj, hB, hMn, hlen, hvq, hdec, hcj⟩ :=
      hC.after_right ha hA hmax hv h1 h2 T hv' hR2 hsep hMo hP.symm hb
        (IsCompl.fracPower hvb) hk hSle
    refine ⟨Mr, hMr, hN₁, by rw [hR']; simp [List.append_assoc], x', A, qj, cj, ?_, hvq, hdec,
      hcj, fun h => Bool.noConfusion h⟩
    exact hC.coreG_grow hb hvb hk hbud' hB rfl hMn (by
      simp only [List.length_append]
      omega)
  | false =>
    have hbud' : (xj ++ kj ++ yj).length + c * (C.S * b.length + (C.τ + 1) * b.length) +
        (2 * (C.S * b.length) + (C.τ + 2) * b.length) ≤ C.n * b.length := by
      simpa only [Bool.toNat_false, Nat.add_zero] using hbud
    obtain ⟨M, hN₁M, hsepM⟩ := hiso rfl
    subst hN₁M
    subst hR
    have e : (M ++ xj) ++ (kj ++ (yj ++ Sj')) = M ++ (xj ++ (kj ++ (yj ++ Sj'))) := by
      simp [List.append_assoc]
    rw [e] at T
    obtain ⟨w, b', hb', hw, hwM, hwl⟩ := hsepM
    obtain ⟨M', hM', hMM, hR'⟩ := hC.isolated_right T hb' hw hwM hwl
    have hPj : Pj = (L ++ u) ++ M := by
      have h3 : ((L ++ u) ++ M) ++ xj = Pj ++ xj := by
        rw [← hP]
        simp [List.append_assoc]
      exact (List.append_cancel_right h3).symm
    rw [hPj] at hMo
    have hMo2 : C.MaxOcc (((L ++ u) ++ E₂) ++ M') (xj ++ kj ++ yj) Sj' := by
      have e2 : ((L ++ u) ++ E₂) ++ M' = (L ++ u) ++ M := by
        rw [hMM]
        simp [List.append_assoc]
      rw [e2]
      exact hMo
    have hMo3 : C.MaxOcc ((L' ++ D₃ ++ v' ++ E₃) ++ M') (xj ++ kj ++ yj) Sj' :=
      hMo2.change_left hM'
    refine ⟨M' ++ xj, by simp [hM'], by rw [hMM]; simp [List.append_assoc],
      by rw [hR']; simp [List.append_assoc], xj, E₃ ++ M', v', [], ?_, by simp,
      by simp [List.append_assoc], by simpa using hc₀pos, fun _ => rfl⟩
    exact ⟨(L' ++ D₃ ++ v' ++ E₃) ++ M', Sj', b, vb, by simp [List.append_assoc], rfl, hMo3,
      hb, hvb, hk, hbud'⟩

theorem Axioms.shapeG_head (hC : C.Axioms) (hτS : C.τ ≤ 2 * C.S + 2)
    {pre g k G x y : List α} {c : ℕ}
    {t : List (ι × List α × List α)}
    (hA : (pre ++ g) ++ k ++ (G ++ flat t) ∈ C.Can)
    (hcore : C.CoreG (pre ++ g) k (G ++ flat t) x y c)
    (hN₂ : pre ≠ [] → ∃ N₂, g = N₂ ++ x ∧ C.Sep N₂)
    (hN₁ : t ≠ [] → ∃ N₁, G = y ++ N₁ ∧ C.Sep N₁) :
    ∃ H, C.turnAt (pre ++ g) k (G ++ flat t) = pre ++ H ++ flat t := by
  obtain ⟨P₁, S₁, a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', hP, hS, -, -, -, -, -, -, T,
    hres, -⟩ := hC.turnG hτS hA hcore
  have hleft : ∃ Ml, L' = pre ++ Ml := by
    by_cases hpre : pre = []
    · exact ⟨L', by simp [hpre]⟩
    · obtain ⟨N₂, hg, w, b, hb, hw, hwN, hwl⟩ := hN₂ hpre
      have hP₁ : P₁ = pre ++ N₂ := by
        have h3 : (pre ++ N₂) ++ x = P₁ ++ x := by
          rw [← hP, hg]
          simp [List.append_assoc]
        exact (List.append_cancel_right h3).symm
      rw [hP₁] at T
      obtain ⟨Ml, -, -, hL'⟩ := hC.isolated_left T hb hw hwN hwl
      exact ⟨Ml, hL'⟩
  have hright : ∃ Mr, R' = Mr ++ flat t := by
    by_cases ht : t = []
    · exact ⟨R', by simp [ht, flat]⟩
    · obtain ⟨N₁, hG, w, b, hb, hw, hwN, hwl⟩ := hN₁ ht
      have hS₁ : S₁ = N₁ ++ flat t := by
        have h3 : y ++ (N₁ ++ flat t) = y ++ S₁ := by
          rw [← hS, hG]
          simp [List.append_assoc]
        exact (List.append_cancel_left h3).symm
      rw [hS₁] at T
      obtain ⟨Mr, -, -, hR'⟩ := hC.isolated_right T hb hw hwN hwl
      exact ⟨Mr, hR'⟩
  obtain ⟨Ml, hL'⟩ := hleft
  obtain ⟨Mr, hR'⟩ := hright
  exact ⟨Ml ++ D₃ ++ v' ++ E₃ ++ Mr, by rw [hres, hL', hR']; simp [List.append_assoc]⟩

end RankCtx

end BurnsideOdd
