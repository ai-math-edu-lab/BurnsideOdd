import BurnsideOdd.AfterTurn
import BurnsideOdd.Locality

namespace BurnsideOdd

variable {α : Type*}

theorem pow_split {c D K r : List α} {n m₁ m₂ : ℕ} (hc : 0 < c.length)
    (h : D ++ K ++ r = (List.replicate n c).flatten)
    (hD : D.length ≤ m₁ * c.length) (hK : (m₁ + m₂) * c.length ≤ D.length + K.length) :
    ∃ δ ρ, K = δ ++ (List.replicate m₂ c).flatten ++ ρ ∧
      D ++ δ = (List.replicate m₁ c).flatten := by
  have hlen := congrArg List.length h
  rw [length_flatten_replicate] at hlen
  simp only [List.length_append] at hlen
  have hn : m₁ + m₂ ≤ n := by
    by_contra hcon
    have h3 : (n + 1) * c.length ≤ (m₁ + m₂) * c.length := Nat.mul_le_mul_right _ (by omega)
    have e : (n + 1) * c.length = n * c.length + c.length := by ring
    omega
  obtain ⟨q, hq⟩ : ∃ q, n = m₁ + m₂ + q := ⟨n - (m₁ + m₂), by omega⟩
  rw [hq, flatten_replicate_add, flatten_replicate_add] at h
  have l₁ : (List.replicate m₁ c).flatten.length = m₁ * c.length := length_flatten_replicate _ _
  have l₂ : (List.replicate m₂ c).flatten.length = m₂ * c.length := length_flatten_replicate _ _
  have h' : D ++ (K ++ r) = (List.replicate m₁ c).flatten ++
      ((List.replicate m₂ c).flatten ++ (List.replicate q c).flatten) := by
    simpa [List.append_assoc] using h
  have hpre : D <+: (List.replicate m₁ c).flatten :=
    List.prefix_of_prefix_length_le ⟨_, rfl⟩ ⟨_, h'.symm⟩ (by rw [l₁]; exact hD)
  obtain ⟨δ, hδ⟩ := hpre
  have hlδ := congrArg List.length hδ
  rw [List.length_append, l₁] at hlδ
  have h2 : K ++ r = δ ++ ((List.replicate m₂ c).flatten ++ (List.replicate q c).flatten) := by
    have h3 : D ++ (K ++ r) =
        D ++ (δ ++ ((List.replicate m₂ c).flatten ++ (List.replicate q c).flatten)) := by
      rw [h', ← hδ, List.append_assoc]
    exact List.append_cancel_left h3
  have hpre2 : δ ++ (List.replicate m₂ c).flatten <+: K := by
    have p1 : δ ++ (List.replicate m₂ c).flatten <+: K ++ r :=
      ⟨(List.replicate q c).flatten, by rw [h2]; simp [List.append_assoc]⟩
    have p2 : K <+: K ++ r := List.prefix_append _ _
    apply List.prefix_of_prefix_length_le p1 p2
    rw [List.length_append, l₂]
    have e : (m₁ + m₂) * c.length = m₁ * c.length + m₂ * c.length := by ring
    omega
  obtain ⟨ρ, hρ⟩ := hpre2
  exact ⟨δ, ρ, hρ.symm, hδ⟩

theorem prefix_of_pow {a p r : List α} {n : ℕ} (h : p ++ r = (List.replicate n a).flatten)
    (hp : a.length ≤ p.length) : a <+: p := by
  cases n with
  | zero =>
    have h0 : p = [] := by
      have hl := congrArg List.length h
      simp only [List.length_append, List.replicate_zero, List.flatten_nil,
        List.length_nil] at hl
      exact List.eq_nil_of_length_eq_zero (by omega)
    have ha : a = [] := by
      rw [h0, List.length_nil] at hp
      exact List.eq_nil_of_length_eq_zero (by omega)
    rw [ha]
    exact List.nil_prefix
  | succ n =>
    rw [List.replicate_succ, List.flatten_cons] at h
    exact List.prefix_of_prefix_length_le ⟨_, h.symm⟩ ⟨r, rfl⟩ hp

theorem prefix_root_eq {a a' p r r' : List α} {n n' : ℕ}
    (h : p ++ r = (List.replicate n a).flatten) (h' : p ++ r' = (List.replicate n' a').flatten)
    (hl : a'.length = a.length) (hp : a.length ≤ p.length) : a' = a := by
  have p1 := prefix_of_pow h hp
  have p2 := prefix_of_pow h' (by omega)
  exact (List.prefix_of_prefix_length_le p2 p1 (by omega)).eq_of_length hl

namespace RankCtx

variable {C : RankCtx α} {a L u R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem Axioms.hat_core_right (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length)
    (h2 : u.length + (3 * C.S + 2 * C.τ + 2) * a.length ≤ C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    {P₁ x k y S₁ N₁ b : List α} (hR : R = N₁ ++ (k ++ y ++ S₁)) (hsep : C.Sep N₁)
    (hM : C.MaxOcc P₁ (x ++ k ++ y) S₁) (hPx : P₁ ++ x = (L ++ u) ++ N₁)
    (hb : b ∈ C.Root) (hzb : FracPower b (x ++ k ++ y))
    (hk : (C.τ + 1) * b.length ≤ k.length) (hSle : C.S ≤ C.τ + 1)
    {P' x₁ w₁ S' : List α} (hLh : L' ++ D₃ = P' ++ x₁) (hRh : E₃ ++ R' = w₁ ++ S') :
    ∃ P'' x' kh sh N₂, C.can (L ++ v ++ R) = P'' ++ (x' ++ k ++ y) ++ S₁ ∧
      C.MaxOcc P'' (x' ++ k ++ y) S₁ ∧ v' = kh ++ sh ∧
      (sh.length = C.S * a.length + (C.τ + 1) * a.length ∧
        C.n * a.length < kh.length + u.length + (3 * C.S + C.τ + 1) * a.length) ∧
      P'' = (P' ++ x₁ ++ kh) ++ N₂ ∧ C.Sep N₂ ∧
      (sh ++ w₁) ++ S' = N₂ ++ ((x' ++ k ++ y) ++ S₁) := by
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have e1 : (C.τ + 1) * a.length = C.τ * a.length + a.length := by ring
  have e3 : (C.τ + 3) * a.length = C.τ * a.length + 3 * a.length := by ring
  have e4 : (3 * C.S + 2 * C.τ + 2) * a.length =
      3 * (C.S * a.length) + 2 * (C.τ * a.length) + 2 * a.length := by ring
  have e4' : (3 * C.S + C.τ + 1) * a.length =
      3 * (C.S * a.length) + C.τ * a.length + a.length := by ring
  have hlen := hv.length
  have hcost := hC.cost_remainder ha hv T
  have hvl := T.length_v
  have hv'len : (C.τ + 1) * a.length ≤ v'.length := by omega
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hfv' : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  obtain ⟨Mr, -, -, hR', P'', x', A, qj, cj, hB, hMn, -, hvq, hcj, hcjl⟩ :=
    hC.after_right ha hA hmax hv h1 (by omega) T hv'len hR hsep hM hPx hb hzb hk hSle
  rw [hc₀l] at hcjl
  obtain ⟨kh, sh, hkh, hshl⟩ : ∃ kh sh, v' = kh ++ sh ∧
      sh.length = C.S * a.length + (C.τ + 1) * a.length :=
    ⟨v'.take (v'.length - (C.S * a.length + (C.τ + 1) * a.length)),
      v'.drop (v'.length - (C.S * a.length + (C.τ + 1) * a.length)),
      (List.take_append_drop _ _).symm, by rw [List.length_drop]; omega⟩
  have hkhl : v'.length = kh.length + sh.length := by rw [hkh, List.length_append]
  obtain ⟨w, hw, hfw, hwl⟩ := hC.sep_in_remainder hc₀ hfv' (by rw [hc₀l]; omega) hkh hvq
  have hqj : qj = kh ++ w := by
    have h3 : (kh ++ w) ++ cj = qj ++ cj := by
      rw [← hvq, hkh, hw]
      simp [List.append_assoc]
    exact (List.append_cancel_right h3).symm
  have e' : ∀ Z, cj ++ (E₃ ++ (Mr ++ Z)) = A ++ (x' ++ Z) := by
    intro Z
    have h3 := congrArg (fun l => l ++ Z) hcj
    simpa [List.append_assoc] using h3
  have hP'' : P'' = (P' ++ x₁ ++ kh) ++ (w ++ A) := by
    have h3 : ((P' ++ x₁ ++ kh) ++ (w ++ A)) ++ x' = P'' ++ x' := by
      rw [← hB, ← hLh, hvq, hqj]
      have h4 := e' []
      simp only [List.append_nil] at h4
      simp only [List.append_assoc]
      rw [h4]
    exact (List.append_cancel_right h3).symm
  refine ⟨P'', x', kh, sh, w ++ A, ?_, hMn, hkh, ⟨hshl, by omega⟩, hP'',
    ⟨w, winv C.inv a, hc₀, hfw, ⟨[], A, by simp⟩, hwl⟩, ?_⟩
  · rw [T.hres, hR']
    have e : L' ++ D₃ ++ v' ++ E₃ ++ (Mr ++ (k ++ y ++ S₁)) =
        ((L' ++ D₃ ++ v' ++ E₃) ++ Mr) ++ (k ++ y ++ S₁) := by
      simp [List.append_assoc]
    rw [e, hB]
    simp [List.append_assoc]
  · rw [List.append_assoc, ← hRh, hR', hw]
    simp only [List.append_assoc]
    rw [e']

theorem Axioms.hat_ident (hC : C.Axioms) {c : List α} (hc : c ∈ C.Root)
    {Rq vq Lq F₁ F₂ F₃ vq' G₁ G₂ G₃ Rq' : List α}
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (Tq : C.Type2 L Rq vq Lq F₁ F₂ F₃ vq' G₁ G₂ G₃ Rq')
    {P' x₁ kh y' S'' δ ρ Pq xq wq Sq δq ρq : List α}
    (hLh : L' ++ D₃ = P' ++ x₁)
    (hkh : kh = δ ++ (List.replicate (C.τ + 1) c).flatten ++ ρ)
    (hδ : D₂ ++ δ = (List.replicate C.S c).flatten)
    (hMA : C.MaxOcc P' (x₁ ++ kh ++ y') S'')
    (hLq : Lq ++ F₃ = Pq ++ xq) (hRq : G₃ ++ Rq' = wq ++ Sq)
    (hvq : vq' = δq ++ (List.replicate (C.τ + 1) c).flatten ++ ρq)
    (hδq : F₂ ++ δq = (List.replicate C.S c).flatten)
    (hMB : C.MaxOcc Pq (xq ++ vq' ++ wq) Sq)
    (hcomm : P' ++ (x₁ ++ kh ++ y') ++ S'' = C.can (L ++ vq ++ Rq)) :
    x₁ ++ kh ++ y' = xq ++ vq' ++ wq := by
  have hpow : (List.replicate (C.τ + 1) c).flatten = (List.replicate C.τ c).flatten ++ c :=
    flatten_replicate_succ' _ _
  have hWA : P' ++ (x₁ ++ kh ++ y') ++ S'' =
      (L' ++ D₃ ++ δ) ++ (List.replicate C.τ c).flatten ++ (c ++ ρ ++ y' ++ S'') := by
    have e : P' ++ (x₁ ++ kh ++ y') ++ S'' = (P' ++ x₁) ++ kh ++ y' ++ S'' := by
      simp [List.append_assoc]
    rw [e, ← hLh, hkh, hpow]
    simp [List.append_assoc]
  have hWB : C.can (L ++ vq ++ Rq) =
      (Lq ++ F₃ ++ δq) ++ (List.replicate C.τ c).flatten ++ (c ++ ρq ++ G₃ ++ Rq') := by
    rw [Tq.hres, hvq, hpow]
    simp [List.append_assoc]
  have mA : (L' ++ D₃ ++ δ) ++ (List.replicate C.τ c).flatten ++ (c ++ ρ ++ y' ++ S'') ∈
      C.Can := by
    rw [← hWA, hcomm]
    exact hC.can_mem _
  have mB : (Lq ++ F₃ ++ δq) ++ (List.replicate C.τ c).flatten ++ (c ++ ρq ++ G₃ ++ Rq') ∈
      C.Can := by
    rw [← hWB]
    exact hC.can_mem _
  have c1 : C.cls (L' ++ D₃ ++ δ) = C.cls L * C.cls (List.replicate C.S c).flatten := by
    rw [← hδ, T.hL]
    simp only [hC.cls_append]
    rw [← hC.tri_cls D₁ D₂ D₃ T.triD]
    simp only [mul_assoc]
  have c2 : C.cls (Lq ++ F₃ ++ δq) = C.cls L * C.cls (List.replicate C.S c).flatten := by
    rw [← hδq, Tq.hL]
    simp only [hC.cls_append]
    rw [← hC.tri_cls F₁ F₂ F₃ Tq.triD]
    simp only [mul_assoc]
  have hWc : L' ++ D₃ ++ δ = Lq ++ F₃ ++ δq := hC.left_determined hc mA mB (c1.trans c2.symm)
  have h₁ : C.MaxOcc P' ((x₁ ++ δ) ++ (List.replicate (C.τ + 1) c).flatten ++ (ρ ++ y')) S'' := by
    have e : (x₁ ++ δ) ++ (List.replicate (C.τ + 1) c).flatten ++ (ρ ++ y') = x₁ ++ kh ++ y' := by
      rw [hkh]
      simp [List.append_assoc]
    rw [e]
    exact hMA
  have h₂ : C.MaxOcc Pq ((xq ++ δq) ++ (List.replicate (C.τ + 1) c).flatten ++ (ρq ++ wq))
      Sq := by
    have e : (xq ++ δq) ++ (List.replicate (C.τ + 1) c).flatten ++ (ρq ++ wq) =
        xq ++ vq' ++ wq := by
      rw [hvq]
      simp [List.append_assoc]
    rw [e]
    exact hMB
  have hP : P' ++ (x₁ ++ δ) = Pq ++ (xq ++ δq) := by
    calc P' ++ (x₁ ++ δ) = (L' ++ D₃) ++ δ := by rw [hLh, List.append_assoc]
      _ = (Lq ++ F₃) ++ δq := hWc
      _ = Pq ++ (xq ++ δq) := by rw [hLq, List.append_assoc]
  have hS : (ρ ++ y') ++ S'' = (ρq ++ wq) ++ Sq := by
    have h3 := hWA.symm.trans (hcomm.trans hWB)
    rw [hWc] at h3
    have h4 := List.append_cancel_left h3
    simp only [List.append_assoc] at h4
    have h5 := List.append_cancel_left h4
    rw [hRq] at h5
    simpa [List.append_assoc] using h5
  have hlen : (C.τ + 1) * c.length ≤ (List.replicate (C.τ + 1) c).flatten.length := by
    rw [length_flatten_replicate]
  obtain ⟨hx, hw⟩ := hC.maxOcc_unique h₁ h₂ hP hS hc ⟨C.τ + 1, List.infix_refl _⟩ hlen
  calc x₁ ++ kh ++ y' = (x₁ ++ δ) ++ (List.replicate (C.τ + 1) c).flatten ++ (ρ ++ y') := by
        rw [hkh]
        simp [List.append_assoc]
    _ = (xq ++ δq) ++ (List.replicate (C.τ + 1) c).flatten ++ (ρq ++ wq) := by rw [hx, hw]
    _ = xq ++ vq' ++ wq := by
        rw [hvq]
        simp [List.append_assoc]

end RankCtx

end BurnsideOdd
