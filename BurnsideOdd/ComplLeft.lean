import BurnsideOdd.Compl
import BurnsideOdd.InverseTurn

namespace BurnsideOdd

variable {α ι : Type*}

theorem pow_split_right {c r K E : List α} {n m₁ m₂ : ℕ} (hc : 0 < c.length)
    (h : r ++ K ++ E = (List.replicate n c).flatten)
    (hE : E.length ≤ m₁ * c.length) (hK : (m₁ + m₂) * c.length ≤ K.length + E.length) :
    ∃ ρ δ, K = ρ ++ (List.replicate m₂ c).flatten ++ δ ∧
      δ ++ E = (List.replicate m₁ c).flatten := by
  have hlen := congrArg List.length h
  rw [length_flatten_replicate] at hlen
  simp only [List.length_append] at hlen
  have hn : m₁ + m₂ ≤ n := by
    by_contra hcon
    have h3 : (n + 1) * c.length ≤ (m₁ + m₂) * c.length := Nat.mul_le_mul_right _ (by omega)
    have e : (n + 1) * c.length = n * c.length + c.length := by ring
    omega
  obtain ⟨q, hq⟩ : ∃ q, n = q + m₂ + m₁ := ⟨n - (m₁ + m₂), by omega⟩
  rw [hq, flatten_replicate_add, flatten_replicate_add] at h
  have l₁ : (List.replicate m₁ c).flatten.length = m₁ * c.length := length_flatten_replicate _ _
  have l₂ : (List.replicate m₂ c).flatten.length = m₂ * c.length := length_flatten_replicate _ _
  have hsuf : E <:+ (List.replicate m₁ c).flatten :=
    List.suffix_of_suffix_length_le ⟨r ++ K, rfl⟩ ⟨_, h.symm⟩ (by rw [l₁]; exact hE)
  obtain ⟨δ, hδ⟩ := hsuf
  have hlδ := congrArg List.length hδ
  rw [List.length_append, l₁] at hlδ
  have h2 : r ++ K = (List.replicate q c).flatten ++ ((List.replicate m₂ c).flatten ++ δ) := by
    have h3 : (r ++ K) ++ E =
        ((List.replicate q c).flatten ++ ((List.replicate m₂ c).flatten ++ δ)) ++ E := by
      rw [h, ← hδ]
      simp [List.append_assoc]
    exact List.append_cancel_right h3
  have hsuf2 : (List.replicate m₂ c).flatten ++ δ <:+ K := by
    have p1 : (List.replicate m₂ c).flatten ++ δ <:+ r ++ K :=
      ⟨(List.replicate q c).flatten, h2.symm⟩
    have p2 : K <:+ r ++ K := List.suffix_append _ _
    apply List.suffix_of_suffix_length_le p1 p2
    rw [List.length_append, l₂]
    have e : (m₁ + m₂) * c.length = m₁ * c.length + m₂ * c.length := by ring
    omega
  obtain ⟨ρ, hρ⟩ := hsuf2
  exact ⟨ρ, δ, by rw [← hρ]; simp [List.append_assoc], hδ⟩

theorem suffix_of_pow {a p r : List α} {n : ℕ} (h : r ++ p = (List.replicate n a).flatten)
    (hp : a.length ≤ p.length) : a <:+ p := by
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
    exact List.nil_suffix
  | succ n =>
    rw [flatten_replicate_succ'] at h
    exact List.suffix_of_suffix_length_le ⟨_, h.symm⟩ ⟨r, rfl⟩ hp

theorem suffix_root_eq {a a' p r r' : List α} {n n' : ℕ}
    (h : r ++ p = (List.replicate n a).flatten) (h' : r' ++ p = (List.replicate n' a').flatten)
    (hl : a'.length = a.length) (hp : a.length ≤ p.length) : a' = a := by
  have p1 := suffix_of_pow h hp
  have p2 := suffix_of_pow h' (by omega)
  exact (List.suffix_of_suffix_length_le p2 p1 (by omega)).eq_of_length hl

namespace RankCtx

variable {C : RankCtx α} {a L u R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem IsCompl.rotate_pow (hv : C.IsCompl a u v) (hal : 0 < a.length) :
    ∃ w, (List.replicate C.n (a.rotate u.length)).flatten = w ++ u ∧
      winv C.inv u ++ v = (List.replicate C.n (winv C.inv (a.rotate u.length))).flatten := by
  obtain ⟨w, hw, hvw⟩ := hv
  have h1 := append_rotate_pow hal (⟨w, hw⟩ : u <+: (List.replicate C.n a).flatten) C.n
  have h2 : (List.replicate C.n (a.rotate u.length)).flatten = w ++ u := by
    have h3 : u ++ (List.replicate C.n (a.rotate u.length)).flatten = u ++ (w ++ u) := by
      rw [h1, ← hw, List.append_assoc]
    exact List.append_cancel_left h3
  refine ⟨w, h2, ?_⟩
  rw [← winv_pow, h2, winv_append, hvw]

theorem Axioms.hat_core_left (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length)
    (h2 : u.length + (3 * C.S + 2 * C.τ + 2) * a.length ≤ C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    {P₁ x k y S₁ N₂ b : List α} (hL : L = (P₁ ++ x ++ k) ++ N₂) (hsep : C.Sep N₂)
    (hM : C.MaxOcc P₁ (x ++ k ++ y) S₁) (hyS : y ++ S₁ = N₂ ++ (u ++ R))
    (hb : b ∈ C.Root) (hzb : FracPower b (x ++ k ++ y))
    (hk : (C.τ + 1) * b.length ≤ k.length) (hSle : C.S ≤ C.τ + 1)
    {P' x₁ w₁ Sh : List α} (hLh : L' ++ D₃ = P' ++ x₁) (hRh : E₃ ++ R' = w₁ ++ Sh) :
    ∃ y' S' sh kh N₁, C.can (L ++ v ++ R) = P₁ ++ (x ++ k ++ y') ++ S' ∧
      C.MaxOcc P₁ (x ++ k ++ y') S' ∧ v' = sh ++ kh ∧
      (sh.length = C.S * a.length + (C.τ + 1) * a.length ∧
        C.n * a.length < kh.length + u.length + (3 * C.S + C.τ + 1) * a.length) ∧
      S' = N₁ ++ (kh ++ w₁ ++ Sh) ∧ C.Sep N₁ ∧
      P' ++ (x₁ ++ sh) = (P₁ ++ (x ++ k ++ y')) ++ N₁ := by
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
  obtain ⟨Ml, -, -, hL', y', S', A, ch, qh, hB, hMn, -, hvq, hch, hchl⟩ :=
    hC.after_left ha hA hmax hv h1 (by omega) T hv'len hL hsep hM hyS hb hzb hk hSle
  rw [hc₀l] at hchl
  obtain ⟨sh, kh, hkh, hshl⟩ : ∃ sh kh, v' = sh ++ kh ∧
      sh.length = C.S * a.length + (C.τ + 1) * a.length :=
    ⟨v'.take (C.S * a.length + (C.τ + 1) * a.length),
      v'.drop (C.S * a.length + (C.τ + 1) * a.length),
      (List.take_append_drop _ _).symm, by rw [List.length_take]; omega⟩
  have hkhl : v'.length = sh.length + kh.length := by rw [hkh, List.length_append]
  obtain ⟨w, hw, hfw, hwl⟩ := hC.sep_in_remainder hc₀ hfv' (by rw [hc₀l]; omega) hvq hkh
  have hsh : sh = ch ++ w := by
    have h3 : (ch ++ w) ++ kh = sh ++ kh := by
      rw [← hkh, hvq, hw]
      simp [List.append_assoc]
    exact (List.append_cancel_right h3).symm
  have e : ∀ Z, Ml ++ (D₃ ++ (ch ++ Z)) = y' ++ (A ++ Z) := by
    intro Z
    have h4 := congrArg (fun l => l ++ Z) hch
    simpa [List.append_assoc] using h4
  have hS' : S' = (A ++ w) ++ (kh ++ w₁ ++ Sh) := by
    have h3 : y' ++ S' = y' ++ ((A ++ w) ++ (kh ++ w₁ ++ Sh)) := by
      rw [← hB, hvq, hw]
      simp only [List.append_assoc]
      rw [e, hRh]
    exact List.append_cancel_left h3
  refine ⟨y', S', sh, kh, A ++ w, ?_, hMn, hkh, ⟨hshl, by omega⟩, hS',
    ⟨w, winv C.inv a, hc₀, hfw, ⟨A, [], by simp⟩, hwl⟩, ?_⟩
  · rw [T.hres, hL']
    have e5 : (P₁ ++ x ++ k) ++ Ml ++ D₃ ++ v' ++ E₃ ++ R' =
        (P₁ ++ x ++ k) ++ (Ml ++ (D₃ ++ v' ++ E₃ ++ R')) := by
      simp [List.append_assoc]
    rw [e5, hB]
    simp [List.append_assoc]
  · have e0 : P' ++ (x₁ ++ sh) = (P' ++ x₁) ++ sh := by simp [List.append_assoc]
    rw [e0, ← hLh, hL', hsh]
    simp only [List.append_assoc]
    rw [e]

theorem Axioms.hat_ident_right (hC : C.Axioms) {c : List α} (hc : c ∈ C.Root)
    {Lq vq Lq' F₁ F₂ F₃ vq' G₁ G₂ G₃ Rq' : List α}
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (Tq : C.Type2 Lq R vq Lq' F₁ F₂ F₃ vq' G₁ G₂ G₃ Rq')
    {P'' x' kh w₁ Sh δ ρ Pq xq wq Sq δq ρq : List α}
    (hRh : E₃ ++ R' = w₁ ++ Sh)
    (hkh : kh = ρ ++ (List.replicate (C.τ + 1) c).flatten ++ δ)
    (hδ : δ ++ E₁ = (List.replicate C.S c).flatten)
    (hMA : C.MaxOcc P'' (x' ++ kh ++ w₁) Sh)
    (hLq : Lq' ++ F₃ = Pq ++ xq) (hRq : G₃ ++ Rq' = wq ++ Sq)
    (hvq : vq' = ρq ++ (List.replicate (C.τ + 1) c).flatten ++ δq)
    (hδq : δq ++ G₁ = (List.replicate C.S c).flatten)
    (hMB : C.MaxOcc Pq (xq ++ vq' ++ wq) Sq)
    (hcomm : P'' ++ (x' ++ kh ++ w₁) ++ Sh = C.can (Lq ++ vq ++ R)) :
    x' ++ kh ++ w₁ = xq ++ vq' ++ wq := by
  have hpow : (List.replicate (C.τ + 1) c).flatten = c ++ (List.replicate C.τ c).flatten := by
    rw [List.replicate_succ, List.flatten_cons]
  have hWA : P'' ++ (x' ++ kh ++ w₁) ++ Sh =
      (P'' ++ x' ++ ρ ++ c) ++ (List.replicate C.τ c).flatten ++ (δ ++ E₃ ++ R') := by
    have e : P'' ++ (x' ++ kh ++ w₁) ++ Sh = P'' ++ x' ++ kh ++ (w₁ ++ Sh) := by
      simp [List.append_assoc]
    rw [e, ← hRh, hkh, hpow]
    simp [List.append_assoc]
  have hWB : C.can (Lq ++ vq ++ R) =
      (Lq' ++ F₃ ++ ρq ++ c) ++ (List.replicate C.τ c).flatten ++ (δq ++ G₃ ++ Rq') := by
    rw [Tq.hres, hvq, hpow]
    simp [List.append_assoc]
  have mA : (P'' ++ x' ++ ρ ++ c) ++ (List.replicate C.τ c).flatten ++ (δ ++ E₃ ++ R') ∈
      C.Can := by
    rw [← hWA, hcomm]
    exact hC.can_mem _
  have mB : (Lq' ++ F₃ ++ ρq ++ c) ++ (List.replicate C.τ c).flatten ++ (δq ++ G₃ ++ Rq') ∈
      C.Can := by
    rw [← hWB]
    exact hC.can_mem _
  have c1 : C.cls (δ ++ E₃ ++ R') = C.cls (List.replicate C.S c).flatten * C.cls R := by
    rw [← hδ, T.hR]
    simp only [hC.cls_append]
    rw [← hC.tri_cls E₁ E₂ E₃ T.triE]
    simp only [mul_assoc]
  have c2 : C.cls (δq ++ G₃ ++ Rq') = C.cls (List.replicate C.S c).flatten * C.cls R := by
    rw [← hδq, Tq.hR]
    simp only [hC.cls_append]
    rw [← hC.tri_cls G₁ G₂ G₃ Tq.triE]
    simp only [mul_assoc]
  have hZ : δ ++ E₃ ++ R' = δq ++ G₃ ++ Rq' := hC.right_determined hc mA mB (c1.trans c2.symm)
  have h₁ : C.MaxOcc P'' ((x' ++ ρ) ++ (List.replicate (C.τ + 1) c).flatten ++ (δ ++ w₁)) Sh := by
    have e : (x' ++ ρ) ++ (List.replicate (C.τ + 1) c).flatten ++ (δ ++ w₁) = x' ++ kh ++ w₁ := by
      rw [hkh]
      simp [List.append_assoc]
    rw [e]
    exact hMA
  have h₂ : C.MaxOcc Pq ((xq ++ ρq) ++ (List.replicate (C.τ + 1) c).flatten ++ (δq ++ wq))
      Sq := by
    have e : (xq ++ ρq) ++ (List.replicate (C.τ + 1) c).flatten ++ (δq ++ wq) =
        xq ++ vq' ++ wq := by
      rw [hvq]
      simp [List.append_assoc]
    rw [e]
    exact hMB
  have hS : (δ ++ w₁) ++ Sh = (δq ++ wq) ++ Sq := by
    calc (δ ++ w₁) ++ Sh = δ ++ E₃ ++ R' := by
          rw [List.append_assoc δ w₁ Sh, ← hRh, List.append_assoc δ E₃ R']
      _ = δq ++ G₃ ++ Rq' := hZ
      _ = (δq ++ wq) ++ Sq := by
          rw [List.append_assoc δq wq Sq, ← hRq, List.append_assoc δq G₃ Rq']
  have hP : P'' ++ (x' ++ ρ) = Pq ++ (xq ++ ρq) := by
    have h3 := hWA.symm.trans (hcomm.trans hWB)
    rw [hZ] at h3
    have h4 := List.append_cancel_right h3
    have h5 := List.append_cancel_right (List.append_cancel_right h4)
    rw [hLq] at h5
    simpa [List.append_assoc] using h5
  have hlen : (C.τ + 1) * c.length ≤ (List.replicate (C.τ + 1) c).flatten.length := by
    rw [length_flatten_replicate]
  obtain ⟨hx, hw⟩ := hC.maxOcc_unique h₁ h₂ hP hS hc ⟨C.τ + 1, List.infix_refl _⟩ hlen
  calc x' ++ kh ++ w₁ = (x' ++ ρ) ++ (List.replicate (C.τ + 1) c).flatten ++ (δ ++ w₁) := by
        rw [hkh]
        simp [List.append_assoc]
    _ = (xq ++ ρq) ++ (List.replicate (C.τ + 1) c).flatten ++ (δq ++ wq) := by rw [hx, hw]
    _ = xq ++ vq' ++ wq := by
        rw [hvq]
        simp [List.append_assoc]

end RankCtx

theorem succOf_mem_self [DecidableEq ι] {m j : ι} :
    ∀ l : List ι, succOf m l = some j → m ∈ l := by
  intro l
  induction l with
  | nil =>
    intro h
    simp [succOf] at h
  | cons c l ih =>
    intro h
    by_cases hc : c = m
    · simp [hc]
    · simp only [succOf, hc, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem succOf_asymm [DecidableEq ι] {i j : ι} :
    ∀ l : List ι, l.Nodup → succOf j l = some i → succOf i l ≠ some j := by
  intro l
  induction l with
  | nil =>
    intro _ h
    simp [succOf] at h
  | cons c l ih =>
    intro hnd h h'
    obtain ⟨hc, hl⟩ := List.nodup_cons.mp hnd
    by_cases hcj : c = j
    · have hji : j ≠ i := succOf_ne (c :: l) hnd h
      have hci : c ≠ i := by rw [hcj]; exact hji
      simp only [succOf, hci, ↓reduceIte] at h'
      exact hc (by rw [hcj]; exact succOf_mem l h')
    · simp only [succOf, hcj, ↓reduceIte] at h
      have hci : c ≠ i := by
        intro e
        apply hc
        rw [e]
        exact succOf_mem l h
      simp only [succOf, hci, ↓reduceIte] at h'
      exact ih hl h h'

theorem TState.compl_step_pred [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {i j : ι} (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup)
    (hji : succOf j s.labels = some i)
    {P x k y S b : List α} (h : s.Occ C i P x k y S b)
    (hμ : (x ++ k ++ y).length + (3 * C.S + 2 * C.τ + 2) * b.length ≤ C.n * b.length)
    {P' w S' : List α} (hhat : C.HatOcc P (x ++ k ++ y) S P' w S')
    {Pq xq yq Sq bq : List α} (hq : (s.step C j).Occ C i Pq xq k yq Sq bq)
    {Pq' wq Sq' : List α} (hhatq : C.HatOcc Pq (xq ++ k ++ yq) Sq Pq' wq Sq') :
    Near C b w.length wq.length := by
  have hj : j ∈ s.labels := succOf_mem_self _ hji
  have hne : j ≠ i := succOf_ne s.labels hnd hji
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ h
  have hbl := (hC.root_primitive b hb).length_pos
  have e1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  have e3 : (C.τ + 3) * b.length = C.τ * b.length + 3 * b.length := by ring
  have e4 : (3 * C.S + 2 * C.τ + 2) * b.length =
      3 * (C.S * b.length) + 2 * (C.τ * b.length) + 2 * b.length := by ring
  have e4' : (3 * C.S + C.τ + 1) * b.length =
      3 * (C.S * b.length) + C.τ * b.length + b.length := by ring
  have e5 : (C.S + (C.τ + 1)) * b.length = C.S * b.length + (C.τ + 1) * b.length := by ring
  have hu : (x ++ k ++ y).length = x.length + k.length + y.length := by
    simp only [List.length_append]
  obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, h₂⟩ := TState.occ_exists hs hj
  obtain ⟨hM₂, hb₂, hfb₂, hkb₂⟩ := occAux_data _ _ _ h₂
  have hs' := hs
  obtain ⟨-, yp, cl, hi⟩ := hs'
  obtain ⟨N₁, N₂, -, hsN₂, -, -, hPe, hyS⟩ :=
    occAux_adj hC s.tail [] s.head yp cl hi hnd hji h₂ h
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, ha, hv, T, hLh, hRh, hweq, hMw⟩ :=
    hhat
  have hal : a.length = b.length :=
    hC.root_length_eq hb ha hfb (RankCtx.IsCompl.fracPower hv) (by omega)
  have halpos : 0 < a.length := by
    rw [hal]
    exact hbl
  have hA : P ++ (x ++ k ++ y) ++ S ∈ C.Can := by
    rw [← TState.occ_word h]
    exact hs.1
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  obtain ⟨y', S'', sh, kh, N₁', hW₁, hMn, hkh, ⟨hshl, hkhl⟩, hS'', hsN₁', hPx'⟩ :=
    hC.hat_core_left ha hA hM hv (by rw [hal]; omega) (by rw [hal]; omega) T hPe hsN₂ hM₂ hyS
      hb₂ hfb₂ hkb₂ hSle hLh hRh
  rw [hal] at hkhl hshl
  obtain ⟨hD₂s, -, hvls⟩ := hC.cost_sides ha hv T
  have hlenv := hv.length
  rw [hal] at hD₂s hlenv
  have hv'sh : v'.length = sh.length + kh.length := by rw [hkh, List.length_append]
  have hs₁ := TState.invG_step hC hS1 hSle hτS i s hs
  have hword₁ : (s.step C i).word = P₂ ++ (x₂ ++ k₂ ++ y') ++ S'' := by
    rw [TState.step_word_of_occ hC hS1 hSle hτS s hs h ha hv, hW₁]
  have hj₁ : j ∈ (s.step C i).labels := by
    rw [TState.labels_step]
    exact (List.mem_erase_of_ne hne).mpr hj
  obtain ⟨Pj, xj, kj, yj, Sj, bj, hoj⟩ := TState.occ_exists hs₁ hj₁
  obtain ⟨hkj, hPxj⟩ := occAux_step_pred s.tail [] s.head hnd hji h₂ hoj
  rw [hkj] at hoj
  obtain ⟨hMj, hbj, hfbj, hkbj⟩ := occAux_data _ _ _ hoj
  have hySj : yj ++ Sj = y' ++ S'' := by
    have h4 : Pj ++ (xj ++ k₂ ++ yj) ++ Sj = P₂ ++ (x₂ ++ k₂ ++ y') ++ S'' :=
      (TState.occ_word hoj).symm.trans hword₁
    have h5 : ((Pj ++ xj) ++ k₂) ++ (yj ++ Sj) = ((P₂ ++ x₂) ++ k₂) ++ (y' ++ S'') := by
      simpa [List.append_assoc] using h4
    rw [hPxj] at h5
    exact List.append_cancel_left h5
  obtain ⟨hxj, hyj⟩ :=
    hC.maxOcc_unique hMj hMn hPxj hySj hbj (RankCtx.fracPower_core hfbj) hkbj
  have hPj' : Pj = P₂ := by
    rw [hxj] at hPxj
    exact List.append_cancel_right hPxj
  have hSj' : Sj = S'' := by
    rw [hyj] at hySj
    exact List.append_cancel_left hySj
  rw [hPj', hxj, hyj, hSj'] at hoj
  obtain ⟨a₂, v₂, L₂, F₁, F₂, F₃, v₂', H₁, H₂, H₃, R₂, ha₂, hv₂, h1₂, h2₂, T₂, hv₂'⟩ :=
    TState.turn_data hC hτS hs₁ hoj
  have hA₁ : P₂ ++ (x₂ ++ k₂ ++ y') ++ S'' ∈ C.Can := by
    rw [← hword₁]
    exact hs₁.1
  obtain ⟨bh, hbh, hfbh⟩ := hMw.1
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have ikh : kh <:+: v := ⟨D₂ ++ sh, E₁, by rw [T.hv, hkh]; simp [List.append_assoc]⟩
  have hfkh : FracPower (winv C.inv a) kh := ⟨C.n, ikh.trans hvb.isInfix⟩
  have ew : (x₁ ++ sh) ++ kh ++ w₁ = w := by
    rw [hweq, hkh]
    simp [List.append_assoc]
  have ikw : kh <:+: w := ⟨x₁ ++ sh, w₁, ew⟩
  have hfkh' : FracPower bh kh := by
    obtain ⟨nb, hnb⟩ := hfbh
    exact ⟨nb, ikw.trans hnb⟩
  have hbhl : bh.length = b.length := by
    have h3 := hC.root_length_eq hc₀ hbh hfkh hfkh' (by rw [hc₀l, hal]; omega)
    rw [h3, hc₀l, hal]
  have hMw' : C.MaxOcc P' ((x₁ ++ sh) ++ kh ++ w₁) S' := by
    rw [ew]
    exact hMw
  have hfw' : FracPower bh ((x₁ ++ sh) ++ kh ++ w₁) := by
    rw [ew]
    exact hfbh
  obtain ⟨Mr, -, -, hR₂, Pn, xn, hBn, hMn₂, hup, hlow, -⟩ :=
    hC.update_right ha₂ hA₁ hMn hv₂ h1₂ h2₂ T₂ hv₂' hS'' hsN₁' hMw' hPx' hbh hfw'
      (by rw [hbhl]; omega) hSle
  have hfin : C.can (P₂ ++ v₂ ++ S'') = Pn ++ (xn ++ kh ++ w₁) ++ S' := by
    rw [T₂.hres, hR₂]
    have e : L₂ ++ F₃ ++ v₂' ++ H₃ ++ (Mr ++ (kh ++ w₁ ++ S')) =
        ((L₂ ++ F₃ ++ v₂' ++ H₃) ++ Mr) ++ (kh ++ w₁ ++ S') := by
      simp [List.append_assoc]
    rw [e, hBn]
    simp [List.append_assoc]
  have hs₂ := TState.invG_step hC hS1 hSle hτS j s hs
  obtain ⟨Pr, xr, yr, Sr, br, hor, -, ⟨-, hx2⟩, -, -, hyr⟩ :=
    TState.occ_step hC hS1 hSle hτS (Ne.symm hne) s hs h
  obtain ⟨-, hxq, -, hyq, -, -⟩ := TState.occ_unique hC hq hor
  obtain ⟨-, hySq⟩ := occAux_step_succ s.tail [] s.head hnd hji h hq
  have hyl : yq.length = y.length := by
    rw [hyq]
    exact hyr (succOf_asymm s.labels hnd hji)
  obtain ⟨hyq', hSq'⟩ := List.append_inj hySq hyl
  rw [← hxq] at hx2
  rw [hyq', hSq'] at hhatq hq
  obtain ⟨aq, vq, Lq, G₁, G₂, G₃, vq', K₁, K₂, K₃, Rq', xq₁, wq₁, haq, hvq, Tq, hLq, hRq,
    hwqeq, hMq⟩ := hhatq
  have haql : aq.length = b.length :=
    hC.root_length_eq hb haq (RankCtx.fracPower_core hfb)
      (RankCtx.fracPower_core (RankCtx.IsCompl.fracPower hvq)) hkb
  have haqpos : 0 < aq.length := by
    rw [haql]
    exact hbl
  obtain ⟨w₀, hw₀, hrp⟩ := hv.rotate_pow halpos
  obtain ⟨wq₀, hwq₀, hrpq⟩ := hvq.rotate_pow haqpos
  have hqq : aq.rotate (xq ++ k ++ y).length = a.rotate (x ++ k ++ y).length :=
    suffix_root_eq (p := k ++ y) (r := w₀ ++ x) (r' := wq₀ ++ xq)
      (by rw [hw₀]; simp [List.append_assoc]) (by rw [hwq₀]; simp [List.append_assoc])
      (by rw [List.length_rotate, List.length_rotate, haql, hal])
      (by rw [List.length_rotate, hal, List.length_append]; omega)
  rw [hqq] at hrpq
  obtain ⟨c, hcdef⟩ : ∃ c, c = winv C.inv (a.rotate (x ++ k ++ y).length) := ⟨_, rfl⟩
  rw [← hcdef] at hrp hrpq
  have hc : c ∈ C.Root := by
    rw [hcdef]
    exact hC.root_inv _ (hC.root_rotate a ha _)
  have hcl : c.length = b.length := by
    rw [hcdef, winv_length, List.length_rotate, hal]
  have hcpos : 0 < c.length := by
    rw [hcl]
    exact hbl
  have iE₁ : E₁ <:+: (List.replicate C.n c).flatten := by
    rw [← hrp]
    exact ⟨winv C.inv (x ++ k ++ y) ++ D₂ ++ v', [], by simp [T.hv, List.append_assoc]⟩
  have hE₁ : E₁.length < C.S * c.length :=
    hC.runs T.side_E₁ hc ⟨C.n, iE₁⟩ ⟨[], [], by simp⟩
  obtain ⟨ρ, δ, hkhs, hδ⟩ := pow_split_right (m₁ := C.S) (m₂ := C.τ + 1) hcpos
    (show (winv C.inv (x ++ k ++ y) ++ D₂ ++ sh) ++ kh ++ E₁ = (List.replicate C.n c).flatten by
      rw [← hrp, T.hv, hkh]
      simp [List.append_assoc])
    (Nat.le_of_lt hE₁) (by rw [hcl]; omega)
  have iK₁ : K₁ <:+: (List.replicate C.n c).flatten := by
    rw [← hrpq]
    exact ⟨winv C.inv (xq ++ k ++ y) ++ G₂ ++ vq', [], by simp [Tq.hv, List.append_assoc]⟩
  have hK₁ : K₁.length < C.S * c.length :=
    hC.runs Tq.side_E₁ hc ⟨C.n, iK₁⟩ ⟨[], [], by simp⟩
  have hcostq := hC.cost_remainder haq hvq Tq
  have hlenq := hvq.length
  obtain ⟨hG₂s, -, hvlqs⟩ := hC.cost_sides haq hvq Tq
  have huq : (xq ++ k ++ y).length = xq.length + k.length + y.length := by
    simp only [List.length_append]
  rw [haql] at hcostq hlenq hG₂s
  obtain ⟨ρq, δq, hvqs, hδq⟩ := pow_split_right (m₁ := C.S) (m₂ := C.τ + 1) hcpos
    (show (winv C.inv (xq ++ k ++ y) ++ G₂) ++ vq' ++ K₁ = (List.replicate C.n c).flatten by
      rw [← hrpq, Tq.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hK₁) (by rw [hcl]; omega)
  have hrun : (s.step C i).step C j = (s.step C j).step C i :=
    TState.run_perm_of_invG hC hS1 hSle hτS (List.Perm.swap j i []) (by simp [Ne.symm hne]) s hs
  have hcomm : Pn ++ (xn ++ kh ++ w₁) ++ S' = C.can (Pq ++ vq ++ S) := by
    rw [← hfin, ← TState.step_word_of_occ hC hS1 hSle hτS _ hs₁ hoj ha₂ hv₂, hrun,
      TState.step_word_of_occ hC hS1 hSle hτS _ hs₂ hq haq hvq]
  have hMq' : C.MaxOcc Pq' (xq₁ ++ vq' ++ wq₁) Sq' := by
    rw [← hwqeq]
    exact hMq
  have hid := hC.hat_ident_right hc T Tq hRh hkhs hδ hMn₂ hLq hRq hvqs hδq hMq' hcomm
  have hwl : w.length = (x₁ ++ sh).length + kh.length + w₁.length := by
    rw [← ew]
    simp only [List.length_append]
  have hwql : wq.length = xn.length + kh.length + w₁.length := by
    rw [hwqeq, ← hid]
    simp only [List.length_append]
  rw [hbhl] at hup hlow
  exact ⟨by omega, by omega⟩

end BurnsideOdd
