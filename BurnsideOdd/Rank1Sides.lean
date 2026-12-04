import BurnsideOdd.TieBreak4

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace BurnsideOdd

namespace RankR

namespace R1S

section Lists

variable {β : Type*}

theorem head?_append_ne {l l' : List β} (h : l ≠ []) : (l ++ l').head? = l.head? := by
  rw [List.head?_append, List.head?_eq_some_head h]
  rfl

theorem getLast?_append_ne {l l' : List β} (h : l' ≠ []) : (l ++ l').getLast? = l'.getLast? := by
  rw [List.getLast?_append, List.getLast?_eq_some_getLast h]
  rfl

theorem run_eq_right {A y y' Z Z' : List β} {d : β} (h : A ++ y ++ Z = A ++ y' ++ Z')
    (hy : ∀ c ∈ y, c = d) (hy' : ∀ c ∈ y', c = d)
    (hZ : ∀ c ∈ Z.head?, c ≠ d) (hZ' : ∀ c ∈ Z'.head?, c ≠ d) : y = y' ∧ Z = Z' := by
  have h1 : y ++ Z = y' ++ Z' :=
    List.append_cancel_left (by simpa only [List.append_assoc] using h)
  rcases List.append_eq_append_iff.mp h1 with ⟨a', h2, h3⟩ | ⟨c', h2, h3⟩
  · cases a' with
    | nil =>
      simp only [List.append_nil, List.nil_append] at h2 h3
      exact ⟨h2.symm, h3⟩
    | cons c a'' =>
      exfalso
      have hc : c = d := hy' c (by rw [h2]; simp)
      exact hZ c (by rw [h3]; simp) hc
  · cases c' with
    | nil =>
      simp only [List.append_nil, List.nil_append] at h2 h3
      exact ⟨h2, h3.symm⟩
    | cons c c'' =>
      exfalso
      have hc : c = d := hy c (by rw [h2]; simp)
      exact hZ' c (by rw [h3]; simp) hc

theorem run_eq_left {Z y A Z' y' : List β} {d : β} (h : Z ++ y ++ A = Z' ++ y' ++ A)
    (hy : ∀ c ∈ y, c = d) (hy' : ∀ c ∈ y', c = d)
    (hZ : ∀ c ∈ Z.getLast?, c ≠ d) (hZ' : ∀ c ∈ Z'.getLast?, c ≠ d) : y = y' ∧ Z = Z' := by
  have h1 : Z ++ y = Z' ++ y' := List.append_cancel_right h
  have h2 : [] ++ y.reverse ++ Z.reverse = [] ++ y'.reverse ++ Z'.reverse := by
    have := congrArg List.reverse h1
    simpa only [List.reverse_append, List.nil_append] using this
  obtain ⟨e1, e2⟩ := run_eq_right h2 (fun c hc => hy c (List.mem_reverse.mp hc))
    (fun c hc => hy' c (List.mem_reverse.mp hc))
    (fun c hc => hZ c (by rwa [List.head?_reverse] at hc))
    (fun c hc => hZ' c (by rwa [List.head?_reverse] at hc))
  exact ⟨List.reverse_injective e1, List.reverse_injective e2⟩

theorem disj {P₁ u₁ S₁ P₂ x₂ T₂ : List β} {d₁ d₂ : β} (h : P₁ ++ u₁ ++ S₁ = P₂ ++ x₂ ++ T₂)
    (hu : u₁ ≠ []) (hud : ∀ c ∈ u₁, c = d₁) (hxd : ∀ c ∈ x₂, c = d₂)
    (hS : ∀ c ∈ S₁.head?, c ≠ d₁) (hlt : (P₁ ++ u₁).length < (P₂ ++ x₂).length) :
    ∃ R, P₂ = P₁ ++ u₁ ++ R := by
  have p1 : P₁ ++ u₁ <+: P₂ ++ x₂ ++ T₂ := by rw [← h]; exact List.prefix_append _ _
  have p2 : P₂ <+: P₂ ++ x₂ ++ T₂ := by rw [List.append_assoc]; exact List.prefix_append _ _
  have p3 : P₂ ++ x₂ <+: P₂ ++ x₂ ++ T₂ := List.prefix_append _ _
  by_cases hle : (P₁ ++ u₁).length ≤ P₂.length
  · obtain ⟨R, hR⟩ := List.prefix_of_prefix_length_le p1 p2 hle
    exact ⟨R, hR.symm⟩
  · exfalso
    obtain ⟨M, hM⟩ := List.prefix_of_prefix_length_le p2 p1 (by omega)
    obtain ⟨N, hN⟩ := List.prefix_of_prefix_length_le p1 p3 (by omega)
    have hx : x₂ = M ++ N := by
      have : P₂ ++ x₂ = P₂ ++ (M ++ N) := by rw [← hN, ← hM, List.append_assoc]
      exact List.append_cancel_left this
    have hMl : (P₂ ++ M).length = (P₁ ++ u₁).length := by rw [hM]
    have hNl : (P₁ ++ u₁ ++ N).length = (P₂ ++ x₂).length := by rw [hN]
    simp only [List.length_append] at hMl hNl hlt hle
    have hMne : M ≠ [] := by
      intro e
      subst e
      simp only [List.length_nil] at hMl
      omega
    have hlast : M.getLast hMne = d₁ := by
      have e1 : (P₂ ++ M).getLast? = (P₁ ++ u₁).getLast? := by rw [hM]
      rw [getLast?_append_ne hMne, getLast?_append_ne hu, List.getLast?_eq_some_getLast hMne,
        List.getLast?_eq_some_getLast hu] at e1
      rw [Option.some.inj e1]
      exact hud _ (List.getLast_mem hu)
    have hd : d₁ = d₂ := by
      rw [← hlast]
      exact hxd _ (by rw [hx]; exact List.mem_append_left _ (List.getLast_mem hMne))
    have hS₁ : S₁ = N ++ T₂ := by
      have : P₁ ++ u₁ ++ S₁ = P₁ ++ u₁ ++ (N ++ T₂) := by
        rw [h, ← hN]
        simp only [List.append_assoc]
      exact List.append_cancel_left this
    cases N with
    | nil => simp only [List.length_nil] at hNl; omega
    | cons c N' =>
      apply hS c (by rw [hS₁]; simp)
      rw [hd]
      exact hxd c (by rw [hx]; simp)

end Lists

section Letters

variable {m : ℕ}

theorem isReduced_of_const {v : List (Fin m × Bool)} {e : Fin m × Bool} (hve : ∀ c ∈ v, c = e) :
    FreeGroup.IsReduced v := by
  rw [List.eq_replicate_iff.mpr ⟨rfl, hve⟩]
  exact isReduced_replicate' e _

theorem nbr {L u R : List (Fin m × Bool)} {d : Fin m × Bool}
    (hred : FreeGroup.IsReduced (L ++ u ++ R)) (hne : u ≠ []) (hu : ∀ c ∈ u, c = d)
    (hL : ∀ c ∈ L.getLast?, c ≠ d) (hR : ∀ c ∈ R.head?, c ≠ d) :
    (∀ c ∈ L.getLast?, c.1 ≠ d.1) ∧ (∀ c ∈ R.head?, c.1 ≠ d.1) := by
  have hlast : u.getLast? = some d := by
    rw [List.getLast?_eq_some_getLast hne, hu _ (List.getLast_mem hne)]
  have hhead : u.head? = some d := by
    rw [List.head?_eq_some_head hne, hu _ (List.head_mem hne)]
  constructor
  · intro c hc hcd
    have h1 : FreeGroup.IsReduced (L ++ (u ++ R)) := by rwa [← List.append_assoc]
    unfold FreeGroup.IsReduced at h1
    have h2 := (List.isChain_append.mp h1).2.2 c hc d
      (by rw [head?_append_ne hne, hhead]; rfl)
    exact hL c hc (Prod.ext hcd (h2 hcd))
  · intro c hc hcd
    unfold FreeGroup.IsReduced at hred
    have h2 := (List.isChain_append.mp hred).2.2 d
      (by rw [getLast?_append_ne hne, hlast]; rfl) c hc
    exact hR c hc (Prod.ext hcd (h2 hcd.symm).symm)

theorem red_replace {L u R v : List (Fin m × Bool)} {e : Fin m × Bool} {g : Fin m}
    (hred : FreeGroup.IsReduced (L ++ u ++ R)) (hLg : ∀ c ∈ L.getLast?, c.1 ≠ g)
    (hRg : ∀ c ∈ R.head?, c.1 ≠ g) (hv : v ≠ []) (hve : ∀ c ∈ v, c = e) (heg : e.1 = g) :
    FreeGroup.IsReduced (L ++ v ++ R) := by
  have rL : FreeGroup.IsReduced L := hred.infix ⟨[], u ++ R, by simp [List.append_assoc]⟩
  have rR : FreeGroup.IsReduced R := hred.infix ⟨L ++ u, [], by simp⟩
  have rv : FreeGroup.IsReduced v := isReduced_of_const hve
  unfold FreeGroup.IsReduced at rL rR rv ⊢
  apply List.IsChain.append (List.IsChain.append rL rv ?_) rR ?_
  · intro x hx y hy hxy
    have hy1 : y.1 = g := by rw [hve y (List.mem_of_mem_head? hy)]; exact heg
    exact absurd (hxy.trans hy1) (hLg x hx)
  · intro x hx y hy hxy
    rw [getLast?_append_ne hv] at hx
    have hx1 : x.1 = g := by rw [hve x (List.mem_of_mem_getLast? hx)]; exact heg
    exact absurd (hxy.symm.trans hx1) (hRg y hy)

theorem head_gen {R u v T : List (Fin m × Bool)} {g g' : Fin m} (hu : u ≠ []) (hv : v ≠ [])
    (hug : ∀ c ∈ u, c.1 = g) (hvg : ∀ c ∈ v, c.1 = g)
    (h : ∀ c ∈ (R ++ u ++ T).head?, c.1 ≠ g') : ∀ c ∈ (R ++ v ++ T).head?, c.1 ≠ g' := by
  cases R with
  | cons r R' => simpa using h
  | nil =>
    simp only [List.nil_append] at h ⊢
    rw [head?_append_ne hu, List.head?_eq_some_head hu] at h
    rw [head?_append_ne hv]
    intro c hc
    have hu0 := h (u.head hu) rfl
    rw [hvg c (List.mem_of_mem_head? hc)]
    rw [hug _ (List.head_mem hu)] at hu0
    exact hu0

theorem last_gen {T u v R : List (Fin m × Bool)} {g g' : Fin m} (hu : u ≠ []) (hv : v ≠ [])
    (hug : ∀ c ∈ u, c.1 = g) (hvg : ∀ c ∈ v, c.1 = g)
    (h : ∀ c ∈ (T ++ u ++ R).getLast?, c.1 ≠ g') : ∀ c ∈ (T ++ v ++ R).getLast?, c.1 ≠ g' := by
  have h' : ∀ c ∈ (R.reverse ++ u.reverse ++ T.reverse).head?, c.1 ≠ g' := by
    intro c hc
    apply h
    rw [← List.head?_reverse]
    simpa only [List.reverse_append, List.append_assoc] using hc
  intro c hc
  apply head_gen (R := R.reverse) (T := T.reverse) (u := u.reverse) (v := v.reverse)
    (by simpa using hu) (by simpa using hv) (fun c hc => hug c (List.mem_reverse.mp hc))
    (fun c hc => hvg c (List.mem_reverse.mp hc)) h' c
  rw [← List.head?_reverse] at hc
  simpa only [List.reverse_append, List.append_assoc] using hc

end Letters

section R1Def

variable {m : ℕ}

structure R1 (C : RankCtx (Fin m × Bool)) : Prop where
  ax : C.Axioms
  can_eq : ∀ A, C.can A = FreeGroup.reduce A
  inv_eq : ∀ p, C.inv p = (p.1, !p.2)
  root_len : ∀ a ∈ C.Root, a.length = 1

variable {C : RankCtx (Fin m × Bool)}

theorem R1.reduced (hR : R1 C) {A : List (Fin m × Bool)} (hA : A ∈ C.Can) :
    FreeGroup.IsReduced A := by
  have h := hR.ax.can_of_mem A hA
  rw [hR.can_eq] at h
  exact FreeGroup.IsReduced.of_reduce_eq h

theorem R1.frac (hR : R1 C) {u : List (Fin m × Bool)} (hu : C.IsFrac u) :
    ∃ d, [d] ∈ C.Root ∧ ∀ c ∈ u, c = d := by
  obtain ⟨a, ha, N, hN⟩ := hu
  obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp (hR.root_len a ha)
  refine ⟨d, ha, fun c hc => ?_⟩
  rw [List.flatten_replicate_singleton] at hN
  exact List.eq_of_mem_replicate (hN.subset hc)

theorem frac_of {β : Type*} {C' : RankCtx β} {d : β} {u : List β} (hd : [d] ∈ C'.Root)
    (hu : ∀ c ∈ u, c = d) : C'.IsFrac u :=
  ⟨[d], hd, u.length, by
    rw [List.flatten_replicate_singleton, ← List.eq_replicate_iff.mpr ⟨rfl, hu⟩]⟩

theorem maxOcc_head {β : Type*} {C' : RankCtx β} {L u R : List β} {d : β} (hd : [d] ∈ C'.Root)
    (hu : ∀ c ∈ u, c = d) (hM : C'.MaxOcc L u R) : ∀ c ∈ R.head?, c ≠ d := by
  intro c hc hcd
  cases R with
  | nil => simp at hc
  | cons c' R₀ =>
    have hc' : c' = c := by simpa using hc
    have := (hM.2 [] [c'] L R₀ (by simp) (by simp) (frac_of hd ?_)).2
    · simp at this
    · intro e he
      simp only [List.nil_append, List.mem_append, List.mem_singleton] at he
      rcases he with h | h
      · exact hu e h
      · rw [h, hc', hcd]

theorem maxOcc_last {β : Type*} {C' : RankCtx β} {L u R : List β} {d : β} (hd : [d] ∈ C'.Root)
    (hu : ∀ c ∈ u, c = d) (hM : C'.MaxOcc L u R) : ∀ c ∈ L.getLast?, c ≠ d := by
  intro c hc hcd
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hc
  have := (hM.2 [c] [] ys R hys (by simp) (frac_of hd ?_)).1
  · simp at this
  · intro e he
    simp only [List.append_nil, List.singleton_append, List.mem_cons] at he
    rcases he with h | h
    · rw [h, hcd]
    · exact hu e h

theorem compl_r1 (hR : R1 C) {a u v : List (Fin m × Bool)} {d : Fin m × Bool} (ha : a ∈ C.Root)
    (hu : ∀ c ∈ u, c = d) (hne : u ≠ []) (hc : C.IsCompl a u v) :
    u.length ≤ C.n ∧ v.length = C.n - u.length ∧ ∀ c ∈ v, c = (d.1, !d.2) := by
  obtain ⟨e, rfl⟩ := List.length_eq_one_iff.mp (hR.root_len a ha)
  obtain ⟨w, hw, rfl⟩ := hc
  rw [List.flatten_replicate_singleton] at hw
  have hl := congrArg List.length hw
  simp only [List.length_append, List.length_replicate] at hl
  have he : e = d := by
    have h1 : u.head hne ∈ List.replicate C.n e := by
      rw [← hw]
      exact List.mem_append_left _ (List.head_mem hne)
    rw [← List.eq_of_mem_replicate h1]
    exact hu _ (List.head_mem hne)
  refine ⟨by omega, by rw [winv_length]; omega, ?_⟩
  intro c hc
  unfold winv at hc
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  have : c' = e := List.eq_of_mem_replicate
    (by rw [← hw]; exact List.mem_append_right _ (List.mem_reverse.mp hc'))
  rw [hR.inv_eq, this, he]

theorem compl_mk {u : List (Fin m × Bool)} {d : Fin m × Bool} (hu : ∀ c ∈ u, c = d)
    (hle : u.length ≤ C.n) :
    C.IsCompl [d] u (winv C.inv (List.replicate (C.n - u.length) d)) := by
  refine ⟨List.replicate (C.n - u.length) d, ?_, rfl⟩
  rw [List.flatten_replicate_singleton]
  apply List.eq_replicate_iff.mpr
  refine ⟨by simp only [List.length_append, List.length_replicate]; omega, ?_⟩
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact hu c h
  · exact List.eq_of_mem_replicate h

end R1Def

section Hat

variable {m : ℕ} {C : RankCtx (Fin m × Bool)}

theorem hat_len (hR : R1 C) {P u S P' z S' : List (Fin m × Bool)}
    (hred : FreeGroup.IsReduced (P ++ u ++ S)) (hM : C.MaxOcc P u S) (hne : u ≠ [])
    (hlt : u.length < C.n) (hH : C.HatOcc P u S P' z S') : z.length + u.length = C.n := by
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, ha, hv, T2, hL, hR', hw, hMz⟩ := hH
  obtain ⟨d, hd, hud⟩ := hR.frac hM.1
  obtain ⟨-, hvl, hvd⟩ := compl_r1 hR ha hud hne hv
  obtain ⟨hPg, hSg⟩ := nbr hred hne hud (maxOcc_last hd hud hM) (maxOcc_head hd hud hM)
  have hvne : v ≠ [] := by
    intro e
    rw [e] at hvl
    simp only [List.length_nil] at hvl
    omega
  have hred' : FreeGroup.IsReduced (P ++ v ++ S) := red_replace hred hPg hSg hvne hvd rfl
  have hres := T2.hres
  rw [hR.can_eq, hred'.reduce_eq] at hres
  have hD : D₃ = D₁ ++ D₂ := by
    have h1 : C.cls (D₁ ++ D₂) = C.cls D₃ := by
      rw [hR.ax.cls_append]
      exact hR.ax.tri_cls _ _ _ T2.triD
    have h2 := hR.ax.can_eq_of_cls _ _ h1
    rw [hR.can_eq, hR.can_eq] at h2
    have r1 : FreeGroup.IsReduced (D₁ ++ D₂) := hred'.infix ⟨L', v' ++ E₁ ++ S, by
      rw [T2.hL, T2.hv]
      simp only [List.append_assoc]⟩
    have r2 : FreeGroup.IsReduced D₃ := hred'.infix ⟨L', v' ++ E₃ ++ R', by
      rw [hres]
      simp only [List.append_assoc]⟩
    rw [r1.reduce_eq, r2.reduce_eq] at h2
    exact h2.symm
  have hE : E₃ = E₁ ++ E₂ := by
    have h1 : C.cls (E₁ ++ E₂) = C.cls E₃ := by
      rw [hR.ax.cls_append]
      exact hR.ax.tri_cls _ _ _ T2.triE
    have h2 := hR.ax.can_eq_of_cls _ _ h1
    rw [hR.can_eq, hR.can_eq] at h2
    have r1 : FreeGroup.IsReduced (E₁ ++ E₂) := hred'.infix ⟨P ++ D₂ ++ v', R', by
      rw [T2.hR, T2.hv]
      simp only [List.append_assoc]⟩
    have r2 : FreeGroup.IsReduced E₃ := hred'.infix ⟨L' ++ D₃ ++ v', R', hres.symm⟩
    rw [r1.reduce_eq, r2.reduce_eq] at h2
    exact h2.symm
  have hx : P' ++ x₁ ++ [] = P ++ D₂ ++ [] := by
    rw [List.append_nil, List.append_nil, ← hL, hD, T2.hL, List.append_assoc]
  have hy : [] ++ w₁ ++ S' = [] ++ E₁ ++ S := by
    rw [List.nil_append, List.nil_append, ← hR', hE, T2.hR, List.append_assoc]
  obtain ⟨e', he', hze'⟩ := hR.frac hMz.1
  obtain ⟨c0, hc0⟩ := List.exists_mem_of_ne_nil v' T2.hne
  have hv'v : ∀ c ∈ v', c ∈ v := fun c hc => by rw [T2.hv]; simp [hc]
  have hee : e' = (d.1, !d.2) := by
    rw [← hze' c0 (by rw [hw]; simp [hc0]), hvd c0 (hv'v c0 hc0)]
  subst hee
  have hx₁ : ∀ c ∈ x₁, c = (d.1, !d.2) := fun c hc => hze' c (by rw [hw]; simp [hc])
  have hw₁ : ∀ c ∈ w₁, c = (d.1, !d.2) := fun c hc => hze' c (by rw [hw]; simp [hc])
  have hD₂ : ∀ c ∈ D₂, c = (d.1, !d.2) := fun c hc => hvd c (by rw [T2.hv]; simp [hc])
  have hE₁ : ∀ c ∈ E₁, c = (d.1, !d.2) := fun c hc => hvd c (by rw [T2.hv]; simp [hc])
  have hPl : ∀ c ∈ P.getLast?, c ≠ (d.1, !d.2) := fun c hc hcd => hPg c hc (by rw [hcd])
  have hSh : ∀ c ∈ S.head?, c ≠ (d.1, !d.2) := fun c hc hcd => hSg c hc (by rw [hcd])
  obtain ⟨ex, -⟩ := run_eq_left hx hx₁ hD₂ (maxOcc_last he' hze' hMz) hPl
  obtain ⟨ey, -⟩ := run_eq_right hy hw₁ hE₁ (maxOcc_head he' hze' hMz) hSh
  have hzv : z = v := by rw [hw, ex, ey, T2.hv]
  rw [hzv, hvl]
  omega

end Hat

section States

variable {m : ℕ} {C : RankCtx (Fin m × Bool)}

theorem occ_letters {ι : Type*} [DecidableEq ι] (hR : R1 C) {s : TState ι (Fin m × Bool)} {i : ι}
    {P x k y S b : List (Fin m × Bool)} (h : s.Occ C i P x k y S b) :
    ∃ d, [d] ∈ C.Root ∧ (∀ c ∈ x ++ k ++ y, c = d) ∧ k ≠ [] ∧ C.MaxOcc P (x ++ k ++ y) S := by
  obtain ⟨hM, hb, -, hkb⟩ := occAux_data _ _ _ h
  obtain ⟨d, hd, hud⟩ := hR.frac hM.1
  refine ⟨d, hd, hud, ?_, hM⟩
  intro hk
  rw [hk, hR.root_len b hb] at hkb
  simp at hkb

theorem step_keep (hR : R1 C) (K : TC.Std C) {s : TState ℕ (Fin m × Bool)} (hs : s.InvG C)
    (hnd : s.labels.Nodup)
    (hbd : ∀ j P x k y S b, s.Occ C j P x k y S b → (x ++ k ++ y).length < C.n)
    {i j : ℕ} (hi : i ∈ s.labels) (hj : j ∈ s.labels) (hij : i ≠ j)
    {P x k y S b : List (Fin m × Bool)} (h : s.Occ C i P x k y S b) :
    ∃ P' S' b', (s.step C j).Occ C i P' x k y S' b' := by
  obtain ⟨Pj, xj, kj, yj, Sj, bj, hj'⟩ := TState.occ_exists hs hj
  obtain ⟨d, hd, hud, hk, hM⟩ := occ_letters hR h
  obtain ⟨dj, hdj, hujd, hkj, hMj⟩ := occ_letters hR hj'
  have hW := TState.occ_word h
  have hWj := TState.occ_word hj'
  have hred : FreeGroup.IsReduced s.word := hR.reduced hs.1
  have hred1 : FreeGroup.IsReduced (P ++ (x ++ k ++ y) ++ S) := by rw [← hW]; exact hred
  have hred2 : FreeGroup.IsReduced (Pj ++ (xj ++ kj ++ yj) ++ Sj) := by rw [← hWj]; exact hred
  have hune : x ++ k ++ y ≠ [] := by simp [hk]
  have hularge : xj ++ kj ++ yj ≠ [] := by simp [hkj]
  obtain ⟨hPg, hSg⟩ := nbr hred1 hune hud (maxOcc_last hd hud hM) (maxOcc_head hd hud hM)
  obtain ⟨hPjg, hSjg⟩ := nbr hred2 hularge hujd (maxOcc_last hdj hujd hMj)
    (maxOcc_head hdj hujd hMj)
  have hltj := hbd j Pj xj kj yj Sj bj hj'
  have hcj : C.IsCompl [dj] (xj ++ kj ++ yj)
      (winv C.inv (List.replicate (C.n - (xj ++ kj ++ yj).length) dj)) :=
    compl_mk hujd (by omega)
  obtain ⟨-, hvjl, hvjd⟩ := compl_r1 hR hdj hujd hularge hcj
  generalize winv C.inv (List.replicate (C.n - (xj ++ kj ++ yj).length) dj) = vj at hcj hvjl hvjd
  have hvlarge : vj ≠ [] := by
    intro e
    rw [e] at hvjl
    simp only [List.length_nil] at hvjl
    omega
  have hnew : (s.step C j).word = Pj ++ vj ++ Sj := by
    rw [TState.step_word_of_occ K.ax K.S1 K.Sle K.τS s hs hj' hdj hcj, hR.can_eq]
    exact (red_replace hred2 hPjg hSjg hvlarge hvjd rfl).reduce_eq
  have hug : ∀ c ∈ xj ++ kj ++ yj, c.1 = dj.1 := fun c hc => by rw [hujd c hc]
  have hvg : ∀ c ∈ vj, c.1 = dj.1 := fun c hc => by rw [hvjd c hc]
  have hdd : ∀ {d' : Fin m × Bool} {x' y' : List (Fin m × Bool)},
      (∀ c ∈ x' ++ k ++ y', c = d') → d' = d := by
    intro d' x' y' hud'
    obtain ⟨c0, hc0⟩ := List.exists_mem_of_ne_nil k hk
    rw [← hud' c0 (by simp [hc0]), hud c0 (by simp [hc0])]
  rcases TC.before_total s.labels hi hj hij with hb | hb
  · obtain ⟨y', S', c', h', -⟩ := TC.occ_step_keep_left K hs hnd hb h
    have hlt := TC.occ_end_before K hs hnd hb h hj'
    have e0 : P ++ (x ++ k ++ y) ++ S = Pj ++ xj ++ (kj ++ yj ++ Sj) := by
      rw [← hW, hWj]
      simp only [List.append_assoc]
    obtain ⟨R, hPj⟩ := disj e0 hune hud (fun c hc => hujd c (by simp [hc]))
      (maxOcc_head hd hud hM) hlt
    have hS : S = R ++ (xj ++ kj ++ yj) ++ Sj := by
      have : P ++ (x ++ k ++ y) ++ S = P ++ (x ++ k ++ y) ++ (R ++ (xj ++ kj ++ yj) ++ Sj) := by
        rw [← hW, hWj, hPj]
        simp only [List.append_assoc]
      exact List.append_cancel_left this
    obtain ⟨d', hd', hud', -, hM'⟩ := occ_letters hR h'
    have e' := hdd hud'
    subst e'
    have e1 : (P ++ x ++ k) ++ y ++ (R ++ vj ++ Sj) = (P ++ x ++ k) ++ y' ++ S' := by
      have := hnew.symm.trans (TState.occ_word h')
      rw [hPj] at this
      simpa only [List.append_assoc] using this
    have hZ : ∀ c ∈ (R ++ vj ++ Sj).head?, c ≠ d' := by
      have h1 : ∀ c ∈ (R ++ (xj ++ kj ++ yj) ++ Sj).head?, c.1 ≠ d'.1 := by
        rw [← hS]
        exact hSg
      intro c hc hcd
      exact head_gen hularge hvlarge hug hvg h1 c hc (by rw [hcd])
    obtain ⟨hyy, -⟩ := run_eq_right e1 (fun c hc => hud c (by simp [hc]))
      (fun c hc => hud' c (by simp [hc])) hZ (maxOcc_head hd' hud' hM')
    rw [← hyy] at h'
    exact ⟨P, S', c', h'⟩
  · obtain ⟨P', x', c', h', -⟩ := TC.occ_step_keep_right K hs hnd hb h
    have hlt := TC.occ_end_before K hs hnd hb hj' h
    have e0 : Pj ++ (xj ++ kj ++ yj) ++ Sj = P ++ x ++ (k ++ y ++ S) := by
      rw [← hWj, hW]
      simp only [List.append_assoc]
    obtain ⟨R, hP⟩ := disj e0 hularge hujd (fun c hc => hud c (by simp [hc]))
      (maxOcc_head hdj hujd hMj) hlt
    have hSj : Sj = R ++ (x ++ k ++ y) ++ S := by
      have : Pj ++ (xj ++ kj ++ yj) ++ Sj =
          Pj ++ (xj ++ kj ++ yj) ++ (R ++ (x ++ k ++ y) ++ S) := by
        rw [← hWj, hW, hP]
        simp only [List.append_assoc]
      exact List.append_cancel_left this
    obtain ⟨d', hd', hud', -, hM'⟩ := occ_letters hR h'
    have e' := hdd hud'
    subst e'
    have e1 : (Pj ++ vj ++ R) ++ x ++ (k ++ y ++ S) = P' ++ x' ++ (k ++ y ++ S) := by
      have := hnew.symm.trans (TState.occ_word h')
      rw [hSj] at this
      simpa only [List.append_assoc] using this
    have hZ : ∀ c ∈ (Pj ++ vj ++ R).getLast?, c ≠ d' := by
      have h1 : ∀ c ∈ (Pj ++ (xj ++ kj ++ yj) ++ R).getLast?, c.1 ≠ d'.1 := by
        rw [← hP]
        exact hPg
      intro c hc hcd
      exact last_gen hularge hvlarge hug hvg h1 c hc (by rw [hcd])
    obtain ⟨hxx, -⟩ := run_eq_left e1 (fun c hc => hud c (by simp [hc]))
      (fun c hc => hud' c (by simp [hc])) hZ (maxOcc_last hd' hud' hM')
    rw [← hxx] at h'
    exact ⟨P', S, c', h'⟩

def Good (C : RankCtx (Fin m × Bool)) (θ : ℕ) (X : List (Fin m × Bool))
    (s : TState ℕ (Fin m × Bool)) : Prop :=
  s.InvG C ∧ s.labels.Nodup ∧ ∀ i P x k y S b, s.Occ C i P x k y S b →
    ∃ P₀ S₀, C.LongOcc θ X P₀ (x ++ k ++ y) S₀ ∧ P₀.length = i

theorem long_bound (hR : R1 C) {θ : ℕ} {X : List (Fin m × Bool)} (HX : C.WordHyp θ X)
    {P u S : List (Fin m × Bool)} (h : C.LongOcc θ X P u S) :
    u.length + (4 * C.S + 3 * C.τ + 4) ≤ C.n := by
  obtain ⟨hA, hM, a, ha, hf, hθ⟩ := h
  have := HX.semi P u S a hA hM ha hf hθ
  rw [hR.root_len a ha] at this
  have h4 := C.semiDepth_ge θ
  simp only [Nat.mul_one] at this
  omega

theorem good_step (hR : R1 C) (K : TC.Std C) {θ : ℕ} {X : List (Fin m × Bool)}
    (HX : C.WordHyp θ X) {s : TState ℕ (Fin m × Bool)} (hg : Good C θ X s) (j : ℕ) :
    Good C θ X (s.step C j) := by
  obtain ⟨hs, hnd, h3⟩ := hg
  by_cases hj : j ∈ s.labels
  · refine ⟨TState.invG_step K.ax K.S1 K.Sle K.τS j s hs,
      by rw [TState.labels_step]; exact hnd.erase j, ?_⟩
    intro i P x k y S b h
    have hi : i ∈ (s.step C j).labels := occAux_mem _ _ _ h
    rw [TState.labels_step] at hi
    have hij : i ≠ j := by
      intro e
      subst e
      exact ((List.Nodup.mem_erase_iff hnd).mp hi).1 rfl
    have him : i ∈ s.labels := List.mem_of_mem_erase hi
    obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, h₁⟩ := TState.occ_exists hs him
    have hbd : ∀ j' P x k y S b, s.Occ C j' P x k y S b → (x ++ k ++ y).length < C.n := by
      intro j' P x k y S b ho
      obtain ⟨P₀, S₀, hl, -⟩ := h3 _ _ _ _ _ _ _ ho
      have := long_bound hR HX hl
      omega
    obtain ⟨P', S', b', h'⟩ := step_keep hR K hs hnd hbd him hj hij h₁
    obtain ⟨-, e2, e3, e4, -⟩ := TState.occ_unique K.ax h' h
    obtain ⟨P₀, S₀, hl, hP⟩ := h3 _ _ _ _ _ _ _ h₁
    exact ⟨P₀, S₀, by rw [← e2, ← e3, ← e4]; exact hl, hP⟩
  · rw [TState.step_of_not_mem C j s hj]
    exact ⟨hs, hnd, h3⟩

theorem good_run (hR : R1 C) (K : TC.Std C) {θ : ℕ} {X : List (Fin m × Bool)}
    (HX : C.WordHyp θ X) :
    ∀ (σ : List ℕ) (s : TState ℕ (Fin m × Bool)), Good C θ X s → Good C θ X (s.run C σ) := by
  intro σ
  induction σ with
  | nil => intro s hg; exact hg
  | cons a σ ih => intro s hg; exact ih _ (good_step hR K HX hg a)

theorem good_ofWord (hR : R1 C) {θ : ℕ} {X : List (Fin m × Bool)} (HX : C.WordHyp θ X) :
    Good C θ X (TState.ofWord C θ X) :=
  ⟨TState.ofWord_invG hR.ax HX, TState.ofWord_nodup hR.ax HX, fun _ _ _ _ _ _ _ h =>
    ⟨_, _, (TState.ofWord_occ hR.ax HX h).2, (TState.ofWord_occ hR.ax HX h).1⟩⟩

theorem sides_general (hR : R1 C) (K : TC.Std C) {θ : ℕ} {X : List (Fin m × Bool)}
    (HX : C.WordHyp θ X) {P w S : List (Fin m × Bool)} (hlong : C.LongOcc θ X P w S)
    {γ : List ℕ} {z : List (Fin m × Bool)} {B : ℕ}
    (hside : ((TState.ofWord C θ X).sys C).Side γ P.length z B) :
    (P.length ∉ γ → z.length = w.length) ∧ (P.length ∈ γ → z.length + w.length = C.n) := by
  have hG := good_ofWord hR HX
  change (TState.ofWord C θ X).Side C γ P.length z B at hside
  have key : ∀ (σ : List ℕ) (x k y P₁ S₁ b : List (Fin m × Bool)),
      ((TState.ofWord C θ X).run C σ).Occ C P.length P₁ x k y S₁ b → x ++ k ++ y = w := by
    intro σ x k y P₁ S₁ b ho
    obtain ⟨-, -, h3⟩ := good_run hR K HX σ _ hG
    obtain ⟨P₀, S₀, hl, hP⟩ := h3 _ _ _ _ _ _ _ ho
    exact (RankCtx.maxOcc_eq_of_start hl.1 hlong.1 hl.2.1 hlong.2.1 hP).2.1
  constructor
  · intro hi
    rw [TState.side_of_not_mem hi] at hside
    obtain ⟨P₁, x, k, y, S₁, b, ho, rfl, -⟩ := hside
    rw [key γ x k y P₁ S₁ b ho]
  · intro hi
    rw [TState.side_of_mem hi] at hside
    obtain ⟨P₁, x, k, y, S₁, b, P', S', ho, hH, -⟩ := hside
    have e := key _ x k y P₁ S₁ b ho
    obtain ⟨hinv, -, -⟩ := good_run hR K HX (γ.erase P.length) _ hG
    have hred : FreeGroup.IsReduced (P₁ ++ (x ++ k ++ y) ++ S₁) := by
      rw [← TState.occ_word ho]
      exact hR.reduced hinv.1
    obtain ⟨-, -, -, hk, hM⟩ := occ_letters hR ho
    have hne : x ++ k ++ y ≠ [] := by simp [hk]
    rw [e] at hred hM hne hH
    have hb := long_bound hR HX hlong
    exact hat_len hR hred hM hne (by omega) hH

end States

end R1S

open R1S

section Final

variable {m n τ : ℕ}

theorem r1_ctxR (T : TowerFull m n τ 0 ((0 : ℕ) : ℕ∞)) (hτ : 2 ≤ τ) (hτn : τ ≤ n) :
    R1 (ctxR T) where
  ax := (hyps T (by omega) hτ hτn).1
  can_eq := fun A => by rw [ctxR_can]; exact T.can_zero A
  inv_eq := fun _ => rfl
  root_len := by
    intro a ha
    rw [mem_root] at ha
    unfold relDef at ha
    simp only [↓reduceIte] at ha
    obtain ⟨x, e, -, hx⟩ := ha
    rw [TowerGlue.flatten_replicate_inj (by omega) e]
    exact hx

theorem std_ctxR {k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 2 ≤ τ) (hτn : τ ≤ n) :
    TC.Std (ctxR T) :=
  ⟨(hyps T (by omega) hτ hτn).1, by show 1 ≤ τ; omega, by show τ ≤ τ + 1; omega,
    by show τ ≤ 2 * τ + 2; omega⟩

theorem rank1Sides_k0 (T : TowerFull m n τ 0 ((0 : ℕ) : ℕ∞)) (hτ : 2 ≤ τ) (hτn : τ ≤ n) :
    Rank1Sides T := by
  intro X HX P w S hlong γ z B _ hside
  exact sides_general (r1_ctxR T hτ hτn) (std_ctxR T hτ hτn) HX hlong hside

theorem rank1Sides_of_eq {k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 2 ≤ τ) (hτn : τ ≤ n) :
    k = 0 → Rank1Sides T := by
  intro hk
  subst hk
  exact rank1Sides_k0 T hτ hτn

end Final

end RankR

end BurnsideOdd
