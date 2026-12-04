import BurnsideOdd.LemF12C

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace BurnsideOdd

variable {α : Type*}

namespace RankCtx

variable {C : RankCtx α} {a L u R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem Axioms.influence_b_right_hf12 (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {P z' Y S' b : List α}
    (hL' : L' = P ++ z') (hB : D₃ ++ v' ++ E₃ ++ R' = Y ++ S')
    (hM : C.MaxOcc P (z' ++ Y) S') (hb : b ∈ C.Root) (hMb : FracPower b (z' ++ Y))
    (hz' : C.S * b.length ≤ z'.length) (hab : a.length = b.length)
    (HY : ∀ w, FracPower b w → FracPower (winv C.inv a) w → 2 * w.length < b.length) :
    2 * Y.length < 2 * (C.S * b.length) + b.length := by
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hfv' : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  have hv'c₀ : (C.τ + 1) * (winv C.inv a).length ≤ v'.length := by
    rw [hc₀l]
    exact hv'
  obtain ⟨nb, hnb⟩ := hMb
  have hswallow : ∀ cs, Y = D₃ ++ (v' ++ cs) → False := by
    intro cs hY
    have hinf : z' ++ D₃ ++ v' <:+: z' ++ Y := ⟨[], cs, by rw [hY]; simp⟩
    have i2 : v' <:+: z' ++ D₃ ++ v' := ⟨z' ++ D₃, [], by simp⟩
    have hfrb : FracPower b (z' ++ D₃ ++ v') := ⟨nb, hinf.trans hnb⟩
    have hv'b : FracPower b v' := ⟨nb, (i2.trans hinf).trans hnb⟩
    have hbl : b.length = (winv C.inv a).length :=
      hC.root_length_eq hc₀ hb hfv' hv'b hv'c₀
    have hx1 : z' ++ D₃ <:+ L' ++ D₃ := ⟨P, by rw [hL']; simp⟩
    have h3 := hC.no_swallow ha hA hmax hv h1 h2 T hv' hx1 ⟨b, hb, hfrb⟩
    rw [List.length_append] at h3
    rw [hbl, hc₀l] at hz'
    omega
  rw [List.append_assoc, List.append_assoc] at hB
  rcases List.append_eq_append_iff.mp hB with ⟨as, hY, hrest⟩ | ⟨bs, hD, -⟩
  · have hD₃M : D₃ <:+: z' ++ Y := ⟨z', as, by rw [hY]; simp⟩
    have hD₃len := hC.runs T.side_D₃ hb (⟨nb, hD₃M.trans hnb⟩ : FracPower b D₃)
      ⟨[], [], by simp⟩
    rcases List.append_eq_append_iff.mp hrest with ⟨cs, has, -⟩ | ⟨ds, hv'eq, hS'⟩
    · exact (hswallow cs (by rw [hY, has])).elim
    · by_cases hds : ds = []
      · exfalso
        apply hswallow []
        rw [hY, List.append_nil, hv'eq, hds, List.append_nil]
      · have hMb' : FracPower b ((z' ++ D₃) ++ as) := by
          rw [List.append_assoc, ← hY]
          exact ⟨nb, hnb⟩
        have hvo : FracPower (winv C.inv a) (as ++ ds) := by
          rw [← hv'eq]
          exact hfv'
        have h3 := HY as (S47.frac_sub hMb' ⟨z' ++ D₃, [], by simp⟩)
          (S47.frac_sub hvo ⟨[], ds, by simp⟩)
        have hYl : Y.length = D₃.length + as.length := by rw [hY, List.length_append]
        omega
  · have hYD : Y <:+: D₃ := ⟨[], bs, by rw [hD]; simp⟩
    have hYM : Y <:+: z' ++ Y := ⟨z', [], by simp⟩
    have h3 := hC.runs T.side_D₃ hb (⟨nb, hYM.trans hnb⟩ : FracPower b Y) hYD
    omega

theorem Axioms.influence_b_right_mirror_hf12 (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {P' Y z' S b : List α}
    (hR' : R' = z' ++ S) (hB : L' ++ D₃ ++ v' ++ E₃ = P' ++ Y)
    (hM : C.MaxOcc P' (Y ++ z') S) (hb : b ∈ C.Root) (hMb : FracPower b (Y ++ z'))
    (hz' : C.S * b.length ≤ z'.length) (hab : a.length = b.length)
    (HY : ∀ w, FracPower b w → FracPower (winv C.inv a) w → 2 * w.length < b.length) :
    2 * Y.length < 2 * (C.S * b.length) + b.length := by
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hfv' : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  have hv'c₀ : (C.τ + 1) * (winv C.inv a).length ≤ v'.length := by
    rw [hc₀l]
    exact hv'
  obtain ⟨nb, hnb⟩ := hMb
  have hswallow : ∀ ds, Y = ds ++ v' ++ E₃ → False := by
    intro ds hY
    have hinf : v' ++ (E₃ ++ z') <:+: Y ++ z' :=
      ⟨ds, [], by rw [hY]; simp [List.append_assoc]⟩
    have i2 : v' <:+: v' ++ (E₃ ++ z') := ⟨[], E₃ ++ z', by simp⟩
    have hfrb : FracPower b (v' ++ (E₃ ++ z')) := ⟨nb, hinf.trans hnb⟩
    have hv'b : FracPower b v' := ⟨nb, (i2.trans hinf).trans hnb⟩
    have hbl : b.length = (winv C.inv a).length :=
      hC.root_length_eq hc₀ hb hfv' hv'b hv'c₀
    have hy1 : E₃ ++ z' <+: E₃ ++ R' := ⟨S, by rw [hR']; simp [List.append_assoc]⟩
    have h3 := hC.no_swallow_right ha hA hmax hv h1 h2 T hv' hy1 ⟨b, hb, hfrb⟩
    rw [List.length_append] at h3
    rw [hbl, hc₀l] at hz'
    omega
  rcases List.append_eq_append_iff.mp hB with ⟨as, -, hE⟩ | ⟨bs, hW, hY⟩
  · have hYE : Y <:+: E₃ := ⟨as, [], by simp [hE]⟩
    have hYM : Y <:+: Y ++ z' := ⟨[], z', by simp⟩
    have h3 := hC.runs T.side_E₃ hb (⟨nb, hYM.trans hnb⟩ : FracPower b Y) hYE
    omega
  · have hE₃M : E₃ <:+: Y ++ z' := ⟨bs, z', by rw [hY]⟩
    have hE₃len := hC.runs T.side_E₃ hb (⟨nb, hE₃M.trans hnb⟩ : FracPower b E₃)
      ⟨[], [], by simp⟩
    rcases List.append_eq_append_iff.mp hW with ⟨cs, hP', hv'eq⟩ | ⟨ds, -, hbs⟩
    · by_cases hcs : cs = []
      · exfalso
        apply hswallow []
        rw [hY, List.nil_append, hv'eq, hcs, List.nil_append]
      · have hMb' : FracPower b (bs ++ (E₃ ++ z')) := by
          rw [← List.append_assoc, ← hY]
          exact ⟨nb, hnb⟩
        have hvo : FracPower (winv C.inv a) (cs ++ bs) := by
          rw [← hv'eq]
          exact hfv'
        have h3 := HY bs (S47.frac_sub hMb' ⟨[], E₃ ++ z', by simp⟩)
          (S47.frac_sub hvo ⟨cs, [], by simp⟩)
        have hYl : Y.length = bs.length + E₃.length := by rw [hY, List.length_append]
        omega
    · exact (hswallow ds (by rw [hY, hbs])).elim

theorem Axioms.influence_b_left_hf12 (hC : C.Axioms) {z' X₀ X₁ q D a b : List α}
    (hD : C.Side D) (hX₀ : X₀ <:+: D) (hb : b ∈ C.Root) (hz : FracPower b (z' ++ X₀ ++ X₁))
    (hu : FracPower a (X₁ ++ q))
    (HX : ∀ w, FracPower b w → FracPower a w → 2 * w.length < b.length) :
    2 * (X₀.length + X₁.length) < 2 * (C.S * b.length) + b.length := by
  have i1 : X₀ <:+: z' ++ X₀ ++ X₁ := ⟨z', X₁, rfl⟩
  have h1 := hC.runs hD hb (S47.frac_sub hz i1) hX₀
  have h2 := HX X₁ (S47.frac_sub hz ⟨z' ++ X₀, [], by simp⟩) (S47.frac_sub hu ⟨[], q, by simp⟩)
  omega

theorem Axioms.influence_b_left_mirror_hf12 (hC : C.Axioms) {q X₁ X₀ z' D a b : List α}
    (hD : C.Side D) (hX₀ : X₀ <:+: D) (hb : b ∈ C.Root) (hz : FracPower b (X₁ ++ (X₀ ++ z')))
    (hu : FracPower a (q ++ X₁))
    (HX : ∀ w, FracPower b w → FracPower a w → 2 * w.length < b.length) :
    2 * (X₁.length + X₀.length) < 2 * (C.S * b.length) + b.length := by
  have i1 : X₀ <:+: X₁ ++ (X₀ ++ z') := ⟨X₁, z', by simp⟩
  have h1 := hC.runs hD hb (S47.frac_sub hz i1) hX₀
  have h2 := HX X₁ (S47.frac_sub hz ⟨[], X₀ ++ z', by simp⟩) (S47.frac_sub hu ⟨q, [], by simp⟩)
  omega

theorem Axioms.update_left_hf12 (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {P₁ x k y S₁ N₂ b : List α}
    (hL : L = (P₁ ++ x ++ k) ++ N₂) (hsep : C.Sep N₂)
    (hM : C.MaxOcc P₁ (x ++ k ++ y) S₁) (hyS : y ++ S₁ = N₂ ++ (u ++ R))
    (hb : b ∈ C.Root) (hzb : FracPower b (x ++ k ++ y))
    (hk : (C.τ + 1) * b.length ≤ k.length) (hSle : C.S ≤ C.τ + 1)
    (hab : a.length = b.length) :
    ∃ Ml, Ml ≠ [] ∧ N₂ = Ml ++ D₁ ∧ L' = (P₁ ++ x ++ k) ++ Ml ∧
      ∃ y' S', Ml ++ (D₃ ++ v' ++ E₃ ++ R') = y' ++ S' ∧ C.MaxOcc P₁ (x ++ k ++ y') S' ∧
        ((∀ w, FracPower b w → FracPower (winv C.inv a) w → 2 * w.length < b.length) →
          2 * y'.length < 2 * y.length + (2 * (C.S * b.length) + b.length)) ∧
        ((∀ w, FracPower b w → FracPower a w → 2 * w.length < b.length) →
          2 * y.length < 2 * y'.length + (2 * (C.S * b.length) + b.length)) := by
  have hbl := (hC.root_primitive b hb).length_pos
  have T' := T
  rw [hL] at T'
  obtain ⟨w, bw, hbw, hw, hwN, hwlen⟩ := hsep
  obtain ⟨Ml, hMl, hN₂, hL'⟩ := hC.isolated_left T' hbw hw hwN hwlen
  refine ⟨Ml, hMl, hN₂, hL', ?_⟩
  have hyS' : y ++ S₁ = Ml ++ (D₁ ++ (u ++ R)) := by
    rw [hyS, hN₂]
    simp [List.append_assoc]
  have main : ∀ X, y = Ml ++ X → D₁ ++ (u ++ R) = X ++ S₁ →
      ∃ y' S', Ml ++ (D₃ ++ v' ++ E₃ ++ R') = y' ++ S' ∧ C.MaxOcc P₁ (x ++ k ++ y') S' ∧
        ((∀ w, FracPower b w → FracPower (winv C.inv a) w → 2 * w.length < b.length) →
          2 * y'.length < 2 * y.length + (2 * (C.S * b.length) + b.length)) ∧
        ((∀ w, FracPower b w → FracPower a w → 2 * w.length < b.length) →
          2 * y.length < 2 * y'.length + (2 * (C.S * b.length) + b.length)) := by
    intro X hyX hXS
    have hno : ∀ as, X = (D₁ ++ u) ++ as → R = as ++ S₁ → False := by
      intro as hXa hRa
      have hfr : C.IsFrac ((x ++ k ++ Ml ++ D₁) ++ u ++ as) := by
        have e : (x ++ k ++ Ml ++ D₁) ++ u ++ as = x ++ k ++ y := by
          rw [hyX, hXa]
          simp [List.append_assoc]
        rw [e]
        exact hM.1
      have hLe : L = P₁ ++ (x ++ k ++ Ml ++ D₁) := by
        rw [hL, hN₂]
        simp [List.append_assoc]
      have h0 := (hmax.2 (x ++ k ++ Ml ++ D₁) as P₁ S₁ hLe hRa hfr).1
      have hl := congrArg List.length h0
      simp only [List.length_append, List.length_nil] at hl
      exact hMl (List.eq_nil_of_length_eq_zero (by omega))
    have hXS' : (D₁ ++ u) ++ R = X ++ S₁ := by
      rw [List.append_assoc]
      exact hXS
    rcases List.append_eq_append_iff.mp hXS' with ⟨as, hXa, hRa⟩ | ⟨U', hDu, hS₁U⟩
    · exact (hno as hXa hRa).elim
    · by_cases hU' : U' = []
      · exfalso
        apply hno []
        · rw [hU'] at hDu
          simpa using hDu.symm
        · rw [hS₁U, hU']
          simp
      · have hL'' : L' = P₁ ++ (x ++ k ++ Ml) := by
          rw [hL']
          simp [List.append_assoc]
        have e : (x ++ k ++ Ml) ++ X = x ++ k ++ y := by
          rw [hyX]
          simp [List.append_assoc]
        have hz : C.MaxOcc P₁ ((x ++ k ++ Ml) ++ X) (U' ++ R) := by
          rw [e, ← hS₁U]
          exact hM
        have hzb' : FracPower b ((x ++ k ++ Ml) ++ X) := by
          rw [e]
          exact hzb
        have hlen : (C.τ + 1) * b.length ≤ (x ++ k ++ Ml).length := by
          simp only [List.length_append]
          omega
        obtain ⟨hXlen, Y, S', hB, hMn, hall⟩ :=
          hC.lemma_4_44_left_eq ha hA hmax hv h1 h2 T hv' hL'' hDu hU' hz hb hzb' hlen hSle hab
        obtain ⟨c, hc, hcf⟩ := hMn.1
        obtain ⟨hcl, hYlen⟩ := hall c hc hcf
        have hyl : y.length = Ml.length + X.length := by rw [hyX, List.length_append]
        have hYr : (∀ w, FracPower b w → FracPower (winv C.inv a) w → 2 * w.length < b.length) →
            2 * Y.length < 2 * (C.S * b.length) + b.length := by
          intro HY
          have hcz : FracPower c (x ++ k ++ Ml) := S47.frac_sub hcf ⟨[], Y, by simp⟩
          have hbz : FracPower b (x ++ k ++ Ml) := S47.frac_sub hzb' ⟨[], X, by simp⟩
          have hτb : b.length ≤ (C.τ + 1) * b.length := Nat.le_mul_of_pos_left _ (by omega)
          have hrot : c ~r b := FinWide.rot_of_same (by rw [hcl]; exact hbl) hcl hcz hbz
            (by rw [hcl]; omega)
          have HYc : ∀ w, FracPower c w → FracPower (winv C.inv a) w → 2 * w.length < c.length :=
            fun w h1' h2' => by rw [hcl]; exact HY w (FinWide.frac_of_rot hrot h1') h2'
          have hz'c : C.S * c.length ≤ (x ++ k ++ Ml).length := by
            rw [hcl]
            have h3 : C.S * b.length ≤ (C.τ + 1) * b.length := Nat.mul_le_mul_right _ hSle
            omega
          have h4 := hC.influence_b_right_hf12 ha hA hmax hv h1 h2 T hv' hL'' hB hMn hc hcf hz'c
            (by rw [hcl, hab]) HYc
          rw [hcl] at h4
          exact h4
        have hXr : (∀ w, FracPower b w → FracPower a w → 2 * w.length < b.length) →
            2 * X.length < 2 * (C.S * b.length) + b.length := by
          intro HX
          rcases List.append_eq_append_iff.mp hDu with ⟨as, hXe, hue⟩ | ⟨bs, hD, -⟩
          · have hzb'' : FracPower b ((x ++ k ++ Ml) ++ D₁ ++ as) := by
              rw [List.append_assoc, ← hXe]
              exact hzb'
            have hfu : FracPower a (as ++ U') := by
              obtain ⟨w, hw, -⟩ := hv
              have hp : u <+: (List.replicate C.n a).flatten := ⟨w, hw⟩
              rw [← hue]
              exact ⟨C.n, hp.isInfix⟩
            have hside : C.Side D₁ := ⟨D₁, D₂, D₃, T.triD, Or.inl rfl⟩
            have h3 := hC.influence_b_left_hf12 hside ⟨[], [], by simp⟩ hb hzb'' hfu HX
            have hXl : X.length = D₁.length + as.length := by rw [hXe, List.length_append]
            omega
          · have hside : C.Side D₁ := ⟨D₁, D₂, D₃, T.triD, Or.inl rfl⟩
            have hXD : X <:+: D₁ := ⟨[], bs, by simp [hD]⟩
            have h3 := hC.runs hside hb (S47.frac_sub hzb' ⟨x ++ k ++ Ml, [], by simp⟩) hXD
            omega
        refine ⟨Ml ++ Y, S', by rw [hB]; simp [List.append_assoc], ?_, ?_, ?_⟩
        · have e2 : x ++ k ++ (Ml ++ Y) = (x ++ k ++ Ml) ++ Y := by
            simp [List.append_assoc]
          rw [e2]
          exact hMn
        · intro HY
          have := hYr HY
          rw [List.length_append]
          omega
        · intro HX
          have := hXr HX
          rw [List.length_append]
          omega
  rcases List.append_eq_append_iff.mp hyS' with ⟨B, hMlB, hS₁⟩ | ⟨X, hyX, hXS⟩
  · by_cases hB : B = []
    · exact main [] (by simp [hMlB, hB]) (by simp [hS₁, hB])
    · have hM' : C.MaxOcc P₁ (x ++ k ++ y) (B ++ (D₃ ++ v' ++ E₃ ++ R')) := by
        rw [hS₁] at hM
        exact hM.change_right hB
      exact ⟨y, B ++ (D₃ ++ v' ++ E₃ ++ R'), by rw [hMlB]; simp [List.append_assoc], hM',
        fun _ => by omega, fun _ => by omega⟩
  · exact main X hyX hXS

theorem Axioms.update_right_hf12 (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {P₁ x k y S₁ N₁ b : List α}
    (hR : R = N₁ ++ (k ++ y ++ S₁)) (hsep : C.Sep N₁)
    (hM : C.MaxOcc P₁ (x ++ k ++ y) S₁) (hPx : P₁ ++ x = (L ++ u) ++ N₁)
    (hb : b ∈ C.Root) (hzb : FracPower b (x ++ k ++ y))
    (hk : (C.τ + 1) * b.length ≤ k.length) (hSle : C.S ≤ C.τ + 1)
    (hab : a.length = b.length) :
    ∃ Mr, Mr ≠ [] ∧ N₁ = E₂ ++ Mr ∧ R' = Mr ++ (k ++ y ++ S₁) ∧
      ∃ P' x', (L' ++ D₃ ++ v' ++ E₃) ++ Mr = P' ++ x' ∧ C.MaxOcc P' (x' ++ k ++ y) S₁ ∧
        ((∀ w, FracPower b w → FracPower (winv C.inv a) w → 2 * w.length < b.length) →
          2 * x'.length < 2 * x.length + (2 * (C.S * b.length) + b.length)) ∧
        ((∀ w, FracPower b w → FracPower a w → 2 * w.length < b.length) →
          2 * x.length < 2 * x'.length + (2 * (C.S * b.length) + b.length)) := by
  have hbl := (hC.root_primitive b hb).length_pos
  have T' := T
  rw [hR] at T'
  obtain ⟨w, bw, hbw, hw, hwN, hwlen⟩ := hsep
  obtain ⟨Mr, hMr, hN₁, hR'⟩ := hC.isolated_right T' hbw hw hwN hwlen
  refine ⟨Mr, hMr, hN₁, hR', ?_⟩
  have hPx' : P₁ ++ x = ((L ++ u) ++ E₂) ++ Mr := by
    rw [hPx, hN₁]
    simp [List.append_assoc]
  have main : ∀ X, x = X ++ Mr → P₁ ++ X = (L ++ u) ++ E₂ →
      ∃ P' x', (L' ++ D₃ ++ v' ++ E₃) ++ Mr = P' ++ x' ∧ C.MaxOcc P' (x' ++ k ++ y) S₁ ∧
        ((∀ w, FracPower b w → FracPower (winv C.inv a) w → 2 * w.length < b.length) →
          2 * x'.length < 2 * x.length + (2 * (C.S * b.length) + b.length)) ∧
        ((∀ w, FracPower b w → FracPower a w → 2 * w.length < b.length) →
          2 * x.length < 2 * x'.length + (2 * (C.S * b.length) + b.length)) := by
    intro X hxX hPX
    have hno : ∀ as, L = P₁ ++ as → X = as ++ (u ++ E₂) → False := by
      intro as hLa hXa
      have hfr : C.IsFrac (as ++ u ++ (E₂ ++ Mr ++ k ++ y)) := by
        have e : as ++ u ++ (E₂ ++ Mr ++ k ++ y) = x ++ k ++ y := by
          rw [hxX, hXa]
          simp [List.append_assoc]
        rw [e]
        exact hM.1
      have hRe : R = (E₂ ++ Mr ++ k ++ y) ++ S₁ := by
        rw [hR, hN₁]
        simp [List.append_assoc]
      have h0 := (hmax.2 as (E₂ ++ Mr ++ k ++ y) P₁ S₁ hLa hRe hfr).2
      have hl := congrArg List.length h0
      simp only [List.length_append, List.length_nil] at hl
      exact hMr (List.eq_nil_of_length_eq_zero (by omega))
    have hPX' : P₁ ++ X = L ++ (u ++ E₂) := by
      rw [hPX]
      simp [List.append_assoc]
    rcases List.append_eq_append_iff.mp hPX' with ⟨as, hLa, hXa⟩ | ⟨U', hP₁U, hUE⟩
    · exact (hno as hLa hXa).elim
    · by_cases hU' : U' = []
      · exfalso
        apply hno []
        · rw [hP₁U, hU']
          simp
        · rw [hU'] at hUE
          simpa using hUE.symm
      · have hR'' : R' = (Mr ++ k ++ y) ++ S₁ := by
          rw [hR']
          simp [List.append_assoc]
        have e : X ++ (Mr ++ k ++ y) = x ++ k ++ y := by
          rw [hxX]
          simp [List.append_assoc]
        have hz : C.MaxOcc (L ++ U') (X ++ (Mr ++ k ++ y)) S₁ := by
          rw [e, ← hP₁U]
          exact hM
        have hzb' : FracPower b (X ++ (Mr ++ k ++ y)) := by
          rw [e]
          exact hzb
        have hlen : (C.τ + 1) * b.length ≤ (Mr ++ k ++ y).length := by
          simp only [List.length_append]
          omega
        obtain ⟨hXlen, P', Y, hB, hMn, hall⟩ :=
          hC.lemma_4_44_right_eq ha hA hmax hv h1 h2 T hv' hR'' hUE hU' hz hb hzb' hlen hSle hab
        obtain ⟨c, hc, hcf⟩ := hMn.1
        obtain ⟨hcl, hYlen⟩ := hall c hc hcf
        have hxl : x.length = X.length + Mr.length := by rw [hxX, List.length_append]
        have hYr : (∀ w, FracPower b w → FracPower (winv C.inv a) w → 2 * w.length < b.length) →
            2 * Y.length < 2 * (C.S * b.length) + b.length := by
          intro HY
          have hcz : FracPower c (Mr ++ k ++ y) := S47.frac_sub hcf ⟨Y, [], by simp⟩
          have hbz : FracPower b (Mr ++ k ++ y) := S47.frac_sub hzb' ⟨X, [], by simp⟩
          have hτb : b.length ≤ (C.τ + 1) * b.length := Nat.le_mul_of_pos_left _ (by omega)
          have hrot : c ~r b := FinWide.rot_of_same (by rw [hcl]; exact hbl) hcl hcz hbz
            (by rw [hcl]; omega)
          have HYc : ∀ w, FracPower c w → FracPower (winv C.inv a) w → 2 * w.length < c.length :=
            fun w h1' h2' => by rw [hcl]; exact HY w (FinWide.frac_of_rot hrot h1') h2'
          have hz'c : C.S * c.length ≤ (Mr ++ k ++ y).length := by
            rw [hcl]
            have h3 : C.S * b.length ≤ (C.τ + 1) * b.length := Nat.mul_le_mul_right _ hSle
            omega
          have h4 := hC.influence_b_right_mirror_hf12 ha hA hmax hv h1 h2 T hv' hR'' hB hMn hc
            hcf hz'c (by rw [hcl, hab]) HYc
          rw [hcl] at h4
          exact h4
        have hXr : (∀ w, FracPower b w → FracPower a w → 2 * w.length < b.length) →
            2 * X.length < 2 * (C.S * b.length) + b.length := by
          intro HX
          have hside : C.Side E₂ := ⟨E₁, E₂, E₃, T.triE, Or.inr (Or.inl rfl)⟩
          rcases List.append_eq_append_iff.mp hUE with ⟨as, -, hE⟩ | ⟨bs, hue, hXe⟩
          · have hXE : X <:+: E₂ := ⟨as, [], by simp [hE]⟩
            have h3 := hC.runs hside hb (S47.frac_sub hzb' ⟨[], Mr ++ k ++ y, by simp⟩) hXE
            omega
          · have hzb'' : FracPower b (bs ++ (E₂ ++ (Mr ++ k ++ y))) := by
              rw [← List.append_assoc, ← hXe]
              exact hzb'
            have hfu : FracPower a (U' ++ bs) := by
              obtain ⟨w, hw, -⟩ := hv
              have hp : u <+: (List.replicate C.n a).flatten := ⟨w, hw⟩
              rw [← hue]
              exact ⟨C.n, hp.isInfix⟩
            have h3 := hC.influence_b_left_mirror_hf12 hside ⟨[], [], by simp⟩ hb hzb'' hfu HX
            have hXl : X.length = bs.length + E₂.length := by rw [hXe, List.length_append]
            omega
        refine ⟨P', Y ++ Mr, by rw [hB]; simp [List.append_assoc], ?_, ?_, ?_⟩
        · have e2 : (Y ++ Mr) ++ k ++ y = Y ++ (Mr ++ k ++ y) := by
            simp [List.append_assoc]
          rw [e2]
          exact hMn
        · intro HY
          have := hYr HY
          rw [List.length_append]
          omega
        · intro HX
          have := hXr HX
          rw [List.length_append]
          omega
  rcases List.append_eq_append_iff.mp hPx' with ⟨as, hLas, hxas⟩ | ⟨B, hP₁B, hMrB⟩
  · exact main as hxas hLas.symm
  · by_cases hB : B = []
    · exact main [] (by simp [hMrB, hB]) (by simp [hP₁B, hB])
    · have hM' : C.MaxOcc ((L' ++ D₃ ++ v' ++ E₃) ++ B) (x ++ k ++ y) S₁ := by
        rw [hP₁B] at hM
        exact hM.change_left hB
      exact ⟨(L' ++ D₃ ++ v' ++ E₃) ++ B, x, by rw [hMrB]; simp [List.append_assoc], hM',
        fun _ => by omega, fun _ => by omega⟩

end RankCtx

end BurnsideOdd
