import BurnsideOdd.Update
import BurnsideOdd.Section47a
import BurnsideOdd.Section71c

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

variable {α : Type*}

namespace RankCtx

variable {C : RankCtx α} {a L u R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem Axioms.overlap_lt_eqlen (hC : C.Axioms) {X p c q Y a b : List α}
    (hmax : C.MaxOcc X (p ++ c) (q ++ Y)) (hq : q ≠ [])
    (ha : a ∈ C.Root) (hza : FracPower a (p ++ c))
    (hub : FracPower b (c ++ q)) (hab : b.length = a.length) :
    c.length < a.length := by
  by_contra hlt
  have hle : a.length ≤ c.length := by omega
  have hal := (hC.root_primitive a ha).length_pos
  have hg := S47.frac_glue hal hab.symm hza hub hle
  have h0 := (hmax.2 [] q X Y (by simp) rfl ⟨a, ha, by simpa using hg⟩).2
  exact hq h0

theorem Axioms.overlap_lt_left_eqlen (hC : C.Axioms) {Y q c p X a b : List α}
    (hmax : C.MaxOcc (Y ++ q) (c ++ p) X) (hq : q ≠ [])
    (hza : FracPower a (c ++ p))
    (hb : b ∈ C.Root) (hub : FracPower b (q ++ c)) (hab : b.length = a.length) :
    c.length < a.length := by
  by_contra hlt
  have hle : b.length ≤ c.length := by omega
  have hbl := (hC.root_primitive b hb).length_pos
  have hg := S47.frac_glue hbl hab hub hza hle
  have h0 := (hmax.2 q [] Y X rfl (by simp) ⟨b, hb, by simpa [List.append_assoc] using hg⟩).1
  exact hq h0

theorem Axioms.occ_overlap_sameRoot (hC : C.Axioms) {P u S P₂ u₂ S₂ a a₂ : List α}
    (hA : P ++ u ++ S = P₂ ++ u₂ ++ S₂) (hM : C.MaxOcc P u S) (ha : a ∈ C.Root)
    (hfa : FracPower a u) (hM₂ : C.MaxOcc P₂ u₂ S₂)
    (hfa₂ : FracPower a₂ u₂) (hlen : a₂.length = a.length) (hlt : P.length < P₂.length) :
    P.length + u.length < P₂.length + a.length := by
  have hal := (hC.root_primitive a ha).length_pos
  have h0 : P ++ (u ++ S) = P₂ ++ (u₂ ++ S₂) := by simpa [List.append_assoc] using hA
  rcases List.append_eq_append_iff.mp h0 with ⟨p, hP₂, hrest⟩ | ⟨p', hP, -⟩
  · have hlp := congrArg List.length hP₂
    rw [List.length_append] at hlp
    have hpne : p ≠ [] := by
      intro h
      rw [h, List.length_nil] at hlp
      omega
    rcases List.append_eq_append_iff.mp hrest with ⟨d, hp, -⟩ | ⟨c, hu, hrest2⟩
    · have hl := congrArg List.length hp
      rw [List.length_append] at hl
      omega
    · have hlu := congrArg List.length hu
      rw [List.length_append] at hlu
      have hcontained : ∀ r, c = u₂ ++ r → S₂ = r ++ S → False := by
        intro r hc hS₂
        have hfr : C.IsFrac (p ++ u₂ ++ r) := by
          have e : p ++ u₂ ++ r = u := by
            rw [hu, hc]
            simp [List.append_assoc]
          rw [e]
          exact ⟨a, ha, hfa⟩
        exact hpne (hM₂.2 p r P S hP₂ hS₂ hfr).1
      rcases List.append_eq_append_iff.mp hrest2 with ⟨r, hc, hS₂⟩ | ⟨q, hu₂, hS⟩
      · exact (hcontained r hc hS₂).elim
      · by_cases hq : q = []
        · exfalso
          refine hcontained [] ?_ ?_
          · rw [hu₂, hq]
            simp
          · rw [hS, hq]
            simp
        · have hM' : C.MaxOcc P (p ++ c) (q ++ S₂) := by
            rw [← hu, ← hS]
            exact hM
          have hza : FracPower a (p ++ c) := by
            rw [← hu]
            exact hfa
          have hub : FracPower a₂ (c ++ q) := by
            rw [← hu₂]
            exact hfa₂
          have hov := hC.overlap_lt_eqlen hM' hq ha hza hub hlen
          omega
  · have hl := congrArg List.length hP
    rw [List.length_append] at hl
    omega

theorem Axioms.influence_b_left_eq (hC : C.Axioms) {P z' X₀ X₁ q Y D a b : List α}
    (hmax : C.MaxOcc P (z' ++ X₀ ++ X₁) (q ++ Y)) (hq : q ≠ [])
    (hD : C.Side D) (hX₀ : X₀ <:+: D)
    (hb : b ∈ C.Root) (hz : FracPower b (z' ++ X₀ ++ X₁))
    (hu : FracPower a (X₁ ++ q)) (hab : a.length = b.length) :
    X₀.length + X₁.length < C.S * b.length + b.length := by
  have i1 : X₀ <:+: z' ++ X₀ ++ X₁ := ⟨z', X₁, rfl⟩
  obtain ⟨nz, hnz⟩ := hz
  have h1 := hC.runs hD hb (⟨nz, i1.trans hnz⟩ : FracPower b X₀) hX₀
  have h2 := hC.overlap_lt_eqlen hmax hq hb ⟨nz, hnz⟩ hu hab
  omega

theorem Axioms.influence_b_left_mirror_eq (hC : C.Axioms) {Y q X₁ X₀ z' S D a b : List α}
    (hmax : C.MaxOcc (Y ++ q) (X₁ ++ (X₀ ++ z')) S) (hq : q ≠ [])
    (hD : C.Side D) (hX₀ : X₀ <:+: D)
    (hb : b ∈ C.Root) (hz : FracPower b (X₁ ++ (X₀ ++ z')))
    (ha : a ∈ C.Root) (hu : FracPower a (q ++ X₁)) (hab : a.length = b.length) :
    X₁.length + X₀.length < C.S * b.length + b.length := by
  have i1 : X₀ <:+: X₁ ++ (X₀ ++ z') := ⟨X₁, z', by simp⟩
  obtain ⟨nz, hnz⟩ := hz
  have h1 := hC.runs hD hb (⟨nz, i1.trans hnz⟩ : FracPower b X₀) hX₀
  have h2 := hC.overlap_lt_left_eqlen hmax hq ⟨nz, hnz⟩ ha hu hab
  omega

theorem Axioms.influence_b_right_eq (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {P z' Y S' b : List α}
    (hL' : L' = P ++ z') (hB : D₃ ++ v' ++ E₃ ++ R' = Y ++ S')
    (hM : C.MaxOcc P (z' ++ Y) S') (hb : b ∈ C.Root) (hMb : FracPower b (z' ++ Y))
    (hz' : C.S * b.length ≤ z'.length) (hab : a.length = b.length) :
    Y.length < C.S * b.length + b.length := by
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
      · have hM' : C.MaxOcc P ((z' ++ D₃) ++ as) (ds ++ (E₃ ++ R')) := by
          rw [List.append_assoc, ← hY, ← hS']
          exact hM
        have hMb' : FracPower b ((z' ++ D₃) ++ as) := by
          rw [List.append_assoc, ← hY]
          exact ⟨nb, hnb⟩
        have hvo : FracPower (winv C.inv a) (as ++ ds) := by
          rw [← hv'eq]
          exact hfv'
        have h3 := hC.overlap_lt_eqlen hM' hds hb hMb' hvo (by rw [hc₀l, hab])
        have hYl : Y.length = D₃.length + as.length := by rw [hY, List.length_append]
        omega
  · have hYD : Y <:+: D₃ := ⟨[], bs, by rw [hD]; simp⟩
    have hYM : Y <:+: z' ++ Y := ⟨z', [], by simp⟩
    have h3 := hC.runs T.side_D₃ hb (⟨nb, hYM.trans hnb⟩ : FracPower b Y) hYD
    omega

theorem Axioms.influence_b_right_mirror_eq (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {P' Y z' S b : List α}
    (hR' : R' = z' ++ S) (hB : L' ++ D₃ ++ v' ++ E₃ = P' ++ Y)
    (hM : C.MaxOcc P' (Y ++ z') S) (hb : b ∈ C.Root) (hMb : FracPower b (Y ++ z'))
    (hz' : C.S * b.length ≤ z'.length) (hab : a.length = b.length) :
    Y.length < C.S * b.length + b.length := by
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
      · have hM' : C.MaxOcc ((L' ++ D₃) ++ cs) (bs ++ (E₃ ++ z')) S := by
          rw [← hP', ← List.append_assoc, ← hY]
          exact hM
        have hMb' : FracPower b (bs ++ (E₃ ++ z')) := by
          rw [← List.append_assoc, ← hY]
          exact ⟨nb, hnb⟩
        have hvo : FracPower (winv C.inv a) (cs ++ bs) := by
          rw [← hv'eq]
          exact hfv'
        have h3 := hC.overlap_lt_left_eqlen hM' hcs hMb' hc₀ hvo (by rw [hc₀l, hab])
        have hYl : Y.length = bs.length + E₃.length := by rw [hY, List.length_append]
        omega
    · exact (hswallow ds (by rw [hY, hbs])).elim

theorem Axioms.lemma_4_44_left_eq (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {P z' X U' b : List α}
    (hL' : L' = P ++ z') (hX : D₁ ++ u = X ++ U') (hU' : U' ≠ [])
    (hz : C.MaxOcc P (z' ++ X) (U' ++ R)) (hb : b ∈ C.Root)
    (hzb : FracPower b (z' ++ X)) (hlen : (C.τ + 1) * b.length ≤ z'.length)
    (hSle : C.S ≤ C.τ + 1) (hab : a.length = b.length) :
    X.length < C.S * b.length + b.length ∧
      ∃ Y S', D₃ ++ v' ++ E₃ ++ R' = Y ++ S' ∧ C.MaxOcc P (z' ++ Y) S' ∧
        ∀ c ∈ C.Root, FracPower c (z' ++ Y) →
          c.length = b.length ∧ Y.length < C.S * b.length + b.length := by
  obtain ⟨nb, hnb⟩ := hzb
  have iz' : z' <:+: z' ++ X := ⟨[], X, by simp⟩
  have hfz' : FracPower b z' := ⟨nb, iz'.trans hnb⟩
  constructor
  · rcases List.append_eq_append_iff.mp hX with ⟨as, hXe, hue⟩ | ⟨bs, hD, -⟩
    · have hz' : C.MaxOcc P (z' ++ D₁ ++ as) (U' ++ R) := by
        rw [List.append_assoc, ← hXe]
        exact hz
      have hzb' : FracPower b (z' ++ D₁ ++ as) := by
        rw [List.append_assoc, ← hXe]
        exact ⟨nb, hnb⟩
      have hfu : FracPower a (as ++ U') := by
        obtain ⟨w, hw, -⟩ := hv
        have hp : u <+: (List.replicate C.n a).flatten := ⟨w, hw⟩
        rw [← hue]
        exact ⟨C.n, hp.isInfix⟩
      have hside : C.Side D₁ := ⟨D₁, D₂, D₃, T.triD, Or.inl rfl⟩
      have h3 := hC.influence_b_left_eq hz' hU' hside ⟨[], [], by simp⟩ hb hzb' hfu hab
      have hXl : X.length = D₁.length + as.length := by rw [hXe, List.length_append]
      omega
    · have hside : C.Side D₁ := ⟨D₁, D₂, D₃, T.triD, Or.inl rfl⟩
      have hXD : X <:+: D₁ := ⟨[], bs, by simp [hD]⟩
      have iX : X <:+: z' ++ X := ⟨z', [], by simp⟩
      have h3 := hC.runs hside hb (⟨nb, iX.trans hnb⟩ : FracPower b X) hXD
      omega
  · have hfr : C.IsFrac z' := ⟨b, hb, hfz'⟩
    obtain ⟨P₀, x, w, S₀, hP, hBw, hM⟩ := C.exists_maxOcc hfr P (D₃ ++ v' ++ E₃ ++ R')
    have hx : x = [] := by
      have hz' : C.MaxOcc (P₀ ++ x) (z' ++ X) (U' ++ R) := by
        rw [← hP]
        exact hz
      have hfx : C.IsFrac (x ++ z') := isFrac_infix hM.1 ⟨[], w, by simp⟩
      exact hC.no_left_extension hz' hb ⟨nb, hnb⟩ hlen hfx
    have hP' : P = P₀ := by simp [hP, hx]
    rw [hx, List.nil_append, ← hP'] at hM
    refine ⟨w, S₀, hBw, hM, ?_⟩
    intro c hc hcf
    have icz' : z' <:+: z' ++ w := ⟨[], w, by simp⟩
    obtain ⟨nc, hnc⟩ := hcf
    have hcl : c.length = b.length :=
      hC.root_length_eq hb hc hfz' ⟨nc, icz'.trans hnc⟩ hlen
    have hz'c : C.S * c.length ≤ z'.length := by
      rw [hcl]
      have h3 : C.S * b.length ≤ (C.τ + 1) * b.length :=
        Nat.mul_le_mul_right _ hSle
      omega
    have h4 := hC.influence_b_right_eq ha hA hmax hv h1 h2 T hv' hL' hBw hM hc ⟨nc, hnc⟩ hz'c
      (by rw [hcl, hab])
    rw [hcl] at h4
    exact ⟨hcl, h4⟩

theorem Axioms.lemma_4_44_right_eq (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {S z' X U' b : List α}
    (hR' : R' = z' ++ S) (hX : u ++ E₂ = U' ++ X) (hU' : U' ≠ [])
    (hz : C.MaxOcc (L ++ U') (X ++ z') S) (hb : b ∈ C.Root)
    (hzb : FracPower b (X ++ z')) (hlen : (C.τ + 1) * b.length ≤ z'.length)
    (hSle : C.S ≤ C.τ + 1) (hab : a.length = b.length) :
    X.length < C.S * b.length + b.length ∧
      ∃ P' Y, L' ++ D₃ ++ v' ++ E₃ = P' ++ Y ∧ C.MaxOcc P' (Y ++ z') S ∧
        ∀ c ∈ C.Root, FracPower c (Y ++ z') →
          c.length = b.length ∧ Y.length < C.S * b.length + b.length := by
  obtain ⟨nb, hnb⟩ := hzb
  have iz' : z' <:+: X ++ z' := ⟨X, [], by simp⟩
  have hfz' : FracPower b z' := ⟨nb, iz'.trans hnb⟩
  constructor
  · rcases List.append_eq_append_iff.mp hX with ⟨as, -, hE⟩ | ⟨bs, hue, hXe⟩
    · have hside : C.Side E₂ := ⟨E₁, E₂, E₃, T.triE, Or.inr (Or.inl rfl)⟩
      have hXE : X <:+: E₂ := ⟨as, [], by simp [hE]⟩
      have iX : X <:+: X ++ z' := ⟨[], z', by simp⟩
      have h3 := hC.runs hside hb (⟨nb, iX.trans hnb⟩ : FracPower b X) hXE
      omega
    · have hz' : C.MaxOcc (L ++ U') (bs ++ (E₂ ++ z')) S := by
        rw [← List.append_assoc, ← hXe]
        exact hz
      have hzb' : FracPower b (bs ++ (E₂ ++ z')) := by
        rw [← List.append_assoc, ← hXe]
        exact ⟨nb, hnb⟩
      have hfu : FracPower a (U' ++ bs) := by
        obtain ⟨w, hw, -⟩ := hv
        have hp : u <+: (List.replicate C.n a).flatten := ⟨w, hw⟩
        rw [← hue]
        exact ⟨C.n, hp.isInfix⟩
      have hside : C.Side E₂ := ⟨E₁, E₂, E₃, T.triE, Or.inr (Or.inl rfl)⟩
      have h3 := hC.influence_b_left_mirror_eq hz' hU' hside ⟨[], [], by simp⟩ hb hzb' ha hfu hab
      have hXl : X.length = bs.length + E₂.length := by rw [hXe, List.length_append]
      omega
  · have hfr : C.IsFrac z' := ⟨b, hb, hfz'⟩
    obtain ⟨P₀, x, w, S₀, hBx, hS, hM⟩ := C.exists_maxOcc hfr (L' ++ D₃ ++ v' ++ E₃) S
    have hw : w = [] := by
      have hz' : C.MaxOcc (L ++ U') (X ++ z') (w ++ S₀) := by
        rw [← hS]
        exact hz
      have hfw : C.IsFrac (z' ++ w) := isFrac_infix hM.1 ⟨x, [], by simp [List.append_assoc]⟩
      exact hC.no_right_extension hz' hb ⟨nb, hnb⟩ hlen hfw
    have hS' : S = S₀ := by simp [hS, hw]
    rw [hw, List.append_nil, ← hS'] at hM
    refine ⟨P₀, x, hBx, hM, ?_⟩
    intro c hc hcf
    have icz' : z' <:+: x ++ z' := ⟨x, [], by simp⟩
    obtain ⟨nc, hnc⟩ := hcf
    have hcl : c.length = b.length :=
      hC.root_length_eq hb hc hfz' ⟨nc, icz'.trans hnc⟩ hlen
    have hz'c : C.S * c.length ≤ z'.length := by
      rw [hcl]
      have h3 : C.S * b.length ≤ (C.τ + 1) * b.length :=
        Nat.mul_le_mul_right _ hSle
      omega
    have h4 := hC.influence_b_right_mirror_eq ha hA hmax hv h1 h2 T hv' hR' hBx hM hc
      ⟨nc, hnc⟩ hz'c (by rw [hcl, hab])
    rw [hcl] at h4
    exact ⟨hcl, h4⟩

end RankCtx

namespace S71c

theorem OccAt.overlap_sameRoot {C : RankCtx α} {θ : ℕ} {A : List α} (hC : C.Axioms)
    {c c' : ℕ} {u u' a a' : List α}
    (h : OccAt C θ A c u) (h' : OccAt C θ A c' u') (hlt : c < c') (ha : a ∈ C.Root)
    (hf : FracPower a u) (hf' : FracPower a' u') (hl : a'.length = a.length) :
    c + u.length < c' + a.length := by
  obtain ⟨P, S, hl1, rfl⟩ := h
  obtain ⟨P', S', hl1', rfl⟩ := h'
  exact hC.occ_overlap_sameRoot (hl1.1.symm.trans hl1'.1) hl1.2.1 ha hf hl1'.2.1 hf' hl hlt

end S71c

end BurnsideOdd
