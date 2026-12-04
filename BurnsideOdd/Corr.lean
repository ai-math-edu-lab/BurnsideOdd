import BurnsideOdd.IsolatedInv

namespace BurnsideOdd

variable {α : Type*}

namespace RankCtx

variable {C : RankCtx α} {a L u R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem Axioms.corr_end (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {P z' Y S' b : List α}
    (hL' : L' = P ++ z') (hB : D₃ ++ v' ++ E₃ ++ R' = Y ++ S')
    (hMb : FracPower b (z' ++ Y)) (hb : b ∈ C.Root)
    (hz' : C.S * b.length ≤ z'.length) :
    (∃ bs, D₃ = Y ++ bs) ∨ (∃ as ds, Y = D₃ ++ as ∧ v' = as ++ ds ∧ ds ≠ []) := by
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
  · rcases List.append_eq_append_iff.mp hrest with ⟨cs, has, -⟩ | ⟨ds, hv'eq, -⟩
    · exact (hswallow cs (by rw [hY, has])).elim
    · by_cases hds : ds = []
      · exfalso
        apply hswallow []
        rw [hY, List.append_nil, hv'eq, hds, List.append_nil]
      · exact Or.inr ⟨as, ds, hY, hv'eq, hds⟩
  · exact Or.inl ⟨bs, hD⟩

theorem Axioms.corr_start (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {P' Y z' S b : List α}
    (hR' : R' = z' ++ S) (hB : L' ++ D₃ ++ v' ++ E₃ = P' ++ Y)
    (hMb : FracPower b (Y ++ z')) (hb : b ∈ C.Root)
    (hz' : C.S * b.length ≤ z'.length) :
    (∃ as, E₃ = as ++ Y) ∨ (∃ cs bs, Y = bs ++ E₃ ∧ v' = cs ++ bs ∧ cs ≠ []) := by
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
  · exact Or.inl ⟨as, hE⟩
  · rcases List.append_eq_append_iff.mp hW with ⟨cs, -, hv'eq⟩ | ⟨ds, -, hbs⟩
    · by_cases hcs : cs = []
      · exfalso
        apply hswallow []
        rw [hY, List.nil_append, hv'eq, hcs, List.nil_append]
      · exact Or.inr ⟨cs, bs, hY, hv'eq, hcs⟩
    · exact (hswallow ds (by rw [hY, hbs])).elim

theorem Axioms.lemma_4_44_right (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {S z' X U' b : List α}
    (hR' : R' = z' ++ S) (hX : u ++ E₂ = U' ++ X) (hU' : U' ≠ [])
    (hz : C.MaxOcc (L ++ U') (X ++ z') S) (hb : b ∈ C.Root)
    (hzb : FracPower b (X ++ z')) (hlen : (C.τ + 1) * b.length ≤ z'.length)
    (hSle : C.S ≤ C.τ + 1) :
    X.length < C.S * b.length + (C.τ + 1) * b.length ∧
      ∃ P' Y, L' ++ D₃ ++ v' ++ E₃ = P' ++ Y ∧ C.MaxOcc P' (Y ++ z') S ∧
        ∀ c ∈ C.Root, FracPower c (Y ++ z') →
          c.length = b.length ∧
            Y.length < C.S * b.length + (C.τ + 1) * b.length := by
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
      have h3 := hC.influence_b_left_mirror hz' hU' hside ⟨[], [], by simp⟩ hb hzb' ha hfu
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
    have h4 := hC.influence_b_right_mirror ha hA hmax hv h1 h2 T hv' hR' hBx hM hc
      ⟨nc, hnc⟩ hz'c
    rw [hcl] at h4
    exact ⟨hcl, h4⟩

end RankCtx

end BurnsideOdd
