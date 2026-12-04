import BurnsideOdd.Lemma453

namespace BurnsideOdd

theorem foldl_step_perm {ι σ : Type*} (step : ι → σ → σ) (Good : List ι → σ → Prop)
    (hperm : ∀ {l l' : List ι} {s : σ}, l.Perm l' → Good l s → Good l' s)
    (hpres : ∀ {x : ι} {l : List ι} {s : σ}, Good (x :: l) s → Good l (step x s))
    (hcomm : ∀ {x y : ι} {l : List ι} {s : σ}, x ≠ y → Good (x :: y :: l) s →
      step y (step x s) = step x (step y s))
    {l₁ l₂ : List ι} (h : l₁.Perm l₂) :
    ∀ s, l₁.Nodup → Good l₁ s →
      l₁.foldl (fun s i => step i s) s = l₂.foldl (fun s i => step i s) s := by
  induction h with
  | nil =>
    intro s _ _
    rfl
  | cons x _ ih =>
    intro s hnd hg
    simp only [List.foldl_cons]
    exact ih _ (List.nodup_cons.mp hnd).2 (hpres hg)
  | swap x y l =>
    intro s hnd hg
    simp only [List.foldl_cons]
    have hne : y ≠ x := by
      intro hxy
      rw [hxy] at hnd
      simp at hnd
    rw [hcomm hne hg]
  | trans h₁ _ ih₁ ih₂ =>
    intro s hnd hg
    rw [ih₁ s hnd hg]
    exact ih₂ s (h₁.nodup_iff.mp hnd) (hperm h₁ hg)

variable {α : Type*}

namespace RankCtx

variable {C : RankCtx α} {a L u R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem Axioms.lemma_4_44_left (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {P z' X U' b : List α}
    (hL' : L' = P ++ z') (hX : D₁ ++ u = X ++ U') (hU' : U' ≠ [])
    (hz : C.MaxOcc P (z' ++ X) (U' ++ R)) (hb : b ∈ C.Root)
    (hzb : FracPower b (z' ++ X)) (hlen : (C.τ + 1) * b.length ≤ z'.length)
    (hSle : C.S ≤ C.τ + 1) :
    X.length < C.S * b.length + (C.τ + 1) * b.length ∧
      ∃ Y S', D₃ ++ v' ++ E₃ ++ R' = Y ++ S' ∧ C.MaxOcc P (z' ++ Y) S' ∧
        ∀ c ∈ C.Root, FracPower c (z' ++ Y) →
          c.length = b.length ∧
            Y.length < C.S * b.length + (C.τ + 1) * b.length := by
  obtain ⟨nb, hnb⟩ := hzb
  have iz' : z' <:+: z' ++ X := ⟨[], X, by simp⟩
  have hfz' : FracPower b z' := ⟨nb, iz'.trans hnb⟩
  constructor
  ·
    rcases List.append_eq_append_iff.mp hX with ⟨as, hXe, hue⟩ | ⟨bs, hD, -⟩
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
      have h3 := hC.influence_b_left hz' hU' hside ⟨[], [], by simp⟩ hb hzb' ha hfu
      have hXl : X.length = D₁.length + as.length := by rw [hXe, List.length_append]
      omega
    · have hside : C.Side D₁ := ⟨D₁, D₂, D₃, T.triD, Or.inl rfl⟩
      have hXD : X <:+: D₁ := ⟨[], bs, by simp [hD]⟩
      have iX : X <:+: z' ++ X := ⟨z', [], by simp⟩
      have h3 := hC.runs hside hb (⟨nb, iX.trans hnb⟩ : FracPower b X) hXD
      omega
  ·
    have hfr : C.IsFrac z' := ⟨b, hb, hfz'⟩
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
    have h4 := hC.influence_b_right ha hA hmax hv h1 h2 T hv' hL' hBw hM hc ⟨nc, hnc⟩ hz'c
    rw [hcl] at h4
    exact ⟨hcl, h4⟩

end RankCtx

end BurnsideOdd
