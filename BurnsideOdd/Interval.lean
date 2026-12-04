import BurnsideOdd.Zone

namespace BurnsideOdd

variable {α ι : Type*}

theorem predOf_succOf_ne [DecidableEq ι] {m ℓ : ι} :
    ∀ (l : List ι) (q : Option ι), l.Nodup → (∀ a, q = some a → a ∉ l) →
      predOf m q l = some ℓ → succOf m l ≠ some ℓ := by
  intro l
  induction l with
  | nil =>
    intro q _ _ h
    simp [predOf] at h
  | cons c l ih =>
    intro q hnd hq hp hs
    by_cases hc : c = m
    · simp only [predOf, hc, ↓reduceIte] at hp
      simp only [succOf, hc, ↓reduceIte] at hs
      have hmem : ℓ ∈ c :: l := by
        cases l with
        | nil => simp at hs
        | cons d l =>
          have hd : d = ℓ := by simpa using hs
          simp [hd]
      exact hq ℓ hp hmem
    · simp only [predOf, hc, ↓reduceIte] at hp
      simp only [succOf, hc, ↓reduceIte] at hs
      exact ih (some c) (List.nodup_cons.mp hnd).2 (fun a ha => by
        have e : c = a := Option.some.inj ha
        rw [← e]
        exact (List.nodup_cons.mp hnd).1) hp hs

theorem TState.occ_step_total [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {ℓ m : ι} (hne : m ≠ ℓ) (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup)
    {P x k y S b : List α} (h : s.Occ C m P x k y S b) :
    ∃ P' x' y' S' b', (s.step C ℓ).Occ C m P' x' k y' S' b' ∧ b'.length = b.length ∧
      Near C b (x ++ k ++ y).length (x' ++ k ++ y').length := by
  obtain ⟨P', x', y', S', b', h', hb', ⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hpx, hsy⟩ :=
    TState.occ_step hC hS1 hSle hτS hne s hs h
  refine ⟨P', x', y', S', b', h', hb', ?_⟩
  have hu : (x ++ k ++ y).length = x.length + k.length + y.length := by
    simp only [List.length_append]
  have hu' : (x' ++ k ++ y').length = x'.length + k.length + y'.length := by
    simp only [List.length_append]
  by_cases hp : predOf m none s.labels = some ℓ
  · have hy := hsy (predOf_succOf_ne s.labels none hnd (fun a ha => by simp at ha) hp)
    constructor <;> omega
  · have hx := hpx hp
    constructor <;> omega

end BurnsideOdd
