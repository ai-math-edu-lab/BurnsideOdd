import BurnsideOdd.Sp12PLocal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AZ

open RankR Sp12C Sp12P

variable {ι α : Type*} [DecidableEq ι]

structure Corners (Y : SideSys ι α) (g h : ι) (E₀ E₂ : ℕ) : Prop where
  off : ∀ u B, Y.Side [] h u B → u.length < E₀ * B
  on : ∀ u B, Y.Side [g] h u B → u.length < E₀ * B
  far : ∀ f, succOf h Y.labels = some f → ∀ u u' B B', Y.Side [] h u B → Y.Side [f] h u' B' →
    u'.length < u.length + E₂ * B

theorem len_local {Y : SideSys ι α} (ax : Y.Ax) {g h f : ι}
    (hg : succOf g Y.labels = some h) (hf : succOf h Y.labels = some f)
    {σ γ : List ι} (cσ : Y.Cfg σ) (cγ : Y.Cfg γ) (hh : h ∈ σ ↔ h ∈ γ) (gg : g ∈ σ ↔ g ∈ γ)
    (ff : f ∈ σ ↔ f ∈ γ) {z₁ z₂ : List α} {B₁ B₂ : ℕ} (s₁ : Y.Side σ h z₁ B₁)
    (s₂ : Y.Side γ h z₂ B₂) : B₁ = B₂ ∧ z₁.length = z₂.length := by
  refine SideSys.side_congr' ax hg cσ.1 cγ.1 cσ.2 cγ.2 gg hh ⟨?_, ?_⟩ s₁ s₂
  · rintro ⟨x, hx, hs⟩
    have e : x = f := Option.some.inj (hs.symm.trans hf)
    exact ⟨x, by rw [e] at hx ⊢; exact ff.mp hx, hs⟩
  · rintro ⟨x, hx, hs⟩
    have e : x = f := Option.some.inj (hs.symm.trans hf)
    exact ⟨x, by rw [e] at hx ⊢; exact ff.mpr hx, hs⟩

theorem len_local_end {Y : SideSys ι α} (ax : Y.Ax) {g h : ι}
    (hg : succOf g Y.labels = some h) (hf : succOf h Y.labels = none)
    {σ γ : List ι} (cσ : Y.Cfg σ) (cγ : Y.Cfg γ) (hh : h ∈ σ ↔ h ∈ γ) (gg : g ∈ σ ↔ g ∈ γ)
    {z₁ z₂ : List α} {B₁ B₂ : ℕ} (s₁ : Y.Side σ h z₁ B₁)
    (s₂ : Y.Side γ h z₂ B₂) : B₁ = B₂ ∧ z₁.length = z₂.length := by
  refine SideSys.side_congr' ax hg cσ.1 cγ.1 cσ.2 cγ.2 gg hh ⟨?_, ?_⟩ s₁ s₂
  · rintro ⟨x, -, hs⟩; rw [hf] at hs; cases hs
  · rintro ⟨x, -, hs⟩; rw [hf] at hs; cases hs

private theorem cfg_of {Y : SideSys ι α} {l : List ι} (nd : l.Nodup) (sub : ∀ c ∈ l, c ∈ Y.labels) :
    Y.Cfg l := ⟨nd, sub⟩

theorem off_of_corners {Y : SideSys ι α} (ax : Y.Ax) {g h : ι} {E₀ E₂ : ℕ}
    (hg : succOf g Y.labels = some h) (cor : Corners Y g h E₀ E₂) :
    ∀ σ, Y.Cfg σ → h ∉ σ → ∀ u B, Y.Side σ h u B → u.length < (E₀ + E₂) * B := by
  intro σ cσ hσ u B side
  have nd := ax.nodup
  have gl : g ∈ Y.labels := succOf_mem_self _ hg
  have hl : h ∈ Y.labels := succOf_mem _ hg
  have gh : g ≠ h := succOf_ne _ nd hg
  obtain ⟨β, βpos, hβ⟩ := SideSys.root_len_exists ax hl
  have eB : B = β := hβ σ u B cσ.1 side
  have c₀ : Y.Cfg [] := cfg_of List.nodup_nil (by simp)
  have c₁ : Y.Cfg [g] := cfg_of (by simp) (by simpa using gl)
  obtain ⟨u₀, B₀, s₀⟩ := ax.exists_side hl c₀.1
  obtain ⟨u₁, B₁, s₁⟩ := ax.exists_side hl c₁.1
  have e₀ : B₀ = B := (hβ _ _ _ c₀.1 s₀).trans eB.symm
  have e₁ : B₁ = B := (hβ _ _ _ c₁.1 s₁).trans eB.symm
  have b₀ : u₀.length < E₀ * B := by have := cor.off _ _ s₀; rwa [e₀] at this
  have b₁ : u₁.length < E₀ * B := by have := cor.on _ _ s₁; rwa [e₁] at this
  rw [Nat.add_mul]
  have hg' : h ≠ g := Ne.symm gh
  cases hfs : succOf h Y.labels with
  | none =>
    by_cases gσ : g ∈ σ
    · have l := (len_local_end ax hg hfs cσ c₁ (by simp [hσ, hg']) (by simp [gσ]) side s₁).2
      generalize E₀ * B = M at *; generalize E₂ * B = N at *; omega
    · have l := (len_local_end ax hg hfs cσ c₀ (by simp [hσ]) (by simp [gσ]) side s₀).2
      generalize E₀ * B = M at *; generalize E₂ * B = N at *; omega
  | some f =>
    have fl : f ∈ Y.labels := succOf_mem _ hfs
    have hf : h ≠ f := succOf_ne _ nd hfs
    have gf : g ≠ f := by
      intro e
      rw [← e] at hfs
      exact succOf_asymm _ nd hfs hg
    have fg : f ≠ g := Ne.symm gf
    have fh : f ≠ h := Ne.symm hf
    have c₂ : Y.Cfg [f] := cfg_of (by simp) (by simpa using fl)
    have c₃ : Y.Cfg [g, f] := cfg_of (by simp [gf]) (by simp [gl, fl])
    obtain ⟨u₂, B₂, s₂⟩ := ax.exists_side hl c₂.1
    obtain ⟨u₃, B₃, s₃⟩ := ax.exists_side hl c₃.1
    have b₂ : u₂.length < u₀.length + E₂ * B := by
      have := cor.far f hfs _ _ _ _ s₀ s₂; rwa [e₀] at this
    have add := ax.additive hg hfs c₀.1 c₁.1 c₂.1 c₃.1 c₀.2 c₁.2 c₂.2 c₃.2
      (by simp [hg']) (by simp [hf]) (by simp [hg', hf]) (by simp [gf]) (by simp)
      (by simp [fg]) (by simp) s₀ s₁ s₂ s₃
    by_cases gσ : g ∈ σ
    · by_cases fσ : f ∈ σ
      · have l := (len_local ax hg hfs cσ c₃ (by simp [hσ, hg', hf]) (by simp [gσ])
          (by simp [fσ]) side s₃).2
        generalize E₀ * B = M at *; generalize E₂ * B = N at *; omega
      · have l := (len_local ax hg hfs cσ c₁ (by simp [hσ, hg']) (by simp [gσ])
          (by simp [fσ, fg]) side s₁).2
        generalize E₀ * B = M at *; generalize E₂ * B = N at *; omega
    · by_cases fσ : f ∈ σ
      · have l := (len_local ax hg hfs cσ c₂ (by simp [hσ, hf]) (by simp [gσ, gf])
          (by simp [fσ]) side s₂).2
        generalize E₀ * B = M at *; generalize E₂ * B = N at *; omega
      · have l := (len_local ax hg hfs cσ c₀ (by simp [hσ]) (by simp [gσ])
          (by simp [fσ]) side s₀).2
        generalize E₀ * B = M at *; generalize E₂ * B = N at *; omega

theorem uncertified_of_corners {Y : SideSys ι α} {n : ℕ} (hn : 449 ≤ n) (ax : Y.Ax)
    (quant : Y.Quant n 25 24) {g h : ι} (hg : succOf g Y.labels = some h)
    (cor : Corners Y g h 88 25) : ¬ Y.CertR (thr n 12) mSeq g h true :=
  short_successor_uncertified hn ax quant (succOf_mem _ hg) (off_of_corners ax hg cor)

end BurnsideOdd.Sp12AZ
