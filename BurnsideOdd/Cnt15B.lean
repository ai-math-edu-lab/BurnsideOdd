import BurnsideOdd.Cnt15

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Cnt15

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp

section Gen

variable {α : Type*} {C : RankCtx α}

theorem liveA_of_final_long (hC : C.Axioms) {θ : ℕ} {X : List α} (HX : C.WordHyp θ X)
    {σ : List ℕ} (hσ : σ.Nodup) (hσX : ∀ c ∈ σ, c ∈ (TState.ofWord C θ X).labels) {x : ℕ}
    (hxl : x ∈ (TState.ofWord C θ X).labels) (hxσ : x ∉ σ)
    (hfin : ∀ (z : List α) (b : ℕ), (TState.ofWord C θ X).Side C σ x z b →
      (θ + C.S + C.τ + 1) * b ≤ z.length) :
    CertM.LiveA C θ X σ x := by
  have hY := HX.sysAx hC
  have hnil : ∀ (z : List α) (b : ℕ), (TState.ofWord C θ X).Side C [] x z b → θ * b ≤ z.length :=
    fun z b h => CertM.side_nil_long hC HX h
  have hfin' : ∀ (z : List α) (b : ℕ), (TState.ofWord C θ X).Side C σ x z b → θ * b ≤ z.length := by
    intro z b h
    have := hfin z b h
    have e : (θ + C.S + C.τ + 1) * b = θ * b + (C.S * b + C.τ * b + b) := by ring
    omega
  refine ⟨hxl, fun δ hδ hδσ z b hz => ?_⟩
  have hxδ : x ∉ δ := fun h => hxσ (hδσ x h)
  have cmp : ∀ γ : List ℕ, γ.Nodup → (∀ m ∈ γ, m ∈ (TState.ofWord C θ X).labels) → x ∉ γ →
      ((∃ m ∈ δ, succOf m (TState.ofWord C θ X).labels = some x) ↔
        (∃ m ∈ γ, succOf m (TState.ofWord C θ X).labels = some x)) →
      ((∃ m ∈ δ, succOf x (TState.ofWord C θ X).labels = some m) ↔
        (∃ m ∈ γ, succOf x (TState.ofWord C θ X).labels = some m)) →
      (∀ (z' : List α) (b' : ℕ), (TState.ofWord C θ X).Side C γ x z' b' → θ * b' ≤ z'.length) →
      θ * b ≤ z.length := by
    intro γ hγ hγX hxγ hP hQ hlong
    obtain ⟨z', b', hz'⟩ := hY.exists_side hxl hγ
    obtain ⟨e1, e2⟩ := hY.congr hxl hδ hγ (fun m hm => hσX m (hδσ m hm)) hγX
      ⟨fun h => absurd h hxδ, fun h => absurd h hxγ⟩ hP hQ hz hz'
    have := hlong z' b' hz'
    rw [e1, e2]; exact this
  have step : ∀ q, q ∈ σ → q ∉ δ →
      ((∃ m ∈ δ ++ [q], succOf m (TState.ofWord C θ X).labels = some x) ↔
        (∃ m ∈ σ, succOf m (TState.ofWord C θ X).labels = some x)) →
      ((∃ m ∈ δ ++ [q], succOf x (TState.ofWord C θ X).labels = some m) ↔
        (∃ m ∈ σ, succOf x (TState.ofWord C θ X).labels = some m)) →
      θ * b ≤ z.length := by
    intro q hqσ hqδ hP hQ
    have hγ : (δ ++ [q]).Nodup := List.nodup_append.mpr ⟨hδ, List.nodup_singleton q,
      fun a ha b hb => by
        rw [List.mem_singleton] at hb; subst hb; exact fun e => hqδ (e ▸ ha)⟩
    have hγX : ∀ m ∈ δ ++ [q], m ∈ (TState.ofWord C θ X).labels := by
      intro m hm
      rcases List.mem_append.mp hm with h | h
      · exact hσX m (hδσ m h)
      · rw [List.mem_singleton] at h; subst h; exact hσX _ hqσ
    have hxγ : x ∉ δ ++ [q] := by
      intro h
      rcases List.mem_append.mp h with h | h
      · exact hxδ h
      · rw [List.mem_singleton] at h; subst h; exact hxσ hqσ
    have hqx : x ≠ q := fun e => hxσ (e ▸ hqσ)
    obtain ⟨z', b', hz'⟩ := hY.exists_side hxl hγ
    obtain ⟨zf, bf, hzf⟩ := hY.exists_side hxl hσ
    obtain ⟨e1, e2⟩ := hY.congr hxl hγ hσ hγX hσX
      ⟨fun h => absurd h hxγ, fun h => absurd h hxσ⟩ hP hQ hz' hzf
    have hf := hfin zf bf hzf
    rw [← e1, ← e2] at hf
    rw [TState.side_of_not_mem hxδ] at hz
    change (TState.ofWord C θ X).Side C (δ ++ [q]) x z' b' at hz'
    rw [TState.side_of_not_mem hxγ] at hz'
    obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀, ho, hz0, hb0⟩ := hz
    obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, ho', hz1, hb1⟩ := hz'
    rw [TState.run_append_singleton] at ho'
    have hinv := TState.invG_run hC HX.S_pos HX.S_le HX.τ_le δ _ (TState.ofWord_invG hC HX)
    have hnd := TState.labels_run_nodup C δ _ (TState.ofWord_nodup hC HX)
    obtain ⟨P', x', y', S', b'', ho'', hb'', hnear⟩ :=
      TState.occ_step_total hC HX.S_pos HX.S_le HX.τ_le hqx _ hinv hnd ho
    obtain ⟨-, ex, ek, ey, -, eb⟩ := TState.occ_unique hC ho'' ho'
    subst hz0 hz1 hb0 hb1
    rw [← ex, ← ek, ← ey] at hf
    rw [eb, hb''] at hf
    obtain ⟨-, h2⟩ := hnear
    have e : (θ + C.S + C.τ + 1) * b₀.length =
        θ * b₀.length + (C.S * b₀.length + (C.τ + 1) * b₀.length) := by ring
    omega
  by_cases hP : ∃ m ∈ δ, succOf m (TState.ofWord C θ X).labels = some x
  · have hPσ : ∃ m ∈ σ, succOf m (TState.ofWord C θ X).labels = some x := by
      obtain ⟨m, hm, e⟩ := hP; exact ⟨m, hδσ m hm, e⟩
    by_cases hQ : ∃ m ∈ δ, succOf x (TState.ofWord C θ X).labels = some m
    · have hQσ : ∃ m ∈ σ, succOf x (TState.ofWord C θ X).labels = some m := by
        obtain ⟨m, hm, e⟩ := hQ; exact ⟨m, hδσ m hm, e⟩
      exact cmp σ hσ hσX hxσ ⟨fun _ => hPσ, fun _ => hP⟩ ⟨fun _ => hQσ, fun _ => hQ⟩ hfin'
    · by_cases hQσ : ∃ q ∈ σ, succOf x (TState.ofWord C θ X).labels = some q
      · obtain ⟨q, hqσ, hq⟩ := hQσ
        have hqδ : q ∉ δ := fun h => hQ ⟨q, h, hq⟩
        refine step q hqσ hqδ ⟨fun _ => hPσ, fun _ => ?_⟩ ⟨fun _ => ⟨q, hqσ, hq⟩, fun _ => ?_⟩
        · obtain ⟨m, hm, e⟩ := hP; exact ⟨m, List.mem_append_left _ hm, e⟩
        · exact ⟨q, List.mem_append_right _ (List.mem_singleton_self q), hq⟩
      · exact cmp σ hσ hσX hxσ ⟨fun _ => hPσ, fun _ => hP⟩
          ⟨fun ⟨q, hq, e⟩ => absurd ⟨q, hδσ q hq, e⟩ hQσ, fun h => absurd h hQσ⟩ hfin'
  · by_cases hQ : ∃ m ∈ δ, succOf x (TState.ofWord C θ X).labels = some m
    · have hQσ : ∃ m ∈ σ, succOf x (TState.ofWord C θ X).labels = some m := by
        obtain ⟨m, hm, e⟩ := hQ; exact ⟨m, hδσ m hm, e⟩
      by_cases hPσ : ∃ p ∈ σ, succOf p (TState.ofWord C θ X).labels = some x
      · obtain ⟨p, hpσ, hp⟩ := hPσ
        have hpδ : p ∉ δ := fun h => hP ⟨p, h, hp⟩
        refine step p hpσ hpδ ⟨fun _ => ⟨p, hpσ, hp⟩, fun _ => ?_⟩ ⟨fun _ => hQσ, fun _ => ?_⟩
        · exact ⟨p, List.mem_append_right _ (List.mem_singleton_self p), hp⟩
        · obtain ⟨m, hm, e⟩ := hQ; exact ⟨m, List.mem_append_left _ hm, e⟩
      · exact cmp σ hσ hσX hxσ ⟨fun h => absurd h hP, fun h => absurd h hPσ⟩
          ⟨fun _ => hQσ, fun _ => hQ⟩ hfin'
    · exact cmp [] List.nodup_nil (by simp) (by simp)
        ⟨fun h => absurd h hP, fun ⟨m, hm, _⟩ => absurd hm (by simp)⟩
        ⟨fun h => absurd h hQ, fun ⟨m, hm, _⟩ => absurd hm (by simp)⟩ hnil

end Gen

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem liveT_of_final_long (hτ : 4 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ))) {z : ℕ}
    (hzl : z ∈ (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).labels)
    (hz : z ∉ turnedX T X) {w : Wd m} {B : ℕ}
    (hw : (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Side (RankR.ctxR T) (turnedX T X) z w B)
    (hbig : (7 * τ + 4) * B ≤ w.length) :
    CertM.LiveT T X z := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) hn (RankR.tieCR T) hX
  have HX := HR.self
  have hY := HX.sysAx hC
  have hσs : (turnedX T X).Pairwise (· < ·) := S71c.canCfgW_sorted hC HX _ _ _
  have hσnd : (turnedX T X).Nodup := hσs.imp (fun h => ne_of_lt h)
  have hlab' : ∀ c ∈ turnedX T X, c ∈ (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).labels :=
    fun c hc => mem_labels_of_canCfg hc
  have hfin : ∀ (z' : Wd m) (b : ℕ), (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Side
      (RankR.ctxR T) (turnedX T X) z z' b → (5 * τ + 3 + (RankR.ctxR T).S + (RankR.ctxR T).τ + 1) * b ≤
        z'.length := by
    intro z' b hz'
    obtain ⟨e1, e2⟩ := hY.congr hzl hσnd hσnd hlab' hlab' Iff.rfl Iff.rfl Iff.rfl hw hz'
    rw [← e1, ← e2, RankR.ctxR_S, RankR.ctxR_τ]
    have e : (5 * τ + 3 + τ + τ + 1) = 7 * τ + 4 := by ring
    rw [e]; exact hbig
  exact (liveA_of_final_long hC HX hσnd hlab' hzl hz hfin).live hσnd _

end Tower

end BurnsideOdd.Cnt15
