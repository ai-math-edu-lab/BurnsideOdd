import BurnsideOdd.Lay15R

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide
  BurnsideOdd.FinWide BurnsideOdd.LayLarge

def markIdx15 (U v B : ℕ) : ℕ := (min (max B (U - 1)) (U - 1 + 15 * v) - (U - 1) + v - 1) / v

theorem markIdx15_lt_iff {U v B k : ℕ} (hv : 0 < v) :
    k < markIdx15 U v B ↔ k * v < min (max B (U - 1)) (U - 1 + 15 * v) - (U - 1) := by
  unfold markIdx15
  rw [← Nat.succ_le, Nat.le_div_iff_mul_le hv, Nat.succ_mul]
  omega

theorem mark15_lt {U v B j : ℕ} (hv : 0 < v) (h : j < markIdx15 U v B) : U - 1 + j * v < B := by
  rw [markIdx15_lt_iff hv] at h
  omega

theorem mark15_ge {U v B j : ℕ} (hv : 0 < v) (hj : j ≤ 14) (h : markIdx15 U v B ≤ j) :
    B ≤ U - 1 + j * v := by
  have h' : ¬ j < markIdx15 U v B := by omega
  rw [markIdx15_lt_iff hv] at h'
  have := Nat.mul_le_mul_right v hj
  omega

theorem markIdx15_le {U v B : ℕ} (hv : 0 < v) : markIdx15 U v B ≤ 15 := by
  by_contra! h
  have h15 : 15 < markIdx15 U v B := h
  rw [markIdx15_lt_iff hv] at h15
  omega

theorem markIdx15_mono {U v B B' : ℕ} (hv : 0 < v) (h : B ≤ B') :
    markIdx15 U v B ≤ markIdx15 U v B' := by
  by_contra! hlt
  have h1 : markIdx15 U v B' < markIdx15 U v B := hlt
  rw [markIdx15_lt_iff hv] at h1
  have h2 : ¬ markIdx15 U v B' < markIdx15 U v B' := lt_irrefl _
  rw [markIdx15_lt_iff hv] at h2
  omega

theorem markIdx15_zero {U v B : ℕ} (hv : 0 < v) (h : B ≤ U - 1) : markIdx15 U v B = 0 := by
  by_contra! hne
  have : 0 < markIdx15 U v B := Nat.pos_of_ne_zero hne
  rw [markIdx15_lt_iff hv] at this
  omega

theorem markIdx15_15 {U v B : ℕ} (hv : 0 < v) (h : U - 1 + 14 * v < B) : markIdx15 U v B = 15 := by
  have hTop : 14 < markIdx15 U v B := by rw [markIdx15_lt_iff hv]; omega
  have := markIdx15_le (U := U) (B := B) hv
  omega

theorem cap15_of {U v B₁ B₂ c : ℕ} (hv : 0 < v)
    (H : ∀ j, j + c ≤ 14 → B₁ ≤ U - 1 + j * v → U - 1 + (j + c) * v < B₂ → False) :
    markIdx15 U v B₂ ≤ markIdx15 U v B₁ + c := by
  by_contra! hc
  have h15 := markIdx15_le (U := U) (B := B₂) hv
  exact H (markIdx15 U v B₁) (by omega) (mark15_ge hv (by omega) le_rfl) (mark15_lt hv (by omega))

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem frame_base15 (hτ : 2 ≤ τ)
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq : ℕ} {S₀ S₁ U W : Wd m}
    (win : WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W)
    (vp : 0 < V.length) :
    ∃ U₀ W₀ : Wd m, Cw T dec A' E B' = U₀ ++ GapMid.pw (V.rotate kr) (τ-1) ++ W₀ ∧
      q0 T dec A' E B' L₁ < U₀.length ∧ U₀.length ≤ q0 T dec A' E B' L₁ + V.length := by
  obtain ⟨fw,bad,stE,rightS,sx,frame,op,leftFl,rightBound,rightFrac,leftFrac⟩ := win
  have rm := Nat.mod_lt kr vp
  by_cases r0 : kr % V.length = 0
  · obtain ⟨inst,nr,data,window,scan,anc,can,noLong⟩ := fw
    have decomp := P719.decomp (Cw T dec A' E B') A' B'
    change P719.dM (Cw T dec A' E B') A' B' = _ at window
    rw [window] at decomp
    have whole : Cw T dec A' E B' = (P719.lcp (Cw T dec A' E B') A' ++ L₁) ++ GapMid.pw V τ ++
        (R₁ ++ P719.dQ (Cw T dec A' E B') A' B') := by
      simpa only [List.append_assoc] using decomp
    have hqC : (P719.lcp (Cw T dec A' E B') A' ++ L₁).length = q0 T dec A' E B' L₁ := by
      simp [q0, off]
    have hrot : V.rotate kr = V := by rw [← List.rotate_mod, r0, List.rotate_zero]
    refine ⟨(P719.lcp (Cw T dec A' E B') A' ++ L₁) ++ V, R₁ ++ P719.dQ (Cw T dec A' E B') A' B',
      ?_, ?_, ?_⟩
    · have e1 : GapMid.pw V τ = GapMid.pw V (1 + (τ - 1)) := by congr 1; omega
      refine whole.trans ?_
      rw [hrot, e1, GapMid.pw_add]
      simp only [GapMid.pw, List.replicate_one, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.append_assoc]
    · rw [List.length_append, hqC]; omega
    · rw [List.length_append, hqC]
  · exact ⟨U, W, frame, by omega, by omega⟩

def FiveMarkL15 : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq : ℕ}
    {S₀ S₁ U W U₀ W₀ : Wd m} {j : ℕ},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W →
    τ+1 ≤ mm → G ≠ [] → q0 T dec A' E B' L₁ < s₀ →
    Cw T dec A' E B' = U₀ ++ GapMid.pw (V.rotate kr) (τ-1) ++ W₀ →
    q0 T dec A' E B' L₁ < U₀.length → U₀.length ≤ q0 T dec A' E B' L₁ + V.length →
    j + 5 ≤ τ - 1 →
    s₀ + S₀.length ≤ U₀.length - 1 + j * V.length →
    U₀.length - 1 + (j + 4) * V.length < s₀ + (S₀.length + (WinLow.cut1 L pp qq - pp)) →
    U₀.length - 1 + (j + 5) * V.length < s₀ + S₀.length + (qq - pp) → False

def SixMarkR15 : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq : ℕ}
    {S₀ S₁ U W U₀ W₀ : Wd m} {j : ℕ},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W →
    τ+1 ≤ mm → G ≠ [] →
    Cw T dec A' E B' = U₀ ++ GapMid.pw (V.rotate kr) (τ-1) ++ W₀ →
    q0 T dec A' E B' L₁ < U₀.length → U₀.length ≤ q0 T dec A' E B' L₁ + V.length →
    1 ≤ j → j + 5 ≤ τ - 1 →
    s₀ + (S₀.length + (WinLow.cut1 L pp qq - pp)) + (WinLow.cut2 L M pp qq - WinLow.cut1 L pp qq)
      ≤ U₀.length - 1 + j * V.length →
    U₀.length - 1 + (j + 5) * V.length < s₀ + S₀.length + (qq - pp) →
    s₀ + S₀.length ≤ U₀.length - 1 + (j - 1) * V.length → False

def ThickGapEarlyIn15AtR : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq : ℕ} {S₀ S₁ U W : Wd m},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W →
    SeamZR T A' B' Z L M R → τ+1 ≤ mm → G ≠ [] →
    s₀ ≤ q0 T dec A' E B' L₁ → s₃ < q0 T dec A' E B' L₁ + τ*V.length → False

def ThickGapLatePast15AtR : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq : ℕ} {S₀ S₁ U W : Wd m},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W →
    SeamZR T A' B' Z L M R → τ+1 ≤ mm → G ≠ [] →
    q0 T dec A' E B' L₁ < s₀ → q0 T dec A' E B' L₁ + τ*V.length ≤ s₃ → False

def ThickGapLateIn15AtR : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq J₀ : ℕ} {S₀ S₁ U W : Wd m},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W →
    SeamZR T A' B' Z L M R → τ+1 ≤ mm → G ≠ [] →
    q0 T dec A' E B' L₁ < s₀ → s₃ < q0 T dec A' E B' L₁ + τ*V.length →
    s₀ ≤ U.length + J₀*V.length →
    U.length + (J₀+10)*V.length + (w0 a₀ a₁ mm).length ≤ s₃ → J₀ + 11 ≤ τ - 1 → False

end BurnsideOdd.Lay15
