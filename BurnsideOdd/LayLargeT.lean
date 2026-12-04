import BurnsideOdd.LayLargeR

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.LayLarge

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide
  BurnsideOdd.FinWide

section Words

variable {α : Type*} {C : RankCtx α}

theorem frac_decomp (hC : C.Axioms) {c w : List α} (hc : c ∈ C.Root) (hw : FracPower c w)
    {N s : ℕ} (hl : w.length = N * c.length + s) (hs : s ≤ c.length) :
    ∃ c' ∈ C.Root, c'.length = c.length ∧ w = GapMid.pw c' N ++ c'.take s := by
  have hal := (hC.root_primitive c hc).length_pos
  obtain ⟨ρ, hρ⟩ := hw.letters
  have hl' : (c.rotate ρ).length = c.length := List.length_rotate _ _
  have hpre : w <+: (List.replicate w.length (c.rotate ρ)).flatten :=
    prefix_pow_of_letters (by rw [hl']; exact hal)
      (fun i hi => by rw [hρ i hi, pw_rotate hal])
  refine ⟨c.rotate ρ, hC.root_rotate _ hc _, hl', ?_⟩
  have e : GapMid.pw (c.rotate ρ) (w.length + (N + 1)) =
      GapMid.pw (c.rotate ρ) N ++ (c.rotate ρ ++ GapMid.pw (c.rotate ρ) w.length) := by
    rw [show w.length + (N+1) = N + (1 + w.length) by omega, GapMid.pw_add, GapMid.pw_add]
    simp [GapMid.pw]
  have hp : w <+: GapMid.pw (c.rotate ρ) N ++ (c.rotate ρ ++ GapMid.pw (c.rotate ρ) w.length) := by
    rw [← e, GapMid.pw_add]; exact hpre.trans (List.prefix_append _ _)
  have lP : (GapMid.pw (c.rotate ρ) N).length = N * c.length := by rw [GapMid.length_pw, hl']
  rw [List.prefix_iff_eq_take] at hp
  rw [hp, show w.length = (GapMid.pw (c.rotate ρ) N).length + s by omega,
    List.take_length_add_append, List.take_append_of_le_length (by rw [hl']; exact hs)]

theorem flank_short (hC : C.Axioms) {V b p : List α} (hV : Primitive V) (hVR : V ∉ C.Root)
    (hb : b ∈ C.Root) (hpb : FracPower b p) (hpV : FracPower V p) : p.length < V.length + b.length := by
  by_contra! hl
  obtain ⟨k, hk⟩ := common_frac_power (hC.root_primitive b hb) hV hpb hpV (by omega)
  exact hVR (hk ▸ hC.root_rotate b hb k)

end Words

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem rephase_data (hC : (ctxR T).Axioms) {V a₀ a₁ G : Wd m} {kr mm δ : ℕ}
    (data : R78Data T V a₀ a₁ G kr mm) (hG : G = []) {f : Wd m} (hf : f ∈ (ctxR T).Root)
    (hff : FracPower f (V.rotate δ)) (hfl : f.length = (a₀++a₁).length) :
    ∃ a₀' a₁' : Wd m, R78Data T V a₀' a₁' [] δ mm ∧ (a₀'++a₁').length = (a₀++a₁).length := by
  obtain ⟨ha, ha1, hmm, hrot, -⟩ := data
  subst hG
  have lV : V.length = mm * (a₀++a₁).length + a₀.length := by
    have := congrArg List.length hrot
    simp only [List.length_rotate, List.length_append, GapMid.length_pw, List.length_nil,
      Nat.add_zero] at this
    rw [List.length_append]; exact this
  have ha0 : a₀.length < (a₀++a₁).length := by
    have := List.length_pos_of_ne_nil ha1; simp only [List.length_append]; omega
  obtain ⟨c', hc', lc', hdec⟩ := frac_decomp hC hf hff (N := mm) (s := a₀.length)
    (by rw [List.length_rotate, lV, hfl]) (by omega)
  refine ⟨c'.take a₀.length, c'.drop a₀.length, ⟨?_, ?_, hmm, ?_, Or.inl rfl⟩, ?_⟩
  · rw [List.take_append_drop]; exact hc'
  · intro h0
    have := congrArg List.length h0
    simp only [List.length_drop, List.length_nil] at this
    omega
  · rw [List.take_append_drop, List.append_nil]; exact hdec
  · rw [List.take_append_drop, lc', hfl]

theorem win_whole {d : ℕ} {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm N : ℕ}
    (fw : FreeWin T dec d A B A' E B' V a₀ a₁ G kr mm N L₁ R₁ Z L M R) :
    Cw T dec A' E B' = (P719.lcp (Cw T dec A' E B') A' ++ L₁) ++ GapMid.pw V N ++
      (R₁ ++ P719.dQ (Cw T dec A' E B') A' B') ∧
    (P719.lcp (Cw T dec A' E B') A' ++ L₁).length = q0 T dec A' E B' L₁ := by
  obtain ⟨inst,nr,data,window,scan,anc,can,noLong⟩ := fw
  have decomp := P719.decomp (Cw T dec A' E B') A' B'
  change P719.dM (Cw T dec A' E B') A' B' = _ at window
  rw [window] at decomp
  exact ⟨by simpa only [List.append_assoc] using decomp, by simp [q0, off]⟩

theorem win_lap {d : ℕ} {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm N : ℕ}
    (fw : FreeWin T dec d A B A' E B' V a₀ a₁ G kr mm N L₁ R₁ Z L M R) {j : ℕ} (hj : j + 1 ≤ N) :
    S71d.seg (Cw T dec A' E B') (q0 T dec A' E B' L₁ + j*V.length)
      (q0 T dec A' E B' L₁ + j*V.length + V.length) = V := by
  obtain ⟨wh, hq⟩ := win_whole T dec fw
  have e : GapMid.pw V N = GapMid.pw V j ++ V ++ GapMid.pw V (N - j - 1) := by
    rw [show N = j + (1 + (N - j - 1)) by omega, GapMid.pw_add, GapMid.pw_add]
    simp [GapMid.pw, List.append_assoc]
  apply S71d.seg_eq (P := P719.lcp (Cw T dec A' E B') A' ++ L₁ ++ GapMid.pw V j)
    (Q := GapMid.pw V (N - j - 1) ++ (R₁ ++ P719.dQ (Cw T dec A' E B') A' B'))
  · conv_lhs => rw [wh]
    rw [e]; simp only [List.append_assoc]
  · simp only [List.length_append, GapMid.length_pw] at hq ⊢; omega
  · simp only [List.length_append, GapMid.length_pw] at hq ⊢; omega

theorem win_frac {d : ℕ} {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm N : ℕ}
    (fw : FreeWin T dec d A B A' E B' V a₀ a₁ G kr mm N L₁ R₁ Z L M R) {x y : ℕ}
    (hx : q0 T dec A' E B' L₁ ≤ x) (hxy : x ≤ y) (hy : y ≤ q0 T dec A' E B' L₁ + N*V.length) :
    FracPower V (S71d.seg (Cw T dec A' E B') x y) := by
  obtain ⟨wh, hq⟩ := win_whole T dec fw
  have sp : S71d.seg (Cw T dec A' E B') (q0 T dec A' E B' L₁) (q0 T dec A' E B' L₁ + N*V.length) =
      GapMid.pw V N := by
    apply S71d.seg_eq wh
    · exact hq.symm
    · rw [GapMid.length_pw, hq]
  apply S71.fracPower_infix (show FracPower V (GapMid.pw V N) from ⟨N, List.infix_refl _⟩)
  rw [← sp]; exact S71d.seg_sub _ hx hy

theorem flank_root (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {d : ℕ}
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm N : ℕ}
    (fw : FreeWin T dec d A B A' E B' V a₀ a₁ G kr mm N L₁ R₁ Z L M R) (thick : τ+1 ≤ mm)
    {P Q : Wd m} {K i x y : ℕ}
    (word : Cw T dec A' E B' = P ++ Pat (V.rotate kr) (w0 a₀ a₁ mm) K ++ Q) (hiK : i ≤ K)
    (hx : x ≤ P.length + i*(V.rotate kr).length)
    (hy : P.length + i*(V.rotate kr).length + (w0 a₀ a₁ mm).length ≤ y)
    {b : Wd m} (hb : b ∈ (ctxR T).Root) (fb : FracPower b (S71d.seg (Cw T dec A' E B') x y)) :
    b.length = (a₀++a₁).length := by
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have eqY : V.rotate kr = w0 a₀ a₁ mm ++ G := fw.2.2.1.2.2.2.1
  have core := pat_at eqY (i := i) (j := 0) (by omega) word
  have zero : Pat (V.rotate kr) (w0 a₀ a₁ mm) 0 = w0 a₀ a₁ mm := by simp [Pat, GapMid.pw]
  rw [zero] at core
  have hap : GapMid.pw (a₀++a₁) ((ctxR T).τ + 1) <:+: S71d.seg (Cw T dec A' E B') x y := by
    rw [ctxR_τ]
    refine (pw_infix_of_le (a₀++a₁) thick a₀).trans ?_
    change w0 a₀ a₁ mm <:+: _
    rw [← core]; exact S71d.seg_sub _ hx hy
  obtain ⟨kk, hkk⟩ := LeftEntry.root_of_pow_succ hC (by rw [ctxR_τ]; omega) fw.2.2.1.1 hb fb hap
  rw [hkk, List.length_rotate]

end BurnsideOdd.LayLarge
