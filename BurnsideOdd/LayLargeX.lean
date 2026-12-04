import BurnsideOdd.LayLargeW

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.LayLarge

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide S47h

section Generic

variable {α : Type*} {C : RankCtx α} {Y w₀ X₁ a : List α}

theorem block_after3 (hSτ : C.S ≤ C.τ) (D : PatD C Y w₀ X₁ a) {Q Pre : List α}
    (hQ : Q = Pre ++ GapMid.Pat Y w₀ 3) {e₀ : ℕ} (he : e₀ ≤ Pre.length + Y.length) :
    ∃ N M₀ d Z₀ : List α, d ∈ C.Root ∧ C.Sep N ∧ ∀ Q' : List α,
      (Q ++ Q').drop e₀ = (N ++ M₀) ++ (List.replicate C.τ d).flatten ++ (Z₀ ++ Q') := by
  obtain ⟨s, t, hst⟩ := D.pow
  have ha := D.root
  have hY := D.eq
  have hsep : C.Sep (List.replicate C.τ a).flatten :=
    ⟨(List.replicate C.τ a).flatten, a, ha, ⟨C.τ, List.infix_refl _⟩, List.infix_refl _, by
      rw [length_flatten_replicate]; exact Nat.mul_le_mul_right _ hSτ⟩
  subst hst
  subst hY
  have hA₀ : e₀ ≤ (Pre ++ (s ++ (List.replicate C.τ a).flatten ++ t ++ X₁) ++ s).length := by
    simp only [List.length_append] at he ⊢; omega
  refine ⟨(Pre ++ (s ++ (List.replicate C.τ a).flatten ++ t ++ X₁) ++ s).drop e₀ ++
      (List.replicate C.τ a).flatten, t ++ X₁ ++ s, a,
    t ++ X₁ ++ (s ++ (List.replicate C.τ a).flatten ++ t),
    ha, L510.sep_mono hsep (List.suffix_append _ _).isInfix, fun Q' => ?_⟩
  have hQ' : Q ++ Q' = (Pre ++ (s ++ (List.replicate C.τ a).flatten ++ t ++ X₁) ++ s) ++
      ((List.replicate C.τ a).flatten ++ (t ++ X₁ ++ s) ++ (List.replicate C.τ a).flatten ++
        (t ++ X₁ ++ (s ++ (List.replicate C.τ a).flatten ++ t)) ++ Q') := by
    rw [hQ]
    simp only [GapMid.Pat, GapMid.pw, List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc]
  rw [hQ', List.drop_append_of_le_length hA₀]
  simp only [List.append_assoc]

theorem seg_mid' {P X S : List α} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ X.length) :
    S71d.seg (P ++ X ++ S) (P.length + i) (P.length + j) = S71d.seg X i j := by
  have hs := GapMid.split3 X hij hj
  have hl := GapMid.length_seg X hij hj
  apply S71d.seg_eq (P := P ++ X.take i) (Q := X.drop j ++ S)
  · conv_lhs => rw [hs]
    simp only [List.append_assoc]
  · rw [List.length_append, List.length_take]; omega
  · rw [List.length_append, List.length_take, hl]; omega

theorem seg_pw_up (V : List α) {N i j : ℕ} (hij : i ≤ j) (hj : j ≤ N * V.length) :
    S71d.seg (GapMid.pw V (N + 1)) (i + V.length) (j + V.length) =
      S71d.seg (GapMid.pw V (N + 1)) i j := by
  have h1 : S71d.seg (GapMid.pw V (N + 1)) (i + V.length) (j + V.length) =
      S71d.seg (GapMid.pw V N) i j := by
    rw [GapMid.pw_succ, show GapMid.pw V N = [] ++ GapMid.pw V N ++ [] by simp]
    have := seg_mid' (P := V) (X := GapMid.pw V N) (S := []) hij (by rw [GapMid.length_pw]; exact hj)
    rw [show V ++ ([] ++ GapMid.pw V N ++ []) = V ++ GapMid.pw V N ++ [] by simp,
      Nat.add_comm i, Nat.add_comm j, this]
    simp
  have h2 : S71d.seg (GapMid.pw V (N + 1)) i j = S71d.seg (GapMid.pw V N) i j := by
    rw [GapMid.pw_succ']
    have := seg_mid' (P := []) (X := GapMid.pw V N) (S := V) hij (by rw [GapMid.length_pw]; exact hj)
    simpa using this
  rw [h1, h2]

theorem seg_pw_shift (V : List α) {N : ℕ} : ∀ (k i j : ℕ), i ≤ j → j + k * V.length ≤ N * V.length →
    S71d.seg (GapMid.pw V N) (i + k * V.length) (j + k * V.length) =
      S71d.seg (GapMid.pw V N) i j := by
  intro k
  induction k with
  | zero => intro i j _ _; simp
  | succ k ih =>
    intro i j hij hj
    by_cases hV0 : V.length = 0
    · simp [hV0]
    have e1 : i + (k + 1) * V.length = (i + V.length) + k * V.length := by ring
    have e2 : j + (k + 1) * V.length = (j + V.length) + k * V.length := by ring
    rw [e1, e2, ih (i + V.length) (j + V.length) (by omega) (by rw [← e2]; exact hj)]
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := by
      have h3 : (k + 1) * V.length ≤ N * V.length := by omega
      have h4 := Nat.le_of_mul_le_mul_right h3 (by omega)
      exact ⟨N - 1, by omega⟩
    exact seg_pw_up V hij (by
      have : (N' + 1) * V.length = N' * V.length + V.length := by ring
      have : (k + 1) * V.length = k * V.length + V.length := by ring
      nlinarith)

end Generic

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem mark_occ (hC : (ctxR T).Axioms) (hτ : 2 ≤ τ) {V a₀ a₁ G : Wd m} {kr mm : ℕ}
    (data : R78Data T V a₀ a₁ G kr mm) (thick : τ+1 ≤ mm) (hG : G ≠ [])
    (eqY : V.rotate kr = w0 a₀ a₁ mm ++ G)
    {W Pre R : Wd m} {N i : ℕ} (hW : W = Pre ++ GapMid.pw (V.rotate kr) N ++ R) (hi : i < N)
    {θ b : ℕ} {v : Wd m} (ho : OccAt (ctxR T) θ W b v)
    (hb : b ≤ Pre.length + i * (V.rotate kr).length)
    (he : Pre.length + i * (V.rotate kr).length + (w0 a₀ a₁ mm).length + 1 ≤ b + v.length) :
    False := by
  obtain ⟨c, hc, hfc, -⟩ := ho.root
  have hG1 : (G.take 1).length = 1 := by
    rw [List.length_take]; have := List.length_pos_of_ne_nil hG; omega
  have eN : GapMid.pw (V.rotate kr) N =
      GapMid.pw (V.rotate kr) i ++ (w0 a₀ a₁ mm ++ G.take 1) ++
        (G.drop 1 ++ GapMid.pw (V.rotate kr) (N - i - 1)) := by
    obtain ⟨l, hl⟩ : ∃ l, N = i + (1 + l) := ⟨N - i - 1, by omega⟩
    rw [hl, show i + (1 + l) - i - 1 = l by omega, GapMid.pw_add, GapMid.pw_add]
    have e1 : GapMid.pw (V.rotate kr) 1 = w0 a₀ a₁ mm ++ G.take 1 ++ G.drop 1 := by
      simp only [GapMid.pw, List.replicate_one, List.flatten_cons, List.flatten_nil,
        List.append_nil, eqY, List.append_assoc, List.take_append_drop]
    rw [e1]; simp only [List.append_assoc]
  have hW' : W = (Pre ++ GapMid.pw (V.rotate kr) i) ++ (w0 a₀ a₁ mm ++ G.take 1) ++
      (G.drop 1 ++ GapMid.pw (V.rotate kr) (N - i - 1) ++ R) := by
    rw [hW, eN]; simp only [List.append_assoc]
  have hwin := win_of_eq hW'
  have lP : (Pre ++ GapMid.pw (V.rotate kr) i).length = Pre.length + i * (V.rotate kr).length := by
    rw [List.length_append, GapMid.length_pw]
  rw [lP, List.length_append, hG1] at hwin
  have hvW := ho.end_le
  have sub : w0 a₀ a₁ mm ++ G.take 1 <:+: v := by
    rw [← hwin, ← ho.win]
    exact win_sub W hb (by omega) hvW
  exact CoreWider.thick_max_right T hC hτ data thick hG hc (S71.fracPower_infix hfc sub)

theorem win_short (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {d : ℕ}
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm N : ℕ}
    (fw : FreeWin T dec d A B A' E B' V a₀ a₁ G kr mm N L₁ R₁ Z L M R) (hN : 5 ≤ N)
    (thick : τ ≤ mm) {s e : ℕ} (hs : q0 T dec A' E B' L₁ ≤ s) (hse : s ≤ e)
    (he : e ≤ q0 T dec A' E B' L₁ + N * V.length) {c : Wd m} (hc : c ∈ (ctxR T).Root)
    (hf : FracPower c (S71d.seg (Cw T dec A' E B') s e)) : e - s < (5*τ+3) * c.length := by
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨wp, wv, vp⟩ := core_len T dec hτ hn fw
  obtain ⟨wh, hq⟩ := win_whole T dec fw
  have fw0 := fw
  obtain ⟨inst,nr,data,window,scan,anc,can,noLong⟩ := fw0
  have eqY : V.rotate kr = w0 a₀ a₁ mm ++ G := data.2.2.2.1
  have hVR : V ∉ (ctxR T).Root := fun h => nr.2.2.2 ((mem_root T).1 h)
  have hak : GapMid.pw (a₀ ++ a₁) τ <:+: V.rotate kr := by
    rw [eqY]; exact (pw_infix_of_le (a₀++a₁) thick a₀).trans (List.prefix_append _ _).isInfix
  have hτa : τ * (a₀ ++ a₁).length ≤ (w0 a₀ a₁ mm).length := by
    have := (pw_infix_of_le (a₀++a₁) thick a₀).length_le
    rw [GapMid.length_pw] at this
    change τ * (a₀ ++ a₁).length ≤ (GapMid.pw (a₀ ++ a₁) mm ++ a₀).length
    linarith [Nat.mul_comm τ (a₀ ++ a₁).length]
  set C := Cw T dec A' E B' with hCdef
  set q := q0 T dec A' E B' L₁ with hqdef
  have hCl : q + N * V.length ≤ C.length := by
    have := congrArg List.length wh
    simp only [List.length_append, GapMid.length_pw] at this hq
    omega
  have sp : S71d.seg C q (q + N * V.length) = GapMid.pw V N := by
    apply S71d.seg_eq wh
    · exact hq.symm
    · rw [GapMid.length_pw, hq]
  have h5V : 5 * V.length ≤ N * V.length := Nat.mul_le_mul_right _ hN
  by_contra! hlong
  have fV := win_frac T dec fw hs hse he
  have lt := S71b.frac_window_lt hC nr.1 hVR data.1 (k := kr) hak hc fV hf
  rw [GapMid.length_seg C hse (by omega), ctxR_τ] at lt
  have eC : ∀ i j, i ≤ j → j ≤ N * V.length →
      S71d.seg C (q + i) (q + j) = S71d.seg (GapMid.pw V N) i j := by
    intro i j hij hj
    have e1 : C = (P719.lcp C A' ++ L₁) ++ GapMid.pw V N ++ (R₁ ++ P719.dQ C A' B') := wh
    have := seg_mid' (P := P719.lcp C A' ++ L₁) (X := GapMid.pw V N)
      (S := R₁ ++ P719.dQ C A' B') hij (by rw [GapMid.length_pw]; exact hj)
    rw [← e1, hq] at this
    exact this
  obtain ⟨ρ, kk, hρ, hρV⟩ : ∃ ρ kk, s - q = ρ + kk * V.length ∧ ρ < V.length :=
    ⟨(s - q) % V.length, (s - q) / V.length,
      by have := Nat.mod_add_div (s - q) V.length; rw [Nat.mul_comm] at this; omega,
      Nat.mod_lt _ vp⟩
  have ℓlt : e - s < 2 * V.length := by omega
  have tr : S71d.seg C s e = S71d.seg C (q + (ρ + 2 * V.length)) (q + (ρ + (e - s) + 2 * V.length)) := by
    have hs' : s = q + (ρ + kk * V.length) := by omega
    have he' : e = q + ((ρ + (e - s)) + kk * V.length) := by omega
    rw [eC _ _ (by omega) (by omega)]
    conv_lhs => rw [hs', he']
    rw [eC _ _ (by omega) (by omega)]
    rw [seg_pw_shift V kk ρ (ρ + (e - s)) (by omega) (by omega),
      seg_pw_shift V 2 ρ (ρ + (e - s)) (by omega) (by omega)]
  rw [tr] at hf
  have hL : ¬ LongIn T C q (q + N * V.length) := noLong
  rcases GapMid.flank T hC nr.1 hVR data.1 hak (by omega) (by omega) sp hCl hL hc (by omega)
      (by omega) hf (by omega) (by omega) (by omega) with ⟨h1, -⟩ | ⟨h1, -⟩
  · omega
  · omega

theorem decTransferMk (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n)
    {L M u M' R R' : Wd m} {x E R3 : ℕ}
    (H : (ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)))
    (H' : (ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R')))
    (hl : (ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hl' : (ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R')) (L ++ M) u (M' ++ R'))
    (hpu : (L ++ M ++ u).length ≤ x) (hxE : x < E) (hER : E ≤ R3)
    (hRX : R3 < (L ++ M ++ u ++ M').length)
    (hfar : ∀ b v, OccAt (ctxR T) (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)) b v → x < b →
      (L ++ M ++ u ++ M').length ≤ b)
    (hleft : ∀ (Q : Wd m) b v, OccAt (ctxR T) (5 * τ + 3) (L ++ M ++ u ++ M' ++ Q) b v → b ≤ x →
      b + v.length < E)
    (hright : ∀ (Q : Wd m) b v, OccAt (ctxR T) (5 * τ + 3) (L ++ M ++ u ++ M' ++ Q) b v → x < b →
      (L ++ M ++ u ++ M').length ≤ b + v.length → R3 < b)
    (hiso2 : ∀ (Q : Wd m) i k, i ≤ E → (L ++ M ++ u ++ M').length ≤ k →
      k ≤ (L ++ M ++ u ++ M' ++ Q).length → (ctxR T).StrongIsoIn (win (L ++ M ++ u ++ M' ++ Q) i (k - i)))
    (hiso0 : ∀ (Q : Wd m) i k, i ≤ x → R3 < k → k ≤ (L ++ M ++ u ++ M' ++ Q).length →
      (ctxR T).StrongIsoIn (win (L ++ M ++ u ++ M' ++ Q) i (k - i)))
    (hsep : ∀ (Q : Wd m) i k, i < E → R3 < k → k ≤ (L ++ M ++ u ++ M' ++ Q).length →
      (ctxR T).Sep (win (L ++ M ++ u ++ M' ++ Q) i (k - i)))
    (hafter : ∀ e₀, e₀ < E → ∃ N M₀ d Z₀ : Wd m, d ∈ (ctxR T).Root ∧ (ctxR T).Sep N ∧ ∀ Q : Wd m,
      (L ++ M ++ u ++ M' ++ Q).drop e₀ = (N ++ M₀) ++ (List.replicate (ctxR T).τ d).flatten ++ (Z₀ ++ Q))
    (hent : ∀ b v, OccAt (ctxR T) (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)) b v → (L ++ M).length < b →
        b ≤ x → x < b + v.length →
        ∀ c ∈ (ctxR T).Root, FracPower c v → v.length ≤ (7 * τ + 4) * c.length) :
    ((L ++ M).length ∈ (ctxR T).canCfgW (5 * τ + 3) (thr n τ) mSeq
        (tieCR T (L ++ M ++ u ++ (M' ++ R))) (L ++ M ++ u ++ (M' ++ R)) ↔
      (L ++ M).length ∈ (ctxR T).canCfgW (5 * τ + 3) (thr n τ) mSeq
        (tieCR T (L ++ M ++ u ++ (M' ++ R'))) (L ++ M ++ u ++ (M' ++ R'))) := by
  let := fbOrd m
  obtain ⟨h1, -, -⟩ := thr_ok (by omega : 4 ≤ τ) (by omega : 32 * τ + 14 ≤ n)
  exact decTransferMk_word (ctxR_std T (by omega) (by omega))
    (by rw [ctxR_S, ctxR_τ]) (by rw [ctxR_n, ctxR_S, ctxR_τ]; exact h1) H H' hl hl' hpu hxE hER hRX
    hfar hleft hright hiso2 hiso0 hsep hafter
    (fun b v ho h1 h2 h3 => Inert.inertOcc_ctxR T (by omega) (hent b v ho h1 h2 h3))

end BurnsideOdd.LayLarge
