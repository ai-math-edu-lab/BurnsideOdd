import BurnsideOdd.CoreBroadC

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AO

section AltR

open S71c L510 CanAlt

variable {α : Type*} {C : RankCtx α} {θ : ℕ}

theorem turn_block2 (hC : C.Axioms) {W : List α} (H : C.WordHyp θ W) {γ : List ℕ} {c : ℕ}
    (hγnd : γ.Nodup) (hγc : ∀ a ∈ γ, a < c)
    {P0 x0 k y S b0 : List α} (h0 : (TState.ofWord C θ W).Occ C c P0 x0 k y S b0) :
    ∃ (a P x L' D₁ D₃ v' E₃ R' qj cj : List α),
      (((TState.ofWord C θ W).run C γ).step C c).word = L' ++ D₃ ++ v' ++ E₃ ++ R' ∧
      (∃ b', ((TState.ofWord C θ W).run C γ).Occ C c P x k y S b') ∧
      P = L' ++ D₁ ∧ C.Side D₁ ∧ R' <:+ S ∧
      BlkA C θ W c a ⟨D₃, v', E₃, (D₃ ++ v' ++ E₃).length, W.length - R'.length,
        W.length - R'.length⟩ ∧
      R' = W.drop (W.length - R'.length) ∧
      v' = qj ++ cj ∧ cj.length < (C.τ + 1) * a.length ∧ C.S * a.length ≤ qj.length ∧
      winv C.inv a ∈ C.Root ∧
      (∀ c' ∈ (((TState.ofWord C θ W).run C γ).step C c).labels, c < c' →
        ∀ {Pc xc kc yc Sc bc : List α},
          (((TState.ofWord C θ W).run C γ).step C c).Occ C c' Pc xc kc yc Sc bc →
          (L' ++ D₃ ++ qj).length ≤ Pc.length ∧ (kc ++ yc ++ Sc).length ≤ R'.length) ∧
      ∃ vv D₂ E₁ E₂ : List α, a ∈ C.Root ∧ C.IsCompl a (x ++ k ++ y) vv ∧ C.Type2 P S vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' := by
  have K : TC.Std C := ⟨hC, H.S_pos, H.S_le, H.τ_le⟩
  set s := TState.ofWord C θ W with hsdef
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hsort := TState.ofWord_sorted hC H
  have hcγ : c ∉ γ := fun h => absurd (hγc c h) (lt_irrefl c)
  set t := s.run C γ with htdef
  have ht := TState.invG_run K.ax K.S1 K.Sle K.τS γ s hs
  have hndt := TState.labels_run_nodup C γ s hnd
  have hsortt := sorted_run (C := C) γ s hsort
  obtain ⟨P, x, b', ho, -⟩ := run_keep_right_occ K γ s hs hnd hsort hγc h0
  have nb := near_ends K hs hγnd hcγ h0 ho
  have nb' := near_ends_rev K hs hγnd hcγ h0 ho
  obtain ⟨a, vv, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ha, hv, h1, h2, T, hv'len⟩ :=
    TState.turn_data K.ax K.τS ht ho
  obtain ⟨-, hb0r, hfb0, hkb0⟩ := occAux_data _ _ _ h0
  have hab : a.length = b0.length := hC.root_length_eq hb0r ha (RankCtx.fracPower_core hfb0)
    (RankCtx.fracPower_core (RankCtx.IsCompl.fracPower hv)) hkb0
  rw [← hab] at nb nb'
  have hal := (hC.root_primitive a ha).length_pos
  have hword : (t.step C c).word = L' ++ D₃ ++ v' ++ E₃ ++ R' := by
    rw [TState.step_word_of_occ K.ax K.S1 K.Sle K.τS t ht ho ha hv, T.hres]
  have hfv : FracPower (winv C.inv a) vv := by
    obtain ⟨w, hw, hvw⟩ := id hv
    refine ⟨C.n, ?_⟩
    rw [hvw, ← winv_pow, ← hw, winv_append]
    exact (List.prefix_append _ _).isInfix
  have hia := hC.root_inv a ha
  have hD := side_short hC ⟨D₁, D₂, D₃, T.triD, Or.inr (Or.inl rfl)⟩ hia hfv
    ⟨[], v' ++ E₁, by rw [T.hv]; simp only [List.nil_append, List.append_assoc]⟩
  have hE := side_short hC ⟨E₁, E₂, E₃, T.triE, Or.inl rfl⟩ hia hfv
    ⟨D₂ ++ v', [], by rw [T.hv]; simp only [List.append_nil]⟩
  rw [winv_length] at hD hE
  have hfv' : FracPower (winv C.inv a) v' :=
    S71.fracPower_infix hfv ⟨D₂, E₁, by rw [T.hv]⟩
  obtain ⟨w, hw, hvw⟩ := id hv
  have hlw := congrArg List.length hw
  rw [List.length_append, length_flatten_replicate] at hlw
  have hvl : vv.length = w.length := by rw [hvw, winv_length]
  have hvv := congrArg List.length T.hv
  obtain ⟨hl0, hlong⟩ := TState.ofWord_occ hC H h0
  obtain ⟨a₀, ha₀, hfa₀, hθa₀⟩ := hlong.2.2
  have ea₀ : a₀.length = b0.length := hC.root_length_eq hb0r ha₀ hfb0 hfa₀
    (by simp only [List.length_append]; omega)
  rw [ea₀] at hθa₀
  have hsemi := H.semi' P0 (x0 ++ k ++ y) S b0 hlong.1 hlong.2.1 hb0r hfb0 hθa₀
  rw [← hab] at hsemi
  have e2 : (4 * C.S + 3 * C.τ + 4) * a.length =
      4 * (C.S * a.length) + 3 * (C.τ * a.length) + 4 * a.length := by ring
  have e4 : (C.τ + 1) * a.length = C.τ * a.length + a.length := by ring
  have e5 : (C.S + C.τ + 1) * a.length = C.S * a.length + C.τ * a.length + a.length := by ring
  simp only [List.length_append] at nb nb' hsemi hlw hvv
  rw [e2] at hsemi
  rw [e4] at nb nb'
  have hv'big : C.S * a.length + 2 * (C.τ * a.length) + 2 * a.length < v'.length := by omega
  have hSW : S <:+ W := by
    have hw0 := TState.occ_word h0
    rw [TState.ofWord_word] at hw0
    exact ⟨P0 ++ (x0 ++ k ++ y), hw0.symm⟩
  have hRS : R' <:+ S := ⟨E₂, T.hR.symm⟩
  have hRW : R' = W.drop (W.length - R'.length) := (drop_of_suffix (hRS.trans hSW)).symm
  have hblk : BlkA C θ W c a ⟨D₃, v', E₃, (D₃ ++ v' ++ E₃).length, W.length - R'.length,
      W.length - R'.length⟩ := by
    refine ⟨P0, x0, k, y, S, b0, P, x, vv, L', D₁, D₂, E₁, E₂, R', h0, ha, hab, hv, h1, h2, T,
      by rw [e4]; omega, by rw [e4]; omega, hD, hE, hfv', ?_, le_rfl,
      fun h => absurd h (lt_irrefl _), rfl, le_rfl, Nat.sub_le _ _⟩
    simp only [List.length_append]
    omega
  have hct : c ∈ t.labels := occAux_mem _ _ _ ho
  have hst := TState.invG_step K.ax K.S1 K.Sle K.τS c t ht
  have hndst := TC.labels_nodup_step C hndt c
  have hsortst := sorted_step (C := C) t c hsortt
  by_cases hex : ∃ c' ∈ t.labels, c < c'
  · obtain ⟨c', hc't, hcc'⟩ := hex
    obtain ⟨q, hq⟩ := TC.exists_succ_of_before _ (TC.before_of_lt _ hsortt hct hc't hcc')
    have hcq : c < q := TC.lt_of_before _ hsortt (before_of_succOf _ hq)
    obtain ⟨qj, cj, hvq, hcj, hnext⟩ := after_turn_next K ht hndt hq ho ha hv h1 h2 T hv'len
    have hql := congrArg List.length hvq
    rw [List.length_append] at hql
    rw [e4] at hcj
    refine ⟨a, P, x, L', D₁, D₃, v', E₃, R', qj, cj, hword, ⟨b', ho⟩, T.hL,
      ⟨D₁, D₂, D₃, T.triD, Or.inl rfl⟩, hRS, hblk, hRW, hvq, by rw [e4]; exact hcj, by omega,
      hia, ?_, vv, D₂, E₁, E₂, ha, hv, T⟩
    intro c'' hc'' hcc'' Pc xc kc yc Sc bc hoc
    have hc''t : c'' ∈ t.labels := by
      rw [TState.labels_step] at hc''
      exact List.mem_of_mem_erase hc''
    have hqle : q ≤ c'' := succOf_sorted_le _ hsortt hq c'' hc''t hcc''
    rcases Nat.eq_or_lt_of_le hqle with e | e
    · subst e
      exact hnext hoc
    · have hqs : q ∈ (t.step C c).labels := by
        rw [TState.labels_step]
        exact (List.mem_erase_of_ne (by omega)).mpr (succOf_mem _ hq)
      obtain ⟨Pq, xq, kq, yq, Sq, bq, hoq⟩ := TState.occ_exists hst hqs
      obtain ⟨n1, n2⟩ := hnext hoq
      have hbef : Before q c'' (t.step C c).labels := TC.before_of_lt _ hsortst hqs hc'' e
      have l1 := TC.occ_start_lt K hst hndst hbef hoq hoc
      have l2 := TC.occ_end_before K hst hndst hbef hoq hoc
      have w := congrArg List.length ((TState.occ_word hoq).symm.trans (TState.occ_word hoc))
      simp only [List.length_append] at w l2 n1 n2 ⊢
      omega
  · push Not at hex
    refine ⟨a, P, x, L', D₁, D₃, v', E₃, R', v', [], hword, ⟨b', ho⟩, T.hL,
      ⟨D₁, D₂, D₃, T.triD, Or.inl rfl⟩, hRS, hblk, hRW, (List.append_nil _).symm,
      by rw [List.length_nil]; exact Nat.mul_pos (by omega) hal, by omega, hia, ?_, vv, D₂, E₁, E₂, ha, hv, T⟩
    intro c'' hc'' hcc'' Pc xc kc yc Sc bc _
    have hc''t : c'' ∈ t.labels := by
      rw [TState.labels_step] at hc''
      exact List.mem_of_mem_erase hc''
    exact absurd (hex c'' hc''t) (by omega)

def NextSpellR (C : RankCtx α) (θ : ℕ) (W : List α) (lbl e q : ℕ) : Prop :=
  ∀ P0 x0 k y S b0, (TState.ofWord C θ W).Occ C lbl P0 x0 k y S b0 → e < P0.length →
    ∃ A a vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α, a ∈ C.Root ∧ C.IsCompl a (x0 ++ k ++ y) vv ∧
      C.Type2 (A ++ S71d.seg W e P0.length) S vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' ∧
      (D₁ = S71d.seg W q P0.length ∨ q = e)

theorem spellR_zero (hC : C.Axioms) {W : List α} {c : ℕ} {P x k y S b a vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}
    (h0 : (TState.ofWord C θ W).Occ C c P x k y S b) (ha : a ∈ C.Root)
    (hv : C.IsCompl a (x ++ k ++ y) vv) (T : C.Type2 P S vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') :
    NextSpellR C θ W c 0 L'.length := by
  intro P1 x1 k1 y1 S1 b1 h1 hlt
  obtain ⟨eP, ex, ek, ey, eS, -⟩ := TState.occ_unique hC h0 h1
  subst eP ex ek ey eS
  have hw0 := TState.occ_word h0
  rw [TState.ofWord_word] at hw0
  have hseg : S71d.seg W 0 P.length = P := by
    have := GapMid.seg_eq (C := W) (U := []) (M := P) (W := (x ++ k ++ y) ++ S)
      (by rw [hw0]; simp only [List.nil_append, List.append_assoc])
    simpa using this
  refine ⟨[], a, vv, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ha, hv, by rw [List.nil_append, hseg]; exact T,
    Or.inl ?_⟩
  have hW : W = L' ++ D₁ ++ ((x ++ k ++ y) ++ S) := by
    rw [hw0, T.hL]; simp only [List.append_assoc]
  have := GapMid.seg_eq hW
  have hl : L'.length + D₁.length = P.length := by rw [T.hL, List.length_append]
  rw [hl] at this
  exact this.symm

theorem spellR_of_word (hC : C.Axioms) {W : List α} {s : TState ℕ α}
    {c : ℕ} {P0 x0 k y S b0 A P x b' a vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α} {e q : ℕ}
    (h0 : (TState.ofWord C θ W).Occ C c P0 x0 k y S b0) (ho : s.Occ C c P x k y S b')
    (hwP : A ++ W.drop e = P ++ (x ++ k ++ y) ++ S) (ha : a ∈ C.Root)
    (hv : C.IsCompl a (x ++ k ++ y) vv) (T : C.Type2 P S vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hq : q = e ∨ (A.length ≤ L'.length ∧ q = e + (L'.length - A.length))) :
    NextSpellR C θ W c e q := by
  intro P1 x1 k1 y1 S1 b1 h1 hlt
  obtain ⟨eP, ex, ek, ey, eS, -⟩ := TState.occ_unique hC h0 h1
  subst eP ex ek ey eS
  have hw0 := TState.occ_word h0
  rw [TState.ofWord_word] at hw0
  obtain ⟨first, k2, k3⟩ := CoreBroad.left_side_close hC hw0 (occAux_data _ _ _ h0).1 hwP
    (occAux_data _ _ _ ho).1 T.hL hlt
  have l0 := congrArg List.length hw0
  have lc := congrArg List.length hwP
  simp only [List.length_append, List.length_drop] at l0 lc
  have d1 : (A ++ W.drop e).drop P.length = x ++ (k ++ y ++ S) := by
    rw [hwP]; simp only [List.append_assoc, List.drop_left]
  have d2 : (A ++ W.drop e).drop P.length = W.drop P0.length := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop]
    congr 1; omega
  have d3 : W.drop P0.length = x0 ++ (k ++ y ++ S) := by
    rw [hw0]; simp only [List.append_assoc, List.drop_left]
  have hx : x = x0 := List.append_cancel_right ((d1.symm.trans d2).trans d3)
  subst hx
  have hPe : P = A ++ S71d.seg W e P0.length := by
    have t1 : (A ++ W.drop e).take P.length = P := by
      rw [hwP]; simp only [List.append_assoc, List.take_left]
    have hl : P.length - A.length = P0.length - e := by omega
    rw [← t1, List.take_append, List.take_of_length_le (by omega), hl]
    unfold S71d.seg
    rw [List.drop_take]
  refine ⟨A, a, vv, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ha, hv, by rw [← hPe]; exact T, ?_⟩
  rcases hq with hq | ⟨hle, hq⟩
  · exact Or.inr hq
  · exact Or.inl (by rw [hq]; exact (k2 hle).symm)

def AltInvR (C : RankCtx α) (θ : ℕ) (W : List α) (σ : List ℕ) (i : ℕ) : Prop :=
  ∃ (q₀ e : ℕ) (Bk : ℕ → Blk α),
    ((TState.ofWord C θ W).run C (σ.take i)).word = altWord W q₀ Bk i ++ W.drop e ∧
    (∀ j, j < i → BlkOK C θ W (σ.getD j 0) (Bk j)) ∧
    (∀ j, j + 1 < i → ∀ P x k y S b, (TState.ofWord C θ W).Occ C (σ.getD (j + 1) 0) P x k y S b →
      (Bk j).q ≤ (P ++ x).length) ∧
    (i = 0 → q₀ = 0 ∧ e = 0) ∧
    (0 < i → ∀ P x k y S b, (TState.ofWord C θ W).Occ C (σ.getD 0 0) P x k y S b →
      q₀ ≤ (P ++ x).length ∧ ∃ D₁, C.Side D₁ ∧ W.take q₀ ++ D₁ = P) ∧
    (0 < i → (Bk (i - 1)).p = e ∧ (Bk (i - 1)).q = e ∧
      (Bk (i - 1)).ℓ = ((Bk (i - 1)).D ++ (Bk (i - 1)).v ++ (Bk (i - 1)).E).length ∧
      ∃ a qj cj, BlkA C θ W (σ.getD (i - 1) 0) a (Bk (i - 1)) ∧ (Bk (i - 1)).v = qj ++ cj ∧
        cj.length < (C.τ + 1) * a.length ∧ C.S * a.length ≤ qj.length ∧
        winv C.inv a ∈ C.Root ∧
        ∀ c' ∈ ((TState.ofWord C θ W).run C (σ.take i)).labels, σ.getD (i - 1) 0 < c' →
          ∀ {Pc xc kc yc Sc bc : List α},
            ((TState.ofWord C θ W).run C (σ.take i)).Occ C c' Pc xc kc yc Sc bc →
            (altWord W q₀ Bk (i - 1) ++ (Bk (i - 1)).D ++ qj).length ≤ Pc.length ∧
              (kc ++ yc ++ Sc).length + e ≤ W.length) ∧
    (∀ j, j + 1 < i → ∀ P x k y S b, (TState.ofWord C θ W).Occ C (σ.getD (j + 1) 0) P x k y S b →
      (Bk j).p < P.length → (Bk j).q ≤ P.length ∧ P719a.SideBitC C (S71d.seg W (Bk j).q P.length)) ∧
    (0 < i → NextSpellR C θ W (σ.getD 0 0) 0 q₀) ∧
    (∀ j, j + 1 < i → NextSpellR C θ W (σ.getD (j + 1) 0) (Bk j).p (Bk j).q)

theorem altInvR_zero (W : List α) (σ : List ℕ) : AltInvR C θ W σ 0 := by
  refine ⟨0, 0, fun _ => ⟨[], [], [], 0, 0, 0⟩, ?_, fun j h => absurd h (Nat.not_lt_zero _),
    fun j h => absurd h (by omega), fun _ => ⟨rfl, rfl⟩, fun h => absurd h (lt_irrefl 0),
    fun h => absurd h (lt_irrefl 0), fun j h => absurd h (by omega), fun h => absurd h (lt_irrefl 0),
    fun j h => absurd h (by omega)⟩
  simp [altWord, TState.run, TState.ofWord_word]

theorem altInvR_succ (hC : C.Axioms) {W : List α} (H : C.WordHyp θ W) {σ : List ℕ}
    (hσs : σ.Pairwise (· < ·)) (hσl : ∀ c ∈ σ, c ∈ (TState.ofWord C θ W).labels) {i : ℕ}
    (hi : i < σ.length) (hI : AltInvR C θ W σ i) : AltInvR C θ W σ (i + 1) := by
  have K : TC.Std C := ⟨hC, H.S_pos, H.S_le, H.τ_le⟩
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  set c := σ.getD i 0 with hcdef
  have hcσ : c ∈ σ := by rw [hcdef, getD_lt σ hi]; exact List.getElem_mem hi
  have hγc := lt_of_take_sorted hσs hi
  have hγnd : (σ.take i).Nodup :=
    ((hσs.imp (fun h => Nat.ne_of_lt h)).sublist (List.take_sublist i σ))
  obtain ⟨P0, x0, k, y, S, b0, h0⟩ := TState.occ_exists hs (hσl c hcσ)
  obtain ⟨a, P, x, L', D₁, D₃, v', E₃, R', qj, cj, hword, ⟨b', ho⟩, hP, hside, hRS, hblk, hRW,
    hvq, hcj, hqj, hia, hnext, vvT, D₂T, E₁T, E₂T, haT, hvT, TT⟩ := turn_block2 hC H hγnd hγc h0
  obtain ⟨q₀, e, Bk, hcur, hok, hcl, h00, hq0, hopen, hls, hns0, hns⟩ := hI
  have hrun : (TState.ofWord C θ W).run C (σ.take (i + 1)) =
      ((TState.ofWord C θ W).run C (σ.take i)).step C c := by
    rw [take_succ_getD σ hi, TC.run_append]
    rfl
  have hwP := TState.occ_word ho
  rw [hcur] at hwP
  have hw0 := TState.occ_word h0
  rw [TState.ofWord_word] at hw0
  have lW := congrArg List.length hw0
  have lc := congrArg List.length hwP
  simp only [List.length_append, List.length_drop] at lW lc
  set newblk : Blk α := ⟨D₃, v', E₃, (D₃ ++ v' ++ E₃).length, W.length - R'.length,
    W.length - R'.length⟩ with hnewdef
  have hnewword : newblk.word W = D₃ ++ v' ++ E₃ := by
    show (D₃ ++ v' ++ E₃).take (D₃ ++ v' ++ E₃).length ++
      wseg W (W.length - R'.length) (W.length - R'.length) = _
    rw [List.take_length, wseg_self, List.append_nil]
  have hRl : R'.length ≤ W.length := by
    have := hRS.length_le
    omega
  have hR'e : (W.length - R'.length) + R'.length = W.length := by omega
  rcases Nat.eq_zero_or_pos i with hi0 | hipos
  ·
    subst hi0
    obtain ⟨rfl, rfl⟩ := h00 rfl
    have hc0 : altWord W 0 Bk 0 = [] := by simp [altWord]
    rw [hc0, List.nil_append, List.drop_zero] at hwP
    have ho' : (TState.ofWord C θ W).Occ C c P x k y S b' := by
      have h' := ho
      rw [List.take_zero] at h'
      exact h'
    obtain ⟨eP, -, -, -, -, -⟩ := TState.occ_unique hC h0 ho'
    subst eP
    have hLW : L' = W.take L'.length := by
      have : L' <+: W := by
        rw [hwP, hP]
        exact ((List.prefix_append L' D₁).trans (List.prefix_append _ _)).trans
          (List.prefix_append _ _)
      exact List.prefix_iff_eq_take.mp this
    have hA0 : altWord W L'.length (fun _ => newblk) 0 = L' := by
      simp only [altWord, List.range_zero, List.map_nil, List.flatten_nil, List.append_nil]
      exact hLW.symm
    refine ⟨L'.length, W.length - R'.length, fun _ => newblk, ?_, ?_, ?_,
      fun h => absurd h (by omega), ?_, ?_, ?_, fun _ => spellR_zero hC ho' haT hvT TT, fun j hj => absurd hj (by omega)⟩
    · rw [hrun, hword, altWord_succ, hA0, hnewword, ← hRW]
      simp only [List.append_assoc]
    · intro j hj
      have : j = 0 := by omega
      subst this
      exact ⟨a, hblk⟩
    · intro j hj
      omega
    · intro _ P1 x1 k1 y1 S1 b1 h1
      obtain ⟨eP, ex, -, -, -, -⟩ := TState.occ_unique hC h0 h1
      subst eP ex
      refine ⟨by rw [hP]; simp only [List.length_append]; omega, D₁, hside, ?_⟩
      rw [← hLW, hP]
    · intro _
      refine ⟨rfl, rfl, rfl, a, qj, cj, hblk, hvq, hcj, hqj, hia, ?_⟩
      intro c' hc' hcc' Pc xc kc yc Sc bc hoc
      rw [hrun] at hc' hoc
      obtain ⟨n1, n2⟩ := hnext c' hc' hcc' hoc
      refine ⟨by rw [show (0 + 1 - 1 : ℕ) = 0 from rfl, hA0]; exact n1, by omega⟩
    · intro j hj
      omega
  ·
    obtain ⟨ib, rfl⟩ : ∃ ib, i = ib + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hopen hcl
    obtain ⟨hBp, hBq, hBℓ, aB, qjB, cjB, hBA, hBv, hcjB, hqjB, hiaB, hafter⟩ := hopen hipos
    set B := Bk ib with hBdef
    set A₀ := altWord W q₀ Bk ib with hA₀def
    have hBword : B.word W = B.D ++ B.v ++ B.E := by
      simp only [Blk.word, hBℓ, hBp, hBq, wseg_self, List.take_length, List.append_nil]
    rw [altWord_succ, ← hA₀def, ← hBdef, hBword] at hwP
    have hcmem : c ∈ ((TState.ofWord C θ W).run C (σ.take (ib + 1))).labels := by
      rw [TC.mem_labels_run C _ _ hnd]
      exact ⟨hσl c hcσ, fun h => absurd (hγc c h) (lt_irrefl c)⟩
    have hibl : σ.getD ib 0 < c := by
      apply hγc
      rw [getD_lt σ (by omega)]
      exact List.mem_iff_getElem.mpr ⟨ib, by rw [List.length_take]; omega, by
        rw [List.getElem_take]⟩
    obtain ⟨n1, n2⟩ := hafter c hcmem hibl ho
    have hBA' := hBA
    obtain ⟨P0', x0', k', y', S', b0', -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hfvB, -⟩ := hBA'
    have hcut : (A₀ ++ B.D ++ qjB).length ≤ L'.length + C.S * aB.length := by
      by_contra hlt
      push Not at hlt
      have hQP : A₀ ++ B.D ++ qjB <+: P := by
        apply List.prefix_of_prefix_length_le _ (show P <+: A₀ ++ (B.D ++ B.v ++ B.E) ++ W.drop e from
          ⟨(x ++ k ++ y) ++ S, by rw [hwP]; simp only [List.append_assoc]⟩) n1
        rw [hBv]
        exact ⟨cjB ++ B.E ++ W.drop e, by simp only [List.append_assoc]⟩
      obtain ⟨Rq, hRq⟩ := hQP
      set r := max L'.length (A₀ ++ B.D).length with hr
      have hD₁ : D₁ = P.drop L'.length := by rw [hP, List.drop_left]
      have hinf : (A₀ ++ B.D ++ qjB).drop r <:+: D₁ := by
        rw [hD₁, ← hRq, List.drop_append_of_le_length (l₁ := A₀ ++ B.D ++ qjB)
          (by simp only [List.length_append] at hlt ⊢; omega)]
        refine List.IsInfix.trans ?_ (List.prefix_append _ _).isInfix
        have : (A₀ ++ B.D ++ qjB).drop r = ((A₀ ++ B.D ++ qjB).drop L'.length).drop (r - L'.length) := by
          rw [List.drop_drop]
          congr 1
          omega
        rw [this]
        exact (List.drop_suffix _ _).isInfix
      have hsufq : (A₀ ++ B.D ++ qjB).drop r <:+ qjB := by
        rw [show r = (A₀ ++ B.D).length + (r - (A₀ ++ B.D).length) by omega, ← List.drop_drop,
          List.drop_left]
        exact List.drop_suffix _ _
      have hfr : FracPower (winv C.inv aB) ((A₀ ++ B.D ++ qjB).drop r) :=
        S71.fracPower_infix hfvB (hsufq.isInfix.trans (by rw [hBv]; exact List.infix_append [] _ _))
      have := frac_in_side hC hside hiaB hfr hinf
      rw [winv_length, List.length_drop, hr] at this
      simp only [List.length_append] at this hlt hqjB
      omega
    have hLP : L' <+: P := by rw [hP]; exact List.prefix_append _ _
    have hPc : P <+: A₀ ++ (B.D ++ B.v ++ B.E) ++ W.drop e :=
      ⟨(x ++ k ++ y) ++ S, by rw [hwP]; simp only [List.append_assoc]⟩
    have hLc := hLP.trans hPc
    have hLl := hLc.length_le
    have hLPl := hLP.length_le
    have lcur := congrArg List.length hwP
    have hvl := congrArg List.length hBv
    simp only [List.length_append, List.length_drop] at lcur hLl hvl hcut n2
    have e5 : (C.S + C.τ + 1) * aB.length = C.S * aB.length + C.τ * aB.length + aB.length := by
      ring
    have e4 : (C.τ + 1) * aB.length = C.τ * aB.length + aB.length := by ring
    rw [e4] at hcjB
    obtain ⟨B', hB'w, hB'A, hB'q, hB'side, hB'p, hB'qq⟩ : ∃ B' : Blk α, A₀ ++ B'.word W = L' ∧
        BlkA C θ W (σ.getD ib 0) aB B' ∧ B'.q ≤ (P0 ++ x0).length ∧
        (B'.p < P0.length → B'.q ≤ P0.length ∧ P719a.SideBitC C (S71d.seg W B'.q P0.length)) ∧
        B'.p = B.p ∧ (B'.q = B.p ∨ ((A₀ ++ (B.D ++ B.v ++ B.E)).length ≤ L'.length ∧
          B'.q = e + (L'.length - (A₀ ++ (B.D ++ B.v ++ B.E)).length))) := by
      by_cases hA : (A₀ ++ (B.D ++ B.v ++ B.E)).length ≤ L'.length
      · refine ⟨⟨B.D, B.v, B.E, B.ℓ, B.p, e + (L'.length - (A₀ ++ (B.D ++ B.v ++ B.E)).length)⟩,
          ?_, ?_, ?_, ?_, rfl, Or.inr ⟨hA, rfl⟩⟩
        · have hL'eq := List.prefix_iff_eq_take.mp hLc
          rw [take_app_ge _ _ hA] at hL'eq
          conv_rhs => rw [hL'eq]
          simp only [Blk.word, wseg, hBℓ, hBp, List.take_length, Nat.add_sub_cancel_left,
            List.append_assoc]
        · refine hBA.close ?_ (le_of_eq hBℓ) (fun h => absurd h (by rw [hBℓ]; exact lt_irrefl _))
            (by rw [hBp]; omega) ?_
          · rw [hBℓ]
            simp only [List.length_append]
            omega
          · simp only [List.length_append] at hA ⊢
            omega
        · simp only [List.length_append] at hA lW ⊢
          omega
        · intro hpP
          change B.p < P0.length at hpP
          rw [hBp] at hpP
          obtain ⟨k1, k2, -⟩ := CoreBroad.left_side_close hC hw0 (occAux_data _ _ _ h0).1 hwP
            (occAux_data _ _ _ ho).1 hP hpP
          refine ⟨?_, Or.inr ⟨D₁, hside, ?_⟩⟩
          · show e + (L'.length - (A₀ ++ (B.D ++ B.v ++ B.E)).length) ≤ P0.length
            have := hLP.length_le
            clear * - k1 this hA
            simp only [List.length_append] at k1 this hA ⊢
            omega
          · show S71d.seg W (e + (L'.length - (A₀ ++ (B.D ++ B.v ++ B.E)).length)) P0.length <:+: D₁
            simpa only [k2 hA] using List.infix_refl D₁
      · push Not at hA
        simp only [List.length_append] at hA
        refine ⟨⟨B.D, B.v, B.E, L'.length - A₀.length, B.p, B.p⟩, ?_, ?_, ?_, ?_, rfl, Or.inl rfl⟩
        · have hL'eq := List.prefix_iff_eq_take.mp hLc
          rw [List.take_append_of_le_length (by simp only [List.length_append]; omega),
            take_app_ge _ _ (by omega)] at hL'eq
          conv_rhs => rw [hL'eq]
          simp only [Blk.word, wseg_self, List.append_nil]
        · refine hBA.close ?_ (by simp only [List.length_append]; omega) (fun _ => rfl) le_rfl
            (by rw [hBp]; omega)
          rw [e5]
          omega
        · simp only [List.length_append] at lW ⊢
          rw [hBp]
          omega
        · intro hpP
          change B.p < P0.length at hpP
          rw [hBp] at hpP
          have lt' : L'.length < (A₀ ++ (B.D ++ B.v ++ B.E)).length := by
            simp only [List.length_append]; omega
          obtain ⟨-, -, k3⟩ := CoreBroad.left_side_close hC hw0 (occAux_data _ _ _ h0).1 hwP
            (occAux_data _ _ _ ho).1 hP hpP
          refine ⟨?_, Or.inr ⟨D₁, hside, ?_⟩⟩
          · change B.p ≤ P0.length
            rw [hBp]; exact hpP.le
          · change S71d.seg W B.p P0.length <:+: D₁
            rw [hBp]
            exact k3 lt'
    set Bk' : ℕ → Blk α := fun j => if j = ib + 1 then newblk else if j = ib then B' else Bk j
      with hBk'
    have hk1 : Bk' (ib + 1) = newblk := by simp [hBk']
    have hk0 : Bk' ib = B' := by simp [hBk']
    have hkj : ∀ j, j < ib → Bk' j = Bk j := by
      intro j hj
      simp [hBk', show j ≠ ib + 1 by omega, show j ≠ ib by omega]
    have hAlt : altWord W q₀ Bk' (ib + 1) = L' := by
      rw [altWord_succ, hk0, altWord_congr W q₀ hkj, ← hA₀def, hB'w]
    refine ⟨q₀, W.length - R'.length, Bk', ?_, ?_, ?_, fun h => absurd h (by omega), ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrun, hword, altWord_succ, hAlt, hk1, hnewword, ← hRW]
      simp only [List.append_assoc]
    · intro j hj
      rcases (show j < ib ∨ j = ib ∨ j = ib + 1 by omega) with h | h | h
      · rw [hkj j h]
        exact hok j (by omega)
      · subst h
        rw [hk0]
        exact ⟨aB, hB'A⟩
      · subst h
        rw [hk1]
        exact ⟨a, hblk⟩
    · intro j hj P1 x1 k1 y1 S1 b1 h1
      rcases (show j < ib ∨ j = ib by omega) with h | h
      · rw [hkj j h]
        exact hcl j (by omega) P1 x1 k1 y1 S1 b1 h1
      · subst h
        obtain ⟨eP, ex, -, -, -, -⟩ := TState.occ_unique hC h0 h1
        subst eP ex
        rw [hk0]
        exact hB'q
    · intro _
      exact hq0 hipos
    · intro _
      simp only [Nat.add_sub_cancel]
      refine ⟨by rw [hk1], by rw [hk1], by rw [hk1], a, qj, cj, by rw [hk1]; exact hblk,
        by rw [hk1]; exact hvq, hcj, hqj, hia, ?_⟩
      intro c' hc' hcc' Pc xc kc yc Sc bc hoc
      rw [hrun] at hc' hoc
      obtain ⟨m1, m2⟩ := hnext c' hc' hcc' hoc
      refine ⟨by rw [hAlt, hk1]; exact m1, by omega⟩
    · intro j hj P1 x1 k1 y1 S1 b1 h1 hpj
      rcases (show j < ib ∨ j = ib by omega) with h | h
      · rw [hkj j h] at hpj ⊢
        exact hls j (by omega) P1 x1 k1 y1 S1 b1 h1 hpj
      · subst h
        obtain ⟨eP, ex, -, -, -, -⟩ := TState.occ_unique hC h0 h1
        subst eP ex
        rw [hk0] at hpj ⊢
        exact hB'side hpj
    · intro _
      exact hns0 hipos
    · intro j hj
      rcases (show j < ib ∨ j = ib by omega) with h | h
      · rw [hkj j h]
        exact hns j (by omega)
      · subst h
        rw [hk0, hB'p, hBp]
        exact spellR_of_word hC h0 ho hwP haT hvT TT
          (by rcases hB'qq with h | h
              · left; rw [h, hBp]
              · right; exact h)

theorem altInvR_all (hC : C.Axioms) {W : List α} (H : C.WordHyp θ W) {σ : List ℕ}
    (hσs : σ.Pairwise (· < ·)) (hσl : ∀ c ∈ σ, c ∈ (TState.ofWord C θ W).labels) :
    ∀ i, i ≤ σ.length → AltInvR C θ W σ i := by
  intro i
  induction i with
  | zero => intro _; exact altInvR_zero W σ
  | succ i ih => intro h; exact altInvR_succ hC H hσs hσl (by omega) (ih (by omega))

theorem canR_altR (hC : C.Axioms) {W : List α} (H : C.WordHyp θ W) (lam m : ℕ → ℕ)
    (tie : ℕ → Bool) :
    ∃ (q₀ : ℕ) (Bk : ℕ → Blk α),
      C.canR θ lam m tie W = altWord W q₀ Bk (C.canCfgW θ lam m tie W).length ∧
      (∀ j, j < (C.canCfgW θ lam m tie W).length →
        BlkOK C θ W ((C.canCfgW θ lam m tie W).getD j 0) (Bk j)) ∧
      (∀ j, j + 1 < (C.canCfgW θ lam m tie W).length → ∀ P x k y S b,
        (TState.ofWord C θ W).Occ C ((C.canCfgW θ lam m tie W).getD (j + 1) 0) P x k y S b →
        (Bk j).q ≤ (P ++ x).length) ∧
      ((C.canCfgW θ lam m tie W).length = 0 → q₀ = W.length) ∧
      (0 < (C.canCfgW θ lam m tie W).length →
        (Bk ((C.canCfgW θ lam m tie W).length - 1)).q = W.length ∧
        ∀ P x k y S b,
          (TState.ofWord C θ W).Occ C ((C.canCfgW θ lam m tie W).getD 0 0) P x k y S b →
          q₀ ≤ (P ++ x).length ∧ ∃ D₁, C.Side D₁ ∧ W.take q₀ ++ D₁ = P) ∧
      (∀ j, j + 1 < (C.canCfgW θ lam m tie W).length → ∀ P x k y S b,
        (TState.ofWord C θ W).Occ C ((C.canCfgW θ lam m tie W).getD (j + 1) 0) P x k y S b →
        (Bk j).p < P.length → (Bk j).q ≤ P.length ∧ P719a.SideBitC C (S71d.seg W (Bk j).q P.length)) ∧
      (0 < (C.canCfgW θ lam m tie W).length → NextSpellR C θ W ((C.canCfgW θ lam m tie W).getD 0 0) 0 q₀) ∧
      (∀ j, j + 1 < (C.canCfgW θ lam m tie W).length →
        NextSpellR C θ W ((C.canCfgW θ lam m tie W).getD (j + 1) 0) (Bk j).p (Bk j).q) := by
  set σ := C.canCfgW θ lam m tie W with hσdef
  have hσs : σ.Pairwise (· < ·) := canCfgW_sorted hC H lam m tie
  have hσl : ∀ c ∈ σ, c ∈ (TState.ofWord C θ W).labels := fun c hc => mem_labels_of_canCfg hc
  obtain ⟨q₀, e, Bk, hw, hok, hcl, h00, hq0, hopen, hls, hns0, hns⟩ := altInvR_all hC H hσs hσl σ.length le_rfl
  have hcan : C.canR θ lam m tie W = altWord W q₀ Bk σ.length ++ W.drop e := by
    rw [RankCtx.canR_eq, ← hσdef, ← hw, List.take_length]
  rcases Nat.eq_zero_or_pos σ.length with ht | ht
  · obtain ⟨rfl, rfl⟩ := h00 ht
    refine ⟨W.length, Bk, ?_, fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega),
      fun _ => rfl, fun h => absurd h (by omega), fun j hj => absurd hj (by omega),
      fun h => absurd h (by omega), fun j hj => absurd hj (by omega)⟩
    rw [hcan, ht]
    simp [altWord]
  · obtain ⟨t, ht'⟩ : ∃ t, σ.length = t + 1 := ⟨σ.length - 1, by omega⟩
    obtain ⟨hBp, hBq, hBℓ, a, qj, cj, hBA, -⟩ := hopen ht
    rw [ht', Nat.add_sub_cancel] at hBp hBq hBℓ hBA
    set B := Bk t with hBdef
    set Bk' : ℕ → Blk α := fun j => if j = t then ⟨B.D, B.v, B.E, B.ℓ, B.p, W.length⟩ else Bk j
      with hBk'
    have hk1 : Bk' t = ⟨B.D, B.v, B.E, B.ℓ, B.p, W.length⟩ := by simp [hBk']
    have hkj : ∀ j, j < t → Bk' j = Bk j := by
      intro j hj
      simp [hBk', show j ≠ t by omega]
    obtain ⟨P0, x0, k, y, S, b0, P, x, vv, L', D₁, D₂, E₁, E₂, R', -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, hpq, hqW⟩ := hBA
    have hpW : B.p ≤ W.length := le_trans hpq hqW
    have hB1 : B.D.length + B.v.length ≤ B.ℓ := by
      rw [hBℓ]
      simp only [List.length_append]
      omega
    refine ⟨q₀, Bk', ?_, ?_, ?_, fun h => absurd h (by omega), ?_, ?_, hns0, ?_⟩
    · rw [hcan, ht', altWord_succ, altWord_succ, hk1, altWord_congr W q₀ hkj, List.append_assoc]
      congr 1
      show B.word W ++ W.drop e = (B.D ++ B.v ++ B.E).take B.ℓ ++ wseg W B.p W.length
      rw [wseg_drop]
      simp only [Blk.word, hBp, hBq, wseg_self, List.append_nil]
    · intro j hj
      rcases (show j < t ∨ j = t by omega) with h | h
      · rw [hkj j h]
        exact hok j hj
      · rw [h, hk1]
        obtain ⟨a', hA'⟩ := hok t (by omega)
        exact ⟨a', hA'.close (le_trans hB1 (Nat.le_add_right _ _))
          (le_of_eq hBℓ) (fun h => absurd h (by rw [hBℓ]; exact lt_irrefl _)) hpW le_rfl⟩
    · intro j hj P x k y S b h
      rw [hkj j (by omega)]
      exact hcl j hj P x k y S b h
    · intro _
      exact ⟨by rw [ht', Nat.add_sub_cancel, hk1], hq0 ht⟩
    · intro j hj P x k y S b h hp
      rw [hkj j (by omega)] at hp ⊢
      exact hls j (by omega) P x k y S b h hp
    · intro j hj
      rw [hkj j (by omega)]
      exact hns j hj

end AltR

section AltS

open RankCtx Ind S71 S71b S71c S71d L510 CanAlt GapMid WinLow Align

def AltLeftSides2 (m n τ : ℕ) : Prop :=
  ∀ {k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool) {W : Wd m},
    (RankR.ctxR T).Axioms → (RankR.ctxR T).WordHyp (5 * τ + 3) W →
    ∃ (q₀ : ℕ) (Bk : ℕ → Blk (Fin m × Bool)),
      RankR.canRw T tieW W = CanAlt.altWord W q₀ Bk
        ((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).length ∧
      (∀ j, j < ((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).length →
        CanAlt.BlkOK (RankR.ctxR T) (5 * τ + 3) W
          (((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).getD j 0) (Bk j)) ∧
      (∀ j, j + 1 < ((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).length →
        ∀ P x k y S b, (TState.ofWord (RankR.ctxR T) (5 * τ + 3) W).Occ (RankR.ctxR T)
          (((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).getD (j + 1) 0)
            P x k y S b →
          (Bk j).q ≤ (P ++ x).length) ∧
      (((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).length = 0 →
        q₀ = W.length) ∧
      (0 < ((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).length →
        (Bk (((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).length - 1)).q =
          W.length ∧
        ∀ P x k y S b, (TState.ofWord (RankR.ctxR T) (5 * τ + 3) W).Occ (RankR.ctxR T)
          (((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).getD 0 0)
            P x k y S b →
          q₀ ≤ (P ++ x).length ∧ ∃ D₁, (RankR.ctxR T).Side D₁ ∧ W.take q₀ ++ D₁ = P) ∧
      (∀ j, j + 1 < ((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).length →
        ∀ P x k y S b, (TState.ofWord (RankR.ctxR T) (5 * τ + 3) W).Occ (RankR.ctxR T)
          (((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).getD (j + 1) 0)
            P x k y S b →
          (Bk j).p < P.length → (Bk j).q ≤ P.length ∧ GapMid.SideBit T (S71d.seg W (Bk j).q P.length)) ∧
      (0 < ((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).length →
        NextSpellR (RankR.ctxR T) (5 * τ + 3) W
          (((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).getD 0 0) 0 q₀) ∧
      (∀ j, j + 1 < ((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).length →
        NextSpellR (RankR.ctxR T) (5 * τ + 3) W
          (((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).getD (j + 1) 0)
          (Bk j).p (Bk j).q)

theorem altLeftSides2 (m n τ : ℕ) : AltLeftSides2 m n τ := by
  intro k T tieW W hC H
  exact canR_altR hC H (RankR.thr n τ) RankR.mSeq (tieW W)

end AltS

end BurnsideOdd.Sp12AO
