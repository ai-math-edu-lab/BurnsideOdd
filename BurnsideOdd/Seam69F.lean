import BurnsideOdd.Seam69E

namespace BurnsideOdd

namespace Seam69

open Classical S47 S47h S47i

variable {α : Type*} {C : RankCtx α}

def Square476 (C : RankCtx α) : Prop :=
  ∀ X Y Z L u R a v P w S b vw : List α, TurnG C X Y L u R a v → TurnG C X Z P w S b vw →
    ¬ (L = P ∧ u = w) → C.τ * a.length ≤ u.length →
    u.length + 2 * (C.τ * a.length) ≤ C.n * a.length →
    (4 * C.τ + 2) * a.length ≤ u.length → (3 * C.τ + 2) * b.length ≤ w.length →
    ∃ W, Corr C (2 * C.τ + 1) Y W w b ∧ Rel476 C Z W

theorem step_squareOut (hC : C.Axioms) (hn : 1 ≤ C.n) {K : ℚ} (G : Cut34.GapAnchorOut C K)
    {X Y Z L u R a v P w S b vw : List α}
    (tu : TurnG C X Y L u R a v) (tw : TurnG C X Z P w S b vw) (hne : ¬ (L = P ∧ u = w))
    (hτu : C.τ * a.length ≤ u.length) (hr : u.length + 2 * (C.τ * a.length) ≤ C.n * a.length)
    (hbig : (K + eps C) * b.length < w.length)
    (hu : (4 * C.τ + 2) * a.length ≤ u.length) (hw : (3 * C.τ + 2) * b.length ≤ w.length)
    (hout : w.length + C.τ * b.length ≤ C.n * b.length ∨ (C.n + C.τ + 1) * b.length ≤ w.length) :
    ∃ W, Corr C (3 * C.τ + 1) Z W u a ∧ Corr C (2 * C.τ + 1) Y W w b := by
  have e1 : C.τ + 1 + (3 * C.τ + 1) = 4 * C.τ + 2 := by ring
  have e2 : C.τ + 1 + (2 * C.τ + 1) = 3 * C.τ + 2 := by ring
  rcases G X Y Z L u R a v P w S b vw tu tw hne hτu hr hbig hu hw hout with h | h
  · exact square hC hn tu tw h (by rw [e1]; exact hu) (by rw [e2]; exact hw)
  · obtain ⟨W, h1, h2⟩ := square hC hn tw tu h (by rw [e2]; exact hw) (by rw [e1]; exact hu)
    exact ⟨W, h2, h1⟩

theorem normRel (hC : C.Axioms) (hS : C.S ≤ C.τ) (hN : 4 * (C.τ : ℚ) + 2 ≤ (C.n : ℚ) / 2)
    {A B : List α} (h : Rel476 C A B) :
    (∃ q, (C.n : ℚ) / 2 - C.τ < q ∧ TurnGR C A B q) ∨
    (∃ q, (C.n : ℚ) / 2 - C.τ < q ∧ TurnGR C B A q) := by
  have t0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  rcases h with ⟨q, hq, ht⟩ | ⟨q, hq, ht⟩
  · by_cases h' : (C.n : ℚ) / 2 - C.τ < q
    · exact Or.inl ⟨q, h', ht⟩
    · replace h' := not_lt.mp h'
      obtain ⟨q', ht', hq'⟩ := inv_turnGR hC hS ht (by linarith) (by linarith)
      exact Or.inr ⟨q', by linarith, ht'⟩
  · exact Or.inr ⟨q, by linarith, ht⟩

theorem main69F (hC : C.Axioms) (hS : C.S ≤ C.τ) (hτ1 : 1 ≤ C.τ) {K : ℚ}
    (hK : K = (C.n : ℚ) / 2 + 6 * C.τ + 2) (hN : 36 * (C.τ : ℚ) + 14 ≤ C.n)
    (GO : Cut34.GapAnchorOut C K) (SQ : Square476 C) :
    ∀ N₀ : ℕ, ∀ (bX bY : Bool) (X Y EX EY : List α) (kX kY : ℕ) (q : ℚ), kX + kY ≤ N₀ →
      SRun C K (4 * C.τ) bX X EX kX → SRun C K (4 * C.τ) bY Y EY kY →
      TurnGR C X Y q → (C.n : ℚ) / 2 - C.τ < q → DescG C EX EY := by
  have ht1 : (1 : ℚ) ≤ C.τ := by exact_mod_cast hτ1
  have hn1 : 1 ≤ C.n := by
    have : (1 : ℚ) ≤ C.n := by linarith
    exact_mod_cast this
  have hm : 2 * C.τ + 1 ≤ 4 * C.τ := by omega
  have hκ : (C.n : ℚ) / 2 + C.τ ≤ K := by rw [hK]; linarith
  have heps : eps C = 2 * (C.τ : ℚ) + 1 := rfl
  have tlo : ∀ b, K + eps C ≤ thr C K (4 * C.τ) b := thr_ge hm K
  have thi : ∀ b, thr C K (4 * C.τ) b ≤ K + 4 * C.τ := fun b => by
    have := thr_le hm K b; push_cast at this; exact this
  have hBase : 9 * (C.τ : ℚ) + 5 ≤ K + eps C := by rw [hK, heps]; linarith
  have hend : ∀ {b : Bool} {Z E : List α} {k : ℕ}, SRun C K (4 * C.τ) b Z E k →
      E ∈ SCan C ((C.n : ℚ) - 7 * C.τ - 3) := fun h =>
    scan_mono (by push_cast; rw [hK]; linarith) (h.end_mem hm)
  have hpath : ∀ {b : Bool} {Z E : List α} {k : ℕ}, SRun C K (4 * C.τ) b Z E k → PBase C Z E :=
    fun h => pBase_of_path hBase (h.path hC hκ hm)
  have descB : ∀ {b₁ b₂ : Bool} {Z E₁ E₂ : List α} {k₁ k₂ : ℕ},
      SRun C K (4 * C.τ) b₁ Z E₁ k₁ → SRun C K (4 * C.τ) b₂ Z E₂ k₂ → DescG C E₁ E₂ := by
    intro b₁ b₂ Z E₁ E₂ k₁ k₂ h₁ h₂
    rcases srun_flags hC hκ hm h₁ h₂ with h | h
    · exact ⟨E₂, hend h₂, pBase_of_path hBase h, Relation.ReflTransGen.refl⟩
    · exact ⟨E₁, hend h₁, Relation.ReflTransGen.refl, pBase_of_path hBase h⟩
  have hKb : K + eps C + 2 * C.τ + 1 ≤ (C.n : ℚ) - 7 * C.τ - 3 := by rw [hK, heps]; linarith
  intro N₀
  induction N₀ using Nat.strong_induction_on with
  | _ N₀ IH =>
  intro bX bY X Y EX EY kX kY q hN₀ hrX hrY htq hq
  obtain ⟨L, u, R, a, v, tu, hune, rfl⟩ := htq
  have hap : (0 : ℚ) < a.length := by exact_mod_cast root_pos hC tu.root
  have hqa : ((C.n : ℚ) / 2 - C.τ) * a.length < u.length := (lt_div_iff₀ hap).mp hq
  have hrX0 := hrX
  cases hrX with
  | stop _ =>
    refine ⟨EY, hend hrY, Relation.ReflTransGen.head ⟨(u.length : ℚ) / a.length, ?_,
      L, u, R, a, v, tu, hune, rfl⟩ (hpath hrY), Relation.ReflTransGen.refl⟩
    rw [le_div_iff₀ hap]
    exact le_of_coef (by linarith) hqa.le
  | @step _ _ X' _ P w S b vw kX' hs tw hor hrX' =>
    obtain ⟨hwτ, hwθ⟩ := SRun.seam_meas hC hκ hm hs tw
    have hwK : (K + eps C) * b.length < w.length := lt_of_coef (tlo bX) hwθ
    by_cases heq : L = P ∧ u = w
    · have hτu1 : (C.τ + 1) * a.length ≤ u.length :=
        nat_le_of_coef (c := (C.n : ℚ) / 2 - C.τ) (by push_cast; linarith) hqa
      have hY : Y = X' := same_occ hC tu tw heq hτu1
      subst hY
      exact descB hrX' hrY
    have hule : (u.length : ℚ) ≤ thr C K (4 * C.τ) bX * a.length :=
      seam_other hs tu.hA tu.max heq tu.root (compl_fracPower tu.compl)
    have hule' : (u.length : ℚ) ≤ (K + 4 * C.τ) * a.length :=
      le_trans hule (cast_mul_le (thi bX) _)
    have hτu : C.τ * a.length ≤ u.length :=
      nat_le_of_coef (c := (C.n : ℚ) / 2 - C.τ) (by linarith) hqa
    have hr : u.length + 2 * (C.τ * a.length) ≤ C.n * a.length :=
      range_of hule' (by rw [hK]; linarith)
    have hu4 : (4 * C.τ + 2) * a.length ≤ u.length :=
      nat_le_of_coef (c := (C.n : ℚ) / 2 - C.τ) (by push_cast; linarith) hqa
    have hw3 : (3 * C.τ + 2) * b.length ≤ w.length :=
      nat_le_of_coef (c := K + eps C) (by push_cast; rw [hK, heps]; linarith) hwK
    by_cases hnext : ((C.n : ℚ) - (3 * C.τ + 1)) * b.length < w.length
    ·
      obtain ⟨W, cw, rel⟩ := SQ X Y X' L u R a v P w S b vw tu tw heq hτu hr hu4 hw3
      obtain ⟨P₀, w', S₀, b', vw', tw', hb', hlw'⟩ := corr_q cw
      push_cast at hlw'
      have hbig : thr C K (4 * C.τ) bY * b'.length < w'.length := by
        rw [hb']
        have h1 := cast_mul_le (show thr C K (4 * C.τ) bY ≤ (C.n : ℚ) - 5 * C.τ - 2 by
          have := thi bY; linarith) b.length
        linarith
      obtain ⟨kY', rfl, hrW⟩ := srun_corr hC hκ hm hrY tw' hbig
      rcases normRel hC hS (by linarith) rel with ⟨q₁, hq₁, ht₁⟩ | ⟨q₁, hq₁, ht₁⟩
      · exact IH (kX' + kY') (by omega) false false X' W EX EY kX' kY' q₁ le_rfl hrX' hrW ht₁ hq₁
      · exact (IH (kY' + kX') (by omega) false false W X' EY EX kY' kX' q₁ le_rfl hrW hrX' ht₁
          hq₁).symm
    have hout : w.length + C.τ * b.length ≤ C.n * b.length := by
      have h1 : (w.length : ℚ) ≤ ((C.n : ℚ) - (3 * C.τ + 1)) * b.length := not_lt.mp hnext
      have h2 : (0 : ℚ) ≤ C.τ * b.length := by positivity
      have h3 : (0 : ℚ) ≤ b.length := by positivity
      have : ((w.length + C.τ * b.length : ℕ) : ℚ) ≤ ((C.n * b.length : ℕ) : ℚ) := by
        push_cast; nlinarith
      exact_mod_cast this
    obtain ⟨W, cu, cw⟩ := step_squareOut hC hn1 GO tu tw heq hτu hr hwK hu4 hw3 (Or.inl hout)
    obtain ⟨L', u', R', a', v', tu', ha', hlu'⟩ := corr_q cu
    obtain ⟨P₀, w', S₀, b', vw', tw', hb', hlw'⟩ := corr_q cw
    push_cast at hlu' hlw'
    have hu'a : ((C.n : ℚ) / 2 - 4 * C.τ - 1) * a'.length < u'.length := by
      rw [ha']; linarith
    have hw'b : (thr C K (4 * C.τ) bX - 2 * C.τ - 1) * b'.length < w'.length := by
      rw [hb']; linarith
    have hu'Base : (9 * (C.τ : ℚ) + 5) * a'.length ≤ u'.length := le_of_coef (by linarith) hu'a.le
    have hpYW : PBase C Y W := pBase_step hC tw' (le_of_coef (by linarith [tlo bX]) hw'b.le)
    have hX' : X' ∈ SCan C (K + eps C) := hor.resolve_right hnext
    have hX'f : X' ∈ SCan C (thr C K (4 * C.τ) false) := scan_mono (tlo false) hX'
    obtain ⟨hEX, hk0⟩ := SRun.stopped hX'f hrX'
    subst EX
    subst hk0
    have hpX'W : PBase C X' W := pBase_step hC tu' hu'Base
    have hW : W ∈ SCan C ((C.n : ℚ) - 7 * C.τ - 3) :=
      bnd_turn hC hS hX' tu' (nat_le_of_coef (c := (C.n : ℚ) / 2 - 4 * C.τ - 1)
        (by push_cast; linarith) hu'a) hKb
    cases hrY with
    | stop _ => exact ⟨W, hW, hpX'W, hpYW⟩
    | @step _ _ Y'' _ Ps s Ss bs vs kY' hsY tsY horY hrY' =>
      obtain ⟨hsτ, hsθ⟩ := SRun.seam_meas hC hκ hm hsY tsY
      have hsK : (K + eps C) * bs.length < s.length := lt_of_coef (tlo bY) hsθ
      have hs3 : (3 * C.τ + 2) * bs.length ≤ s.length :=
        nat_le_of_coef (c := K + eps C) (by push_cast; rw [hK, heps]; linarith) hsK
      by_cases hsw : P₀ = Ps ∧ w' = s
      · have hl1 : (C.τ + 1) * b'.length ≤ w'.length :=
          nat_le_of_coef (c := thr C K (4 * C.τ) bX - 2 * C.τ - 1)
            (by push_cast; have := tlo bX; rw [heps] at this; linarith) hw'b
        have hW' : W = Y'' := same_occ hC tw' tsY hsw hl1
        subst hW'
        exact ⟨EY, hend hrY', hpX'W.trans (hpath hrY'), Relation.ReflTransGen.refl⟩
      by_cases hnextY : ((C.n : ℚ) - (3 * C.τ + 1)) * bs.length < s.length
      ·
        have hqle : (u.length : ℚ) / a.length ≤ K + 4 * C.τ := by
          rw [div_le_iff₀ hap]; exact hule'
        obtain ⟨q₂, htq₂, hq₂⟩ := inv_turnGR hC hS ⟨L, u, R, a, v, tu, hune, rfl⟩
          (by rw [le_div_iff₀ hap]; exact le_of_coef (by linarith) hqa.le)
          (by rw [hK] at hqle; linarith)
        obtain ⟨L₁, u₁, R₁, a₁, v₁, tu₁, hune₁, rfl⟩ := htq₂
        have hap₁ : (0 : ℚ) < a₁.length := by exact_mod_cast root_pos hC tu₁.root
        have hua₁ : ((C.n : ℚ) / 2 - 12 * C.τ - 2) * a₁.length < u₁.length := by
          have h1 := (lt_div_iff₀ hap₁).mp hq₂
          exact lt_of_coef (by rw [hK] at hqle; linarith) h1
        by_cases hu₁ : L₁ = Ps ∧ u₁ = s
        · have hτu₁ : (C.τ + 1) * a₁.length ≤ u₁.length :=
            nat_le_of_coef (c := (C.n : ℚ) / 2 - 12 * C.τ - 2) (by push_cast; linarith) hua₁
          have hXY : X = Y'' := same_occ hC tu₁ tsY hu₁ hτu₁
          subst hXY
          exact descB hrX0 hrY'
        have hule₁ : (u₁.length : ℚ) ≤ (K + 4 * C.τ) * a₁.length :=
          le_trans (seam_other hsY tu₁.hA tu₁.max hu₁ tu₁.root (compl_fracPower tu₁.compl))
            (cast_mul_le (thi bY) _)
        obtain ⟨W₂, cs, rel₂⟩ := SQ _ _ _ _ _ _ _ _ _ _ _ _ _ tu₁ tsY hu₁
          (nat_le_of_coef (c := (C.n : ℚ) / 2 - 12 * C.τ - 2) (by linarith) hua₁)
          (range_of hule₁ (by rw [hK]; linarith))
          (nat_le_of_coef (c := (C.n : ℚ) / 2 - 12 * C.τ - 2) (by push_cast; linarith) hua₁) hs3
        obtain ⟨P₁, s', S₁, b₁, vs', ts', hb₁, hls'⟩ := corr_q cs
        push_cast at hls'
        have hbig' : thr C K (4 * C.τ) bX * b₁.length < s'.length := by
          rw [hb₁]
          have h1 := cast_mul_le (show thr C K (4 * C.τ) bX ≤ (C.n : ℚ) - 5 * C.τ - 2 by
            have := thi bX; linarith) bs.length
          linarith
        have hbig'' : BigS C (thr C K (4 * C.τ) bX) s' :=
          ⟨b₁, ts'.root, compl_fracPower ts'.compl, hbig'⟩
        have hpos := hs.2.2.2 P₁ s' S₁ ts'.hA ts'.max hbig''
        have hl1 := (big_root hC (thr_tau hκ hm bX) hbig'' ts'.root (compl_fracPower ts'.compl)).1
        have hW₂ : W₂ = X' := same_occ hC ts' tw hpos hl1
        subst W₂
        have hX'0 : SRun C K (4 * C.τ) false X' X' 0 := SRun.stop hX'f
        rcases normRel hC hS (by linarith) rel₂ with ⟨q₁, hq₁, ht₁⟩ | ⟨q₁, hq₁, ht₁⟩
        · exact (IH (kY' + 0) (by omega) false false Y'' X' EY X' kY' 0 q₁ le_rfl hrY' hX'0 ht₁
            hq₁).symm
        · exact IH (0 + kY') (by omega) false false X' Y'' X' EY 0 kY' q₁ le_rfl hX'0 hrY' ht₁ hq₁
      have hY'' : Y'' ∈ SCan C (K + eps C) := horY.resolve_right hnextY
      obtain ⟨hEY, hk0'⟩ := SRun.stopped (scan_mono (tlo false) hY'') hrY'
      subst EY
      subst hk0'
      have hw'le : (w'.length : ℚ) ≤ (K + 4 * C.τ) * b'.length :=
        le_trans (seam_other hsY tw'.hA tw'.max hsw tw'.root (compl_fracPower tw'.compl))
          (cast_mul_le (thi bY) _)
      have hw'K : K * b'.length < w'.length :=
        lt_of_coef (by have := tlo bX; rw [heps] at this; linarith) hw'b
      have houtS : s.length + C.τ * bs.length ≤ C.n * bs.length := by
        have h1 : (s.length : ℚ) ≤ ((C.n : ℚ) - (3 * C.τ + 1)) * bs.length := not_lt.mp hnextY
        have h2 : (0 : ℚ) ≤ C.τ * bs.length := by positivity
        have h3 : (0 : ℚ) ≤ bs.length := by positivity
        have : ((s.length + C.τ * bs.length : ℕ) : ℚ) ≤ ((C.n * bs.length : ℕ) : ℚ) := by
          push_cast; nlinarith
        exact_mod_cast this
      obtain ⟨W₃, cw₃, cs₃⟩ := step_squareOut hC hn1 GO tw' tsY hsw
        (nat_le_of_coef (c := K) (by rw [hK]; linarith) hw'K)
        (range_of hw'le (by rw [hK]; linarith)) hsK
        (nat_le_of_coef (c := K) (by push_cast; rw [hK]; linarith) hw'K) hs3 (Or.inl houtS)
      obtain ⟨P₃, w₃, S₃, b₃, v₃, tw₃, hb₃, hlw₃⟩ := corr_q cw₃
      obtain ⟨P₄, s₄, S₄, b₄, v₄, ts₄, hb₄, hls₄⟩ := corr_q cs₃
      push_cast at hlw₃ hls₄
      have hw₃ : ((C.n : ℚ) / 2 + 3 * C.τ + 1) * b₃.length < w₃.length := by
        rw [hb₃]
        have := cast_mul_le (show (C.n : ℚ) / 2 + 3 * C.τ + 1 ≤ K - 3 * C.τ - 1 by rw [hK]; linarith)
          b'.length
        linarith
      have hs₄ : K * b₄.length < s₄.length := by
        rw [hb₄]
        have := cast_mul_le (show K ≤ K + eps C - 2 * C.τ - 1 by rw [heps]; linarith) bs.length
        linarith
      refine ⟨W₃, bnd_turn hC hS hY'' tw₃ (nat_le_of_coef (c := (C.n : ℚ) / 2 + 3 * C.τ + 1)
        (by push_cast; linarith) hw₃) hKb,
        hpX'W.trans (pBase_step hC ts₄ (le_of_coef (by rw [hK]; linarith) hs₄.le)),
        pBase_step hC tw₃ (le_of_coef (by linarith) hw₃.le)⟩

theorem last_of_anchorF (hC : C.Axioms) (hS : C.S ≤ C.τ) (hτ1 : 1 ≤ C.τ) {K : ℚ}
    (hK : K = (C.n : ℚ) / 2 + 6 * C.τ + 2) (hN : 38 * (C.τ : ℚ) + 18 ≤ C.n) (hMid : IH10I C)
    (hlet : ∀ x : α, [x] ∈ C.Can)
    (hrem : ∀ (θ : ℚ) (E : List α) (x : α), (C.n : ℚ) / 2 ≤ θ → E ∈ SCan C θ →
      C.can (E ++ [x]) ∈ SCan C (θ + C.τ))
    (GO : Cut34.GapAnchorOut C K) (SQ : Square476 C) : Last612 C K := by
  intro b L' Qa Qb R' X' P w S a v Y'' Ps s Ss bs vs EY kY x _ hs ht hB _ hsY tsY horY hrY
  have ht1 : (1 : ℚ) ≤ C.τ := by exact_mod_cast hτ1
  have hS' : (C.S : ℚ) ≤ C.τ := by exact_mod_cast hS
  have hn1 : 1 ≤ C.n := by
    have : (1 : ℚ) ≤ C.n := by linarith
    exact_mod_cast this
  have hm : 2 * C.τ + 1 ≤ 4 * C.τ := by omega
  have hκ : (C.n : ℚ) / 2 + C.τ ≤ K := by rw [hK]; linarith
  have heps : eps C = 2 * (C.τ : ℚ) + 1 := rfl
  have tlo : ∀ b, K + eps C ≤ thr C K (4 * C.τ) b := thr_ge hm K
  have thi : ∀ b, thr C K (4 * C.τ) b ≤ K + 4 * C.τ := fun b => by
    have := thr_le hm K b; push_cast at this; exact this
  have hBase : 9 * (C.τ : ℚ) + 5 ≤ K + eps C := by rw [hK, heps]; linarith
  have hW : C.can (X' ++ [x]) ∈ SCan C (K + eps C + C.τ) :=
    hrem _ _ x (by rw [hK, heps]; linarith) hB
  have hWμ : C.can (X' ++ [x]) ∈ SCan C ((C.n : ℚ) - (8 * C.τ + 5)) :=
    scan_mono (by rw [hK, heps]; linarith) hW
  obtain ⟨-, hθ⟩ := SRun.seam_meas hC hκ hm hs ht
  obtain ⟨P', w', S', b', v', t', hb', hl⟩ := transport hC hn1 hMid ht (hlet x)
    (nat_le_of_coef (c := thr C K (4 * C.τ) b)
      (by push_cast; have := tlo b; rw [heps] at this; linarith) hθ)
  have hl' : ((w.length : ℕ) : ℚ) ≤ ((w'.length + (C.S + 1) * a.length : ℕ) : ℚ) := by
    exact_mod_cast hl
  push_cast at hl'
  have hSa := cast_mul_le hS' a.length
  have hw'K : (K + C.τ) * b'.length < w'.length := by
    rw [hb']
    have := cast_mul_le (tlo b) a.length
    rw [heps] at this
    linarith
  by_cases hsw : P' = Ps ∧ w' = s
  · have hl1 : (C.τ + 1) * b'.length ≤ w'.length :=
      nat_le_of_coef (c := K + C.τ) (by push_cast; rw [hK]; linarith) hw'K
    have hY : C.can (X' ++ [x]) = Y'' := same_occ hC t' tsY hsw hl1
    rw [← hY] at hrY
    exact ⟨_, hWμ, Relation.ReflTransGen.refl, pBase_of_path hBase (hrY.path hC hκ hm)⟩
  obtain ⟨-, hsθ⟩ := SRun.seam_meas hC hκ hm hsY tsY
  have hsK : (K + eps C) * bs.length < s.length := lt_of_coef (tlo b) hsθ
  have hw'le : (w'.length : ℚ) ≤ (K + 4 * C.τ) * b'.length :=
    le_trans (seam_other hsY t'.hA t'.max hsw t'.root (compl_fracPower t'.compl))
      (cast_mul_le (thi b) _)
  by_cases hnY : ((C.n : ℚ) - (3 * C.τ + 1)) * bs.length < s.length
  ·
    exfalso
    obtain ⟨W₃, cs₃, -⟩ := SQ _ _ _ _ _ _ _ _ _ _ _ _ _ t' tsY hsw
      (nat_le_of_coef (c := K + C.τ) (by rw [hK]; linarith) hw'K)
      (range_of hw'le (by rw [hK]; linarith))
      (nat_le_of_coef (c := K + C.τ) (by push_cast; rw [hK]; linarith) hw'K)
      (nat_le_of_coef (c := K + eps C) (by push_cast; rw [hK, heps]; linarith) hsK)
    obtain ⟨P₄, s₄, S₄, b₄, v₄, ts₄, hb₄, hls₄⟩ := corr_q cs₃
    push_cast at hls₄
    have h1 := hW.2 b₄ ts₄.root s₄ ⟨P₄, S₄, ts₄.hA.symm⟩ (compl_fracPower ts₄.compl)
    rw [hb₄] at h1
    have := cast_mul_le (show K + eps C + C.τ ≤ (C.n : ℚ) - 5 * C.τ - 2 by
      rw [hK, heps]; linarith) bs.length
    linarith

  have hY'' : Y'' ∈ SCan C (K + eps C) := horY.resolve_right hnY
  have houtS : s.length + C.τ * bs.length ≤ C.n * bs.length := by
    have h1 : (s.length : ℚ) ≤ ((C.n : ℚ) - (3 * C.τ + 1)) * bs.length := not_lt.mp hnY
    have h2 : (0 : ℚ) ≤ C.τ * bs.length := by positivity
    have h3 : (0 : ℚ) ≤ bs.length := by positivity
    have : ((s.length + C.τ * bs.length : ℕ) : ℚ) ≤ ((C.n * bs.length : ℕ) : ℚ) := by
      push_cast; nlinarith
    exact_mod_cast this
  obtain ⟨W₃, cw₃, cs₃⟩ := step_squareOut hC hn1 GO t' tsY hsw
    (nat_le_of_coef (c := K + C.τ) (by rw [hK]; linarith) hw'K)
    (range_of hw'le (by rw [hK]; linarith)) hsK
    (nat_le_of_coef (c := K + C.τ) (by push_cast; rw [hK]; linarith) hw'K)
    (nat_le_of_coef (c := K + eps C) (by push_cast; rw [hK, heps]; linarith) hsK) (Or.inl houtS)
  obtain ⟨P₄, s₄, S₄, b₄, v₄, ts₄, hb₄, hls₄⟩ := corr_q cs₃
  push_cast at hls₄
  obtain ⟨hEY, -⟩ := SRun.stopped (scan_mono (tlo false) hY'') hrY
  subst EY
  obtain ⟨P₃, w₃, S₃, b₃, v₃, tw₃, hb₃, hlw₃⟩ := corr_q cw₃
  push_cast at hlw₃
  have hb₃p : (0 : ℚ) < b₃.length := by exact_mod_cast root_pos hC tw₃.root
  have hw₃le : (w₃.length : ℚ) ≤ (K + eps C) * b₃.length :=
    hY''.2 b₃ tw₃.root w₃ ⟨P₃, S₃, tw₃.hA.symm⟩ (compl_fracPower tw₃.compl)
  have hw₃τ : (C.τ : ℚ) * b₃.length < w₃.length := by
    rw [hb₃]
    have := cast_mul_le (show (C.τ : ℚ) ≤ K + C.τ - (3 * C.τ + 1) by rw [hK]; linarith)
      b'.length
    linarith
  have hune : w₃ ≠ [] := by
    intro h0; rw [h0] at hw₃τ; simp only [List.length_nil, Nat.cast_zero] at hw₃τ; nlinarith
  have hq₃ : (w₃.length : ℚ) / b₃.length ≤ K + eps C := by rw [div_le_iff₀ hb₃p]; exact hw₃le
  obtain ⟨q', ht', hq'⟩ := inv_turnGR hC hS ⟨P₃, w₃, S₃, b₃, v₃, tw₃, hune, rfl⟩
    (by rw [le_div_iff₀ hb₃p]; linarith) (by rw [hK, heps] at hq₃; linarith)
  have hp1 : PBase C (C.can (X' ++ [x])) W₃ := pBase_step hC ts₄ (by
    rw [hb₄]
    have := cast_mul_le (show 9 * (C.τ : ℚ) + 5 ≤ K + eps C - (2 * C.τ + 1) by
      rw [hK, heps]; linarith) bs.length
    linarith)
  exact ⟨_, hWμ, Relation.ReflTransGen.refl, hp1.trans (Relation.ReflTransGen.single
    ⟨q', by rw [hK, heps] at hq₃; linarith, ht'⟩)⟩

open RankR Ind

variable {m n τ k : ℕ}

theorem square476_ctxR (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) :
    Square476 (ctxR T) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ tu tw hne hτu hr hu hw => square476 T hτ hn tu tw hne hτu hr hu hw

theorem open2_x69d_final (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)
    (hτ : 2 ≤ τ) (hn : 36 * τ + 14 ≤ n) : Sec6.X69d (ctx6 T tieW) := by
  intro A B D q q₁ hA hB hD _ _ ht hq
  have H := hyps T (by omega) hτ (by omega)
  have hn' : (36 * (τ : ℚ) + 14) ≤ n := by exact_mod_cast hn
  have t0 : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
  rw [kapE_eq] at hA hB
  have hD' : D ∈ S47.SCan (ctxR T) (kapEQ n τ) := by
    refine S47.scan_mono ?_ hD
    show (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 + τ ≤ kapEQ n τ
    unfold kapEQ; linarith
  obtain ⟨kX, hX⟩ := srun_prod T hτ (by omega) hA hD'
  obtain ⟨kY, hY⟩ := srun_prod T hτ (by omega) hB hD'
  exact desc_of_descG T tieW (main69F (C := ctxR T) H.1 H.2.2 (show 1 ≤ τ by omega)
    (kapEQ_eq n τ) hn' (Cut34.gapAnchorOut_ctxR T hτ (by omega) _)
    (square476_ctxR T hτ (by omega)) (kX + kY) true true _ _ _ _ kX kY q₁ le_rfl hX hY ht hq)

theorem open2_x612_final (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)
    (hτ : 2 ≤ τ) (hn : 38 * τ + 18 ≤ n) :
    ∀ A B X x, A ∈ (ctx6 T tieW).SCan (ctx6 T tieW).kap →
    B ∈ (ctx6 T tieW).SCan (ctx6 T tieW).lam → X ∈ (ctx6 T tieW).SCan (ctx6 T tieW).kap →
    (ctx6 T tieW).Path (fun q => ((ctx6 T tieW).n : ℚ) / 2 + 2 * (ctx6 T tieW).τ < q) Set.univ
      ((ctx6 T tieW).prod A B) X →
    ∃ W ∈ (ctx6 T tieW).SCan (ctx6 T tieW).mu,
      (ctx6 T tieW).PathBase W ((ctx6 T tieW).canPrev (X ++ [x])) ∧
      (ctx6 T tieW).PathBase W ((ctx6 T tieW).prod A ((ctx6 T tieW).canPrev (B ++ [x]))) := by
  have H := hyps T (by omega) hτ (by omega)
  have hn' : (38 * (τ : ℚ) + 18) ≤ n := by exact_mod_cast hn
  have hMid : IH10I (ctxR T) := (setData T (D0 T)).ih10I (k + 1) τ (by omega) (sub_cast k)
  exact open2_x612_last T tieW hτ (by omega) (last_of_anchorF H.1 H.2.2 (show 1 ≤ τ by omega)
    (kapEQ_eq n τ) hn' hMid (fun x => by rw [ctxR_Can]; exact letter_can T (by omega) x)
    (fun θ E x hθ hE => rem610_tower T tieW hτ (by omega) θ E x hθ hE)
    (Cut34.gapAnchorOut_ctxR T hτ (by omega) _) (square476_ctxR T hτ (by omega)))

end Seam69

end BurnsideOdd
