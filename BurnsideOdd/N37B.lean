import BurnsideOdd.N37
import BurnsideOdd.N34

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace N37

open Classical S47 S47h S47i Seam69

variable {α : Type*} {C : RankCtx α}

set_option maxHeartbeats 1600000 in
theorem main69m (hC : C.Axioms) (hS : C.S ≤ C.τ) (hτ1 : 1 ≤ C.τ) {K : ℚ}
    (hK : K = (C.n : ℚ) / 2 + 6 * C.τ + 2) (hN : 36 * (C.τ : ℚ) + 14 ≤ C.n)
    (GO : Cut34.GapAnchorOut C K) (SQ : Square476 C) {m : ℕ} (hm : 2 * C.τ + 1 ≤ m)
    (hm4 : m ≤ 4 * C.τ) :
    ∀ N₀ : ℕ, ∀ (bX bY : Bool) (X Y EX EY : List α) (kX kY : ℕ) (q : ℚ), kX + kY ≤ N₀ →
      SRun C K m bX X EX kX → SRun C K m bY Y EY kY →
      TurnGR C X Y q → (C.n : ℚ) / 2 - C.τ < q → DescG C EX EY := by
  have ht1 : (1 : ℚ) ≤ C.τ := by exact_mod_cast hτ1
  have hn1 : 1 ≤ C.n := by
    have : (1 : ℚ) ≤ C.n := by linarith
    exact_mod_cast this
  have hm4q : (m : ℚ) ≤ 4 * C.τ := by exact_mod_cast hm4
  have hκ : (C.n : ℚ) / 2 + C.τ ≤ K := by rw [hK]; linarith
  have heps : eps C = 2 * (C.τ : ℚ) + 1 := rfl
  have tlo : ∀ b, K + eps C ≤ thr C K m b := thr_ge hm K
  have thi : ∀ b, thr C K m b ≤ K + m := fun b => by
    have := thr_le hm K b; push_cast at this; exact this
  have hBase : 9 * (C.τ : ℚ) + 5 ≤ K + eps C := by rw [hK, heps]; linarith
  have hend : ∀ {b : Bool} {Z E : List α} {k : ℕ}, SRun C K m b Z E k →
      E ∈ SCan C ((C.n : ℚ) - 7 * C.τ - 3) := fun h =>
    scan_mono (by push_cast; rw [hK]; linarith) (h.end_mem hm)
  have hpath : ∀ {b : Bool} {Z E : List α} {k : ℕ}, SRun C K m b Z E k → PBase C Z E :=
    fun h => pBase_of_path hBase (h.path hC hκ hm)
  have descB : ∀ {b₁ b₂ : Bool} {Z E₁ E₂ : List α} {k₁ k₂ : ℕ},
      SRun C K m b₁ Z E₁ k₁ → SRun C K m b₂ Z E₂ k₂ → DescG C E₁ E₂ := by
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
    have hule : (u.length : ℚ) ≤ thr C K m bX * a.length :=
      seam_other hs tu.hA tu.max heq tu.root (compl_fracPower tu.compl)
    have hule' : (u.length : ℚ) ≤ (K + m) * a.length :=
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
      have hbig : thr C K m bY * b'.length < w'.length := by
        rw [hb']
        have h1 := cast_mul_le (show thr C K m bY ≤ (C.n : ℚ) - 5 * C.τ - 2 by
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
    have hw'b : (thr C K m bX - 2 * C.τ - 1) * b'.length < w'.length := by
      rw [hb']; linarith
    have hu'Base : (9 * (C.τ : ℚ) + 5) * a'.length ≤ u'.length := le_of_coef (by linarith) hu'a.le
    have hpYW : PBase C Y W := pBase_step hC tw' (le_of_coef (by linarith [tlo bX]) hw'b.le)
    have hX' : X' ∈ SCan C (K + eps C) := hor.resolve_right hnext
    have hX'f : X' ∈ SCan C (thr C K m false) := scan_mono (tlo false) hX'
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
          nat_le_of_coef (c := thr C K m bX - 2 * C.τ - 1)
            (by push_cast; have := tlo bX; rw [heps] at this; linarith) hw'b
        have hW' : W = Y'' := same_occ hC tw' tsY hsw hl1
        subst hW'
        exact ⟨EY, hend hrY', hpX'W.trans (hpath hrY'), Relation.ReflTransGen.refl⟩
      by_cases hnextY : ((C.n : ℚ) - (3 * C.τ + 1)) * bs.length < s.length
      ·
        have hqle : (u.length : ℚ) / a.length ≤ K + m := by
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
        have hule₁ : (u₁.length : ℚ) ≤ (K + m) * a₁.length :=
          le_trans (seam_other hsY tu₁.hA tu₁.max hu₁ tu₁.root (compl_fracPower tu₁.compl))
            (cast_mul_le (thi bY) _)
        obtain ⟨W₂, cs, rel₂⟩ := SQ _ _ _ _ _ _ _ _ _ _ _ _ _ tu₁ tsY hu₁
          (nat_le_of_coef (c := (C.n : ℚ) / 2 - 12 * C.τ - 2) (by linarith) hua₁)
          (range_of hule₁ (by rw [hK]; linarith))
          (nat_le_of_coef (c := (C.n : ℚ) / 2 - 12 * C.τ - 2) (by push_cast; linarith) hua₁) hs3
        obtain ⟨P₁, s', S₁, b₁, vs', ts', hb₁, hls'⟩ := corr_q cs
        push_cast at hls'
        have hbig' : thr C K m bX * b₁.length < s'.length := by
          rw [hb₁]
          have h1 := cast_mul_le (show thr C K m bX ≤ (C.n : ℚ) - 5 * C.τ - 2 by
            have := thi bX; linarith) bs.length
          linarith
        have hbig'' : BigS C (thr C K m bX) s' :=
          ⟨b₁, ts'.root, compl_fracPower ts'.compl, hbig'⟩
        have hpos := hs.2.2.2 P₁ s' S₁ ts'.hA ts'.max hbig''
        have hl1 := (big_root hC (thr_tau hκ hm bX) hbig'' ts'.root (compl_fracPower ts'.compl)).1
        have hW₂ : W₂ = X' := same_occ hC ts' tw hpos hl1
        subst W₂
        have hX'0 : SRun C K m false X' X' 0 := SRun.stop hX'f
        rcases normRel hC hS (by linarith) rel₂ with ⟨q₁, hq₁, ht₁⟩ | ⟨q₁, hq₁, ht₁⟩
        · exact (IH (kY' + 0) (by omega) false false Y'' X' EY X' kY' 0 q₁ le_rfl hrY' hX'0 ht₁
            hq₁).symm
        · exact IH (0 + kY') (by omega) false false X' Y'' X' EY 0 kY' q₁ le_rfl hX'0 hrY' ht₁ hq₁
      have hY'' : Y'' ∈ SCan C (K + eps C) := horY.resolve_right hnextY
      obtain ⟨hEY, hk0'⟩ := SRun.stopped (scan_mono (tlo false) hY'') hrY'
      subst EY
      subst hk0'
      have hw'le : (w'.length : ℚ) ≤ (K + m) * b'.length :=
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

def GapDich612B (C : RankCtx α) (K : ℚ) : Prop :=
  ∀ (b : Bool) (Z X' P w S a v Ps s Ss bs vs Y'' : List α) (x : α),
    Bounded C K P → Bounded C K S →
    SeamAt C (thr C K (3 * C.τ + 1) b) Z P w S → TurnG C Z X' P w S a v →
    X' ∈ SCan C (K + eps C) →
    SeamAt C (thr C K (3 * C.τ + 1) b) (C.can (Z ++ [x])) Ps s Ss →
    TurnG C (C.can (Z ++ [x])) Y'' Ps s Ss bs vs → Y'' = C.can (X' ++ [x])

theorem gapDich612B_holds (hC : C.Axioms) (hS : C.S ≤ C.τ) (hn : 1 ≤ C.n) (hMid : IH10I C)
    (hlet : ∀ x : α, [x] ∈ C.Can) {K : ℚ} (hκ : (C.n : ℚ) / 2 + C.τ ≤ K) :
    GapDich612B C K := by
  intro b Z X' P w S a v Ps s Ss bs vs Y'' x bP bS hs ht _ hsY tsY
  have hτ1 : 1 ≤ C.τ := hC.tau_pos ht.root
  have hm : 2 * C.τ + 1 ≤ 3 * C.τ + 1 := by omega
  have tlo : K + eps C ≤ thr C K (3 * C.τ + 1) b := thr_ge hm K b
  have heps : eps C = 2 * (C.τ : ℚ) + 1 := rfl
  rw [heps] at tlo
  have hτq : (1 : ℚ) ≤ C.τ := by exact_mod_cast hτ1
  have hSq : (C.S : ℚ) ≤ C.τ := by exact_mod_cast hS
  have hS0 : (0 : ℚ) ≤ C.S := Nat.cast_nonneg _
  have hn0 : (0 : ℚ) ≤ C.n := Nat.cast_nonneg _
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨-, hθw⟩ := SRun.seam_meas hC hκ hm hs ht
  obtain ⟨hs1, hθs⟩ := SRun.seam_meas hC hκ hm hsY tsY
  have hwτ : (C.τ + C.S + 2) * a.length ≤ w.length := by
    refine nat_le_of_coef (c := thr C K (3 * C.τ + 1) b) ?_ hθw
    push_cast; linarith
  obtain ⟨P₀, x', w₂, z, S₀, T, F₃, D', b', v', t', -, hPP, hTz, hTS, sF, hD⟩ :=
    N34.transportP hC hn hMid ht (hlet x) hwτ
  have hfs := compl_fracPower tsY.compl
  have hfw' := compl_fracPower t'.compl
  have hbs0 : (0 : ℚ) ≤ bs.length := Nat.cast_nonneg _
  have hthr : (K + (2 * C.τ + 1)) * (bs.length : ℚ) ≤ thr C K (3 * C.τ + 1) b * bs.length :=
    cast_mul_le tlo _
  have hSbs : (C.S : ℚ) * bs.length ≤ C.τ * bs.length := cast_mul_le hSq _
  have hτbs : (0 : ℚ) ≤ C.τ * bs.length := by positivity
  have hKbs : (0 : ℚ) ≤ K * bs.length := mul_nonneg hK0 hbs0
  have key : Ps = P₀ ∧ s = x' ++ w₂ ++ z := by
    by_contra hne
    rcases lt_trichotomy Ps.length P₀.length with hlt | heq | hgt
    · obtain ⟨y, c, q, M, hsy, -, hP₀, -, hc1, -⟩ :=
        two_occ hC tsY.hA t'.hA hlt tsY.max t'.max tsY.root hfs t'.root hfw'
      have hyP : y <:+: P := ⟨Ps, M ++ x', by
        rw [hPP, hP₀]; simp only [List.append_assoc]⟩
      have b1 := bP bs tsY.root y hyP (frac_sub hfs ⟨[], c, by rw [hsy, List.nil_append]⟩)
      have hls : (s.length : ℚ) = y.length + c.length := by
        rw [hsy, List.length_append]; push_cast; ring
      have hc1' : ((c.length + 1 : ℕ) : ℚ) ≤ (((C.τ + 1) * bs.length : ℕ) : ℚ) := by
        exact_mod_cast hc1
      push_cast at hc1'
      nlinarith
    · apply hne
      have e : Ps ++ (s ++ Ss) = P₀ ++ ((x' ++ w₂ ++ z) ++ S₀) := by
        rw [← List.append_assoc, ← tsY.hA, t'.hA, List.append_assoc]
      obtain ⟨hLP, he⟩ := List.append_inj e heq
      refine ⟨hLP, ?_⟩
      rcases List.append_eq_append_iff.mp he with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
      · have := (tsY.max.2 [] a' Ps S₀ (by simp) h2 ⟨b', t'.root, by
          rw [List.nil_append, ← h1]; exact hfw'⟩).2
        subst this
        rw [h1, List.append_nil]
      · have := (t'.max.2 [] c' P₀ Ss (by simp) h2 ⟨bs, tsY.root, by
          rw [List.nil_append, ← h1]; exact hfs⟩).2
        subst this
        rw [h1, List.append_nil]
    · obtain ⟨y, c, q, M, -, hsc, -, hS₀, -, hc2⟩ :=
        two_occ hC t'.hA tsY.hA hgt t'.max tsY.max t'.root hfw' tsY.root hfs
      have hq : q <:+: T ++ (F₃ ++ D') := ⟨z ++ M, Ss, by
        simp only [List.append_assoc] at hTz hS₀ ⊢
        rw [hTz, hS₀]⟩
      have hfq : FracPower bs q := frac_sub hfs ⟨c, [], by rw [hsc, List.append_nil]⟩
      have bT := bS.infix hTS.isInfix
      have hqb : (q.length : ℚ) ≤ K * bs.length + C.S * bs.length := by
        rcases infix2_cases hq with h | h | ⟨q₁, q₂, hq12, h1, h2⟩
        · have := bT bs tsY.root q h hfq
          have : (0 : ℚ) ≤ C.S * bs.length := by positivity
          linarith
        · have h3 := N34.len_le_short_tail sF hD tsY.root h hfq
          have h4 : (q.length : ℚ) ≤ ((C.S * bs.length : ℕ) : ℚ) := by exact_mod_cast h3
          push_cast at h4
          linarith
        · have b1 := bT bs tsY.root q₁ h1.isInfix (frac_sub hfq ⟨[], q₂, by rw [hq12]; simp⟩)
          have h3 := N34.len_le_short_tail sF hD tsY.root h2.isInfix
            (frac_sub hfq ⟨q₁, [], by rw [hq12]; simp⟩)
          have h4 : (q₂.length : ℚ) ≤ ((C.S * bs.length : ℕ) : ℚ) := by exact_mod_cast h3
          push_cast at h4
          rw [hq12, List.length_append]; push_cast
          linarith
      have hls : (s.length : ℚ) = c.length + q.length := by
        rw [hsc, List.length_append]; push_cast; ring
      have hc2' : ((c.length + 1 : ℕ) : ℚ) ≤ (((C.τ + 1) * bs.length : ℕ) : ℚ) := by
        exact_mod_cast hc2
      push_cast at hc2'
      nlinarith
  exact same_occ hC tsY t' key hs1

theorem main612B (hC : C.Axioms) (hS : C.S ≤ C.τ) (hτ1 : 1 ≤ C.τ) {K : ℚ}
    (hK : K = (C.n : ℚ) / 2 + 6 * C.τ + 2) (hN : 36 * (C.τ : ℚ) + 16 ≤ C.n) (hMid : IH10I C)
    (hlet : ∀ x : α, [x] ∈ C.Can)
    (hrem : ∀ (θ : ℚ) (E : List α) (x : α), (C.n : ℚ) / 2 ≤ θ → E ∈ SCan C θ →
      C.can (E ++ [x]) ∈ SCan C (θ + C.τ))
    (G : GapDich612B C K) (x : α) (Xf : List α) {b : Bool} {L' Qa Qb s T EX : List α}
    (hR : RunB C K b L' Qa Qb s T EX) :
    Bounded C K L' → Bounded C K T → ∀ {EY : List α} {kY : ℕ},
      SRun C K (3 * C.τ + 1) b (C.can (L' ++ (Qa ++ Qb) ++ (s ++ T) ++ [x])) EY kY →
      Relation.ReflTransGen (fun A B => ∃ q, (C.n : ℚ) / 2 + 2 * C.τ < q ∧ TurnGR C A B q)
        EX Xf →
      ∃ W ∈ SCan C ((C.n : ℚ) - (8 * C.τ + 5)), PBase C W (C.can (Xf ++ [x])) ∧ PBase C W EY := by
  have ht1 : (1 : ℚ) ≤ C.τ := by exact_mod_cast hτ1
  have hS' : (C.S : ℚ) ≤ C.τ := by exact_mod_cast hS
  have hS0 : (0 : ℚ) ≤ C.S := Nat.cast_nonneg _
  have hn1 : 1 ≤ C.n := by
    have : (1 : ℚ) ≤ C.n := by linarith
    exact_mod_cast this
  have hm : 2 * C.τ + 1 ≤ 3 * C.τ + 1 := by omega
  have hκ : (C.n : ℚ) / 2 + C.τ ≤ K := by rw [hK]; linarith
  have heps : eps C = 2 * (C.τ : ℚ) + 1 := rfl
  have tlo : ∀ b, K + eps C ≤ thr C K (3 * C.τ + 1) b := thr_ge hm K
  have thi : ∀ b, thr C K (3 * C.τ + 1) b ≤ K + 3 * C.τ + 1 := fun b => by
    have := thr_le hm K b; push_cast at this; linarith
  have hBase : 9 * (C.τ : ℚ) + 5 ≤ K + eps C := by rw [hK, heps]; linarith
  have hpath : ∀ {b : Bool} {Z E : List α} {k : ℕ}, SRun C K (3 * C.τ + 1) b Z E k →
      PBase C Z E :=
    fun h => pBase_of_path hBase (h.path hC hκ hm)
  have htr : ∀ {Z : List α}, Relation.ReflTransGen
      (fun A B => ∃ q, (C.n : ℚ) / 2 + 2 * C.τ < q ∧ TurnGR C A B q) Z Xf →
      PBase C (C.can (Z ++ [x])) (C.can (Xf ++ [x])) := fun h =>
    transport_path hC hn1 hMid (hlet x) (by linarith) (by linarith) h
  have hstep : ∀ {b : Bool} {Z Z' P w S a v : List α},
      SeamAt C (thr C K (3 * C.τ + 1) b) Z P w S →
      TurnG C Z Z' P w S a v → ∃ P' w' S' b' v',
        TurnG C (C.can (Z ++ [x])) (C.can (Z' ++ [x])) P' w' S' b' v' ∧ b'.length = a.length ∧
        (thr C K (3 * C.τ + 1) b - C.τ - 1) * a.length < w'.length ∧
        (((C.n : ℚ) - (3 * C.τ + 1)) * a.length < w.length →
          ((C.n : ℚ) - 4 * C.τ - 2) * a.length < w'.length) := by
    intro b Z Z' P w S a v hs ht
    obtain ⟨-, hθ⟩ := SRun.seam_meas hC hκ hm hs ht
    obtain ⟨P', w', S', b', v', t', hb', hl⟩ := transport hC hn1 hMid ht (hlet x)
      (nat_le_of_coef (c := thr C K (3 * C.τ + 1) b)
        (by push_cast; have := tlo b; rw [heps] at this; linarith) hθ)
    have hl' : ((w.length : ℕ) : ℚ) ≤ ((w'.length + (C.S + 1) * a.length : ℕ) : ℚ) := by
      exact_mod_cast hl
    push_cast at hl'
    have hSa := cast_mul_le hS' a.length
    refine ⟨P', w', S', b', v', t', hb', by linarith, fun h => by linarith⟩
  induction hR with
  | @stop b L' Qa Qb s T hZ =>
    intro _ _ EY kY hrY hp
    refine ⟨C.can (L' ++ (Qa ++ Qb) ++ (s ++ T) ++ [x]), ?_, htr hp, hpath hrY⟩
    refine scan_mono ?_ (hrem _ _ x (by have := tlo b; rw [heps] at this; linarith) hZ)
    have := thi b
    linarith
  | @last b L' Qa Qb s T P w S a v x₁ y₁ hs ht _ _ hL _ _ _ hST hB =>
    intro bL bT EY kY hrY hp
    have bP : Bounded C K P := bL.infix ⟨[], x₁, by rw [hL]; simp⟩
    have bS : Bounded C K S := bT.infix hST.isInfix
    obtain ⟨P', w', S', b', v', t', hb', hw', hnext⟩ := hstep hs ht
    have hrem' : C.can (C.can (P ++ v ++ S) ++ [x]) ∈ SCan C ((C.n : ℚ) - (8 * C.τ + 5)) :=
      scan_mono (by rw [hK, heps]; linarith)
        (hrem _ _ x (by rw [hK, heps]; linarith) hB)
    cases hrY with
    | stop hY =>
      have hpBase : PBase C (C.can (L' ++ (Qa ++ Qb) ++ (s ++ T) ++ [x]))
          (C.can (C.can (P ++ v ++ S) ++ [x])) :=
        pBase_step hC t' (by
          rw [hb']
          have := cast_mul_le (show 9 * (C.τ : ℚ) + 5 ≤ thr C K (3 * C.τ + 1) b - C.τ - 1 by
            have := tlo b; rw [heps] at this; linarith) a.length
          linarith)
      refine ⟨_, scan_mono ?_ hY, hpBase.trans (htr hp), Relation.ReflTransGen.refl⟩
      have := thi b
      linarith
    | @step _ _ Y'' _ Ps s' Ss bs vs kY' hsY tsY horY hrY' =>
      have hY'' : Y'' = C.can (C.can (P ++ v ++ S) ++ [x]) :=
        G b _ _ P w S a v Ps s' Ss bs vs Y'' x bP bS hs ht hB hsY tsY
      subst hY''
      exact ⟨_, hrem', htr hp, hpath hrY'⟩
  | @next b L' Qa Qb s T P w S a v x₁ y₁ L'' Qa' Qb' s' T'' E hs ht _ _ _ _ _ _ _ hbnd hres _ _
      bL'' bT'' _ _ ih =>
    intro _ _ EY kY hrY hp
    obtain ⟨P', w', S', b', v', t', hb', -, hnext⟩ := hstep hs ht
    have hbig : thr C K (3 * C.τ + 1) b * b'.length < w'.length := by
      rw [hb']
      have := cast_mul_le (show thr C K (3 * C.τ + 1) b ≤ (C.n : ℚ) - 4 * C.τ - 2 by
        have := thi b; linarith) a.length
      linarith [hnext hbnd]
    obtain ⟨kY', -, hrW⟩ := srun_corr hC hκ hm hrY t' hbig
    rw [hres] at hrW
    exact ih bL'' bT'' hrW hp

end N37

namespace N37

open RankR Ind Classical S47 S47h S47i Seam69

variable {m n τ k : ℕ}

noncomputable def prodRB (T : TowerFull m n τ 0 (k : ℕ∞)) (A B : Wd m) : Wd m :=
  S47h.prod (ctxR T) (kapEQ n τ) (3 * τ + 1) A B

noncomputable def ctx6B (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool) :
    Sec6.Ctx m where
  n := n
  τ := τ
  RelPrev := relPrev T
  RelTop := relDef T
  CanPrev := T.Can k
  canPrev := T.can k
  canR := canRw T tieW
  SCan := S47.SCan (ctxR T)
  turn := turnR (ctxR T)
  prod := prodRB T
  stab := stabR T
  Free := S47.Free (ctxR T) τ
  lam := (n : ℚ) / 2 + 3 * (τ : ℚ) + 1
  mu := (n : ℚ) - (8 * (τ : ℚ) + 5)
  lamR := (n : ℚ) / 2 + 3 * (τ : ℚ) + 1
  pe := kapEQ n τ + (3 * (τ : ℚ) + 1)

section Fields

variable (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)

theorem kapE_eqB : (ctx6B T tieW).kapE = kapEQ n τ := by
  simp only [Sec6.Ctx.kapE, Sec6.Ctx.kap, Sec6.Ctx.eps, kapEQ]
  rfl

theorem seam_dataB (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) {A B : Wd m}
    (hA : A ∈ S47.SCan (ctxR T) (kapEQ n τ)) (hB : B ∈ S47.SCan (ctxR T) (kapEQ n τ)) :
    ∃ A₁ D C₁, (ctxR T).can (A ++ B) = A₁ ++ D ++ C₁ ∧ A₁ <+: A ∧ C₁ <:+ B ∧
      (ctxR T).Side D ∧ RunB (ctxR T) (kapEQ n τ) true A₁ [] D [] C₁ (prodRB T A B) ∧
      S47h.Run (ctxR T) (kapEQ n τ) (3 * τ + 1) true ((ctxR T).can (A ++ B)) (prodRB T A B) ∧
      prodRB T A B ∈ S47.SCan (ctxR T) (kapEQ n τ + (3 * (τ : ℚ) + 1)) := by
  have hn' : (34 * (τ : ℚ) + 14) ≤ n := by exact_mod_cast hn
  have t0 : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
  obtain ⟨A₁, D, C₁, h1, h2, h3, h4, h5, h6, h7⟩ := (setData T (D0 T)).lemma_4_70B_tower (k + 1)
    (by omega) (sub_cast k) hτ (by omega) (relSpec0 T) (κ := kapEQ n τ)
    (by unfold kapEQ; linarith) (by unfold kapEQ; push_cast; linarith) hA hB
  have e0 : (setData T (D0 T)).can (k + 1 - 1) = (ctxR T).can := by
    rw [ctxR_can, Nat.add_sub_cancel, setData_can_of_le T (D0 T) le_rfl]
  rw [e0] at h1 h6
  refine ⟨A₁, D, C₁, h1, h2, h3, h4, h5, h6, ?_⟩
  have e : kapEQ n τ + ((3 * τ + 1 : ℕ) : ℚ) = kapEQ n τ + (3 * (τ : ℚ) + 1) := by push_cast; ring
  rw [← e]
  exact h7

theorem srun_prodB (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) {A D : Wd m}
    (hA : A ∈ S47.SCan (ctxR T) (kapEQ n τ)) (hD : D ∈ S47.SCan (ctxR T) (kapEQ n τ)) :
    ∃ kr, SRun (ctxR T) (kapEQ n τ) (3 * τ + 1) true (T.can k (A ++ D)) (prodRB T A D) kr := by
  obtain ⟨A₁, D₃, C₁, h1, -, -, -, hR, -, -⟩ := seam_dataB T hτ hn hA hD
  obtain ⟨kr, hkr⟩ := RunB.toSRun (C := ctxR T) (show 2 * τ + 1 ≤ 3 * τ + 1 by omega) hR
  refine ⟨kr, ?_⟩
  have e : A₁ ++ ([] ++ D₃) ++ ([] ++ C₁) = T.can k (A ++ D) := by
    rw [List.nil_append, List.nil_append, ← h1, ctxR_can]
  rw [e] at hkr
  exact hkr

theorem f_lem470B (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) : ∀ A B,
    A ∈ (ctx6B T tieW).SCan (ctx6B T tieW).kapE → B ∈ (ctx6B T tieW).SCan (ctx6B T tieW).kapE →
    (ctx6B T tieW).prod A B ∈ (ctx6B T tieW).SCan (ctx6B T tieW).pe := by
  intro A B hA hB
  rw [kapE_eqB] at hA hB
  obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ := seam_dataB T hτ hn hA hB
  exact h

theorem f_prod_trivB (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) : ∀ A B,
    A ∈ (ctx6B T tieW).SCan (ctx6B T tieW).kapE → B ∈ (ctx6B T tieW).SCan (ctx6B T tieW).kapE →
    (ctx6B T tieW).canPrev (A ++ B) ∈ (ctx6B T tieW).SCan (ctx6B T tieW).kapE →
    (ctx6B T tieW).prod A B = (ctx6B T tieW).canPrev (A ++ B) := by
  intro A B _ _ hZ
  have hC := (hyps T (by omega) hτ (by omega)).1
  have hn' : (34 * (τ : ℚ) + 14) ≤ n := by exact_mod_cast hn
  have t0 : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
  rw [kapE_eqB] at hZ
  have hZ' : (ctxR T).can (A ++ B) ∈ S47.SCan (ctxR T) (kapEQ n τ + S47.eps (ctxR T)) := by
    rw [ctxR_can]
    exact S47.scan_mono (by show kapEQ n τ ≤ kapEQ n τ + (2 * (τ : ℚ) + 1); linarith) hZ
  have h := S47h.prod_triv hC (κ := kapEQ n τ) (m := 3 * τ + 1)
    (by show (n : ℚ) / 2 + τ ≤ kapEQ n τ; unfold kapEQ; linarith)
    (by show 2 * τ + 1 ≤ 3 * τ + 1; omega) hZ'
  rw [ctxR_can] at h
  exact h

theorem f_seam_firstB (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) : ∀ A B Y q,
    A ∈ (ctx6B T tieW).SCan (ctx6B T tieW).kapE → B ∈ (ctx6B T tieW).SCan (ctx6B T tieW).kapE →
    (ctx6B T tieW).turn ((ctx6B T tieW).canPrev (A ++ B)) Y q →
    (ctx6B T tieW).kapE + (ctx6B T tieW).eps < q → Y ∈ (ctx6B T tieW).SCan (ctx6B T tieW).kapE →
    (ctx6B T tieW).prod A B = Y := by
  intro A B Y q hA hB ht hq hY
  have H := hyps T (by omega) hτ (by omega)
  have hn' : (34 * (τ : ℚ) + 14) ≤ n := by exact_mod_cast hn
  have t0 : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
  rw [kapE_eqB] at hA hB hY hq
  obtain ⟨A₁, D, C₁, h1, h2, h3, h4, -⟩ := seam_data T hτ hn hA hB
  obtain ⟨P, u, S, a, v, t, -, rfl⟩ := ht
  have hal : (0 : ℚ) < a.length := by exact_mod_cast S47.root_pos H.1 t.root
  have hk : (kapEQ n τ + S47.eps (ctxR T)) * a.length < u.length := by
    have := (lt_div_iff₀ hal).mp hq
    exact this
  have t' : S47h.TurnG (ctxR T) ((ctxR T).can (A ++ B)) Y P u S a v := by
    have e : (ctxR T).can (A ++ B) = (ctx6B T tieW).canPrev (A ++ B) := by
      rw [ctxR_can]; rfl
    rw [e]; exact t
  exact S47h.seam_first H.1 H.2.2 (show 1 ≤ τ by omega) (κ := kapEQ n τ) (m := 3 * τ + 1)
    (by show (n : ℚ) / 2 + τ ≤ kapEQ n τ; unfold kapEQ; linarith)
    (by show 2 * τ + 1 ≤ 3 * τ + 1; omega) hA hB h1 h2 h3 h4 t' hk
    (S47.scan_mono (by push_cast; linarith) hY)

theorem f_prod_invB (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) : ∀ A B,
    A ∈ (ctx6B T tieW).SCan (ctx6B T tieW).kapE → B ∈ (ctx6B T tieW).SCan (ctx6B T tieW).kapE →
    (ctx6B T tieW).prod (FreeGroup.invRev B) (FreeGroup.invRev A) =
      FreeGroup.invRev ((ctx6B T tieW).prod A B) := by
  intro A B hA hB
  have hC := (hyps T (by omega) hτ (by omega)).1
  have hn' : (34 * (τ : ℚ) + 14) ≤ n := by exact_mod_cast hn
  have t0 : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
  have hw : ∀ X : Wd m, FreeGroup.invRev X = winv (ctxR T).inv X :=
    fun X => (TowerGlue.winv_linv X).symm
  rw [kapE_eqB] at hA hB
  have hκ : (n : ℚ) / 2 + τ ≤ kapEQ n τ := by unfold kapEQ; linarith
  obtain ⟨-, -, -, -, -, -, -, -, hrun', -⟩ := seam_dataB T hτ hn hA hB
  have hr := run_inv T hτ hn hrun'
  have e : winv (ctxR T).inv ((ctxR T).can (A ++ B)) =
      (ctxR T).can (FreeGroup.invRev B ++ FreeGroup.invRev A) := by
    rw [← hw, ← FreeGroup.invRev_append, ctxR_can, T.ih7 k le_rfl]
  rw [e] at hr
  show S47h.prod (ctxR T) (kapEQ n τ) (3 * τ + 1) _ _ = _
  rw [S47h.prod_eq hC (S47h.thr_tau (κ := kapEQ n τ) (m := 3 * τ + 1) hκ
    (by show 2 * τ + 1 ≤ 3 * τ + 1; omega)) hr, hw]
  rfl

theorem open2_x69dB (hτ : 2 ≤ τ) (hn : 36 * τ + 14 ≤ n) : Sec6.X69d (ctx6B T tieW) := by
  intro A B D q q₁ hA hB hD _ _ ht hq
  have H := hyps T (by omega) hτ (by omega)
  have hn' : (36 * (τ : ℚ) + 14) ≤ n := by exact_mod_cast hn
  have t0 : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
  rw [kapE_eqB] at hA hB
  have hD' : D ∈ S47.SCan (ctxR T) (kapEQ n τ) := by
    refine S47.scan_mono ?_ hD
    show (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 + τ ≤ kapEQ n τ
    unfold kapEQ; linarith
  obtain ⟨kX, hX⟩ := srun_prodB T hτ (by omega) hA hD'
  obtain ⟨kY, hY⟩ := srun_prodB T hτ (by omega) hB hD'
  exact desc_of_descG T tieW (main69m (C := ctxR T) H.1 H.2.2 (show 1 ≤ τ by omega)
    (kapEQ_eq n τ) hn' (Cut34.gapAnchorOut_ctxR T hτ (by omega) _)
    (square476_ctxR T hτ (by omega)) (show 2 * τ + 1 ≤ 3 * τ + 1 by omega)
    (show 3 * τ + 1 ≤ 4 * τ by omega) (kX + kY) true true _ _ _ _ kX kY q₁ le_rfl hX hY ht hq)

theorem open2_x612B (hτ : 2 ≤ τ) (hn : 36 * τ + 16 ≤ n) :
    ∀ A B X x, A ∈ (ctx6B T tieW).SCan (ctx6B T tieW).kap →
    B ∈ (ctx6B T tieW).SCan (ctx6B T tieW).lam → X ∈ (ctx6B T tieW).SCan (ctx6B T tieW).kap →
    (ctx6B T tieW).Path (fun q => ((ctx6B T tieW).n : ℚ) / 2 + 2 * (ctx6B T tieW).τ < q) Set.univ
      ((ctx6B T tieW).prod A B) X →
    ∃ W ∈ (ctx6B T tieW).SCan (ctx6B T tieW).mu,
      (ctx6B T tieW).PathBase W ((ctx6B T tieW).canPrev (X ++ [x])) ∧
      (ctx6B T tieW).PathBase W ((ctx6B T tieW).prod A ((ctx6B T tieW).canPrev (B ++ [x]))) := by
  intro A B X x hA hB hX hp
  clear hX
  have H := hyps T (by omega) hτ (by omega)
  have hC := H.1
  have hn' : (36 * (τ : ℚ) + 16) ≤ n := by exact_mod_cast hn
  have t0 : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
  have hA' : A ∈ S47.SCan (ctxR T) (kapEQ n τ) := by
    refine S47.scan_mono ?_ hA
    show (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 + τ ≤ kapEQ n τ
    unfold kapEQ; linarith
  have hB' : B ∈ S47.SCan (ctxR T) (kapEQ n τ) := by
    refine S47.scan_mono ?_ hB
    show (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 ≤ kapEQ n τ
    unfold kapEQ; linarith
  have hBz : T.can k (B ++ [x]) ∈ S47.SCan (ctxR T) (kapEQ n τ) := by
    have h := rem610_tower T tieW hτ (by omega) _ B x (by
      show (n : ℚ) / 2 ≤ (n : ℚ) / 2 + 3 * (τ : ℚ) + 1; linarith) hB
    rw [ctxR_can] at h
    refine S47.scan_mono ?_ h
    show (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 + τ ≤ kapEQ n τ
    unfold kapEQ; linarith
  obtain ⟨A₁, D₃, C₁, h1, h2, h3, h4, hRS, -, -⟩ := seam_dataB T hτ (by omega) hA' hB'
  obtain ⟨kY, hrY⟩ := srun_prodB T hτ (by omega) hA' hBz
  have eY : T.can k (A ++ T.can k (B ++ [x])) =
      (ctxR T).can (A₁ ++ ([] ++ D₃) ++ ([] ++ C₁) ++ [x]) := by
    rw [List.nil_append, List.nil_append, ← h1, ← ctxR_can]
    apply hC.can_eq_of_cls
    simp only [hC.cls_append, hC.can_cls]
    group
  rw [eY] at hrY
  have hp' : Relation.ReflTransGen (fun P Q => ∃ q, ((ctxR T).n : ℚ) / 2 + 2 * (ctxR T).τ < q ∧
      TurnGR (ctxR T) P Q q) (prodRB T A B) X := by
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst' ih =>
      obtain ⟨-, -, q, hq, ht⟩ := hst'
      exact Relation.ReflTransGen.tail ih ⟨q, hq, ht⟩
  have hMid : IH10I (ctxR T) := (setData T (D0 T)).ih10I (k + 1) τ (by omega) (sub_cast k)
  have hlet : ∀ x, [x] ∈ (ctxR T).Can := fun x => by rw [ctxR_Can]; exact letter_can T (by omega) x
  have G : GapDich612B (ctxR T) (kapEQ n τ) :=
    gapDich612B_holds H.1 H.2.2 (show 1 ≤ n by omega) hMid hlet (by
      rw [kapEQ_eq]
      show (n : ℚ) / 2 + τ ≤ (n : ℚ) / 2 + 6 * τ + 2
      linarith)
  obtain ⟨W, hW, hW1, hW2⟩ := main612B (C := ctxR T) hC H.2.2 (show 1 ≤ τ by omega)
    (kapEQ_eq n τ) hn' hMid hlet
    (fun θ E x hθ hE => rem610_tower T tieW hτ (by omega) θ E x hθ hE)
    G x X hRS (hA'.2.infix h2.isInfix) (hB'.2.infix h3.isInfix) hrY hp'
  rw [ctxR_can] at hW1
  exact ⟨W, hW, pathBase_of_pBase T tieW hW1, pathBase_of_pBase T tieW hW2⟩

theorem constsB (hn : 34 * τ + 16 ≤ n) : Sec6.Consts (ctx6B T tieW) := by
  have h : (34 * (τ : ℚ) + 16) ≤ n := by exact_mod_cast hn
  have t0 : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
  constructor <;>
    simp only [ctx6B, Sec6.Ctx.kapE, Sec6.Ctx.kap, Sec6.Ctx.eps, kapEQ] <;> linarith

end Fields

theorem hyp_tieCRB (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 5 ≤ τ) (hn : 36 * τ + 16 ≤ n)
    (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo k) : Sec6.Hyp (ctx6B T (tieCR T)) := by
  have hn36 : 36 * τ + 14 ≤ n := by omega
  exact
  { cst := constsB T (tieCR T) (by omega)
    canPrev_mem := f_canPrev_mem T (tieCR T)
    ih6 := f_ih6 T (tieCR T)
    ih8 := f_ih8 T (tieCR T)
    ih9 := f_ihBase T (tieCR T)
    ih12 := f_ih12 T (tieCR T) (by omega) (by omega)
    ih10 := f_ihMid T (tieCR T) (by omega) (by omega)
    sub_scan := open_sub_scan T (tieCR T) (by omega) (by omega)
    scan_sub := f_scan_sub T (tieCR T)
    scan_mono := f_scan_mono T (tieCR T)
    bounded := f_bounded T (tieCR T) (by omega) (by omega)
    nil_mem := f_nil_mem T (tieCR T) (by omega)
    letter_mem := f_letter_mem T (tieCR T) (by omega) (by omega)
    no_turn_nil := f_no_turn_nil T (tieCR T)
    scan_inv := f_scan_inv T (tieCR T) (by omega) (by omega)
    turn_inv := f_turn_inv T (tieCR T) (by omega) (by omega)
    prod_inv := f_prod_invB T (tieCR T) (by omega) (by omega)
    turn_equiv := f_turn_equiv T (tieCR T)
    inv_turn := f_inv_turn T (tieCR T) (by omega) (by omega)
    lem470 := f_lem470B T (tieCR T) (by omega) (by omega)
    prod_triv := f_prod_trivB T (tieCR T) (by omega) (by omega)
    seam_first := f_seam_firstB T (tieCR T) (by omega) (by omega)
    lem471 := f_lem471 T (tieCR T) (by omega) (by omega)
    cor472 := f_cor472 T (tieCR T) hτ (by omega)
    stab_finite := open2_stab_finite T (tieCR T) (by omega) (by omega) (by omega)
    cor474 := f_cor474 T (tieCR T)
    lemXp := open2_lemXp T (tieCR T) (by omega) (by omega)
    lem476 := f_lem476 T (tieCR T) (by omega) (by omega)
    lem519 := f_lem519 T (tieCR T) (by omega) (by omega)
    prop520 := f_prop520_tieCR_done T hτ hn36 hodd hT
      (rank1Sides_of_eq T (by omega) (by omega))
    canR_turns := f_canR_turns T (tieCR T) (by omega) (by omega)
    rel_cyc := f_rel_cyc T (tieCR T) (by omega)
    bk1 := open_bk1 T (tieCR T) (by omega) (by omega)
    x69d := open2_x69dB T (tieCR T) (by omega) hn36
    x612 := open2_x612B T (tieCR T) (by omega) hn }

end N37

end BurnsideOdd
