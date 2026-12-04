import BurnsideOdd.Sp12EF

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12E

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D

def cutsMid (a0 a1 a2 a3 a4 a5 a6 a7 a8 aBase aMid : ℕ) : ℕ → ℕ
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | 7 => a7 | 8 => a8
  | 9 => aBase | _ => aMid

theorem clamp_facts {q e x : ℕ} (hqe : q ≤ e) :
    q ≤ clamp q e x ∧ clamp q e x ≤ e ∧ (x ≤ q → clamp q e x = q) ∧ (e ≤ x → clamp q e x = e) ∧
    (q ≤ x → x ≤ e → clamp q e x = x) ∧ (q < clamp q e x → q < x) ∧
    (clamp q e x < e → x < e) ∧ (q < x → q < e → q < clamp q e x) ∧
    (x < e → q < e → clamp q e x < e) ∧ (clamp q e x ≤ x ∨ x ≤ q) ∧ (x ≤ clamp q e x ∨ e ≤ x) := by
  simp only [clamp]; omega

theorem clamp_q_lt {q e x : ℕ} (hx : x ≤ e) : q < clamp q e x ↔ q < x := by
  simp only [clamp]; omega

theorem clamp_lt_e {q e x : ℕ} (hx : q ≤ x) (hqe : q ≤ e) : clamp q e x < e ↔ x < e := by
  simp only [clamp]; omega

theorem clamp_eq_q {q e x : ℕ} (hqe : q ≤ e) (hx : x ≤ q) : clamp q e x = q := by
  simp only [clamp]; omega

theorem clamp_eq_e {q e x : ℕ} (hqe : q ≤ e) (hx : e ≤ x) : clamp q e x = e := by
  simp only [clamp]; omega

theorem clamp_le_self {q e x : ℕ} (hx : q ≤ x) : clamp q e x ≤ x := by
  simp only [clamp]; omega

theorem self_le_clamp {q e x : ℕ} (hx : x ≤ e) : x ≤ clamp q e x := by
  simp only [clamp]; omega

theorem clamp_lt {q e x y : ℕ} (h : clamp q e x < clamp q e y) : x < y := by
  simp only [clamp] at h; omega

section MPos

variable {m : ℕ} {s₀ pp qq : ℕ} {S₀ : Wd m}

theorem mPos_mono {x y : ℕ} (h : x ≤ y) : mPos s₀ pp qq S₀ x ≤ mPos s₀ pp qq S₀ y := by
  unfold mPos; omega

theorem mPos_lo {x : ℕ} : s₀ + S₀.length ≤ mPos s₀ pp qq S₀ x := by unfold mPos; omega

theorem mPos_hi (hpq : pp ≤ qq) {x : ℕ} : mPos s₀ pp qq S₀ x ≤ s₀ + S₀.length + (qq - pp) := by
  unfold mPos; omega

theorem mPos_lt {x y : ℕ} (h : mPos s₀ pp qq S₀ x < mPos s₀ pp qq S₀ y) : x < y := by
  unfold mPos at h; omega

theorem mPos_slot (hpq : pp ≤ qq) {xa xb z l : ℕ} (hab : xa ≤ xb) (hl : 0 < l)
    (h1 : mPos s₀ pp qq S₀ xa ≤ z) (h2 : z + l ≤ mPos s₀ pp qq S₀ xb) :
    xa ≤ pp + (z - (s₀ + S₀.length)) ∧ pp + (z - (s₀ + S₀.length)) + l ≤ xb := by
  unfold mPos at h1 h2; omega

theorem mPos_cut1 (L₀ : Wd m) :
    s₀ + (S₀.length + (WinLow.cut1 L₀ pp qq - pp)) = mPos s₀ pp qq S₀ L₀.length := by
  simp only [mPos, WinLow.cut1, Nat.add_assoc]

theorem cut2_pure (pp qq x0 a b c d : ℕ) :
    max (max pp (min x0 qq)) (min (x0 + (a + b + c + d)) qq) = max pp (min (x0 + a + b + c + d) qq) := by
  omega

theorem mPos_cut2 (L₀ M W₁ W₂ W₃ W₄ : Wd m) (hMl : M.length = W₁.length + W₂.length + W₃.length + W₄.length) :
    s₀ + S₀.length + (WinLow.cut2 L₀ M pp qq - pp) =
      mPos s₀ pp qq S₀ (L₀.length + W₁.length + W₂.length + W₃.length + W₄.length) := by
  unfold mPos WinLow.cut2 WinLow.cut1
  rw [hMl, cut2_pure]

end MPos

section Layout

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

set_option maxHeartbeats 800000 in
theorem prep_count (hτ : 12 ≤ τ) (hodd : n % 2 = 1) (hn : 36*τ+17 ≤ n) (hk : 1 ≤ k)
    (hT : T.toTower.RelSpecUpTo k)
    {A B A'' E B'' V a₀ a₁ G L R X L₀ M R₀ S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m}
    {kr mm s₀ s₃ pp qq : ℕ}
    (ps : PrepSlot T A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄) :
    ∃ I0 I4 I6 IBase n0 n1 n2 n3 n4 n5 n6 n7 n8 nBase : ℕ,
      τ ≤ I0 + armL T (T.dec k) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ + I4 + I6 +
        armR T (T.dec k) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ + IBase +
        (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + nBase) ∧
      I0 ≤ n0 ∧ I4 ≤ n4 ∧ I6 ≤ n6 ∧ IBase ≤ nBase ∧
      n0 ≤ 1 ∧ n1 ≤ 1 ∧ n2 ≤ 1 ∧ n3 ≤ 1 ∧ n4 ≤ 1 ∧ n5 ≤ 1 ∧ n6 ≤ 1 ∧ n7 ≤ 1 ∧ n8 ≤ 1 ∧ nBase ≤ 1 ∧
      (n0 = 1 ↔ q0 T (T.dec k) A'' E B'' L < s₀) ∧
      (nBase = 1 ↔ s₃ < q0 T (T.dec k) A'' E B'' L + τ * V.length) ∧
      (¬ AnchL T (T.dec k) A'' E B'' L s₀ S₀ → n0 = 0 ∧ n1 = 0) ∧
      (¬ AnchR T (T.dec k) A'' E B'' V L s₀ pp qq S₀ → n8 = 0 ∧ nBase = 0) ∧
      n3 ≤ W₁.length ∧ n4 ≤ W₂.length ∧ n5 ≤ W₃.length ∧ n6 ≤ W₄.length ∧
      (ArmsVis T (T.dec k) A'' E B'' V L L₀ M s₀ pp qq S₀ ↔ n2 = 1 ∧ n7 = 1) ∧
      (MidFull T (T.dec k) A'' E B'' V L L₀ M W₁ W₂ W₃ W₄ s₀ pp qq S₀ ↔
        n3 = 1 ∧ n5 = 1 ∧ (n4 = 1 ∨ n6 = 1)) ∧
      (n2 = 0 → armL T (T.dec k) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ = 0) ∧
      (n7 = 0 → armR T (T.dec k) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ = 0) ∧
      (1 ≤ I0 → LeftEnd T (T.dec k) A'' E B'' V a₀ a₁ L kr mm) ∧
      (1 ≤ IBase → RightEnd T (T.dec k) A'' E B'' V L kr) ∧
      (LeftEnd T (T.dec k) A'' E B'' V a₀ a₁ L kr mm → RightEnd T (T.dec k) A'' E B'' V L kr →
        False) := by
  obtain ⟨⟨⟨pre, prod, npref, win, sx⟩, edL, edR, sxE⟩, ht, hp, -, sl⟩ := ps
  obtain ⟨fw,stE,rightS,leftFl,rightBound,rightFrac,leftFrac,-⟩ := win
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨eX, -, -, -⟩ := fw.2.2.2.2.2.1
  obtain ⟨inst,nr,data,word,-,-,can,noLong⟩ := id fw
  obtain ⟨hM, sW1, sW3, ⟨b2, hb2, fW2⟩, ⟨b4, hb4, fW4⟩⟩ := sl
  have hVl : 0 < V.length := nr.1.length_pos
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have eqY : V.rotate kr = w0 a₀ a₁ mm ++ G := data.2.2.2.1
  have hap : 0 < (a₀ ++ a₁).length := (hC.root_primitive _ data.1).length_pos
  have wle : (w0 a₀ a₁ mm).length ≤ V.length := by
    have h := congrArg List.length eqY
    rw [yl, List.length_append] at h
    omega
  have hτmm : τ * (a₀ ++ a₁).length ≤ mm * (a₀ ++ a₁).length :=
    Nat.mul_le_mul_right _ data.2.2.1
  have wlen := w0_length a₀ a₁ mm
  have wpos : 0 < (w0 a₀ a₁ mm).length := by
    have := Nat.mul_le_mul_right (a₀ ++ a₁).length (show 1 ≤ τ by omega); omega
  have pin : GapMid.pw (a₀ ++ a₁) τ <:+: w0 a₀ a₁ mm := pw_infix_of_le (a₀ ++ a₁) data.2.2.1 a₀
  obtain ⟨hs03,hs3C,hpq,hqZ,stretch,side0,side1,-,-⟩ := stE.1
  have parts : S71d.seg (Cw T (T.dec k) A'' E B'') s₀ s₃ =
      S₀ ++ (S71d.seg X pp qq ++ S₁) := by
    simpa only [List.append_assoc] using stretch
  obtain ⟨first,rest⟩ := GapMid.seg_split _ S₀ _ hs03 hs3C parts
  have oldLen := GapMid.length_seg X hpq hqZ
  have stretchLen := GapMid.length_seg _ hs03 hs3C
  rw [parts, List.length_append, List.length_append, oldLen] at stretchLen
  obtain ⟨c, hc⟩ : ∃ c, c = s₀ + S₀.length := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = c + (qq - pp) := ⟨_, rfl⟩
  rw [← hc] at first rest
  have cs : c ≤ s₃ := by omega
  have o1 : s₀ ≤ c := by omega
  have o5 : b ≤ s₃ := by omega
  obtain ⟨old,last⟩ := GapMid.seg_split _ (S71d.seg X pp qq) S₁ cs hs3C rest
  rw [oldLen, ← hb] at old last
  have bC : b ≤ (Cw T (T.dec k) A'' E B'').length := by omega
  have cb : c ≤ b := by omega
  have eqEnd : pp + (b - c) = qq := by omega
  have align : ∀ i l, c ≤ i → i + l ≤ b →
      S71d.seg (Cw T (T.dec k) A'' E B'') i (i + l) =
        S71d.seg X (pp + (i - c)) (pp + (i - c) + l) := fun i l lo hi =>
    L718.seg_aligned bC cb (by rw [eqEnd]; exact hqZ) (by rw [eqEnd]; exact old) lo hi
  have hXl : X.length = L₀.length + W₁.length + W₂.length + W₃.length + W₄.length + R₀.length := by
    rw [eX, hM]; simp only [List.length_append]; omega
  have sg1 : S71d.seg X L₀.length (L₀.length + W₁.length) = W₁ :=
    GapMid.seg_eq (show X = L₀ ++ W₁ ++ (W₂ ++ W₃ ++ W₄ ++ R₀) by
      rw [eX, hM]; simp only [List.append_assoc])
  have sg2 : S71d.seg X (L₀.length + W₁.length) (L₀.length + W₁.length + W₂.length) = W₂ := by
    have := GapMid.seg_eq (show X = (L₀ ++ W₁) ++ W₂ ++ (W₃ ++ W₄ ++ R₀) by
      rw [eX, hM]; simp only [List.append_assoc])
    simpa only [List.length_append] using this
  have sg3 : S71d.seg X (L₀.length + W₁.length + W₂.length)
      (L₀.length + W₁.length + W₂.length + W₃.length) = W₃ := by
    have := GapMid.seg_eq (show X = (L₀ ++ W₁ ++ W₂) ++ W₃ ++ (W₄ ++ R₀) by
      rw [eX, hM]; simp only [List.append_assoc])
    simpa only [List.length_append] using this
  have sg4 : S71d.seg X (L₀.length + W₁.length + W₂.length + W₃.length)
      (L₀.length + W₁.length + W₂.length + W₃.length + W₄.length) = W₄ := by
    have := GapMid.seg_eq (show X = (L₀ ++ W₁ ++ W₂ ++ W₃) ++ W₄ ++ R₀ by
      rw [eX, hM]; simp only [List.append_assoc])
    simpa only [List.length_append] using this
  have hMl : M.length = W₁.length + W₂.length + W₃.length + W₄.length := by
    rw [hM]; simp only [List.length_append]
  have e1 := mPos_cut1 (s₀ := s₀) (pp := pp) (qq := qq) (S₀ := S₀) L₀
  have e2 := mPos_cut2 (s₀ := s₀) (pp := pp) (qq := qq) (S₀ := S₀) L₀ M W₁ W₂ W₃ W₄ hMl
  have slotIn : ∀ xa xb (W : Wd m), S71d.seg X xa xb = W → xa ≤ xb → ∀ i l, 0 < l →
      mPos s₀ pp qq S₀ xa ≤ i → i + l ≤ mPos s₀ pp qq S₀ xb →
      S71d.seg (Cw T (T.dec k) A'' E B'') i (i + l) <:+: W := by
    intro xa xb W hW hab i l hl h1 h2
    obtain ⟨p1, p2⟩ := mPos_slot hpq hab hl h1 h2
    have l1 := mPos_lo (s₀ := s₀) (pp := pp) (qq := qq) (S₀ := S₀) (x := xa)
    have l2 := mPos_hi (s₀ := s₀) (S₀ := S₀) hpq (x := xb)
    rw [← hc] at p1 p2 l1 l2
    rw [align i l (by omega) (by omega), ← hW]
    exact S71d.seg_sub X p1 p2
  have decomp := P719.decomp (Cw T (T.dec k) A'' E B'') A'' B''
  change P719.dM (Cw T (T.dec k) A'' E B'') A'' B'' = _ at word
  rw [word] at decomp
  have whole : Cw T (T.dec k) A'' E B'' = (P719.lcp (Cw T (T.dec k) A'' E B'') A'' ++ L) ++
      GapMid.pw V τ ++ (R ++ P719.dQ (Cw T (T.dec k) A'' E B'') A'' B'') := by
    simpa only [List.append_assoc] using decomp
  have winSpell : S71d.seg (Cw T (T.dec k) A'' E B'') (q0 T (T.dec k) A'' E B'' L)
      (q0 T (T.dec k) A'' E B'' L + τ * V.length) = GapMid.pw V τ := by
    apply S71d.seg_eq whole <;> simp [q0, off, Cw, GapMid.length_pw]
  have hCq : q0 T (T.dec k) A'' E B'' L + τ * V.length ≤ (Cw T (T.dec k) A'' E B'').length := by
    have hl := congrArg List.length whole
    simp only [List.length_append, GapMid.length_pw] at hl
    have hq0 : q0 T (T.dec k) A'' E B'' L =
        (P719.lcp (Cw T (T.dec k) A'' E B'') A'').length + L.length := rfl
    omega
  have word' : P719.mid (rankData T (tieCR T) (T.dec k)) A'' E B'' =
      L ++ GapMid.pw V (τ-1+1) ++ R := by
    rw [Nat.sub_add_cancel (by omega)]; exact word
  obtain ⟨U,W₀,frame,offset⟩ := CoreWide.block_of_midWide T (T.dec k) kr hVl word'
  have op : U.length = q0 T (T.dec k) A'' E B'' L + kr % V.length := offset
  have rm := Nat.mod_lt kr hVl
  have wAt : ∀ j, j ≤ τ - 2 →
      S71d.seg (Cw T (T.dec k) A'' E B'') (q0 T (T.dec k) A'' E B'' L + kr % V.length + j * V.length)
        (q0 T (T.dec k) A'' E B'' L + kr % V.length + j * V.length + (w0 a₀ a₁ mm).length) =
          w0 a₀ a₁ mm := by
    intro j h
    obtain ⟨S, hS, hl⟩ := CoreWide.core_word frame eqY (K := 0) (by omega : j + 0 + 1 ≤ τ - 1)
    have e := GapMid.seg_eq hS
    rw [hl, yl, GapMid.pat_zero, op] at e
    exact e
  have zz : ∀ i j, (i + j) * V.length = i * V.length + j * V.length := fun i j => Nat.add_mul i j _
  have hsplit : (τ - 2) * V.length + 2 * V.length = τ * V.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have h2v : 2 * V.length ≤ τ * V.length := Nat.mul_le_mul_right _ (by omega)
  have noW : ∀ S' : Wd m, SideBit T S' → ¬ w0 a₀ a₁ mm <:+: S' := by
    intro S' hS' hsub
    rcases hS' with rfl | ⟨D', hD', hSD⟩
    · have := hsub.length_le; simp only [List.length_nil] at this; omega
    · exact side_noPow T hC hD' hSD data.1 (pin.trans hsub)
  have fshort : ∀ t t', q0 T (T.dec k) A'' E B'' L ≤ t → t ≤ t' →
      t' ≤ q0 T (T.dec k) A'' E B'' L + τ * V.length →
      (∃ b' ∈ (ctxR T).Root, FracPower b' (S71d.seg (Cw T (T.dec k) A'' E B'') t t')) →
      t' - t < V.length + τ * (a₀ ++ a₁).length := fun t t' h1 h2 h3 hf =>
    frac_short T hC nr data winSpell h1 h2 h3 hCq hf
  have leftE : q0 T (T.dec k) A'' E B'' L < s₀ →
      q0 T (T.dec k) A'' E B'' L + kr % V.length + (w0 a₀ a₁ mm).length ≤ s₀ →
      LeftEnd T (T.dec k) A'' E B'' V a₀ a₁ L kr mm := fun late h => by
    unfold Sp12D.LeftEnd; exact ⟨s₀, h, by omega, leftFrac late⟩
  have rightE : s₃ < q0 T (T.dec k) A'' E B'' L + τ * V.length →
      s₃ ≤ q0 T (T.dec k) A'' E B'' L + kr % V.length + (τ - 2) * V.length →
      RightEnd T (T.dec k) A'' E B'' V L kr := fun ins h => by
    unfold Sp12D.RightEnd; exact ⟨s₃, h, rightFrac ins.le⟩
  have twoE : LeftEnd T (T.dec k) A'' E B'' V a₀ a₁ L kr mm →
      RightEnd T (T.dec k) A'' E B'' V L kr → False := by
    intro hL hR
    unfold Sp12D.LeftEnd at hL
    unfold Sp12D.RightEnd at hR
    obtain ⟨x, hx1, hx2, hfl⟩ := hL
    obtain ⟨y, hy, hfr⟩ := hR
    exact twoEnd_contra T (by omega) hn nr data (N := τ) (by omega) winSpell hCq hx1 hx2 hfl hy hfr
  generalize hq : q0 T (T.dec k) A'' E B'' L = q at *
  generalize he : q + τ * V.length = e at *
  have qe : q ≤ e := by omega
  have m01 := mPos_mono (s₀ := s₀) (pp := pp) (qq := qq) (S₀ := S₀)
    (show L₀.length ≤ L₀.length + W₁.length by omega)
  have m12 := mPos_mono (s₀ := s₀) (pp := pp) (qq := qq) (S₀ := S₀)
    (show L₀.length + W₁.length ≤ L₀.length + W₁.length + W₂.length by omega)
  have m23 := mPos_mono (s₀ := s₀) (pp := pp) (qq := qq) (S₀ := S₀)
    (show L₀.length + W₁.length + W₂.length ≤ L₀.length + W₁.length + W₂.length + W₃.length by omega)
  have m34 := mPos_mono (s₀ := s₀) (pp := pp) (qq := qq) (S₀ := S₀)
    (show L₀.length + W₁.length + W₂.length + W₃.length ≤
      L₀.length + W₁.length + W₂.length + W₃.length + W₄.length by omega)
  have m0lo := mPos_lo (s₀ := s₀) (pp := pp) (qq := qq) (S₀ := S₀) (x := L₀.length)
  have m4hi := mPos_hi (s₀ := s₀) (S₀ := S₀) hpq
    (x := L₀.length + W₁.length + W₂.length + W₃.length + W₄.length)
  rw [← hc] at m0lo m4hi
  rw [← hb] at m4hi
  obtain ⟨t, htd⟩ : ∃ t : ℕ → ℕ, t = cutsMid q (clamp q e s₀) (clamp q e (s₀ + S₀.length))
      (clamp q e (mPos s₀ pp qq S₀ L₀.length))
      (clamp q e (mPos s₀ pp qq S₀ (L₀.length + W₁.length)))
      (clamp q e (mPos s₀ pp qq S₀ (L₀.length + W₁.length + W₂.length)))
      (clamp q e (mPos s₀ pp qq S₀ (L₀.length + W₁.length + W₂.length + W₃.length)))
      (clamp q e (mPos s₀ pp qq S₀ (L₀.length + W₁.length + W₂.length + W₃.length + W₄.length)))
      (clamp q e (s₀ + S₀.length + (qq - pp))) (clamp q e s₃) e := ⟨_, rfl⟩
  have t0e : t 0 = q := by rw [htd]; rfl
  have t1e : t 1 = clamp q e s₀ := by rw [htd]; rfl
  have t2e : t 2 = clamp q e c := by rw [htd, hc]; rfl
  have t3e : t 3 = clamp q e (mPos s₀ pp qq S₀ L₀.length) := by rw [htd]; rfl
  have t4e : t 4 = clamp q e (mPos s₀ pp qq S₀ (L₀.length + W₁.length)) := by rw [htd]; rfl
  have t5e : t 5 = clamp q e (mPos s₀ pp qq S₀ (L₀.length + W₁.length + W₂.length)) := by
    rw [htd]; rfl
  have t6e : t 6 = clamp q e (mPos s₀ pp qq S₀ (L₀.length + W₁.length + W₂.length + W₃.length)) := by
    rw [htd]; rfl
  have t7e : t 7 = clamp q e
      (mPos s₀ pp qq S₀ (L₀.length + W₁.length + W₂.length + W₃.length + W₄.length)) := by
    rw [htd]; rfl
  have t8e : t 8 = clamp q e b := by rw [htd, hb, hc]; rfl
  have tBasee : t 9 = clamp q e s₃ := by rw [htd]; rfl
  have tMide : t 10 = e := by rw [htd]; rfl
  have tmono : ∀ i, i < 10 → t i ≤ t (i+1) := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
      omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [t0e, t1e]; exact le_clamp qe
    · rw [t1e, t2e]; exact clamp_mono o1
    · rw [t2e, t3e]; exact clamp_mono m0lo
    · rw [t3e, t4e]; exact clamp_mono m01
    · rw [t4e, t5e]; exact clamp_mono m12
    · rw [t5e, t6e]; exact clamp_mono m23
    · rw [t6e, t7e]; exact clamp_mono m34
    · rw [t7e, t8e]; exact clamp_mono m4hi
    · rw [t8e, tBasee]; exact clamp_mono o5
    · rw [tBasee, tMide]; exact clamp_le
  have zin : ∀ j, j ≤ τ - 2 → q ≤ q + kr % V.length + j * V.length ∧
      q + kr % V.length + j * V.length + (w0 a₀ a₁ mm).length ≤ e := by
    intro j hj
    have := Nat.mul_le_mul_right V.length hj
    omega
  have hzz : ∀ j, (fun j => q + kr % V.length + j * V.length) (j+1) =
      (fun j => q + kr % V.length + j * V.length) j + V.length := fun j => by
    simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  have unc : ∀ j, j ≤ τ - 2 → ∀ x y l, 0 < l →
      q + kr % V.length + j * V.length + l ≤ e →
      clamp q e x ≤ q + kr % V.length + j * V.length →
      q + kr % V.length + j * V.length + l ≤ clamp q e y →
      x ≤ q + kr % V.length + j * V.length ∧ q + kr % V.length + j * V.length + l ≤ y :=
    fun j hj x y l hl he' h1 h2 => unclamp (zin j hj).1 he' hl h1 h2
  have nS : ∀ i, (i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 8) → ∀ j, j ≤ τ - 2 →
      t i ≤ q + kr % V.length + j * V.length →
      q + kr % V.length + j * V.length + (w0 a₀ a₁ mm).length ≤ t (i+1) → False := by
    intro i hi j hj h1 h2
    have zi := zin j hj
    rcases hi with rfl | rfl | rfl | rfl
    · rw [t1e] at h1; rw [t2e] at h2
      obtain ⟨u1, u2⟩ := unc j hj _ _ _ wpos zi.2 h1 h2
      apply noW S₀ side0
      rw [← wAt j hj, ← first]
      exact S71d.seg_sub _ u1 u2
    · rw [t3e] at h1; rw [t4e] at h2
      obtain ⟨u1, u2⟩ := unc j hj _ _ _ wpos zi.2 h1 h2
      apply noW W₁ sW1
      rw [← wAt j hj]
      exact slotIn _ _ W₁ sg1 (by omega) _ _ wpos u1 u2
    · rw [t5e] at h1; rw [t6e] at h2
      obtain ⟨u1, u2⟩ := unc j hj _ _ _ wpos zi.2 h1 h2
      apply noW W₃ sW3
      rw [← wAt j hj]
      exact slotIn _ _ W₃ sg3 (by omega) _ _ wpos u1 u2
    · rw [t8e] at h1; rw [tBasee] at h2
      obtain ⟨u1, u2⟩ := unc j hj _ _ _ wpos zi.2 h1 h2
      apply noW S₁ side1
      rw [← wAt j hj, ← last]
      exact S71d.seg_sub _ u1 u2
  have twoIn : ∀ j, j + 1 ≤ τ - 2 →
      (∃ b' ∈ (ctxR T).Root, FracPower b' (S71d.seg (Cw T (T.dec k) A'' E B'')
        (q + kr % V.length + j * V.length)
        (q + kr % V.length + j * V.length + (V.length + (w0 a₀ a₁ mm).length)))) → False := by
    intro j hj hf
    have zi := zin j (by omega)
    have zi1 := zin (j+1) hj
    have e1' := zz j 1
    have h := fshort (q + kr % V.length + j * V.length)
      (q + kr % V.length + j * V.length + (V.length + (w0 a₀ a₁ mm).length))
      zi.1 (by omega) (by omega) hf
    omega
  have nP : ∀ i, (i = 0 ∨ i = 4 ∨ i = 6 ∨ i = 9) → ∀ j, j + 1 ≤ τ - 2 →
      t i ≤ q + kr % V.length + j * V.length →
      q + kr % V.length + (j+1) * V.length + (w0 a₀ a₁ mm).length ≤ t (i+1) → False := by
    intro i hi j hj h1 h2
    have zi := zin j (by omega)
    have zi1 := zin (j+1) hj
    have e1' := zz j 1
    have hl2 : q + kr % V.length + (j + 1) * V.length + (w0 a₀ a₁ mm).length =
        q + kr % V.length + j * V.length + (V.length + (w0 a₀ a₁ mm).length) := by omega
    rw [hl2] at h2 zi1
    rcases hi with rfl | rfl | rfl | rfl
    · rw [t1e] at h2
      have cl := clamp_facts (x := s₀) qe
      by_cases late : q < s₀
      · obtain ⟨b', hb', hf⟩ := leftFrac late
        refine twoIn j hj ⟨b', hb', S71.fracPower_infix hf (S71d.seg_sub _ zi.1 ?_)⟩
        omega
      · omega
    · rw [t4e] at h1; rw [t5e] at h2
      obtain ⟨u1, u2⟩ := unc j (by omega) _ _ _ (by omega) zi1.2 h1 h2
      exact twoIn j hj
        ⟨b2, hb2, S47.frac_sub fW2 (slotIn _ _ W₂ sg2 (by omega) _ _ (by omega) u1 u2)⟩
    · rw [t6e] at h1; rw [t7e] at h2
      obtain ⟨u1, u2⟩ := unc j (by omega) _ _ _ (by omega) zi1.2 h1 h2
      exact twoIn j hj
        ⟨b4, hb4, S47.frac_sub fW4 (slotIn _ _ W₄ sg4 (by omega) _ _ (by omega) u1 u2)⟩
    · rw [tBasee] at h1; rw [tMide] at h2
      have cl := clamp_facts (x := s₃) qe
      by_cases ins : s₃ < e
      · obtain ⟨b', hb', hf⟩ := rightFrac ins.le
        refine twoIn j hj ⟨b', hb', S71.fracPower_infix hf (S71d.seg_sub _ (by omega) ?_)⟩
        omega
      · omega
  obtain ⟨I0, I4, I6, IBase, n0, n1, n2, n3, n4, n5, n6, n7, n8, nBase, cnt, b0, b4', b6', bBase', d0, d4, d6, dBase, g0, g1,
      g2, g3, g4, g5, g6, g7, g8, gBase, c0, c1, c2, c3, c4, c5, c6, c7, c8, cBase, eI0, eIBase⟩ :=
    countMid (z := fun j => q + kr % V.length + j * V.length) (v := V.length)
      (ℓ := (w0 a₀ a₁ mm).length) (N := τ - 2) (q := q) (e := e) (t := t) hzz wpos wle tmono
      t0e tMide zin nS nP
  have hAL : armL T (T.dec k) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ =
      (inside (fun j => q + kr % V.length + j * V.length) (w0 a₀ a₁ mm).length (τ - 2)
        (t 2) (t 3)).card := by
    unfold armL coresIn
    rw [e1, t2e, t3e, hq, ← he, hc]
  have hAR : armR T (T.dec k) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ =
      (inside (fun j => q + kr % V.length + j * V.length) (w0 a₀ a₁ mm).length (τ - 2)
        (t 7) (t 8)).card := by
    unfold armR coresIn
    rw [e2, t7e, t8e, hq, ← he, hb, hc]
  rw [t0e, t1e] at g0
  rw [t1e, t2e] at g1
  rw [t2e, t3e] at g2
  rw [t3e, t4e] at g3
  rw [t4e, t5e] at g4
  rw [t5e, t6e] at g5
  rw [t6e, t7e] at g6
  rw [t7e, t8e] at g7
  rw [t8e, tBasee] at g8
  rw [tBasee, tMide] at gBase
  rw [t1e] at eI0
  rw [tBasee] at eIBase
  have hs0e : s₀ ≤ e := by clear * - leftFl he h2v; omega
  have hqe' : q < e := by
    have : 12 * V.length ≤ τ * V.length := Nat.mul_le_mul_right _ hτ
    clear * - he hVl this; omega
  have hqs3 : q ≤ s₃ := by clear * - rightBound he h2v hsplit; omega
  refine ⟨I0, I4, I6, IBase, n0, n1, n2, n3, n4, n5, n6, n7, n8, nBase, ?_, b0, b4', b6', bBase',
    c0, c1, c2, c3, c4, c5, c6, c7, c8, cBase, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [hAL, hAR]; clear * - cnt hτ; omega
  · exact g0.trans (clamp_q_lt hs0e)
  · exact gBase.trans (clamp_lt_e hqs3 qe)
  · intro hA
    unfold AnchL at hA
    rw [hq, ← hc] at hA
    have h1 : clamp q e s₀ = q := clamp_eq_q qe (by omega)
    have h2 : clamp q e c = q := clamp_eq_q qe (by omega)
    rw [h1] at g0 g1
    rw [h2] at g1
    refine ⟨?_, ?_⟩
    · by_contra h0; exact absurd (g0.mp (by omega)) (lt_irrefl _)
    · by_contra h0; exact absurd (g1.mp (by omega)) (lt_irrefl _)
  · intro hA
    unfold AnchR at hA
    rw [hq, he, ← hc, ← hb] at hA
    have h1 : clamp q e b = e := clamp_eq_e qe (by omega)
    have h2 : clamp q e s₃ = e := clamp_eq_e qe (by omega)
    rw [h1, h2] at g8
    rw [h2] at gBase
    refine ⟨?_, ?_⟩
    · by_contra h0; exact absurd (g8.mp (by omega)) (lt_irrefl _)
    · by_contra h0; exact absurd (gBase.mp (by omega)) (lt_irrefl _)
  · by_contra hh
    have := mPos_lt (clamp_lt (g3.mp (by omega)))
    clear * - this hh c3; omega
  · by_contra hh
    have := mPos_lt (clamp_lt (g4.mp (by omega)))
    clear * - this hh c4; omega
  · by_contra hh
    have := mPos_lt (clamp_lt (g5.mp (by omega)))
    clear * - this hh c5; omega
  · by_contra hh
    have := mPos_lt (clamp_lt (g6.mp (by omega)))
    clear * - this hh c6; omega
  · unfold ArmsVis cw
    rw [e1, e2, hq, he, ← hc, ← hb]
    exact ⟨fun h => ⟨g2.mpr h.1, g7.mpr h.2⟩, fun h => ⟨g2.mp h.1, g7.mp h.2⟩⟩
  · unfold MidFull cw
    rw [e1, e2, hq, he]
    exact ⟨fun h => ⟨g3.mpr h.1, g5.mpr h.2.1, h.2.2.elim (fun h' => Or.inl (g4.mpr h'))
        (fun h' => Or.inr (g6.mpr h'))⟩,
      fun h => ⟨g3.mp h.1, g5.mp h.2.1, h.2.2.elim (fun h' => Or.inl (g4.mp h'))
        (fun h' => Or.inr (g6.mp h'))⟩⟩
  · intro h0
    rw [hAL]
    apply inside_empty wpos
    rw [t2e, t3e]
    by_contra hh
    have := g2.mpr (lt_of_not_ge hh)
    omega
  · intro h0
    rw [hAR]
    apply inside_empty wpos
    rw [t7e, t8e]
    by_contra hh
    have := g7.mpr (lt_of_not_ge hh)
    omega
  · intro h
    have hl : q < s₀ := (g0.trans (clamp_q_lt hs0e)).mp (by omega)
    have := eI0 h
    simp only [Nat.zero_mul, Nat.add_zero] at this
    have := clamp_le_self (q := q) (e := e) (x := s₀) hl.le
    exact leftE hl (by omega)
  · intro h
    have hi : s₃ < e := (gBase.trans (clamp_lt_e hqs3 qe)).mp (by omega)
    have := eIBase h
    have := self_le_clamp (q := q) (e := e) (x := s₃) hi.le
    exact rightE hi (by omega)
  · exact twoE

end Layout

end BurnsideOdd.Sp12E
