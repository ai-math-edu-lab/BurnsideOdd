import BurnsideOdd.Tau11.LayoutPrepared_count7m

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPREP

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E

section Layout

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

set_option maxHeartbeats 1600000 in
theorem prep_count7m (hτ : 11 ≤ τ) (hodd : n % 2 = 1) (hn : 36*τ+17 ≤ n) (hk : 1 ≤ k)
    (hT : T.toTower.RelSpecUpTo k)
    {A B A'' E B'' V a₀ a₁ G L R X L₀ M R₀ S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m}
    {kr mm s₀ s₃ pp qq : ℕ}
    (ps : PrepSlot T A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄)
    (noThree : ∀ j, j + 2 ≤ τ - 2 →
      mPos s₀ pp qq S₀ L₀.length ≤ q0 T (T.dec k) A'' E B'' L + kr % V.length + j * V.length →
      q0 T (T.dec k) A'' E B'' L + kr % V.length + (j+2) * V.length + (w0 a₀ a₁ mm).length ≤
        mPos s₀ pp qq S₀ (L₀.length + W₁.length + W₂.length + W₃.length + W₄.length) → False) :
    ∃ I0 I3 I6 st1 st2 st3 st4 st5 st6 : ℕ,
      τ - 1 ≤ I0 + ((inside (fun j => q0 T (T.dec k) A'' E B'' L + kr % V.length + j * V.length)
          (w0 a₀ a₁ mm).length (τ - 2)
          (clamp (q0 T (T.dec k) A'' E B'' L) (q0 T (T.dec k) A'' E B'' L + τ * V.length)
            (s₀ + S₀.length))
          (clamp (q0 T (T.dec k) A'' E B'' L) (q0 T (T.dec k) A'' E B'' L + τ * V.length)
            (mPos s₀ pp qq S₀ L₀.length))).card +
        (inside (fun j => q0 T (T.dec k) A'' E B'' L + kr % V.length + j * V.length)
          (w0 a₀ a₁ mm).length (τ - 2)
          (clamp (q0 T (T.dec k) A'' E B'' L) (q0 T (T.dec k) A'' E B'' L + τ * V.length)
            (mPos s₀ pp qq S₀ (L₀.length + W₁.length + W₂.length + W₃.length + W₄.length)))
          (clamp (q0 T (T.dec k) A'' E B'' L) (q0 T (T.dec k) A'' E B'' L + τ * V.length)
            (s₀ + S₀.length + (qq - pp)))).card) + I3 + I6 +
        (st1 + st2 + st3 + st4 + st5 + st6) ∧ I3 ≤ 2 ∧
      I0 ≤ 1 ∧ I6 ≤ 1 ∧ st1 ≤ 1 ∧ st2 ≤ 1 ∧ st3 ≤ 1 ∧ st4 ≤ 1 ∧ st5 ≤ 1 ∧ st6 ≤ 1 ∧
      (¬ q0 T (T.dec k) A'' E B'' L < s₀ → I0 = 0 ∧ st1 = 0) ∧
      (¬ s₃ < q0 T (T.dec k) A'' E B'' L + τ * V.length → I6 = 0 ∧ st6 = 0) ∧
      (s₀ + S₀.length ≤ q0 T (T.dec k) A'' E B'' L → st2 = 0) ∧
      (q0 T (T.dec k) A'' E B'' L + τ * V.length ≤ s₀ + S₀.length + (qq - pp) → st5 = 0) ∧
      (1 ≤ I0 → LeftEnd T (T.dec k) A'' E B'' V a₀ a₁ L kr mm) ∧
      (1 ≤ I6 → RightEnd T (T.dec k) A'' E B'' V L kr) ∧
      (LeftEnd T (T.dec k) A'' E B'' V a₀ a₁ L kr mm → RightEnd T (T.dec k) A'' E B'' V L kr →
        False) ∧
      s₀ + S₀.length + (qq - pp) ≤ s₃ ∧ pp ≤ qq := by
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
  have o2 := mPos_lo (s₀ := s₀) (pp := pp) (qq := qq) (S₀ := S₀) (x := L₀.length)
  have o3 := mPos_mono (s₀ := s₀) (pp := pp) (qq := qq) (S₀ := S₀)
    (show L₀.length ≤ L₀.length + W₁.length + W₂.length + W₃.length + W₄.length by omega)
  have o4 := mPos_hi (s₀ := s₀) (S₀ := S₀) hpq
    (x := L₀.length + W₁.length + W₂.length + W₃.length + W₄.length)
  rw [← hc] at o2 o4
  rw [← hb] at o4
  have zin : ∀ j, j ≤ τ - 2 → q0 T (T.dec k) A'' E B'' L ≤ q0 T (T.dec k) A'' E B'' L + kr % V.length + j * V.length ∧
      q0 T (T.dec k) A'' E B'' L + kr % V.length + j * V.length + (w0 a₀ a₁ mm).length ≤
        q0 T (T.dec k) A'' E B'' L + τ * V.length := by
    intro j hj
    have := Nat.mul_le_mul_right V.length hj
    omega
  have hzz : ∀ j, (fun j => q0 T (T.dec k) A'' E B'' L + kr % V.length + j * V.length) (j+1) =
      (fun j => q0 T (T.dec k) A'' E B'' L + kr % V.length + j * V.length) j + V.length := fun j => by
    simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  have nS0 : ∀ j, j ≤ τ - 2 → s₀ ≤ q0 T (T.dec k) A'' E B'' L + kr % V.length + j * V.length →
      q0 T (T.dec k) A'' E B'' L + kr % V.length + j * V.length + (w0 a₀ a₁ mm).length ≤ c → False := by
    intro j hj h1 h2
    apply noW S₀ side0
    rw [← wAt j hj, ← first]
    exact S71d.seg_sub _ h1 h2
  have nS1 : ∀ j, j ≤ τ - 2 → b ≤ q0 T (T.dec k) A'' E B'' L + kr % V.length + j * V.length →
      q0 T (T.dec k) A'' E B'' L + kr % V.length + j * V.length + (w0 a₀ a₁ mm).length ≤ s₃ → False := by
    intro j hj h1 h2
    apply noW S₁ side1
    rw [← wAt j hj, ← last]
    exact S71d.seg_sub _ h1 h2
  have fL : q0 T (T.dec k) A'' E B'' L < s₀ → ∀ i, i + 1 ≤ τ - 2 →
      q0 T (T.dec k) A'' E B'' L ≤ q0 T (T.dec k) A'' E B'' L + kr % V.length + i * V.length →
      q0 T (T.dec k) A'' E B'' L + kr % V.length + (i+1) * V.length + (w0 a₀ a₁ mm).length ≤ s₀ → False := by
    intro late i hi h1 h2
    obtain ⟨b', hb', hf⟩ := leftFrac late
    have e1 := zz i 1
    have h := fshort (q0 T (T.dec k) A'' E B'' L + kr % V.length + i * V.length)
      (q0 T (T.dec k) A'' E B'' L + kr % V.length + (i+1) * V.length + (w0 a₀ a₁ mm).length)
      h1 (by omega) (by omega)
      ⟨b', hb', S71.fracPower_infix hf (S71d.seg_sub _ h1 h2)⟩
    omega
  have fR : s₃ < q0 T (T.dec k) A'' E B'' L + τ * V.length → ∀ i, i + 1 ≤ τ - 2 →
      s₃ ≤ q0 T (T.dec k) A'' E B'' L + kr % V.length + i * V.length →
      q0 T (T.dec k) A'' E B'' L + kr % V.length + (i+1) * V.length + (w0 a₀ a₁ mm).length ≤
        q0 T (T.dec k) A'' E B'' L + τ * V.length → False := by
    intro inside' i hi h1 h2
    obtain ⟨b', hb', hf⟩ := rightFrac inside'.le
    have e1 := zz i 1
    have h := fshort (q0 T (T.dec k) A'' E B'' L + kr % V.length + i * V.length)
      (q0 T (T.dec k) A'' E B'' L + kr % V.length + (i+1) * V.length + (w0 a₀ a₁ mm).length)
      (by omega) (by omega) h2
      ⟨b', hb', S71.fracPower_infix hf (S71d.seg_sub _ h1 h2)⟩
    omega
  have key := count7m (z := fun j => q0 T (T.dec k) A'' E B'' L + kr % V.length + j * V.length)
    (qv := q0 T (T.dec k) A'' E B'' L) (s₁ := mPos s₀ pp qq S₀ L₀.length)
    (s₂ := mPos s₀ pp qq S₀ (L₀.length + W₁.length + W₂.length + W₃.length + W₄.length))
    (PL := LeftEnd T (T.dec k) A'' E B'' V a₀ a₁ L kr mm) (PR := RightEnd T (T.dec k) A'' E B'' V L kr)
    hτ hzz wpos wle zin o1 o2 o3 o4 o5 leftFl h2v nS0 noThree nS1 fL fR
    (fun late h => leftE late (by simpa using h))
    (fun ins h => rightE ins h) twoE rfl
  rw [hb, hc] at key
  obtain ⟨I0, I3, I6, t1, t2, t3, t4, t5, t6, k0, kI3, k1, k2, k3, k4, k5, k6, kernel, k8, kBase, kMid,
    k11, k12, kUpper, kTop, k15, kLarge, kWide⟩ := key
  refine ⟨I0, I3, I6, t1, t2, t3, t4, t5, t6, k0, kI3, k1, k2, k3, k4, k5, k6, kernel, k8, kBase, kMid,
    k11, k12, k15, kLarge, kWide, ?_, hpq⟩
  rw [hb, hc] at o5; exact o5

end Layout

end BurnsideOdd.CLPREP
