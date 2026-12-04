import BurnsideOdd.RightXC
import BurnsideOdd.CntMid
import BurnsideOdd.ZoneL
import BurnsideOdd.CertPos
import BurnsideOdd.P719Count
import BurnsideOdd.Cnt11
import BurnsideOdd.CntMidE

namespace BurnsideOdd.RightX

open RankCtx Ind S71 S71b S71c L510 GapMid L718 RunCls

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

private theorem oldWindowR (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 36 * τ + 18 ≤ n) {κ : ℚ} (hκ : κ + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ))
    {B L₀ Mm R₀ : Wd m} (hBc : B ∈ (RankR.rankData T (RankR.tieCR T) dec).Can) (hR₀B : R₀ <:+ B)
    (hZ : L₀ ++ Mm ++ R₀ ∈ S47.SCan (RankR.ctxR T) κ) {V a₀ a₁ X₁ : Wd m} {kr mm : ℕ}
    (hV : NonRoot T V) (hR : R78Data T V a₀ a₁ X₁ kr mm) {P u S : Wd m}
    (hTu : Turned T (RankR.tieCR T) (L₀ ++ Mm ++ R₀) P u S) {x : ℕ}
    (hd : (L₀ ++ Mm).length ≤ x) (hxP : x < P.length)
    (hxe : x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5).length ≤
      P.length + u.length)
    (hZx : L₀ ++ Mm ++ R₀ = (L₀ ++ Mm ++ R₀).take x ++
      GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5 ++
      (L₀ ++ Mm ++ R₀).drop (x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5).length))
    (hno : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ Mm ++ R₀) b v → x < b →
      b + v.length < x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5).length →
      False)
    (hleZ : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ Mm ++ R₀) b v → b ≤ x →
      x + (V.rotate kr).length < b + v.length →
      b + v.length < x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5).length →
      False) : False := by
  obtain ⟨hl, hmem⟩ := hTu
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HZ := GapMid.wordHyp_Z T hτ hκ hZ
  have hd' := hd
  have hZl0 : (L₀ ++ Mm ++ R₀).length = L₀.length + Mm.length + R₀.length := by
    simp only [List.length_append]
  generalize hZdef : L₀ ++ Mm ++ R₀ = Z at hl hmem HZ hZx hno hleZ hZl0
  obtain ⟨HB, hfix⟩ := N37.W.N37.S.GapMid.canon_data T dec hT hodd hτ hn hBc
  obtain ⟨B₀, hB₀⟩ := hR₀B
  have hBl0 := congrArg List.length hB₀
  simp only [List.length_append] at hBl0
  have D := Loc4.patD_rotV T hC hV hR
  have Di := Loc4.patD_inv T hC D
  have hGinv : winv (RankR.ctxR T).inv (GapMid.Pat (winv (RankR.ctxR T).inv
      (X₁ ++ (GapMid.pw (a₀ ++ a₁) mm ++ a₀))) (winv (RankR.ctxR T).inv
      (GapMid.pw (a₀ ++ a₁) mm ++ a₀)) 5) =
      GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5 := by
    rw [Loc4.winv_pat _ hC.inv_inv, ← D.eq]
  generalize hGdef : GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5 = G
    at hZx hno hGinv hxe hleZ
  have hGl : G.length = 5 * (V.rotate kr).length + (GapMid.pw (a₀ ++ a₁) mm ++ a₀).length := by
    rw [← hGdef, GapMid.length_pat]
  have hlZ := congrArg List.length hl.1
  simp only [List.length_append] at hlZ
  have hxZ : (Z.take x).length = x := by
    rw [List.length_take]; omega
  have hPZ : P <+: Z := ⟨u ++ S, by rw [hl.1]; simp only [List.append_assoc]⟩
  have hxP' : Z.take x <+: P :=
    List.prefix_of_prefix_length_le (List.take_prefix x _) hPZ (by rw [hxZ]; omega)
  obtain ⟨M, hM⟩ := hxP'
  have eZ : Z = Z.take x ++ M ++ u ++ S := by rw [hM]; exact hl.1
  have hG : Z.drop x = M ++ u ++ S := by
    have h2 : Z.take x ++ Z.drop x =
        Z.take x ++ (M ++ u ++ S) := by
      rw [List.take_append_drop]
      conv_lhs => rw [eZ]
      simp only [List.append_assoc]
    exact List.append_cancel_left h2
  have hreg0 : G ++ Z.drop (x + G.length) = M ++ u ++ S := by
    rw [← hG]
    conv_rhs => rw [hZx]
    rw [List.append_assoc, List.drop_left' hxZ]
  have hreg : winv (RankR.ctxR T).inv (GapMid.Pat (winv (RankR.ctxR T).inv
      (X₁ ++ (GapMid.pw (a₀ ++ a₁) mm ++ a₀))) (winv (RankR.ctxR T).inv
      (GapMid.pw (a₀ ++ a₁) mm ++ a₀)) 5) ++ Z.drop (x + G.length) = M ++ u ++ S := by
    rw [hGinv]; exact hreg0
  have hsuf : S.length ≤ (Z.drop (x + G.length)).length := by
    rw [List.length_drop]; omega
  have hZd : Z.drop x = R₀.drop (x - (L₀ ++ Mm).length) := by
    rw [← hZdef]
    obtain ⟨d, hdx⟩ : ∃ d, x = (L₀ ++ Mm).length + d := ⟨x - (L₀ ++ Mm).length, by omega⟩
    rw [hdx, List.drop_append, Nat.add_sub_cancel_left]
    simp
  have eB : B = (B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ M ++ u ++ S := by
    rw [← hB₀]
    conv_lhs => rw [← List.take_append_drop (x - (L₀ ++ Mm).length) R₀, ← hZd, hG]
    simp only [List.append_assoc]
  have hlZ' : (RankR.ctxR T).LongOcc (5 * τ + 3)
      (Z.take x ++ (M ++ u ++ S)) P u S := by
    rw [← hG, List.take_append_drop]; exact hl
  have hlt : (Z.take x).length < P.length := by rw [hxZ]; omega
  obtain ⟨P', hP', hPl⟩ := L510.longOcc_common_suffix
    (L' := B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) hC hlZ' hlt
  have hPM := congrArg List.length hM
  simp only [List.length_append, hxZ] at hPM
  rw [hxZ] at hPl
  have hP'eq : P' = (B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ M := by
    have h1 := hP'.prefix_eq
    have hlen : P'.length = ((B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ M).length := by
      rw [List.length_append]; omega
    rw [hlen, show (B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ (M ++ u ++ S) =
      ((B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ M) ++ (u ++ S) by simp only [List.append_assoc],
      List.take_left' rfl] at h1
    exact h1.symm
  rw [hP'eq, show (B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ (M ++ u ++ S) =
    (B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ M ++ u ++ S by simp only [List.append_assoc],
    ← eB] at hP'
  have HZ' : (RankR.ctxR T).WordHyp (5 * τ + 3) (Z.take x ++ M ++ u ++ S) := by
    rw [← eZ]; exact HZ
  have HB' : (RankR.ctxR T).WordHyp (5 * τ + 3)
      ((B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ M ++ u ++ S) := by
    rw [← eB]; exact HB
  have hlZ2 : (RankR.ctxR T).LongOcc (5 * τ + 3) (Z.take x ++ M ++ u ++ S)
      (Z.take x ++ M) u S := by
    rw [← eZ, hM]; exact hl
  have hlB2 : (RankR.ctxR T).LongOcc (5 * τ + 3)
      ((B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ M ++ u ++ S)
      ((B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ M) u S := by
    rw [← eB]; exact hP'
  have hYi : (winv (RankR.ctxR T).inv (X₁ ++ (GapMid.pw (a₀ ++ a₁) mm ++ a₀))).length =
      (V.rotate kr).length := by
    rw [winv_length, D.eq]; simp only [List.length_append]; omega
  have hno' : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (Z.take x ++ M ++ u ++ S) b v →
      (Z.take x).length < b → b + v.length < (Z.take x).length +
        (5 * (winv (RankR.ctxR T).inv (X₁ ++ (GapMid.pw (a₀ ++ a₁) mm ++ a₀))).length +
          (winv (RankR.ctxR T).inv (GapMid.pw (a₀ ++ a₁) mm ++ a₀)).length) → False := by
    intro b v hov hb hend
    rw [← eZ] at hov
    rw [hxZ] at hb hend
    rw [hYi, winv_length] at hend
    exact hno b v hov hb (by rw [hGl]; exact hend)
  have hleZ' : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (Z.take x ++ M ++ u ++ S) b v →
      b ≤ (Z.take x).length →
      (Z.take x).length + (winv (RankR.ctxR T).inv (X₁ ++ (GapMid.pw (a₀ ++ a₁) mm ++ a₀))).length <
        b + v.length →
      b + v.length < (Z.take x).length +
        (5 * (winv (RankR.ctxR T).inv (X₁ ++ (GapMid.pw (a₀ ++ a₁) mm ++ a₀))).length +
          (winv (RankR.ctxR T).inv (GapMid.pw (a₀ ++ a₁) mm ++ a₀)).length) → False := by
    intro b v hov h1 h2 h3
    rw [← eZ] at hov
    rw [hxZ] at h1 h2 h3
    rw [hYi] at h2 h3
    rw [winv_length] at h3
    exact hleZ b v hov h1 h2 (by rw [hGl]; exact h3)
  have key := FarPre.decTransfer5R_of_crossing T (rightCrossingAgreement T) hτ (by omega)
    Di HZ' HB' hlZ2 hlB2 hreg hsuf hno' hleZ'
  rw [← eZ, hM, ← eB, hfix] at key
  exact List.not_mem_nil (key.mp hmem)

set_option maxHeartbeats 1600000 in
private theorem right_six (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 36 * τ + 18 ≤ n) {d : ℕ} (hd : 7 * τ + 4 ≤ d)
    {A B A'' E B'' V a₀ a₁ X₁ : Wd m} {kr N : ℕ} {L₁ R₁ X L₀ Mm R₀ : Wd m}
    {s₀ s₁ s₂ s₃ pp qq : ℕ} {S₀ S₁ U W : Wd m} {K' : ℕ} (ht : Tight T V)
    (hFW : FreeWin T dec d A B A'' E B'' V a₀ a₁ X₁ kr τ N L₁ R₁ X L₀ Mm R₀)
    (hSt : WinLow.Stretch T (RankR.tieCR T) X L₀ Mm (Cw T dec A'' E B'') s₀ s₃ pp qq S₀ S₁)
    (hs₁ : s₁ = s₀ + (S₀.length + (WinLow.cut1 L₀ pp qq - pp)))
    (hs₂ : s₂ = s₁ + (WinLow.cut2 L₀ Mm pp qq - WinLow.cut1 L₀ pp qq))
    (hUW : Cw T dec A'' E B'' = U ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) (K' + 9) ++ W)
    (p0 : min (max s₀ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length) ≤ U.length)
    (pR : min (max s₂ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length) ≤
      U.length + (K' + 3) * (V.rotate kr).length)
    (p3 : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) (K' + 9)).length ≤
      min (max s₃ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length)) : False := by
  obtain ⟨hI, hV, hR, hw, hX, hanc, hcZ, hl⟩ := hFW
  have hXe := hanc.1
  subst hXe
  obtain ⟨hs03, hs3C, hpq, hqX, hseg, hS₀, hS₁, hleft, hright⟩ := hSt
  have hC := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hκ : ((n : ℚ) - d) + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ) := by
    have : ((7 * τ + 4 : ℕ) : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    linarith
  have D := Loc4.patD_rotV T hC hV hR
  have ha : a₀ ++ a₁ ∈ (RankR.ctxR T).Root := hR.1
  have hne : a₀ ++ a₁ ≠ [] := by
    intro h; exact hR.2.1 (List.append_eq_nil_iff.1 h).2
  have hnil := pw_nil_free (τ := τ) (a := a₀ ++ a₁) hne (by omega)
  have hside : ∀ S, SideBit T S → ¬ GapMid.pw (a₀ ++ a₁) τ <:+: S := by
    rintro S (rfl | ⟨D, hD, hSD⟩)
    · exact hnil
    · exact side_noPow T hC hD hSD ha
  have hinf : GapMid.pw (a₀ ++ a₁) τ <:+: w0 a₀ a₁ τ := pw_infix_of_le _ le_rfl a₀
  have hY : V.rotate kr = w0 a₀ a₁ τ ++ X₁ := hR.2.2.2.1
  have hYpos : 0 < (V.rotate kr).length := D.ypos
  have hwY : (w0 a₀ a₁ τ).length ≤ (V.rotate kr).length := by
    rw [hY]; exact (List.prefix_append _ _).length_le
  have hwτ : τ * (a₀ ++ a₁).length ≤ (w0 a₀ a₁ τ).length := by
    have := D.pow.length_le
    rwa [length_flatten_replicate, RankR.ctxR_τ] at this
  have hRB : R₀ <:+ B := hanc.2.2.1.trans hI.1.2.2.2.1
  have hc1 : pp ≤ WinLow.cut1 L₀ pp qq := by unfold WinLow.cut1; omega
  have hc2 : WinLow.cut1 L₀ pp qq ≤ WinLow.cut2 L₀ Mm pp qq := by unfold WinLow.cut2; omega
  have hc2m : min (L₀.length + Mm.length) qq ≤ WinLow.cut2 L₀ Mm pp qq := by
    unfold WinLow.cut2; omega
  have hs₂' : s₂ + pp = s₀ + S₀.length + WinLow.cut2 L₀ Mm pp qq := by
    rw [hs₂, hs₁]
    have e1 := Nat.add_sub_cancel' hc1
    have e2 := Nat.add_sub_cancel' hc2
    omega
  clear hs₁ hs₂
  generalize hCz : Cw T dec A'' E B'' = Cz at hseg hUW hl hs3C
  generalize hq₀ : q0 T dec A'' E B'' L₁ = q₀ at p0 pR p3 hl
  generalize hNV : N * V.length = NV at p0 pR p3 hl
  clear hq₀ hNV
  have hPl : ∀ j, (Pat (V.rotate kr) (w0 a₀ a₁ τ) j).length =
      j * (V.rotate kr).length + (w0 a₀ a₁ τ).length := fun j => GapMid.length_pat _ _ j
  have e0 : Pat (V.rotate kr) (w0 a₀ a₁ τ) 0 = w0 a₀ a₁ τ := by
    simp only [Pat, GapMid.pw, List.replicate_zero, List.flatten_nil, List.nil_append]
  have hCl := congrArg List.length hUW
  simp only [List.length_append] at hCl
  have hK6 := hPl 6
  have hKK := hPl (K' + 9)
  have hK5 := hPl 5
  have mBase : (K' + 9) * (V.rotate kr).length = K' * (V.rotate kr).length + 9 * (V.rotate kr).length :=
    Nat.add_mul _ _ _
  have m3 : (K' + 3) * (V.rotate kr).length = K' * (V.rotate kr).length + 3 * (V.rotate kr).length :=
    Nat.add_mul _ _ _
  have m4 : (K' + 4) * (V.rotate kr).length = K' * (V.rotate kr).length + 4 * (V.rotate kr).length :=
    Nat.add_mul _ _ _
  have m2 : (K' + 2) * (V.rotate kr).length = K' * (V.rotate kr).length + 2 * (V.rotate kr).length :=
    Nat.add_mul _ _ _
  have hseg' : S71d.seg Cz s₀ s₃ = S₀ ++ (S71d.seg (L₀ ++ Mm ++ R₀) pp qq ++ S₁) := by
    rw [hseg, List.append_assoc]
  obtain ⟨e1, e2⟩ := GapMid.seg_split Cz S₀ _ hs03 hs3C hseg'
  have hXpq : (S71d.seg (L₀ ++ Mm ++ R₀) pp qq).length = qq - pp := GapMid.length_seg _ hpq hqX
  have hsl := GapMid.length_seg Cz hs03 hs3C
  rw [hseg', List.length_append, List.length_append, hXpq] at hsl
  obtain ⟨e3, e4⟩ := GapMid.seg_split Cz (S71d.seg (L₀ ++ Mm ++ R₀) pp qq) S₁ (by omega) hs3C e2
  rw [hXpq] at e3 e4
  have hLq0 : pp + (qq - pp) = qq := by omega
  have hs3eq : s₀ + S₀.length + (qq - pp) + S₁.length = s₃ := by omega
  clear hsl
  generalize hLq : qq - pp = Lq at hXpq e3 e4 hLq0 hs3eq
  clear hLq
  have hU0 : s₀ ≤ U.length := by omega
  have hUq : q₀ ≤ U.length := by omega
  have hUq1 : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) (K' + 9)).length ≤ q₀ + NV := by omega
  have hUs3 : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) (K' + 9)).length ≤ s₃ := by omega
  have hUs2 : s₂ ≤ U.length + (K' + 3) * (V.rotate kr).length := by omega
  have hw0 : S71d.seg Cz U.length (U.length + (w0 a₀ a₁ τ).length) = w0 a₀ a₁ τ := by
    have := pat_at hY (K := K' + 9) (i := 0) (j := 0) (by omega) hUW
    rw [e0, Nat.zero_mul, Nat.add_zero] at this
    exact this
  have hwK : S71d.seg Cz (U.length + (K' + 9) * (V.rotate kr).length)
      (U.length + (K' + 9) * (V.rotate kr).length + (w0 a₀ a₁ τ).length) = w0 a₀ a₁ τ := by
    have := pat_at hY (K := K' + 9) (i := K' + 9) (j := 0) (by omega) hUW
    rw [e0] at this
    exact this
  have hcU : s₀ + S₀.length < U.length + (w0 a₀ a₁ τ).length := by
    by_contra hcon
    apply hside S₀ hS₀
    refine hinf.trans ?_
    rw [← e1, ← hw0]
    exact S71d.seg_sub Cz hU0 (by omega)
  have hcK : U.length + (K' + 9) * (V.rotate kr).length < s₀ + S₀.length + Lq := by
    by_contra hcon
    apply hside S₁ hS₁
    refine hinf.trans ?_
    rw [← e4, ← hwK]
    exact S71d.seg_sub Cz (by omega) (by omega)
  have hP6A := pat_at hY (K := K' + 9) (i := K' + 3) (j := 6) (by omega) hUW
  have hP5A := pat_at hY (K := K' + 9) (i := K' + 4) (j := 5) (by omega) hUW
  have hP6B := pat_at hY (K := K' + 9) (i := K' + 2) (j := 6) (by omega) hUW
  have hP5B := pat_at hY (K := K' + 9) (i := K' + 3) (j := 5) (by omega) hUW
  rw [m3] at hP6A hP5B
  rw [m4] at hP5A
  rw [m2] at hP6B
  have key : ∀ δ, (s₂ ≤ s₀ + S₀.length + δ ∨ (s₂ ≤ s₀ + S₀.length + δ + (V.rotate kr).length ∧
        s₀ + S₀.length + Lq < s₀ + S₀.length + δ + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length +
          (V.rotate kr).length)) →
      s₀ + S₀.length + δ + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length ≤ s₀ + S₀.length + Lq →
      q₀ ≤ s₀ + S₀.length + δ →
      s₀ + S₀.length + δ + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length ≤ q₀ + NV →
      S71d.seg Cz (s₀ + S₀.length + δ) (s₀ + S₀.length + δ +
        (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length) = Pat (V.rotate kr) (w0 a₀ a₁ τ) 6 →
      S71d.seg Cz (s₀ + S₀.length + (δ + (V.rotate kr).length)) (s₀ + S₀.length +
        (δ + (V.rotate kr).length) + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length) =
          Pat (V.rotate kr) (w0 a₀ a₁ τ) 5 → False := by
    intro δ hcase hcq hq0x hq1x hs6 hs5
    have heq : S71d.seg Cz (s₀ + S₀.length) (s₀ + S₀.length + Lq) =
        S71d.seg (L₀ ++ Mm ++ R₀) pp (pp + (s₀ + S₀.length + Lq - (s₀ + S₀.length))) := by
      rw [e3, Nat.add_sub_cancel_left, hLq0]
    have hal6 := seg_aligned (by omega) (by omega) (by omega) heq (i := s₀ + S₀.length + δ)
      (ℓ := (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length) (by omega) hcq
    have hal5 := seg_aligned (by omega) (by omega) (by omega) heq
      (i := s₀ + S₀.length + (δ + (V.rotate kr).length))
      (ℓ := (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at hal6 hal5
    generalize hx₀ : pp + δ = x₀ at hal6 hal5
    have hx : pp + (δ + (V.rotate kr).length) = x₀ + (V.rotate kr).length := by
      rw [← hx₀, Nat.add_assoc]
    rw [hx] at hal5
    have hX6 : L₀ ++ Mm ++ R₀ = (L₀ ++ Mm ++ R₀).take x₀ ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 6 ++
        (L₀ ++ Mm ++ R₀).drop (x₀ + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length) :=
      eq_of_seg (by rw [← hal6, hs6]) (by omega)
    have hX5 : L₀ ++ Mm ++ R₀ = (L₀ ++ Mm ++ R₀).take (x₀ + (V.rotate kr).length) ++
        Pat (V.rotate kr) (w0 a₀ a₁ τ) 5 ++ (L₀ ++ Mm ++ R₀).drop (x₀ + (V.rotate kr).length +
          (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length) :=
      eq_of_seg (by rw [← hal5, hs5]) (by omega)
    have hXl : (L₀ ++ Mm ++ R₀).length = L₀.length + Mm.length + R₀.length := by
      simp only [List.length_append]
    have hd' : L₀.length + Mm.length ≤ x₀ + (V.rotate kr).length := by omega
    obtain ⟨P, u, S, hT', hxP, hxe⟩ : ∃ P u S, Turned T (RankR.tieCR T) (L₀ ++ Mm ++ R₀) P u S ∧
        x₀ + (V.rotate kr).length < P.length ∧
        x₀ + (V.rotate kr).length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length ≤
          P.length + u.length := by
      rcases hright with ⟨P, u, S, hT', h⟩ | h | h
      · refine ⟨P, u, S, hT', ?_⟩
        rcases h with h | ⟨h1, h2, c', hc', hfc⟩
        · exact ⟨by omega, by omega⟩
        · refine ⟨?_, by omega⟩
          by_contra hcon
          have hsub := S71d.seg_sub (L₀ ++ Mm ++ R₀) (i := P.length) (i' := x₀ + (V.rotate kr).length)
            (j := qq) (j' := x₀ + (V.rotate kr).length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length)
            (by omega) (by omega)
          rw [← hal5, hs5] at hsub
          have hlt : (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length <
              (V.rotate kr).length + (RankR.ctxR T).τ * (a₀ ++ a₁).length :=
            S71b.frac_window_lt hC D.prim D.notRoot D.root (k := 0)
            (by rw [List.rotate_zero, D.eq]; exact D.pow.trans (List.prefix_append _ _).isInfix) hc'
            (frac_pat D.eq 5) (S71.fracPower_infix hfc hsub)
          rw [RankR.ctxR_τ] at hlt
          omega
      · exfalso; omega
      · exfalso; omega
    have hno := noLong_transfer T (C := Cz) (X := L₀ ++ Mm ++ R₀) (x := x₀ + (V.rotate kr).length)
      (y := s₀ + S₀.length + (δ + (V.rotate kr).length))
      (ℓ := (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length) hal5 (by omega) (by omega) (by omega)
      (by omega) hl
    have hleZ := noFarX_right T hC hV hR ht (W := L₀ ++ Mm ++ R₀) (x₀ := x₀) hX6 (by omega)
    exact oldWindowR T dec hT hodd hτ hn hκ hI.1.2.1 hRB hX hV hR hT'
      (by rw [List.length_append]; omega) hxP hxe hX5 hno hleZ
  by_cases hcase : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) (K' + 9)).length ≤ s₀ + S₀.length + Lq
  · refine key (U.length + (K' * (V.rotate kr).length + 3 * (V.rotate kr).length) -
      (s₀ + S₀.length)) (Or.inl (by omega)) (by omega) (by omega) (by omega) ?_ ?_
    · rw [show s₀ + S₀.length + (U.length + (K' * (V.rotate kr).length + 3 * (V.rotate kr).length) -
        (s₀ + S₀.length)) = U.length + (K' * (V.rotate kr).length + 3 * (V.rotate kr).length) by
          omega]
      exact hP6A
    · rw [show s₀ + S₀.length + (U.length + (K' * (V.rotate kr).length + 3 * (V.rotate kr).length) -
        (s₀ + S₀.length) + (V.rotate kr).length) =
          U.length + (K' * (V.rotate kr).length + 4 * (V.rotate kr).length) by omega]
      exact hP5A
  · refine key (U.length + (K' * (V.rotate kr).length + 2 * (V.rotate kr).length) -
      (s₀ + S₀.length)) (Or.inr ⟨by omega, by omega⟩) (by omega) (by omega) (by omega) ?_ ?_
    · rw [show s₀ + S₀.length + (U.length + (K' * (V.rotate kr).length + 2 * (V.rotate kr).length) -
        (s₀ + S₀.length)) = U.length + (K' * (V.rotate kr).length + 2 * (V.rotate kr).length) by
          omega]
      exact hP6B
    · rw [show s₀ + S₀.length + (U.length + (K' * (V.rotate kr).length + 2 * (V.rotate kr).length) -
        (s₀ + S₀.length) + (V.rotate kr).length) =
          U.length + (K' * (V.rotate kr).length + 3 * (V.rotate kr).length) by omega]
      exact hP5B

theorem tightWide (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k)
    (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 36 * τ + 18 ≤ n) {d : ℕ} (hd : 7 * τ + 4 ≤ d) :
    FreeCrossB8STight T dec d 17 := by
  have HD := RouteB36.W.RouteB36.S.TwoPow.dyingDecL_of_twoPowDecL T dec hT hodd hτ hn hd
    (FarPre.twoPowDecL T dec hT hodd hτ hn hd)
  intro A B A'' E B'' V a₀ a₁ X₁ kr N L₁ R₁ X L₀ Mm R₀ s₀ s₁ s₂ s₃ pp qq S₀ S₁ U W ht hP hFW hSt
    hs₁ hs₂ hUW p0 p1 p2 p3
  let K' : ℕ := 8
  have hK : 17 ≤ K' + 9 := by decide
  change _ = U ++ Pat _ _ (K' + 9) ++ W at hUW
  change U.length + (Pat _ _ (K' + 9)).length ≤ _ at p3
  obtain ⟨g₀, g₁, h₀, h₁, Xp, e0, hg₁, hgT, hF, e1, hXp, hh₀, hhT⟩ :=
    WinLow.assembleSpace3 T (RankR.tieCR T) hFW.2.2.2.2.2.1.1 hSt.1 hSt.2.1 hSt.2.2.1
      hSt.2.2.2.1 hSt.2.2.2.2.1 hSt.2.2.2.2.2.2.2.1 hSt.2.2.2.2.2.2.2.2 hs₁ hs₂
  by_cases hA6 : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length ≤
      min (max s₁ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length)
  · apply RouteB36.W.RouteB36.S.Dying.left_KD T dec hk hT hodd hτ hn hd (K := K' + 9) (by omega) ht hP hFW hSt hs₁ hUW p0 hA6
      p3
    intro P u S x
    exact HD A B A'' E B'' V a₀ a₁ X₁ kr N L₁ R₁ X L₀ Mm R₀ s₀ s₃ pp qq S₀ S₁ P u S x ht hP hFW hSt
  by_cases hR6 : min (max s₂ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length) ≤
      U.length + (K' + 3) * (V.rotate kr).length
  · exact right_six T dec hT hodd hτ hn hd ht hFW hSt hs₁ hs₂ hUW p0 hR6 p3
  obtain ⟨hI, hV, hR, hw, hX, hanc, hcZ, hl⟩ := hFW
  have hC := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have ha : a₀ ++ a₁ ∈ (RankR.ctxR T).Root := hR.1
  have hinf : GapMid.pw (a₀ ++ a₁) τ <:+: GapMid.pw (a₀ ++ a₁) τ ++ a₀ :=
    pw_infix_of_le _ le_rfl a₀
  have hMb' : ∀ F, F <:+: Mm → ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) τ ++ a₀) 3 <:+: F := by
    rcases hanc.2.2.2 with ⟨-, -, hME, -⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hForm⟩
    · intro F hF'
      subst hME
      exact pat3_of_noPow hinf (fun h => E_noPow T hk (by omega) hC hI.1.2.2.2.2.1 ha (h.trans hF'))
    · exact fun F hF' => midPieceBudget_holds T hC (by omega) Mm hForm V hV a₀ a₁ X₁ kr τ hR F hF'
  have D := Loc4.patD_rotV T hC hV hR
  have hY : V.rotate kr = w0 a₀ a₁ τ ++ X₁ := hR.2.2.2.1
  have hwY : (w0 a₀ a₁ τ).length ≤ (V.rotate kr).length := by
    rw [hY]; exact (List.prefix_append _ _).length_le
  have hmid := pat_at hY (K := K' + 9) (i := 7) (j := 3) (by omega) hUW
  have h6 := GapMid.length_pat (V.rotate kr) (w0 a₀ a₁ τ) 6
  have h3 := GapMid.length_pat (V.rotate kr) (w0 a₀ a₁ τ) 3
  have m3 : (K' + 3) * (V.rotate kr).length = K' * (V.rotate kr).length + 3 * (V.rotate kr).length :=
    Nat.add_mul _ _ _
  have m8 : 8 * (V.rotate kr).length ≤ K' * (V.rotate kr).length :=
    Nat.mul_le_mul_right _ (by omega)
  generalize hq₀ : q0 T dec A'' E B'' L₁ = q₀ at hA6 hR6
  generalize hNV : N * V.length = NV at hA6 hR6
  have hsub := S71d.seg_sub (Cw T dec A'' E B'') (i := min (max s₁ q₀) (q₀ + NV))
    (i' := U.length + 7 * (V.rotate kr).length)
    (j := min (max s₂ q₀) (q₀ + NV))
    (j' := U.length + 7 * (V.rotate kr).length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length)
    (by omega) (by omega)
  rw [hmid] at hsub
  have hclipM := seg_clip (Cw T dec A'' E B'') (Nat.le_add_right q₀ NV) s₁ s₂
  exact hMb' _ (hclipM.trans hF) hsub

end BurnsideOdd.RightX
