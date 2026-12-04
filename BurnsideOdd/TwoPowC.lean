import BurnsideOdd.TwoPowB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

namespace BurnsideOdd

namespace TwoPow

open RankCtx Ind S71 S71b S71c L510 GapMid L718 RunCls Dying

section Old5T

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem resW_of_resTL (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1) (hτ : 5 ≤ τ)
    (hn : 38 * τ + 18 ≤ n) {κ : ℚ} (hκ : κ + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ))
    {A L₀ M R₀ : Wd m} (hAc : A ∈ (RankR.rankData T (RankR.tieCR T) dec).Can) (hL₀A : L₀ <+: A)
    (hZ : L₀ ++ M ++ R₀ ∈ S47.SCan (RankR.ctxR T) κ) {V a₀ a₁ X₁ : Wd m} {kr mm : ℕ}
    (hV : NonRoot T V) (hR : R78Data T V a₀ a₁ X₁ kr mm) {P u S : Wd m}
    (hTu : Turned T (RankR.tieCR T) (L₀ ++ M ++ R₀) P u S) {x : ℕ}
    (hPu : P.length + u.length ≤ x)
    (hxe : x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5).length ≤ L₀.length)
    (hZx : L₀ ++ M ++ R₀ = (L₀ ++ M ++ R₀).take x ++
      GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5 ++
      (L₀ ++ M ++ R₀).drop (x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5).length))
    (hno : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ M ++ R₀) b v → x < b →
      b + v.length < x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5).length →
      False)
    (hreZ : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ M ++ R₀) b v → x < b →
      b < x + (4 * (V.rotate kr).length + (GapMid.pw (a₀ ++ a₁) mm ++ a₀).length) →
      x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5).length ≤ b + v.length →
      False)
    (hres : ResT (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (L₀ ++ M ++ R₀) A P.length x
      (x + (V.rotate kr).length)
      (x + (4 * (V.rotate kr).length + (GapMid.pw (a₀ ++ a₁) mm ++ a₀).length))) :
    Dying.ResW (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (L₀ ++ M ++ R₀) A P.length x := by
  obtain ⟨hl, -⟩ := hTu
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HZ := GapMid.wordHyp_Z T hτ hκ hZ
  have heA : x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5).length ≤
      L₀.length := hxe
  generalize hZdef : L₀ ++ M ++ R₀ = Z at hl HZ hZx hno hreZ hres ⊢
  obtain ⟨HA, -⟩ := GapMid.canon_data T dec hT hodd hτ hn hAc
  obtain ⟨A₁, hA₁⟩ := hL₀A
  have D := Loc4.patD_rotV T hC hV hR
  generalize hGdef : GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5 = G
    at hZx hno heA hreZ
  have hlZ0 := congrArg List.length hl.1
  simp only [List.length_append] at hlZ0
  have hZlen : x + G.length ≤ Z.length := by
    rw [← hZdef]; simp only [List.length_append]; omega
  obtain ⟨e, he⟩ : ∃ e, e = x + G.length := ⟨_, rfl⟩
  rw [← he] at hZx hno heA hZlen hreZ
  have hxZ : (Z.take x).length = x := by rw [List.length_take]; omega
  have hQ : Z.take e = Z.take x ++ G := by
    conv_lhs => rw [hZx]
    rw [List.take_left' (by rw [List.length_append, hxZ, he])]
  have hZe : Z.take e = L₀.take e := by
    rw [← hZdef, List.append_assoc, List.take_append_of_le_length heA]
  have hAe : A.take e = L₀.take e := by
    rw [← hA₁, List.take_append_of_le_length heA]
  have eZQ : Z = Z.take e ++ Z.drop e := (List.take_append_drop e _).symm
  have eAQ : A = Z.take e ++ A.drop e := by
    rw [hZe, ← hAe, List.take_append_drop]
  have hPuQ : P ++ u <+: Z.take e :=
    List.prefix_of_prefix_length_le ⟨S, hl.1.symm⟩ (List.take_prefix e _)
      (by simp only [List.length_append, List.length_take]; omega)
  obtain ⟨M', hM'⟩ := hPuQ
  have eZ : Z = P ++ u ++ (M' ++ Z.drop e) := by
    conv_lhs => rw [eZQ, ← hM']
    simp only [List.append_assoc]
  have hA2 : Z.take e ++ A.drop e = P ++ u ++ (M' ++ A.drop e) := by
    rw [← hM']; simp only [List.append_assoc]
  have hSeq : S = M' ++ Z.drop e := by
    have h2 := hl.1.symm.trans eZ
    simpa only [List.append_assoc, List.append_cancel_left_eq] using h2
  rw [hSeq] at hl
  have hlt : P.length + u.length < (Z.take e).length := by
    have hG0 : 0 < G.length := by
      rw [← hGdef, GapMid.length_pat]; have := D.ypos; omega
    simp only [List.length_take]; omega
  have hlQ : (RankR.ctxR T).LongOcc (5 * τ + 3)
      (Z.take e ++ Z.drop e) P u (M' ++ Z.drop e) := by
    rw [← eZQ]; exact hl
  obtain ⟨S', hS'⟩ := L519.longOcc_common_prefix (R' := A.drop e) hlQ hlt
  have hS'eq : S' = M' ++ A.drop e := by
    have h2 := hS'.1.symm.trans hA2
    simpa only [List.append_assoc, List.append_cancel_left_eq] using h2
  rw [hS'eq, hA2] at hS'
  have hreg : Z.take x ++ GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5 =
      [] ++ P ++ u ++ M' := by
    rw [List.nil_append, hM', hGdef]; exact hQ.symm
  have hpre : ([] ++ P).length ≤ (Z.take x).length := by
    rw [List.nil_append, hxZ]; omega
  have HZ' : (RankR.ctxR T).WordHyp (5 * τ + 3) ([] ++ P ++ u ++ (M' ++ Z.drop e)) := by
    rw [List.nil_append, ← eZ]; exact HZ
  have HA' : (RankR.ctxR T).WordHyp (5 * τ + 3) ([] ++ P ++ u ++ (M' ++ A.drop e)) := by
    rw [List.nil_append, ← hA2, ← eAQ]; exact HA
  have hPl : ([] ++ P ++ u ++ M').length = e := by
    rw [List.nil_append, hM', List.length_take]; omega
  have hno' : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) ([] ++ P ++ u ++ (M' ++ Z.drop e)) b v →
      (Z.take x).length < b → b + v.length < ([] ++ P ++ u ++ M').length → False := by
    intro b v hov hb hend
    rw [List.nil_append, ← eZ] at hov
    rw [hxZ] at hb
    rw [hPl] at hend
    exact hno b v hov hb hend
  have hreZ' : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) ([] ++ P ++ u ++ (M' ++ Z.drop e)) b v →
      (Z.take x).length < b → b < (Z.take x).length + (4 * (V.rotate kr).length +
        (GapMid.pw (a₀ ++ a₁) mm ++ a₀).length) →
      ([] ++ P ++ u ++ M').length ≤ b + v.length → False := by
    intro b v hov hb1 hb2 hend
    rw [List.nil_append, ← eZ] at hov
    rw [hxZ] at hb1 hb2
    rw [hPl] at hend
    exact hreZ b v hov hb1 hb2 hend
  have e1 : [] ++ P ++ u ++ M' ++ Z.drop e = Z := by
    conv_rhs => rw [eZ]
    simp only [List.nil_append, List.append_assoc]
  have e2 : [] ++ P ++ u ++ M' ++ A.drop e = A := by
    conv_rhs => rw [eAQ, hA2]
    simp only [List.nil_append, List.append_assoc]
  have hnoQ : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (([] ++ P ++ u ++ M') ++ Z.drop e) b v →
      (Z.take x).length < b → b + v.length < ([] ++ P ++ u ++ M').length → False := by
    intro b v hov hb hend
    rw [e1] at hov
    rw [hxZ] at hb
    rw [hPl] at hend
    exact hno b v hov hb hend
  have hreQ : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (([] ++ P ++ u ++ M') ++ Z.drop e) b v →
      (Z.take x).length < b → b < (Z.take x).length + (4 * (V.rotate kr).length +
        (GapMid.pw (a₀ ++ a₁) mm ++ a₀).length) →
      ([] ++ P ++ u ++ M').length ≤ b + v.length → False := by
    intro b v hov hb1 hb2 hend
    rw [e1] at hov
    rw [hxZ] at hb1 hb2
    rw [hPl] at hend
    exact hreZ b v hov hb1 hb2 hend
  have HZQ : (RankR.ctxR T).WordHyp (5 * τ + 3) (([] ++ P ++ u ++ M') ++ Z.drop e) := by
    rw [e1]; exact HZ
  have HAQ : (RankR.ctxR T).WordHyp (5 * τ + 3) (([] ++ P ++ u ++ M') ++ A.drop e) := by
    rw [e2]; exact HA
  have hresQ : ResT (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (([] ++ P ++ u ++ M') ++ Z.drop e) (([] ++ P ++ u ++ M') ++ A.drop e) P.length
      (Z.take x).length ((Z.take x).length + (V.rotate kr).length)
      ((Z.take x).length + (4 * (V.rotate kr).length + (GapMid.pw (a₀ ++ a₁) mm ++ a₀).length)) := by
    rw [e1, e2, hxZ]; exact hres
  have hrD := resD_of_resT (lam := RankR.thr n τ) (m := RankR.mSeq) hC
    (by rw [RankR.ctxR_S, RankR.ctxR_τ]) D (Q := [] ++ P ++ u ++ M') (R := Z.drop e)
    (R' := A.drop e) (Pre := Z.take x) hreg HZQ HAQ hnoQ hreQ (a₀ := P.length)
    (by rw [hxZ]; omega) hresQ
  intro kind seq σ hc h0 ut v hlast hσ hov h1 h2 hni
  rw [← e1] at hc hov
  rw [← e2]
  exact hrD kind seq σ hc h0 ut v hlast hσ hov
    (by rw [hxZ]; exact h1) (by rw [hxZ]; exact h2) hni

end Old5T

section DefT

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def TwoPowDecL (d : ℕ) : Prop :=
  ∀ (A B A'' E B'' V a₀ a₁ X₁ : Wd m) (kr N : ℕ) (L₁ R₁ X L₀ Mm R₀ : Wd m)
    (s₀ s₃ pp qq : ℕ) (S₀ S₁ P u S : Wd m) (x : ℕ),
    Tight T V → A'' ++ E ++ B'' ∉ S47.SCan (RankR.ctxR T) ((n : ℚ) - d) →
    FreeWin T dec d A B A'' E B'' V a₀ a₁ X₁ kr τ N L₁ R₁ X L₀ Mm R₀ →
    WinLow.Stretch T (RankR.tieCR T) X L₀ Mm (Cw T dec A'' E B'') s₀ s₃ pp qq S₀ S₁ →
    pp ≤ x → x < pp + (V.rotate kr).length →
    x + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length ≤ qq →
    q0 T dec A'' E B'' L₁ ≤ s₀ + S₀.length + (x - pp) →
    s₀ + S₀.length + (x - pp) + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length ≤
      q0 T dec A'' E B'' L₁ + N * V.length →
    Turned T (RankR.tieCR T) X P u S → P.length + u.length ≤ x →
    x + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length ≤ L₀.length →
    L₀.length < x + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length →
    X = X.take x ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 6 ++
      X.drop (x + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length) →
    (∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) X b v → x < b →
      b + v.length < x + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length → False) →
    ResT (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq X A P.length x
      (x + (V.rotate kr).length) (x + (4 * (V.rotate kr).length + (w0 a₀ a₁ τ).length))

set_option maxHeartbeats 800000 in
theorem dyingDecL_of_twoPowDecL (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1) (hτ : 5 ≤ τ)
    (hn : 38 * τ + 18 ≤ n) {d : ℕ} (hd : 7 * τ + 4 ≤ d) (HT : TwoPowDecL T dec d) :
    DyingDecL T dec d := by
  intro A B A'' E B'' V a₀ a₁ X₁ kr N L₁ R₁ X L₀ Mm R₀ s₀ s₃ pp qq S₀ S₁ P u S x ht hP hFW hSt
    h1 h2 h3 h4 h5 hT' hPu hxe hL6 hX6 hno
  have hres := HT A B A'' E B'' V a₀ a₁ X₁ kr N L₁ R₁ X L₀ Mm R₀ s₀ s₃ pp qq S₀ S₁ P u S x ht hP
    hFW hSt h1 h2 h3 h4 h5 hT' hPu hxe hL6 hX6 hno
  obtain ⟨hI, hV, hR, hw, hX, hanc, hcZ, hl⟩ := hFW
  have hC := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hκ : ((n : ℚ) - d) + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ) := by
    have : ((7 * τ + 4 : ℕ) : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    linarith
  have hXe := hanc.1
  have hLA : L₀ <+: A := hanc.2.1.trans hI.1.2.2.1
  have hY : V.rotate kr = w0 a₀ a₁ τ ++ X₁ := hR.2.2.2.1
  have hx6 : x + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length ≤ X.length := by
    have hLX : L₀.length ≤ X.length := by rw [hXe]; simp only [List.length_append]; omega
    have := hSt.2.2.2.1
    omega
  have hX5 := pat5_of_pat6 hY hX6 hx6
  have hreZ := noFarX_left T hC hV hR ht (W := X) (x := x) hX6 hx6
  subst hXe
  exact resW_of_resTL T dec hT hodd hτ hn hκ hI.1.1 hLA hX hV hR hT' hPu hxe hX5 hno hreZ hres

theorem freeCrossB8STight_of_twoPow (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k)
    (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {d : ℕ} (hd : 7 * τ + 4 ≤ d) {K : ℕ}
    (hK : 18 ≤ K) (HT : TwoPowDecL T dec d) : FreeCrossB8STight T dec d K :=
  freeCrossB8STight_of_dyingL T dec hk hT hodd hτ hn hd hK
    (dyingDecL_of_twoPowDecL T dec hT hodd hτ hn hd HT)

end DefT

end TwoPow

end BurnsideOdd
