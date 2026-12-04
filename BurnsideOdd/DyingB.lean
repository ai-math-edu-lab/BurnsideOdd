import BurnsideOdd.Dying
import BurnsideOdd.NoFarB
import BurnsideOdd.N38
import BurnsideOdd.Deep38C
import BurnsideOdd.RunClsB
import BurnsideOdd.ToggleD
import BurnsideOdd.L718B
import BurnsideOdd.ZoneY
import BurnsideOdd.WinLowD
import BurnsideOdd.Cor711S
import BurnsideOdd.GapMid2H
import BurnsideOdd.GapLongI
import BurnsideOdd.ZoneL
import BurnsideOdd.ZoneJ
import BurnsideOdd.CertV
import BurnsideOdd.RunClsI
import BurnsideOdd.NLow2C

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

namespace BurnsideOdd

namespace Dying

open RankCtx Ind S71 S71b S71c L510 GapMid L718 RunCls

def ResW {α : Type*} (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (A A' : List α) (a₀ x : ℕ) : Prop :=
  ∀ kind seq σ, (TState.ofWord C θ A).Cand C lam m kind seq σ → seq[0]? = some a₀ →
    ∀ ut v, seq.getLast? = some ut → ut ∈ σ → OccAt C θ A ut v → ut ≤ x →
      x < ut + v.length → ¬ InertAt C lam m (seq.length - 1) v →
      (TState.ofWord C θ A').Cand C lam m kind seq σ

section Tower5D

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem decTransfer5DL (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {Y w₀ X₁ a : Wd m}
    (D : Loc4.PatD (RankR.ctxR T) Y w₀ X₁ a) {L M u M' R R' Pre : Wd m}
    (H : (RankR.ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)))
    (H' : (RankR.ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R')))
    (hl : (RankR.ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hl' : (RankR.ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R')) (L ++ M) u (M' ++ R'))
    (hreg : Pre ++ GapMid.Pat Y w₀ 5 = L ++ M ++ u ++ M')
    (hpu : (L ++ M ++ u).length ≤ Pre.length)
    (hno : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)) b v →
      Pre.length < b → b + v.length < (L ++ M ++ u ++ M').length → False)
    (hre : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)) b v → Pre.length < b →
      b < Pre.length + (4 * Y.length + w₀.length) → (L ++ M ++ u ++ M').length ≤ b + v.length →
        False)
    (hres : ResD (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (L ++ M ++ u ++ M') R R'
      (L ++ M).length Pre.length) :
    ((L ++ M).length ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L ++ M ++ u ++ (M' ++ R))) (L ++ M ++ u ++ (M' ++ R)) ↔
      (L ++ M).length ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L ++ M ++ u ++ (M' ++ R'))) (L ++ M ++ u ++ (M' ++ R'))) := by
  letI := RankR.fbOrd m
  obtain ⟨h1, -, -⟩ := RankR.thr_ok (by omega : 4 ≤ τ) (by omega : 32 * τ + 14 ≤ n)
  exact decTransfer5D_word (RankR.ctxR_std T (by omega) (by omega))
    (by rw [RankR.ctxR_S, RankR.ctxR_τ]) D
    (by rw [RankR.ctxR_n, RankR.ctxR_S, RankR.ctxR_τ]; exact h1) H H' hl hl' hreg hpu hno hre hres

end Tower5D

section Old5D

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem oldWindowL5D (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1) (hτ : 5 ≤ τ)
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
    (hres : ResW (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (L₀ ++ M ++ R₀) A
      P.length x) : False := by
  obtain ⟨hl, hmem⟩ := hTu
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HZ := GapMid.wordHyp_Z T hτ hκ hZ
  have heA : x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 5).length ≤
      L₀.length := hxe
  generalize hZdef : L₀ ++ M ++ R₀ = Z at hl hmem HZ hZx hno hreZ hres
  obtain ⟨HA, hfix⟩ := GapMid.canon_data T dec hT hodd hτ hn hAc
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
  have hres' : ResD (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq ([] ++ P ++ u ++ M')
      (Z.drop e) (A.drop e) ([] ++ P).length (Z.take x).length := by
    intro kind seq σ hc h0 ut v hlast hσ hov h1 h2 hni
    rw [e1] at hc hov
    rw [e2]
    rw [List.nil_append] at h0
    rw [hxZ] at h1 h2
    exact hres kind seq σ hc h0 ut v hlast hσ hov h1 h2 hni
  have hlZ : (RankR.ctxR T).LongOcc (5 * τ + 3) (P ++ u ++ (M' ++ Z.drop e)) P u
      (M' ++ Z.drop e) := by
    rw [← eZ]; exact hl
  have hpu : ([] ++ P ++ u).length ≤ (Z.take x).length := by
    rw [List.nil_append, hxZ]; simp only [List.length_append]; omega
  have key := decTransfer5DL T hτ (by omega) D (L := []) HZ' HA' (by simpa using hlZ)
    (by simpa using hS') hreg hpu hno' hreZ' hres'
  simp only [List.nil_append] at key
  rw [← eZ, ← hA2, ← eAQ, hfix] at key
  exact List.not_mem_nil (key.mp hmem)

end Old5D

section DefL

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def DyingDecL (d : ℕ) : Prop :=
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
    ResW (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq X A P.length x

theorem pat5_of_pat6 {X Y w₀ X₁ : Wd m} (hY : Y = w₀ ++ X₁) {x : ℕ}
    (h6 : X = X.take x ++ Pat Y w₀ 6 ++ X.drop (x + (Pat Y w₀ 6).length))
    (hx : x + (Pat Y w₀ 6).length ≤ X.length) :
    X = X.take x ++ Pat Y w₀ 5 ++ X.drop (x + (Pat Y w₀ 5).length) := by
  have e : Pat Y w₀ 6 = Pat Y w₀ 5 ++ (X₁ ++ Pat Y w₀ (6 - 5 - 1)) :=
    pat_pre hY (a := 5) (K := 6) (by omega)
  have hT : (X.take x).length = x := by rw [List.length_take]; omega
  have h6' : X = (X.take x ++ Pat Y w₀ 5) ++
      ((X₁ ++ Pat Y w₀ (6 - 5 - 1)) ++ X.drop (x + (Pat Y w₀ 6).length)) := by
    conv_lhs => rw [h6]
    rw [e]; simp only [List.append_assoc]
  have hd : X.drop (x + (Pat Y w₀ 5).length) =
      (X₁ ++ Pat Y w₀ (6 - 5 - 1)) ++ X.drop (x + (Pat Y w₀ 6).length) := by
    conv_lhs => rw [h6']
    exact List.drop_left' (by rw [List.length_append, hT])
  rw [hd]
  conv_lhs => rw [h6']

end DefL

section LeftD

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 1600000 in
theorem left_KD (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {d : ℕ} (hd : 7 * τ + 4 ≤ d)
    {A B A'' E B'' V a₀ a₁ X₁ : Wd m} {kr N : ℕ} {L₁ R₁ X L₀ Mm R₀ : Wd m}
    {s₀ s₁ s₃ pp qq : ℕ} {S₀ S₁ U W : Wd m} {K : ℕ} (hK : 9 ≤ K) (ht : Tight T V)
    (hP : A'' ++ E ++ B'' ∉ S47.SCan (RankR.ctxR T) ((n : ℚ) - d))
    (hFW : FreeWin T dec d A B A'' E B'' V a₀ a₁ X₁ kr τ N L₁ R₁ X L₀ Mm R₀)
    (hSt : WinLow.Stretch T (RankR.tieCR T) X L₀ Mm (Cw T dec A'' E B'') s₀ s₃ pp qq S₀ S₁)
    (hs₁ : s₁ = s₀ + (S₀.length + (WinLow.cut1 L₀ pp qq - pp)))
    (hUW : Cw T dec A'' E B'' = U ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) K ++ W)
    (p0 : min (max s₀ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length) ≤ U.length)
    (pL : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length ≤
      min (max s₁ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length))
    (p3 : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) K).length ≤
      min (max s₃ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length))
    (HL : ∀ (P u S : Wd m) (x : ℕ), pp ≤ x → x < pp + (V.rotate kr).length →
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
      ResW (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq X A P.length x) : False := by
  have hFW0 := hFW
  have hSt0 := hSt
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
  have hLA : L₀ <+: A := hanc.2.1.trans hI.1.2.2.1
  have hLX : L₀ <+: L₀ ++ Mm ++ R₀ := ⟨Mm ++ R₀, by rw [List.append_assoc]⟩
  have hLlen : L₀.length ≤ (L₀ ++ Mm ++ R₀).length := hLX.length_le
  generalize hCz : Cw T dec A'' E B'' = Cz at hseg hUW hl hs3C
  generalize hq₀ : q0 T dec A'' E B'' L₁ = q₀ at p0 pL p3 hl
  generalize hNV : N * V.length = NV at p0 pL p3 hl
  have hq₀w : (fun _ : Unit => q0 T dec A'' E B'' L₁) = fun _ => q₀ := by rw [hq₀]
  have hNVw : (fun _ : Unit => N * V.length) = fun _ => NV := by rw [hNV]
  clear hq₀ hNV
  have hPl : ∀ j, (Pat (V.rotate kr) (w0 a₀ a₁ τ) j).length = j * (V.rotate kr).length + (w0 a₀ a₁ τ).length := fun j => GapMid.length_pat _ _ j
  have e0 : Pat (V.rotate kr) (w0 a₀ a₁ τ) 0 = w0 a₀ a₁ τ := by simp only [Pat, GapMid.pw, List.replicate_zero, List.flatten_nil, List.nil_append]
  have hCl := congrArg List.length hUW
  simp only [List.length_append] at hCl
  have hK6 := hPl 6
  have hKK := hPl K
  have hK5 := hPl 5
  have hKm : K * (V.rotate kr).length = 9 * (V.rotate kr).length + (K - 9) * (V.rotate kr).length := by
    rw [← Nat.add_mul]; congr 1; omega
  have hseg' : S71d.seg Cz s₀ s₃ = S₀ ++ (S71d.seg (L₀ ++ Mm ++ R₀) pp qq ++ S₁) := by
    rw [hseg, List.append_assoc]
  obtain ⟨e1, e2⟩ := GapMid.seg_split Cz S₀ _ hs03 hs3C hseg'
  have hXpq : (S71d.seg (L₀ ++ Mm ++ R₀) pp qq).length = qq - pp := GapMid.length_seg _ hpq hqX
  have hsl := GapMid.length_seg Cz hs03 hs3C
  rw [hseg', List.length_append, List.length_append, hXpq] at hsl
  obtain ⟨e3, e4⟩ := GapMid.seg_split Cz (S71d.seg (L₀ ++ Mm ++ R₀) pp qq) S₁ (by omega) hs3C e2
  rw [hXpq] at e3 e4
  obtain ⟨c, hc⟩ : ∃ c, c = s₀ + S₀.length := ⟨_, rfl⟩
  rw [← hc] at e3 e4
  have hLq0 : pp + (qq - pp) = qq := by omega
  have hs3eq : c + (qq - pp) + S₁.length = s₃ := by omega
  clear hsl
  generalize hLq : qq - pp = Lq at hXpq e3 e4 hLq0 hs3eq
  clear hLq
  have hc1 : pp ≤ WinLow.cut1 L₀ pp qq := by unfold WinLow.cut1; omega
  have hLc0 : pp + (WinLow.cut1 L₀ pp qq - pp) = WinLow.cut1 L₀ pp qq := Nat.add_sub_cancel' hc1
  generalize hLc : WinLow.cut1 L₀ pp qq - pp = Lc at hs₁ hLc0
  clear hLc
  have hU0 : s₀ ≤ U.length := by omega
  have hUs : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length ≤ s₁ := by omega
  have hUq : q₀ ≤ U.length := by omega
  have hUq1 : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) K).length ≤ q₀ + NV := by omega
  have hUs3 : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) K).length ≤ s₃ := by omega
  have hw0 : S71d.seg Cz U.length (U.length + (w0 a₀ a₁ τ).length) = w0 a₀ a₁ τ := by
    have := pat_at hY (K := K) (i := 0) (j := 0) (by omega) hUW
    rw [e0, Nat.zero_mul, Nat.add_zero] at this
    exact this
  have hw8 : S71d.seg Cz (U.length + 8 * (V.rotate kr).length) (U.length + 8 * (V.rotate kr).length + (w0 a₀ a₁ τ).length) = w0 a₀ a₁ τ := by
    have := pat_at hY (K := K) (i := 8) (j := 0) (by omega) hUW
    rw [e0] at this
    exact this
  have hcU : c < U.length + (w0 a₀ a₁ τ).length := by
    by_contra hcon
    apply hside S₀ hS₀
    refine hinf.trans ?_
    rw [← e1, ← hw0]
    exact S71d.seg_sub Cz hU0 (by omega)
  have hP60 := pat_at hY (K := K) (i := 0) (j := 6) (by omega) hUW
  have hP50 := pat_at hY (K := K) (i := 0) (j := 5) (by omega) hUW
  have hP61 := pat_at hY (K := K) (i := 1) (j := 6) (by omega) hUW
  have hP51 := pat_at hY (K := K) (i := 1) (j := 5) (by omega) hUW
  rw [Nat.zero_mul, Nat.add_zero] at hP60 hP50
  rw [Nat.one_mul] at hP61 hP51
  have hcut1 : pp ≤ WinLow.cut1 L₀ pp qq ∧ WinLow.cut1 L₀ pp qq ≤ max pp L₀.length := by
    unfold WinLow.cut1; omega
  have key : ∀ U', c ≤ U' → U' ≤ U.length + (V.rotate kr).length → (c ≤ U.length → U' = U.length) →
      S71d.seg Cz U' (U' + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length) = Pat (V.rotate kr) (w0 a₀ a₁ τ) 6 →
      S71d.seg Cz U' (U' + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length) = Pat (V.rotate kr) (w0 a₀ a₁ τ) 5 →
      U' + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length ≤ U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length → False := by
    intro U' hcU' hU'Y hU'U hs6 hs5 hU'5
    have hU'U2 : U.length < c ∨ U' = U.length := by
      by_cases h : c ≤ U.length
      · exact Or.inr (hU'U h)
      · exact Or.inl (by omega)
    clear hU'U
    obtain ⟨δ, rfl⟩ : ∃ δ, U' = c + δ := ⟨U' - c, by omega⟩
    have hcq : c + δ + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length ≤ c + Lq := by
      by_contra hcon
      apply hside S₁ hS₁
      refine hinf.trans ?_
      rw [← e4, ← hw8]
      exact S71d.seg_sub Cz (by omega) (by omega)
    have heq : S71d.seg Cz c (c + Lq) =
        S71d.seg (L₀ ++ Mm ++ R₀) pp (pp + (c + Lq - c)) := by
      rw [e3, show pp + (c + Lq - c) = qq by rw [Nat.add_sub_cancel_left]; exact hLq0]
    have hal6 := seg_aligned (by omega) (by omega) (by omega) heq (i := c + δ)
      (ℓ := (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length) hcU' hcq
    have hal5 := seg_aligned (by omega) (by omega) (by omega) heq (i := c + δ)
      (ℓ := (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length) hcU' (by omega)
    rw [Nat.add_sub_cancel_left] at hal6 hal5
    generalize hx : pp + δ = x at hal6 hal5
    have hX6 : L₀ ++ Mm ++ R₀ = (L₀ ++ Mm ++ R₀).take x ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 6 ++
        (L₀ ++ Mm ++ R₀).drop (x + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length) :=
      eq_of_seg (by rw [← hal6, hs6]) (by omega)
    have hX5 : L₀ ++ Mm ++ R₀ = (L₀ ++ Mm ++ R₀).take x ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 5 ++
        (L₀ ++ Mm ++ R₀).drop (x + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length) :=
      eq_of_seg (by rw [← hal5, hs5]) (by omega)
    have hxe : x + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length ≤ L₀.length := by omega
    obtain ⟨P, u, S, hT', hPu⟩ : ∃ P u S, Turned T (RankR.tieCR T) (L₀ ++ Mm ++ R₀) P u S ∧
        P.length + u.length ≤ pp := by
      rcases hleft with h | h | h
      · exact h
      · exfalso; omega
      · exfalso; omega
    have hno := noLong_transfer T (C := Cz) (X := L₀ ++ Mm ++ R₀) (x := x) (y := c + δ)
      (ℓ := (Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length) hal5 (by omega) (by omega) (by omega) (by omega) hl
    have hreZ := noFarX_left T hC hV hR ht (W := L₀ ++ Mm ++ R₀) (x := x) hX6 (by omega)
    by_cases hroom : x + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length ≤ L₀.length
    · have hA6 : A = A.take x ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 6 ++ A.drop (x + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length) :=
        eq_of_seg (by rw [seg_pre_eq hLA hLX hroom, ← hal6, hs6])
          (by have := hLA.length_le; omega)
      exact oldWindowL5 T dec hT hodd hτ hn hκ hI.1.1 hLA hX hV hR hT' (by omega) hxe hX5 hno hreZ
        (noFarX_left T hC hV hR ht (W := A) (x := x) hA6 (by have := hLA.length_le; omega))
    · exact oldWindowL5D T dec hT hodd hτ hn hκ hI.1.1 hLA hX hV hR hT' (by omega) hxe hX5 hno hreZ
        (HL P u S x (by omega) (by omega) (by omega)
          (by rw [congrFun hq₀w ()]; omega) (by rw [congrFun hq₀w (), congrFun hNVw ()]; omega) hT'
          (by omega) hxe (by omega) hX6 hno)
  by_cases hcU0 : c ≤ U.length
  · exact key U.length hcU0 (by omega) (fun _ => rfl) hP60 hP50 (by omega)
  · exact key (U.length + (V.rotate kr).length) (by omega) le_rfl (fun h => absurd h hcU0) hP61 hP51
      (by omega)

end LeftD

section CrossWider

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 1600000 in
theorem crossWider (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {d : ℕ} (hd : 7 * τ + 4 ≤ d)
    {A B A'' E B'' V a₀ a₁ X₁ : Wd m} {kr N : ℕ} {L₁ R₁ X L₀ Mm R₀ : Wd m}
    {s₀ s₁ s₂ s₃ pp qq : ℕ} {S₀ S₁ U W : Wd m} {K : ℕ} (hK : 18 ≤ K) (ht : Tight T V)
    (hP : A'' ++ E ++ B'' ∉ S47.SCan (RankR.ctxR T) ((n : ℚ) - d))
    (hFW : FreeWin T dec d A B A'' E B'' V a₀ a₁ X₁ kr τ N L₁ R₁ X L₀ Mm R₀)
    (hSt : WinLow.Stretch T (RankR.tieCR T) X L₀ Mm (Cw T dec A'' E B'') s₀ s₃ pp qq S₀ S₁)
    (hs₁ : s₁ = s₀ + (S₀.length + (WinLow.cut1 L₀ pp qq - pp)))
    (hs₂ : s₂ = s₁ + (WinLow.cut2 L₀ Mm pp qq - WinLow.cut1 L₀ pp qq))
    (hUW : Cw T dec A'' E B'' = U ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) K ++ W)
    (p0 : min (max s₀ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length) ≤ U.length)
    (p3 : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) K).length ≤
      min (max s₃ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length))
    (HL : ∀ (P u S : Wd m) (x : ℕ), pp ≤ x → x < pp + (V.rotate kr).length →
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
      ResW (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq X A P.length x) : False := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 18 := ⟨K - 18, by omega⟩
  by_cases hA6 : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length ≤
      min (max s₁ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length)
  · exact left_KD T dec hk hT hodd hτ hn hd (K := K' + 18) (by omega) ht hP hFW hSt hs₁ hUW p0 hA6
      p3 HL
  obtain ⟨g₀, g₁, h₀, h₁, Xp, e0, hg₁, hgT, hF, e1, hXp, hh₀, hhT⟩ :=
    WinLow.assembleSpace3 T (RankR.tieCR T) hFW.2.2.2.2.2.1.1 hSt.1 hSt.2.1 hSt.2.2.1
      hSt.2.2.2.1 hSt.2.2.2.2.1 hSt.2.2.2.2.2.2.2.1 hSt.2.2.2.2.2.2.2.2 hs₁ hs₂
  have hLay : Layout T X L₀ Mm (Cw T dec A'' E B'') s₀ s₁ s₂ s₃ g₀ g₁ h₀ h₁ S₀ Xp S₁ :=
    ⟨e0, hSt.2.2.2.2.2.1, hg₁, hgT, hF, e1, hSt.2.2.2.2.2.2.1, hXp, hh₀, hhT⟩
  obtain ⟨-, cM, c1⟩ := side_facts T dec hk hT hodd hτ hn hd hFW hLay
  have hC := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have D := Loc4.patD_rotV T hC hFW.2.1 hFW.2.2.1
  have hY : V.rotate kr = w0 a₀ a₁ τ ++ X₁ := hFW.2.2.1.2.2.2.1
  have hwY : (w0 a₀ a₁ τ).length ≤ (V.rotate kr).length := by
    rw [hY]; exact (List.prefix_append _ _).length_le
  have hl6 := GapMid.length_pat (V.rotate kr) (w0 a₀ a₁ τ) 6
  have hl3 := GapMid.length_pat (V.rotate kr) (w0 a₀ a₁ τ) 3
  have hl7 := GapMid.length_pat (V.rotate kr) (w0 a₀ a₁ τ) 7
  have hlK := GapMid.length_pat (V.rotate kr) (w0 a₀ a₁ τ) (K' + 18)
  have m1 : (K' + 18) * (V.rotate kr).length =
      (K' + 11) * (V.rotate kr).length + 7 * (V.rotate kr).length := by ring
  have m2 : (K' + 11) * (V.rotate kr).length =
      K' * (V.rotate kr).length + 11 * (V.rotate kr).length := by ring
  generalize hq₀ : q0 T dec A'' E B'' L₁ = q₀ at hA6 p0 p3
  generalize hNV : N * V.length = NV at hA6 p0 p3
  by_cases hR7 : min (max s₂ q₀) (q₀ + NV) ≤ U.length + (K' + 11) * (V.rotate kr).length
  · have hpat := pat_at hY (K := K' + 18) (i := K' + 11) (j := 7) (by omega) hUW
    have hsub := S71d.seg_sub (Cw T dec A'' E B'') (i := min (max s₂ q₀) (q₀ + NV))
      (i' := U.length + (K' + 11) * (V.rotate kr).length)
      (j := min (max s₃ q₀) (q₀ + NV))
      (j' := U.length + (K' + 11) * (V.rotate kr).length +
        (Pat (V.rotate kr) (w0 a₀ a₁ τ) 7).length) hR7 (by omega)
    rw [hpat] at hsub
    subst hq₀ hNV
    exact c1 hsub
  · have hpat := pat_at hY (K := K' + 18) (i := 7) (j := 3) (by omega) hUW
    have hsub := S71d.seg_sub (Cw T dec A'' E B'') (i := min (max s₁ q₀) (q₀ + NV))
      (i' := U.length + 7 * (V.rotate kr).length)
      (j := min (max s₂ q₀) (q₀ + NV))
      (j' := U.length + 7 * (V.rotate kr).length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length)
      (by omega) (by omega)
    rw [hpat] at hsub
    subst hq₀ hNV
    exact cM hsub

theorem freeCrossB8STight_of_dyingL (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k)
    (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {d : ℕ} (hd : 7 * τ + 4 ≤ d) {K : ℕ}
    (hK : 18 ≤ K) (HD : DyingDecL T dec d) : FreeCrossB8STight T dec d K := by
  intro A B A'' E B'' V a₀ a₁ X₁ kr N L₁ R₁ X L₀ Mm R₀ s₀ s₁ s₂ s₃ pp qq S₀ S₁ U W ht hP hFW hSt
    hs₁ hs₂ hUW p0 p1 p2 p3
  exact crossWider T dec hk hT hodd hτ hn hd hK ht hP hFW hSt hs₁ hs₂ hUW p0 p3
    (fun P u S x => HD A B A'' E B'' V a₀ a₁ X₁ kr N L₁ R₁ X L₀ Mm R₀ s₀ s₃ pp qq S₀ S₁ P u S x ht hP
      hFW hSt)

end CrossWider

end Dying

end BurnsideOdd
