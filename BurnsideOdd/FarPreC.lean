import BurnsideOdd.InertD
import BurnsideOdd.FarPreB
import BurnsideOdd.N37D
import BurnsideOdd.RouteB36C
import BurnsideOdd.RouteB36B
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Qify
import BurnsideOdd.P725B
import BurnsideOdd.CntMid
import BurnsideOdd.ZoneL
import BurnsideOdd.CertPos
import BurnsideOdd.P719Count
import BurnsideOdd.Cnt11
import BurnsideOdd.N38
import BurnsideOdd.RunClsB
import BurnsideOdd.ToggleD
import BurnsideOdd.L718B
import BurnsideOdd.ZoneY
import BurnsideOdd.WinLowD
import BurnsideOdd.Cor711S
import BurnsideOdd.GapMid2H
import BurnsideOdd.GapLongI
import BurnsideOdd.ZoneJ
import BurnsideOdd.CertV
import BurnsideOdd.RunClsI
import BurnsideOdd.NLow2C
import BurnsideOdd.TwoPowB

namespace BurnsideOdd.FarPre

open RankCtx L510 S71 S71b S71c Blk Loc4 Inert TwoPow TwoPowY Ind GapMid RunCls

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))
    (dec : Wd m → Wd m → Dec10 m)

theorem pattern_hat (hC : (RankR.ctxR T).Axioms) (hn : 32*τ+14 ≤ n)
    {Y a w tail Pre Q R R' : Wd m} (D : PatD (RankR.ctxR T) Y w tail a)
    (hQ : Q = Pre ++ Pat Y w 5)
    (HX : (RankR.ctxR T).WordHyp (5*τ+3) (Q ++ R))
    (HA : (RankR.ctxR T).WordHyp (5*τ+3) (Q ++ R'))
    (hno : ∀ q v, OccAt (RankR.ctxR T) (5*τ+3) (Q ++ R) q v →
      Pre.length < q → q + v.length < Q.length → False) {i₀ : ℕ} :
    ResTH (RankR.ctxR T) (5*τ+3) (RankR.thr n τ) RankR.mSeq (Q ++ R) (Q ++ R') i₀
      Pre.length (Pre.length + Y.length) (Pre.length + (4*Y.length + w.length)) := by
  intro kind seq σ hc _ i u hlst hiσ hu hi _ hni q hq hlo _ _ _ _ _ _
  let C := RankR.ctxR T
  let A := Q ++ R'
  have eX : Q ++ R = Pre ++ Pat Y w 5 ++ R := by rw [hQ]
  have eA : A = Pre ++ Pat Y w 5 ++ R' := by simp [A, hQ]
  have lenQ : Q.length = Pre.length + (5*Y.length + w.length) := by simp [hQ,length_pat]
  have hiend := occ_leftK hC D (by decide : 1 ≤ 5) eX hu hi
  have hw := D.w_le
  have ht := D.t_le
  have hy := D.ypos
  have hu' := occAt_back (R := R') hu (by omega)
  obtain ⟨v,hv⟩ := OccAt.of_label hC HA (succOf_mem _ hq)
  have vend : Q.length ≤ q + v.length := by
    by_contra! he
    exact hno q v (occAt_back (R := R) hv he) hlo he
  have qlo := occ_rightK hC D eA hv hlo.le (lenQ ▸ vend)
  let j := Pre.length + 3*Y.length
  let p := i + u.length
  let G := win A p (j-p)
  let H := win A j (q-j)
  have pj : p ≤ j := by dsimp [p,j]; omega
  have jq : j ≤ q := by dsimp [j]; omega
  have eSτ : C.S ≤ C.τ := by change (RankR.ctxR T).S ≤ (RankR.ctxR T).τ; rw [RankR.ctxR_S,RankR.ctxR_τ]
  have hG : C.Sep G := sep_win eSτ D (i := 2) (by decide : 2 ≤ 5) eA
    (by dsimp [p]; omega) (by dsimp [j]; omega) (by have := hv.end_le; change j ≤ (Q ++ R').length; omega)
  have hH : C.Sep H := sep_win eSτ D (i := 3) (by decide : 3 ≤ 5) eA (by dsimp [j]; omega)
    (by omega) (by have := hv.end_le; change q ≤ (Q ++ R').length; omega)
  have gh : win A p (q-p) = G ++ H := by
    rw [show q-p = (j-p)+(q-j) by omega, S71c.win_add]
    simp [G,H,show p+(j-p)=j by omega]
  obtain ⟨P,x,bk,y,S,b,eu,hoi,hb,hfu,hub⟩ := hu'.state hC HA
  obtain ⟨Qq,xq,kq,yq,Sq,bq,_,hoq,_,_,_⟩ := hv.state hC HA
  have eg := h71_gap_split hC HA hoi hoq (by rw [← eu]; omega)
  rw [← eu] at eg
  change S = win A p (q-p) ++ _ at eg
  rw [gh] at eg
  have large : (7*τ+4)*b.length < u.length := by
    by_contra! le
    apply hni
    apply Dying.inertAt_of_inertOcc
    apply inertOcc_ctxR T hn
    intro c hc' hf'
    rwa [hC.root_length_eq hb hc' hfu hf' hub]
  have hsort := (TState.ofWord_sorted hC HX).sublist hc.common.consecutive.sublist
  have qi := ofWord_succOf_lt _ (TState.ofWord_sorted hC HA) hq
  have qσ : q ∉ σ := fun h => (Nat.not_le_of_lt qi) (le_of_getLast hsort hlst (hc.common.sub q h))
  apply hatSep_of_two_seps ⟨hC,HA.S_pos,HA.S_le,HA.τ_le⟩ (TState.ofWord_invG hC HA)
    (TState.ofWord_nodup hC HA) (TState.ofWord_bounded hC HA) hq hoi hoq hG hH eg
  · rw [← eu, RankR.ctxR_S, RankR.ctxR_τ, show 5*τ+2*τ+3 = 7*τ+3 by omega]
    exact (Nat.mul_le_mul_right _ (by omega : 7*τ+3 ≤ 7*τ+4)).trans large.le
  · exact hc.common.nodup.erase _
  · exact not_mem_erase_self hc.common.nodup _
  · exact fun h => qσ (List.mem_of_mem_erase h)

private theorem factor_hyp (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 36*τ+18 ≤ n) {A : Wd m}
    (hAc : A ∈ (RankR.rankData T (RankR.tieCR T) dec).Can) :
    (RankR.ctxR T).WordHyp (5*τ+3) A := by
  have H := N37.hyp_tieCRB T hτ (by omega) hodd hT
  rw [N37.S.RankR.Can_eq_range T (RankR.tieCR T) dec H] at hAc
  obtain ⟨X,rfl⟩ := hAc
  obtain ⟨hX,-⟩ := H.lamForm_spec X
  apply wordHyp_Z T hτ _ (H.lem519 _ (H.lam_mu hX))
  have h := (show (36:ℚ)*τ+18 ≤ n by exact_mod_cast hn)
  change (n : ℚ)/2 + 3*τ + 1 + ((7*τ+4 : ℕ) : ℚ) ≤ n
  push_cast
  linarith

theorem twoPowHatL (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 36*τ+18 ≤ n) {d : ℕ} (hd : 7*τ+4 ≤ d) : TwoPowHatL T dec d := by
  intro A B A'' E B'' V a₀ a₁ X₁ kr N L₁ R₁ X L₀ Mm R₀ s₀ s₃ pp qq S₀ S₁ P u S x
    _ _ fw st _ _ h6 _ _ _ _ h5 _ hX6 hno
  obtain ⟨inst,hV,hR,_,hX,anc,_,_⟩ := fw
  have hC := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have D := patD_rotV T hC hV hR
  have hX5 := Dying.pat5_of_pat6 hR.2.2.2.1 hX6 (h6.trans st.2.2.2.1)
  let G := Pat (V.rotate kr) (w0 a₀ a₁ τ) 5
  let Q := X.take x ++ G
  have hLX : L₀ <+: X := ⟨Mm ++ R₀, by rw [anc.1]; simp [List.append_assoc]⟩
  have hLA : L₀ <+: A := anc.2.1.trans inst.1.2.2.1
  have hx6 := h6.trans st.2.2.2.1
  have lx : (X.take x).length = x := by rw [List.length_take]; omega
  have lQ : Q.length = x + G.length := by simp [Q, lx]
  obtain ⟨R',heA⟩ := (List.prefix_of_prefix_length_le (show Q <+: X from ⟨_,hX5.symm⟩)
    hLX (by rw [lQ]; exact h5)).trans hLA
  have hκ : ((n : ℚ) - d) + ((7*τ+4 : ℕ) : ℚ) ≤ n := by
    have : ((7*τ+4 : ℕ) : ℚ) ≤ d := by exact_mod_cast hd
    linarith
  have HX := wordHyp_Z T hτ hκ hX
  have HA := factor_hyp T dec hT hodd hτ hn inst.1.1
  let R := X.drop (x + G.length)
  have ex : Q ++ R = X := hX5.symm
  have res := pattern_hat T hC (by omega) D (Q := Q) rfl (ex.symm ▸ HX) (heA.symm ▸ HA)
    (i₀ := P.length) (by
      intro q v hv hlo he
      rw [ex] at hv
      rw [lQ] at he
      exact hno q v hv (lx ▸ hlo) he)
  rwa [ex,heA,lx] at res

theorem twoPowDecL (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 36*τ+18 ≤ n) {d : ℕ} (hd : 7*τ+4 ≤ d) : TwoPowDecL T dec d := by
  intro A B A'' E B'' V a₀ a₁ X₁ kr N L₁ R₁ X L₀ Mm R₀ s₀ s₃ pp qq S₀ S₁ P u S x
    ht hP fw st a1 a2 a3 a4 a5 a6 a7 a8 aBase aMid hno
  have res := twoPowHatL T dec hT hodd hτ hn hd A B A'' E B'' V a₀ a₁ X₁ kr N L₁ R₁
    X L₀ Mm R₀ s₀ s₃ pp qq S₀ S₁ P u S x ht hP fw st a1 a2 a3 a4 a5 a6 a7 a8 aBase aMid hno
  have hκ : ((n : ℚ) - d) + ((7*τ+4 : ℕ) : ℚ) ≤ n := by
    have : ((7*τ+4 : ℕ) : ℚ) ≤ d := by exact_mod_cast hd
    linarith
  exact resT_of_resTH (RankR.hyps T (by omega) (by omega) (by omega)).1
    (wordHyp_Z T hτ hκ fw.2.2.2.2.1) (factor_hyp T dec hT hodd hτ hn fw.1.1.1) res

end BurnsideOdd.FarPre
