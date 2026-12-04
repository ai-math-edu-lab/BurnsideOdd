import BurnsideOdd.SpBroaderB
import BurnsideOdd.Sp718D
import BurnsideOdd.SideQD

namespace BurnsideOdd.SpBroad

open RankCtx RankR Ind S71 S71b S71c S71d GapMid L718 RunCls

theorem mid_no_three_thick {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))
    (ax : (ctxR T).Axioms) (hτ : 2 ≤ τ) {M V a₀ a₁ G : Wd m} {kr mm : ℕ}
    (form : P719a.MidForm (ctxR T) M) (nr : NonRoot T V)
    (data : R78Data T V a₀ a₁ G kr mm) (thick : τ+1 ≤ mm) :
    ¬ Pat (V.rotate kr) (w0 a₀ a₁ mm) 2 <:+: M := by
  rintro ⟨U,W,eq⟩
  let Y := V.rotate kr
  let w := w0 a₀ a₁ mm
  let a := a₀++a₁
  let t := τ*a.length
  obtain ⟨A,B,ρ,D,c,word,bd,sA,sB,sD,hc,frac⟩ := form
  have pat : M = U ++ Pat Y w 2 ++ W := eq.symm
  have h := Loc4H.patD1_rotV T ax nr data thick
  have wt : t+a.length ≤ w.length := h.t1_le
  have wy : w.length ≤ Y.length := h.base.w_le
  have ap := (ax.root_primitive _ data.1).length_pos
  have tp : 0 < t := Nat.mul_pos (by omega) ap
  have yz := congrArg List.length pat
  simp only [List.length_append,length_pat] at yz
  have endR := congrArg List.length word
  simp only [List.length_append] at endR
  have piece (j : ℕ) (hj : j ≤ 2) : seg M (U.length+j*Y.length)
      (U.length+j*Y.length+w.length) = w := by
    simpa only [GapMid.pat_zero] using pat_at h.base.eq (i := j) (j := 0) (by omega) pat
  have pwlen : (GapMid.pw a τ).length = t := length_pw _ _
  have power (j : ℕ) (hj : j ≤ 2) :
      seg M (U.length+j*Y.length) (U.length+j*Y.length+t) = GapMid.pw a τ := by
    obtain ⟨v,e⟩ := S41.pow_prefix_pow a data.2.2.1
    have ew : w = GapMid.pw a τ ++ (v++a₀) := by
      change GapMid.pw a mm ++ a₀ = _
      change GapMid.pw a τ ++ v = GapMid.pw a mm at e
      rw [← e,List.append_assoc]
    have es := (piece j hj).trans ew
    simpa only [pwlen] using (seg_split M _ _ (by omega) (by
      have := Nat.mul_le_mul_right Y.length hj; omega) es).1
  have cut {F : Wd m} (sf : P719a.SideBitC (ctxR T) F) {p e : ℕ}
      (ef : seg M p e = F) (j : ℕ) (hj : j ≤ 2)
      (lo : p ≤ U.length+j*Y.length) : e < U.length+j*Y.length+t := by
    by_contra! hi
    have hit : GapMid.pw a τ <:+: F := ef ▸ power j hj ▸ seg_sub M lo hi
    rcases sf with rfl | ⟨D',sd,inf⟩
    · have := hit.length_le; simp only [pwlen,List.length_nil] at this; omega
    · exact side_noPow T ax sd inf data.1 hit
  let l := A.length+B.length
  let r := l+ρ.length
  have eA : seg M 0 A.length = A := by
    simpa using (GapMid.seg_eq (U := []) (M := A) (W := B++ρ++D)
      (by simpa only [List.nil_append,List.append_assoc] using word : M = []++A++(B++ρ++D)))
  have eB : seg M A.length l = B := GapMid.seg_eq (by simpa only [List.append_assoc] using word :
    M = A++B++(ρ++D))
  have eρ : seg M l r = ρ := by
    simpa only [List.length_append,l,r] using (GapMid.seg_eq word : seg M (A++B).length
      ((A++B).length+ρ.length) = ρ)
  have eD : seg M r M.length = D := by
    simpa only [List.length_append,List.length_nil,Nat.add_zero,r,l,endR] using
      (GapMid.seg_eq (W := []) (by simpa using word : M = (A++B++ρ)++D++[]))
  have cA := cut sA eA 0 (by decide) (by omega)
  simp only [Nat.zero_mul,Nat.add_zero] at cA
  have bad (j : ℕ) (hj : j ≤ 2) (p e : ℕ)
      (ll : l ≤ p) (rr : e ≤ r) (pp : U.length ≤ p) (ee : e ≤ U.length+2*Y.length+w.length)
      (start : p ≤ U.length+j*Y.length) (stop : U.length+j*Y.length+w.length ≤ e)
      (big : Y.length+a.length ≤ e-p) : False := by
    have fr := S71.fracPower_infix frac (eρ ▸ seg_sub M ll rr)
    have fy := S71.fracPower_infix (h.base.frac 2)
      (GapMid.seg_eq pat ▸ seg_sub M pp (by simpa only [length_pat,Nat.add_assoc] using ee))
    have pow := h.pow1.trans ((piece j hj) ▸ seg_sub M start stop)
    apply Loc4H.no_cross ax (by rw [ctxR_τ]; exact hτ) h.base hc fy fr pow
    rw [S71d.length_seg _ (by omega)]; exact big
  rcases bd with rfl | rfl
  · have left : l < U.length+t := by simpa [l] using cA
    have right : U.length+2*Y.length < r := by
      by_contra! le
      have := cut sD eD 2 le_rfl le
      omega
    apply bad 1 (by decide) (max l U.length) (U.length+2*Y.length)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · have cB := cut sB eB 1 (by decide) (by omega)
    have er : r = M.length := by simpa [l,r] using endR.symm
    apply bad 2 le_rfl (max l U.length) (U.length+2*Y.length+w.length)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end BurnsideOdd.SpBroad
