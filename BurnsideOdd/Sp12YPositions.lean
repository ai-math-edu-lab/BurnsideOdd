import BurnsideOdd.Sp12YRow

namespace BurnsideOdd.Sp12Y
open S71d GapMid RankCtx RankR Ind RunCls Sp12X

variable {α : Type*}

private theorem parts (W : List α) {i j : ℕ} (ij : i≤j) :
    W=W.take i++seg W i j++W.drop j := by
  unfold seg
  have sub : (W.take j).take i=W.take i := by simp [List.take_take,Nat.min_eq_left ij]
  rw [←sub]
  simp only [List.take_append_drop]

private theorem clip_layout {W U A N B K L M R l r : List α} {i j p q e f : ℕ}
    (pq : p≤q) (endq : q≤L.length+M.length+R.length) (ij : i≤j)
    (al : A=seg L p q) (nm : N=midSlice L M p q)
    (br : B=seg R (p-(L.length+M.length)) (q-(L.length+M.length)))
    (frame : W=seg (U++A++N++B++K) i j)
    (left : l=seg A (i-U.length) (j-U.length))
    (right : r=seg B (i-(U.length+A.length+N.length)) (j-(U.length+A.length+N.length)))
    (lp : U.length < i → e=1) (rp : j < U.length+A.length+N.length+B.length → f=1) :
    ∃ GL HL GR HR,
    L=GL++l++HL ∧ R=HR++r++GR ∧
    (l≠[] → p≤GL.length ∧ p<L.length ∧ p<q ∧ (e=0 → GL.length=p)) ∧
    (r≠[] → L.length+M.length+R.length-q≤GR.length ∧ L.length+M.length<q ∧ p<q ∧
      (f=0 → GR.length=L.length+M.length+R.length-q)) ∧
    (l≠[] → r≠[] → HL=[] ∧ HR=[] ∧ l++M++r <:+: W) := by
  let h := L.length+M.length
  let w := U.length+A.length+N.length
  change B=seg R (p-h) (q-h) at br
  change r=seg B (i-w) (j-w) at right
  change j<w+B.length → f=1 at rp
  let GL := L.take p++A.take (i-U.length)
  let HL := A.drop (j-U.length)++L.drop q
  let HR := R.take (p-h)++B.take (i-w)
  let GR := B.drop (j-w)++R.drop (q-h)
  have sl := parts L pq
  have sr := parts R (Nat.sub_le_sub_right pq h)
  have sa := parts A (Nat.sub_le_sub_right ij U.length)
  have sb := parts B (Nat.sub_le_sub_right ij w)
  rw [←al] at sl
  rw [←br] at sr
  rw [←left] at sa
  rw [←right] at sb
  refine ⟨GL,HL,GR,HR,?_,?_,?_,?_,?_⟩
  · conv_lhs => rw [sl,sa]
    simp only [GL,HL,List.append_assoc]
  · conv_lhs => rw [sr,sb]
    simp only [GR,HR,List.append_assoc]
  · intro ne
    have pos := List.length_pos_of_ne_nil ne
    rw [left,seg,List.length_drop,List.length_take] at pos
    have len : A.length=min q L.length-p := by rw [al,seg,List.length_drop,List.length_take]
    simp only [GL,List.length_append,List.length_take]
    refine ⟨by omega,by omega,by omega,?_⟩
    intro off
    have : i≤U.length := by by_contra! bad;have := lp bad;omega
    omega
  · intro ne
    have pos := List.length_pos_of_ne_nil ne
    rw [right,seg,List.length_drop,List.length_take] at pos
    have len : B.length=min (q-h) R.length-(p-h) := by rw [br,seg,List.length_drop,List.length_take]
    change q≤h+R.length at endq
    change h+R.length-q≤GR.length ∧ h<q ∧ _
    simp only [GR,List.length_append,List.length_drop]
    refine ⟨by omega,by omega,by omega,?_⟩
    intro off
    have : w+B.length≤j := by by_contra! bad;have := rp bad;omega
    change _=h+R.length-q
    omega
  · intro ll rr
    have pl := List.length_pos_of_ne_nil ll
    have pr := List.length_pos_of_ne_nil rr
    rw [left,seg,List.length_drop,List.length_take] at pl
    rw [right,seg,List.length_drop,List.length_take] at pr
    have lena : A.length=min q L.length-p := by rw [al,seg,List.length_drop,List.length_take]
    have lenb : B.length=min (q-h) R.length-(p-h) := by rw [br,seg,List.length_drop,List.length_take]
    have wv : w=U.length+A.length+N.length := rfl
    have hv : h=L.length+M.length := rfl
    have before : i≤U.length+A.length := by omega
    have beyond : w≤j := by omega
    have eqN : N=M := by
      rw [nm,midSlice,seg,Nat.sub_eq_zero_of_le (by omega : p≤L.length),List.drop_zero,List.take_of_length_le (by omega)]
    refine ⟨by simp [HL,List.drop_eq_nil_of_le (by omega : A.length≤j-U.length),List.drop_eq_nil_of_le (by omega : L.length≤q)],
      by simp [HR,Nat.sub_eq_zero_of_le (by omega : p≤h),Nat.sub_eq_zero_of_le (by omega : i≤w)],?_⟩
    rw [frame,seg_concat _ _ ij,seg_concat _ _ ij,seg_concat _ _ ij,seg_concat _ _ ij]
    rw [wv] at right beyond
    simp only [List.length_append,←left,←right]
    have mid : seg N (i-(U.length+A.length)) (j-(U.length+A.length))=M := by
      rw [seg,Nat.sub_eq_zero_of_le before,List.drop_zero,List.take_of_length_le (by omega),eqN]
    rw [mid]
    exact ⟨seg U i j,seg K (i-(w+B.length)) (j-(w+B.length)),by simp only [w,List.append_assoc]⟩

variable {m n k : ℕ} {T : TowerFull m n 12 0 (k : ℕ∞)}

theorem arm_positions {A B A' E B' V a₀ a₁ G pre suf X L M R : Wd m} {kr mm}
    (h : Pre T (tieCR T) (T.dec k) A B A' E B' V a₀ a₁ G kr mm 12 pre suf)
    (anc : Anchor12 T A' E B' X L M R)
    (g : PricedRow T A' E B' V X L M R (q0 T (T.dec k) A' E B' pre)) :
    ∃ GL HL GR HR, L=GL++g.row.leftArm++HL ∧ R=HR++g.row.rightArm++GR ∧
    (g.row.leftArm≠[] → g.pp≤GL.length ∧ g.pp<L.length ∧ g.pp<g.qq ∧ (g.eL=0 → GL.length=g.pp)) ∧
    (g.row.rightArm≠[] → X.length-g.qq≤GR.length ∧ L.length+M.length<g.qq ∧ g.pp<g.qq ∧
      (g.eR=0 → GR.length=X.length-g.qq)) ∧
    (g.row.leftArm≠[] → g.row.rightArm≠[] → HL=[] ∧ HR=[] ∧ g.row.leftArm++M++g.row.rightArm <:+: GapMid.pw V 12) := by
  obtain ⟨la,ra,lp,rp⟩ := g.placed
  obtain ⟨se,ec,pq,qx,spell,_⟩ := g.stretch.1
  obtain ⟨win,len⟩ := pre_window T h
  have layout := window_eq win (by omega) len se ec pq spell anc.2.2.1
  have size : X.length=L.length+M.length+R.length := by rw [anc.2.2.1];simp only [List.length_append]
  rw [size] at qx ⊢
  apply clip_layout (K:=g.F ++ seg (Cw T (T.dec k) A' E B') g.e (max (q0 T (T.dec k) A' E B' pre + 12*V.length) g.e)) pq qx (Nat.sub_le_sub_right (by omega) _) rfl rfl rfl _ la ra lp rp
  simpa only [leftWing,rightWing,List.append_assoc] using layout

end BurnsideOdd.Sp12Y
