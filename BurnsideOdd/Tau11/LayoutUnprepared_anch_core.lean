import BurnsideOdd.Tau11.LayoutUnprepared_arms
import BurnsideOdd.Tau11.LayoutPassing_one

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLUnprep

open L510 RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X

section Lists
variable {α : Type*}

theorem take_common {L X A : List α} (lx : L <+: X) (la : L <+: A) {i : ℕ} (h : i ≤ L.length) :
    X.take i = A.take i := by
  obtain ⟨s,rfl⟩ := lx
  obtain ⟨t,rfl⟩ := la
  simp [List.take_append_of_le_length h]

theorem take_seg (W : List α) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ W.length) :
    W.take i ++ seg W i j = W.take j := by
  have e : W.take i = (W.take j).take i := by rw [List.take_take, Nat.min_eq_left hij]
  rw [e]
  exact List.take_append_drop _ _

end Lists

section AnchCore
variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))

theorem facing_mono' {X G raw raw' : Wd m} (f : LayoutAnchors.Facing T X G raw)
    (le : raw'.length ≤ raw.length) : LayoutAnchors.Facing T X G raw' := by
  obtain ⟨P,u,S,D,tr,gg,ds,j,x₀,a₀,vv,L₀,L',D₁,D₂,D₃,v',E₁,E₂,E₃,R,Sr,ha,hl,hvv,h2,ty,hE,c1,c2⟩ := f
  have h : D.length+raw'.length ≤ D.length+raw.length := by omega
  refine ⟨P,u,S,D,tr,gg,ds,j,x₀,a₀,vv,L₀,L',D₁,D₂,D₃,v',E₁,E₂,E₃,R,Sr,ha,hl,hvv,h2,ty,hE,by omega,?_⟩
  have := congrArg (List.take (D.length+raw'.length)) c2
  simpa only [List.take_take,Nat.min_eq_left h,Nat.min_eq_right h] using this

theorem seg_sub_pat {Y w G a : Wd m} (D : PatD (ctxR T) Y w G a) {Z : Wd m} {p K i j : ℕ}
    (hij : i+j ≤ K) (sp : seg Z p (p+(Pat Y w K).length) = Pat Y w K)
    (hz : p+(Pat Y w K).length ≤ Z.length) :
    seg Z (p+i*Y.length) (p+i*Y.length+(Pat Y w j).length) = Pat Y w j := by
  have e := L718.eq_of_seg sp hz
  obtain ⟨R₂,h⟩ := Inert.pat_window D.eq hij e
  have s := GapMid.seg_eq h
  have l : (Z.take p ++ GapMid.pw Y i).length = p+i*Y.length := by
    simp only [List.length_append, List.length_take, length_pw]; omega
  rwa [l] at s

theorem inner_excl (ax : (ctxR T).Axioms) {Z P u Dg : Wd m} {pp e b : ℕ} {v : Wd m}
    (guard : OccAt (ctxR T) 58 Z P.length u) (gg : Z.take pp = P ++ u ++ Dg)
    (ds : S47.Short (ctxR T) 11 Dg) (band : S47.Short (ctxR T) 13 (seg Z pp e))
    (ppe : pp ≤ e) (ez : e ≤ Z.length)
    (occ : OccAt (ctxR T) 58 Z b v) (later : P.length < b) (ends : b+v.length ≤ e) : False := by
  have gl := congrArg List.length gg
  simp only [List.length_append, List.length_take] at gl
  have dseg : seg Z (P.length+u.length) pp = Dg := by
    show (Z.take pp).drop (P.length+u.length) = Dg
    rw [gg]
    exact List.drop_left' (by simp)
  obtain ⟨c,hc,fc,big⟩ := occ.root
  have ws : S47.Short (ctxR T) (11+13) (seg Z (P.length+u.length) e) := by
    rw [←GapMid.seg_append Z (by omega : P.length+u.length ≤ pp) ppe ez, dseg]
    exact ds.append band
  rw [L718.seg_eq_win] at ws
  have := guard_entry_bound11 T ax guard occ later hc fc ws ends ez
  omega

theorem two_marks_excl (ax : (ctxR T).Axioms) {Y w G a : Wd m} (D : PatD (ctxR T) Y w G a)
    {Z : Wd m} {x b : ℕ} {v : Wd m}
    (sp : seg Z x (x+(Pat Y w 1).length) = Pat Y w 1) (occ : OccAt (ctxR T) 58 Z b v)
    (lo : b ≤ x) (hi : x+(Pat Y w 1).length ≤ b+v.length) : False := by
  obtain ⟨c,hc,fc,_⟩ := occ.root
  apply not_fraction ax D le_rfl hc
  rw [← sp]
  exact occ_segment occ fc lo hi (by omega)

theorem sep_mark (ax : (ctxR T).Axioms) {Y w G a : Wd m} (D : PatD (ctxR T) Y w G a) :
    (ctxR T).Sep w ∧ (ctxR T).Sep Y ∧ ∃ a ∈ (ctxR T).Root, GapMid.pw a 11 <:+: w := by
  obtain ⟨l,s,hpow⟩ := D.pow
  have sw : (ctxR T).Sep w := by
    rw [← hpow]
    exact Blk.sep_of_pow (C:=ctxR T) (show (ctxR T).S ≤ (ctxR T).τ from le_rfl) D.root
  refine ⟨sw, sep_mono sw (by rw [D.eq]; exact (List.prefix_append _ _).isInfix), a, D.root, ?_⟩
  have h : (List.replicate (ctxR T).τ a).flatten <:+: w := ⟨l,s,hpow⟩
  rw [ctxR_τ] at h
  exact h

theorem guard_common {X A L P u S : Wd m} (lx : L <+: X) (la : L <+: A)
    (o : (ctxR T).LongOcc 58 X P u S) (emin : P.length+u.length < L.length) :
    OccAt (ctxR T) 58 A P.length u := by
  obtain ⟨r,rr⟩ := lx
  obtain ⟨t,tt⟩ := la
  rw [←rr] at o
  obtain ⟨S',h⟩ := L519.longOcc_common_prefix (R':=t) o emin
  exact ⟨P,S',tt ▸ h,rfl⟩

theorem anch_three_core (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 413 ≤ n)
    {X A L Y w G a : Wd m} {pp p e f : ℕ}
    (scan : X ∈ S47.SCan (ctxR T) ((n:ℚ)-126)) (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (facing : LayoutAnchors.Facing T X (X.take pp) (seg X pp e))
    (D : PatD (ctxR T) Y w G a) (lx : L <+: X) (la : L <+: A)
    (marks : seg X p (p+(Pat Y w 2).length) = Pat Y w 2) (lo : pp ≤ p)
    (room : p+(Pat Y w 2).length ≤ e) (eL : e ≤ L.length) (ef : e ≤ f) (fX : f ≤ X.length)
    (band : S47.Short (ctxR T) 13 (seg X pp f))
    (escape : ∀ b v, OccAt (ctxR T) 58 X b v → p+Y.length < b → b < p+Y.length+w.length →
      f < b+v.length → False) : False := by
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨P,u,S,Dg,tr,gg,ds,ref⟩ := facing
  have eX := lx.length_le
  have eA := la.length_le
  have yp := D.ypos
  have wy := D.w_le
  have len2 := length_pat Y w 2
  have len1 := length_pat Y w 1
  have len0 := length_pat Y w 0
  have wp : 0 < w.length := by
    have := D.t_le; have := (ax.root_primitive _ D.root).length_pos; rw [ctxR_τ] at *; omega
  have gl : (X.take pp).length = pp := by rw [List.length_take]; omega
  have gl' := congrArg List.length gg
  simp only [List.length_append] at gl'
  have m0 := seg_sub_pat T D (i:=0) (j:=0) (by omega) marks (by omega)
  have m1 := seg_sub_pat T D (i:=1) (j:=1) (by omega) marks (by omega)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at m0 m1
  have p0 : Pat Y w 0 = w := by simp [GapMid.Pat, GapMid.pw]
  have p1 : Pat Y w 1 = Y ++ w := by simp [GapMid.Pat, GapMid.pw]
  rw [p0] at m0
  obtain ⟨sw,sy,inY⟩ := sep_mark T ax D
  have g : OccAt (ctxR T) 58 X P.length u := ⟨P,S,tr.1,rfl⟩
  have gA := guard_common T lx la tr.1 (by omega)
  have tA : A.take pp = X.take pp := (take_common lx la (by omega)).symm
  have bandA : S47.Short (ctxR T) 13 (seg A pp e) := by
    rw [← common_seg lx la eL]; exact band.infix (seg_sub _ le_rfl ef)
  have m1A : seg A (p+Y.length) (p+Y.length+(Pat Y w 1).length) = Pat Y w 1 := by
    rw [← common_seg lx la (by omega)]; exact m1
  have hz : X.take pp ++ seg X pp p ++ w = X.take (p+w.length) := by
    rw [take_seg X lo (by omega)]
    conv_lhs => rw [← m0]
    exact take_seg X (by omega) (by omega)
  have hzl : (X.take pp ++ seg X pp p ++ w).length = p+w.length := by
    rw [hz, List.length_take]; omega
  have hb : X.take p ++ Y ++ w = X.take (p+(Pat Y w 1).length) := by
    have m1' := seg_sub_pat T D (i:=0) (j:=1) (by omega) marks (by omega)
    simp only [Nat.zero_mul, Nat.add_zero] at m1'
    have t := take_seg X (i:=p) (j:=p+(Pat Y w 1).length) (by omega) (by omega)
    rw [m1'] at t
    rw [List.append_assoc]
    rw [p1] at t ⊢
    exact t
  have hbl : (X.take p ++ Y ++ w).length = p+Y.length+w.length := by
    rw [hb, List.length_take]; omega
  apply LayoutAnchors.fixed_one T spec odd hn scan can tr gg ref inY (E:=seg X pp p)
    (by rw [hz]; exact List.take_prefix _ _) (by rw [hz, take_common lx la (by omega)]; exact List.take_prefix _ _)
    (by rw [GapMid.length_seg X lo (by omega), GapMid.length_seg X (by omega) (by omega)]; omega)
    (B:=X.take p ++ Y ++ w) (by rw [hb]; exact List.take_prefix _ _) (U:=X.take p) (F:=Y) (d:=w) rfl sy sw
    (by rw [List.length_take]; omega)
  · intro b v oc later
    rw [hbl]
    by_contra! hb'
    by_cases ends : b+v.length ≤ f
    · exact inner_excl T ax g gg ds band (by omega) fX oc later ends
    by_cases bp : b ≤ p+Y.length
    · exact two_marks_excl T ax D m1 oc bp (by omega)
    · exact escape b v oc (by omega) (by omega) (by omega)
  · intro b v oc later
    rw [hzl]
    by_contra! hb'
    by_cases ends : b+v.length ≤ e
    · exact inner_excl T ax gA (tA.trans gg) ds bandA (by omega) (by omega) oc later ends
    · exact two_marks_excl T ax D m1A oc (by omega) (by omega)

end AnchCore
end BurnsideOdd.CLUnprep
