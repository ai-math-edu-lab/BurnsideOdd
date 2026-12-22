import BurnsideOdd.Tau10.UnpreparedAndEmpty_lapcut
import BurnsideOdd.Tau10.UnpreparedAndEmpty_eread

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D S47h WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def gridLap (w : WindowBranches.Window s) (r : Bool) := if r then w.G++w.mark else w.mark++w.G

theorem lap_period {prep} (floor : 377≤n) (row : RealizedRow w prep) (r : Bool)
    {c : Wd m} (hc : c∈(ctxR s.val).Root) (fl : FracPower c (facing r (gridLap w r))) :
    c.length<10*(w.a₀++w.a₁).length ∧
    (c.length=(w.a₀++w.a₁).length → w.G=[]) := by
  let ax := (hyps s.val (by omega) (by decide) (by omega)).1
  let t := facing r c
  let a := w.a₀++w.a₁
  have rt : t∈(ctxR s.val).Root := by cases r;exact hc;exact (by simpa [t,facing,ctxR_winv] using ax.root_inv _ hc)
  have f : FracPower t (gridLap w r) := by cases r;exact fl;simpa [t,facing] using fracPower_invRev fl
  have sz : t.length=c.length := by cases r <;> simp [t,facing]
  have fm := S47.frac_sub f (show w.mark <:+: gridLap w r by cases r;exact (List.prefix_append _ _).isInfix;exact (List.suffix_append _ _).isInfix)
  have ha : a∈(ctxR s.val).Root := w.pre.2.2.1.1
  have mark : w.mark=GapMid.pw a 10++w.a₀ := by change GapMid.pw a w.mm++_=_;rw [row.ten]
  have tenth := S47.frac_sub fm (mark ▸ (List.prefix_append _ _).isInfix)
  have up := length_lt_of_cor_4_6 (fun i => ax.cor_4_6 a ha _ (ax.root_rotate t rt i)) tenth
  change t.length<10*a.length at up
  refine ⟨by change c.length<10*a.length;omega,fun eq => ?_⟩
  have ft : FracPower a (GapMid.pw a 10) := ⟨10,List.infix_refl _⟩
  obtain ⟨i,rot⟩ := common_frac_power (ax.root_primitive _ rt) (ax.root_primitive _ ha) tenth ft (by
    change c.length=a.length at eq;rw [sz,eq,Nat.gcd_self,GapMid.length_pw];omega)
  have ff : FracPower a (gridLap w r) := rot ▸ S71b.fracPower_rotate (ax.root_primitive _ rt).length_pos f i
  rcases w.pre.2.2.1.2.2.2.2 with g|mx
  · exact g
  · cases r
    · exact (mx.2 [] w.G List.nil_suffix (List.prefix_refl _) (by simpa [gridLap] using ff)).2
    · exact (mx.2 w.G [] (List.suffix_refl _) List.nil_prefix (by simpa [gridLap] using ff)).1

theorem turn_donor_fraction (floor : 377≤n) {P c d U v Y D Y₀ : Wd m}
    (turn : TurnG (ctxR s.val) (P++(GapMid.pw c 80++d)++U) ((ctxR s.val).can (P++v++U)) P (GapMid.pw c 80++d) U c v)
    (bare : FreeGroup.invRev Y <+: v) (yd : Y=Y₀++D) (proper : d.length<c.length) : FracPower c Y₀ := by
  have cv := turn.compl.resolve_right (fun hi => by
    have len := hi.length
    have fl := Nat.mul_le_mul_right c.length floor
    change (GapMid.pw c 80++d).length=n*c.length+_ at len
    simp only [List.length_append,GapMid.length_pw] at len;omega)
  have vp : v <+: GapMid.pw (winv (ctxR s.val).inv c) n := ⟨_,cv.append_winv⟩
  rw [ctxR_winv] at vp
  have invY : FracPower (FreeGroup.invRev c) (FreeGroup.invRev Y) := ⟨n,bare.isInfix.trans vp.isInfix⟩
  exact S47.frac_sub (show FracPower c Y by simpa using fracPower_invRev invY) (yd ▸ (List.prefix_append _ _).isInfix)

end BurnsideOdd.TenRows.UnpreparedAndEmpty
