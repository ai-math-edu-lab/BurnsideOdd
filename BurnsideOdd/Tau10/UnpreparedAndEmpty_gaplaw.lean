import BurnsideOdd.Tau10.UnpreparedAndEmpty_donorspan
import BurnsideOdd.Tau10.UnpreparedAndEmpty_armcost

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71d GapMid Sp12D S47h WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def GapLaw (a : Layout w) (r : Bool) (P : Wd m) : Prop :=
  ∀ {c b U}, c∈(ctxR s.val).Root → a.operand (!r)=P++b++U → (ctxR s.val).MaxOcc P b U → FracPower c b →
    c.length<10*(w.a₀++w.a₁).length ∧ (c.length=(w.a₀++w.a₁).length → w.G=[]) ∧
    w.G.length+w.a₀.length<c.length ∧ FracPower c (facing r w.mark) ∧
    ∀ {d J : Wd m}, w.G≠[] → d.length=(w.a₀++w.a₁).length → FracPower c J → FracPower d J →
        J.length≤10*d.length+w.a₀.length

theorem gap_law_of_turn {prep} (floor : 377≤n) (row : RealizedRow w prep) (r : Bool)
    (deep : DeepCut row.a r) (alive : arms row.a=2) {P c d U v Y F Y₀ D : Wd m} {mm i j : ℕ}
    (hc : c∈(ctxR s.val).Root) (pd : d <+: c) (many : 31≤mm)
    (word : row.a.operand (!r)=P++(GapMid.pw c mm++d)++U)
    (mx : (ctxR s.val).MaxOcc P (GapMid.pw c mm++d) U)
    (turn : TurnG (ctxR s.val) (P++(GapMid.pw c 80++d)++U) ((ctxR s.val).can (P++v++U)) P (GapMid.pw c 80++d) U c v)
    (bare : FreeGroup.invRev Y <+: v) (mi : i∈(row.a.arm r).marks w) (mj : j∈(row.a.arm r).marks w)
    (adj : if r then i=j+1 else j=i+1) (beg : F.length<(readerMark row.a r i).hi)
    (arm : armPrefix row.a r=F++Y₀) (yd : Y=Y₀++D) (proper : d.length<c.length) : GapLaw row.a r P := by
  obtain ⟨fblock,crop⟩ := donor_span row floor r deep alive mi mj adj beg arm (turn_donor_fraction floor turn bare yd proper) hc
  have fl : FracPower c (facing r (gridLap w r)) := by
    apply S47.frac_sub fblock
    cases r
    · exact ⟨w.G,[],by simp [facing,gridLap,List.append_assoc]⟩
    · exact ⟨FreeGroup.invRev w.G,[],by simp [facing,gridLap,FreeGroup.invRev_append,List.append_assoc]⟩
  obtain ⟨up,eqGap⟩ := lap_period floor row r hc fl
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  intro p b V hp form maxB fb
  obtain ⟨_,eq,_⟩ := (ctxR s.val).maxOcc_eq_of_start word form mx maxB rfl
  subst b
  have fc : FracPower c (GapMid.pw c mm++d) := fracPower_block mm pd
  have len : 31*c.length≤(GapMid.pw c mm++d).length := by
    rw [List.length_append,GapMid.length_pw];exact (Nat.mul_le_mul_right _ many).trans (Nat.le_add_right ..)
  have same := ax.root_length_eq hc hp fc fb (by change 11*c.length≤_;omega)
  obtain ⟨k,rot⟩ := common_frac_power (ax.root_primitive _ hc) (ax.root_primitive _ hp) fc fb (by omega)
  have fm : FracPower c (facing r w.mark) := by
    apply S47.frac_sub fl
    cases r
    · exact (List.prefix_append _ _).isInfix
    · simp only [facing,gridLap,ite_true,FreeGroup.invRev_append]
      exact (List.prefix_append _ _).isInfix
  refine ⟨by omega,fun eq => eqGap (same.symm.trans eq),by omega,rot ▸ S71b.fracPower_rotate (ax.root_primitive _ hc).length_pos fm k,?_⟩
  intro t J gap width jc jt
  rw [rot] at jc
  exact blocked_receiver_bound row r gap width (ax.root_primitive _ hc).length_pos (by omega) fblock (frac_rotate k jc) jt

theorem u_gap_law (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w false) (r : Bool)
    (site : UDonor row.a r) : GapLaw row.a r (beforeTail row.a (!r)) := by
  obtain ⟨c,hc,mm,d,U,v,Y,pd,mx,many,tw,proper,turn,_,_,_,bare,_,F,Y₀,j,mj,arm,yd,_,_,⟨i,mi,adj,beg⟩,_⟩ :=
    unprepared_ray_incident odd floor row r site
  let o := !r
  let dec := s.val.dec (k+1) row.a.ops.A row.a.ops.B
  obtain ⟨_,_,aw,bw,_⟩ := (unprepared_data row).2
  have word : row.a.operand o=beforeTail row.a o++dec.X := by
    cases r
    · change FreeGroup.invRev row.a.ops.B=_
      rw [bw];simp [o,beforeTail,dec,FreeGroup.invRev_append]
    · exact aw
  rw [show dec.X=_ from tw,←List.append_assoc] at word
  have alive := (congrArg (fun q : Tuple => q.2.2.1) row.counts).symm.trans (unprepared_tally row).2.1
  intro p b V hp form maxB fb
  exact gap_law_of_turn floor row r (u_deep_cut floor row r) alive hc pd many word mx turn bare mi mj adj beg arm yd proper hp form maxB fb

theorem u_price_contradiction (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w false)
    (r : Bool) (site : UDonor row.a r) (anch : ¬row.a.clipped (!r)) (guard : VisibleGuard row.a r) : False := by
  have read := anchored_read odd floor row site anch guard
  obtain ⟨Q,u,R,d,c,b,U,oc,hd,fu,_,word,lo,hi,dl,dh,on,alt⟩ := visible_arm_price_line floor row r site anch read
  let j := Q.length+u.length-(beforeTail row.a (!r)).length
  obtain ⟨hc,mx,fb,fd,inside⟩ := on
  obtain ⟨up,eqGap,crop,_,block⟩ := u_gap_law odd floor row r site hc word mx fb
  have al : (forwardMark w r).length=(w.a₀++w.a₁).length := by cases r <;> simp [forwardMark,Nat.add_comm]
  rcases alt with ⟨eq,price⟩|⟨_,width,price⟩
  · rw [eqGap (eq.trans al),List.length_nil] at price;omega
  · have gap : w.G≠[] := by rintro h;rw [h,List.length_nil] at price;omega
    have bound := block gap (width.trans al) (S47.frac_sub fb (List.take_prefix j b).isInfix) fd
    rw [List.length_take,Nat.min_eq_left (show j≤b.length from inside.le)] at bound
    change 53*d.length<33*d.length+w.G.length+j at price
    omega

end BurnsideOdd.TenRows.UnpreparedAndEmpty
