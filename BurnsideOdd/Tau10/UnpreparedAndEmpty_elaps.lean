import BurnsideOdd.Tau10.UnpreparedAndEmpty_eprice
import BurnsideOdd.Tau10.UnpreparedAndEmpty_eleaf

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71d GapMid WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem counted_remaining (odd : n%2=1) (floor : 377≤n) (row : RealizedRowX w true)
    (e : ℕ) (small : e≤1) (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e)) : False := by
  obtain ⟨r,e₁,e₂,tri,slots,c,hc,mm,d,U,v,Y,pd,mx,many,word,proper,turn,cost,bare,F,Y₀,j,mj,arm,yd,large,⟨i,mi,adj,beg⟩,rest⟩ :=
    counted_ray_incident odd floor row e key
  have ray : ERayFor row r e₁ e₂ := ⟨c,hc,mm,d,U,v,Y,pd,mx,many,word,proper,turn,cost,bare,F,Y₀,j,mj,arm,yd,rest⟩
  have prefixData := counted_prefix_at odd floor row r e₁ e₂ tri slots ray
  have prot := counted_protection_at odd floor row e key r e₁ e₂ slots prefixData
  have alive : arms row.a=2 := (congrArg (fun q : Tuple => q.2.2.1) row.counts).symm.trans (congrArg (fun q : Key => q.2.2.2.1) key)
  by_cases cl : row.a.clipped (!r)
  · have clips := (congrArg (fun q : Tuple => q.2.1) row.counts).symm.trans (congrArg (fun q : Key => q.2.2.1) key)
    change bit (row.a.clipped false)+bit (row.a.clipped true)=e at clips
    have anc : ¬row.a.clipped r := by
      intro opp
      cases r <;> simp only [Bool.not_true,Bool.not_false] at cl <;> simp [cl,opp,bit] at clips <;> omega
    have one : e=1 := by cases r <;> simp_all [bit]
    have card : net row.trims r=((row.a.arm r).marks w).card := by simp [net,debit,anc]
    have pn := Finset.card_pos.mpr ⟨j,mj⟩
    have caps := other_cap row.a odd floor row.hypotheses.1 (original_p row.a (empty_data row.toRealizedRow e key).1)
      alive row.trims r anc (by omega) (empty4_readers floor (empty_data row.toRealizedRow e key).1)
    rw [if_pos cl] at caps
    have ac := row.armCap r
    rw [if_neg anc] at ac
    have sum := (congrArg (fun q : Tuple => q.2.2.2.2.2) row.counts).symm.trans (congrArg (fun q : Key => q.2.2.2.2.2.2) key)
    change net row.trims false+net row.trims true=2+2*e at sum
    have both : net row.trims r+net row.trims (!r)=4 := by cases r <;> simp only [Bool.not_false,Bool.not_true] <;> omega
    have md : 1<((row.a.arm r).marks w).card := by omega
    have mark := clip_mark_at floor row e key r e₁ e₂ tri slots prot cl (by omega) md
    exact counted_clip_excluded_at odd floor row e key r e₁ e₂ prot slots cl md
      (counted_edge_at odd floor row e key r e₁ e₂ prot slots cl mark)
  · have law : GapLaw row.a r (prepFront row.a.cuts e₁ e₂ (!r)) := by
      intro p b V hp form maxB fb
      exact gap_law_of_turn floor row.toRealizedRow r (e_deep_cut floor row.toRealizedRow e key slots r) alive
        hc pd many word mx turn bare mi mj adj beg arm yd proper hp form maxB fb
    have guard := prepared_shared odd floor row.toRealizedRow e key slots r prot cl (fun right => by
      rw [right] at cl
      exact selected_position row floor ((EqualityRows.live_edits row.toRealizedRow (counted_full _ e key).1).2 cl).2)
    obtain ⟨Q,u,R,t,p,b,U',oc,ht,fu,_,hp,form,maxB,fb,price,cover,lo,hi,dl,dh,fd,_,inside⟩ :=
      prepared_read_bounds odd floor row.toRealizedRow e key slots tri prot cl guard
    obtain ⟨_,eq,_⟩ := (ctxR s.val).maxOcc_eq_of_start word form mx maxB rfl
    have fc : FracPower c b := eq ▸ fracPower_block mm pd
    have len : 31*c.length≤b.length := by rw [←eq,List.length_append,GapMid.length_pw];exact (Nat.mul_le_mul_right _ many).trans (Nat.le_add_right ..)
    have ax := (hyps s.val (by omega) (by decide) (by omega)).1
    have same := ax.root_length_eq hc hp fc fb (by change 11*c.length≤b.length;omega)
    exact e_price_contradiction floor row r alive law oc ht fu hp form maxB fb price cover lo hi dl dh fd inside (by omega)

theorem e_mixed (odd : n%2=1) (floor : 377≤n) : ELeaf10X m n (.E,1,1,2,1,0,4) :=
  fun _ _ _ row key => counted_remaining odd floor row 1 (by decide) key

theorem e_anchors (odd : n%2=1) (floor : 377≤n) : ELeaf10X m n (.E,2,0,2,1,0,2) :=
  fun _ _ _ row key => counted_remaining odd floor row 0 (by decide) key

end BurnsideOdd.TenRows.UnpreparedAndEmpty
