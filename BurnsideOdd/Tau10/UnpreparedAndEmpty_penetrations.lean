import BurnsideOdd.Tau10.UnpreparedAndEmpty_blockletters

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def DeepCut (a : Layout w) (r : Bool) : Prop :=
  ∃ i, if r then start w i<(a.arm r).lo ∧ (a.arm r).lo+w.a₀.length<start w i+w.mark.length
       else start w i+w.a₀.length<(a.arm r).hi ∧ (a.arm r).hi<start w i+w.mark.length

private theorem deep_cuts {prep} (row : RealizedRow w prep) (floor : 377≤n)
    {l t z} (lg : l∈grid w) (tg : t∈grid w) (lt : l<t)
    (ll : start w l<row.a.bd 1) (lh : row.a.bd 1<start w l+w.mark.length)
    (tl : start w t<row.a.bd 5) (th : row.a.bd 5<start w t+w.mark.length)
    (ok : z<row.a.p.words.length) (side : SideBit s.val row.a.p.words[z])
    (left : (row.a.slot z).lo=(row.a.arm false).hi)
    (right : (row.a.slot z).hi=(row.a.arm true).lo) (r : Bool) : DeepCut row.a r := by
  let a := w.a₀++w.a₁
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have sh := FinWide.sideBit_short ax (by decide : 1≤10) le_rfl side
  have sep := mark_spacing w lt
  have bounds {i} (mem : i∈grid w) : w.q≤start w i ∧ start w i+w.mark.length≤stop w :=
    ⟨by unfold start;omega,(Finset.mem_filter.mp mem).2⟩
  have lb := bounds lg
  have tb := bounds tg
  have vl : (row.a.arm false).hi=row.a.bd 1 := by change visible w (row.a.bd 1)=row.a.bd 1;unfold visible;omega
  have vr : (row.a.arm true).lo=row.a.bd 5 := by change visible w (row.a.bd 5)=row.a.bd 5;unfold visible;omega
  have mark : w.mark=GapMid.pw a 10++w.a₀ := by change GapMid.pw a w.mm++_=_;rw [row.ten]
  have ml : w.mark.length=10*a.length+w.a₀.length := by rw [mark,List.length_append,GapMid.length_pw]
  have fm : FracPower a w.mark := by
    refine ⟨11,[],w.a₁,?_⟩
    rw [List.nil_append,mark,List.append_assoc];exact (S71d.pow_succ_eq' a 10).symm
  have cost {i x y} (ig : i∈grid w) (pos : x<y) (bx : row.a.bd 1≤x) (by' : y≤row.a.bd 5)
      (ix : start w i≤x) (iy : y≤start w i+w.mark.length) : y-x<10*a.length := by
    have inside := slot_read row.a z ok pos (left ▸ vl ▸ bx) (right ▸ vr ▸ by')
    have cut := S47.frac_sub fm (show seg (output w) x y <:+: w.mark by rw [←row.reads i ig];exact seg_sub _ ix iy)
    have limit := sh a w.pre.2.2.1.1 _ inside cut
    rwa [S71d.length_seg _ (iy.trans ((bounds ig).2.trans (window_segment w).2))] at limit
  cases r
  · refine ⟨l,?_⟩
    have c := cost lg lh le_rfl (by omega) ll.le le_rfl
    change start w l+w.a₀.length<(row.a.arm false).hi ∧ _
    rw [vl];omega
  · refine ⟨t,?_⟩
    have c := cost tg tl (by omega) le_rfl le_rfl th.le
    change start w t<(row.a.arm true).lo ∧ _
    rw [vr];omega

theorem u_deep_cut (floor : 377≤n) (row : RealizedRow w false) (r : Bool) : DeepCut row.a r := by
  have sp := (unprepared_data row).2
  have ps := sp.1
  obtain ⟨l,lg,t,tg,lt,ll,lh,tl,th⟩ := central_labels row
  apply deep_cuts row floor lg tg lt ll lh tl th (z:=1) (by simp [Spelling.words]) (parents_u sp).first rfl _ r
  change visible w (row.a.bd 2)=visible w (row.a.bd 5)
  simp [Layout.bd,Spelling.words,ps]

theorem e_deep_cut (floor : 377≤n) (row : RealizedRow w true) (e : ℕ)
    (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e))
    (slots : row.a.p=⟨row.a.cuts.left,[],[],row.a.cuts.middle,[],row.a.cuts.right⟩)
    (r : Bool) : DeepCut row.a r := by
  obtain ⟨l,lg,t,tg,lt,⟨ll,lh⟩,⟨tl,th⟩,_⟩ := empty_central row e key slots
  apply deep_cuts row floor lg tg lt ll lh tl th (z:=3) (by simp [Spelling.words])
    (parents_p floor (empty_data row e key).1).second _ _ r
  · change visible w (row.a.bd 3)=visible w (row.a.bd 1)
    simp [Layout.bd,Spelling.words,slots]
  · change visible w (row.a.bd 4)=visible w (row.a.bd 5)
    simp [Layout.bd,Spelling.words,slots]

end BurnsideOdd.TenRows.UnpreparedAndEmpty
