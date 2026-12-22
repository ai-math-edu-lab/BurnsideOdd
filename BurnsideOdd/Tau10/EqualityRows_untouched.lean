import BurnsideOdd.Tau10.EqualityRows_clearl
import BurnsideOdd.Tau10.EqualityRows_clearr

namespace BurnsideOdd.TenRows.EqualityRows

open WindowBranches RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {A B : Wd m}

theorem untouched {p} (r : RealizedRow w p) (d : Bool) (clip : r.a.clipped d)
    (many : 2≤net r.trims d) :
    ∃ i, i ∈ (r.a.arm d).marks w ∧
      (if d then start w i+w.mark.length ≤ (r.a.arm d).hi-r.trims.outer d
       else (r.a.arm d).lo+r.trims.outer d ≤ start w i) := by
  let arm := (r.a.arm d).marks w
  let deb := debit r.trims d
  let free := arm \ deb
  have lo : 2≤free.card := le_trans many (by
    change arm.card-deb.card≤(arm \ deb).card
    have h := Finset.card_sdiff_add_card_inter arm deb
    have := Finset.card_le_card (Finset.inter_subset_right : arm ∩ deb ⊆ deb)
    omega)
  let f := free.orderEmbOfCardLe (k:=2) lo
  have both (u : Fin 2) := Finset.mem_sdiff.mp (show f u ∈ free from Finset.orderEmbOfCardLe_mem ..)
  have lt : f 0<f 1 := f.strictMono (by decide)
  have gap := marks_order (w:=w) lt
  obtain ⟨a,na⟩ := both 0
  obtain ⟨b,nb⟩ := both 1
  obtain ⟨ga,la,ha⟩ := Finset.mem_filter.mp a
  obtain ⟨gb,lb,hb⟩ := Finset.mem_filter.mp b
  cases d
  · refine ⟨_,b,?_⟩
    change (r.a.arm false).lo+r.trims.outer false ≤ start w (f 1)
    by_contra! too
    apply na
    change _ ∈ debit r.trims false
    rw [debit,if_pos clip]
    exact Finset.mem_filter.mpr ⟨ga,la,by change start w (f 0)+w.mark.length ≤ (r.a.arm false).lo+_;omega⟩
  · refine ⟨_,a,?_⟩
    change start w (f 0)+w.mark.length ≤ (r.a.arm true).hi-r.trims.outer true
    by_contra! too
    apply nb
    change _ ∈ debit r.trims true
    rw [debit,if_pos clip]
    exact Finset.mem_filter.mpr ⟨gb,by change (r.a.arm true).hi-_ ≤ start w (f 1);omega,hb⟩

theorem outer_limits {p} (r : RealizedRow w p) {d : Bool} (clip : r.a.clipped d)
    {i v} (o : OccAt (ctxR s.val) 53 (r.a.rawWord d) i v) (before : i<r.a.armOrigin d)
    {z : ℕ} (clear : r.a.armOrigin d+r.trims.outer d ≤ z)
    (inside : z < r.a.armOrigin d+(r.a.arm d).size) : i+v.length ≤ z := by
  by_contra! passed
  obtain ⟨P,S,occ,idx⟩ := o
  let l := min (r.a.armOrigin d+(r.a.arm d).size) (P.length+v.length)-r.a.armOrigin d
  have eq : P.length=i := idx
  have ev : r.a.entry d false l := by
    refine ⟨false,P,v,S,occ,⟨by omega,by omega⟩,?_,?_⟩
    · dsimp [l];rw [max_eq_left (a:=r.a.armOrigin d) (b:=P.length) (by omega)]
    · dsimp [l];omega
  have cap := (r.trims.maxOuter d clip).2 l ev
  dsimp [l] at cap
  omega

theorem cut_arms {p} (r : RealizedRow w p) {c : Ordinary r.a.cuts r.a.ops.A r.a.ops.B}
    (on : Ordinary.OnRow r.a c) {j} (pa : PosAt c j) :
    r.a.bd 1=rawCut r.a.cuts c.l ∧ r.a.bd 5=rawCut r.a.cuts c.e := by
  change r.a.p=_ at on
  have ls := c.recut_lengths
  have hi := pa.2.1
  constructor
  · calc _=project r.a.cuts c.l := by simp [Layout.bd,Spelling.words,on,Ordinary.l]
         _=_ := by unfold project rawCut;rw [min_eq_left (by omega)]
  · calc _=project r.a.cuts c.e := by simp [Layout.bd,Spelling.words,on,Ordinary.e,Ordinary.p,Ordinary.d,Ordinary.l,Nat.add_assoc]
         _=_ := by unfold project rawCut;rw [min_eq_left hi.le]

open private bd0 bd6 from BurnsideOdd.Tau10.EqualityRows_edges in
theorem left_entry {p} (r : RealizedRow w p) {c : Ordinary r.a.cuts r.a.ops.A r.a.ops.B}
    (on : Ordinary.OnRow r.a c) {j} (pa : PosAt c j) (clip : r.a.clipped false) (many : 2≤net r.trims false) :
    1≤j ∧ EntryL r.a.cuts j := by
  have b := (cut_arms r on pa).1
  change r.a.cuts.raw<w.q ∧ w.q<r.a.bd 1 at clip
  have delta := pa.2.2.2.2.1
  have last := pa.2.2.2.1
  have lim := (marks_order (w:=w) (show j<j+4 by omega))
  have vpos := mark_positive (w:=w)
  have sp : (r.a.arm false).lo=w.q ∧ (r.a.arm false).hi=rawCut r.a.cuts c.l := by
    change visible w (r.a.bd 0)=_ ∧ visible w (r.a.bd 1)=_
    rw [bd0,b]
    rw [b] at clip
    change start w j < rawCut r.a.cuts c.l ∧ rawCut r.a.cuts c.l < start w j+w.mark.length at delta
    change _ ≤ stop w at last
    unfold visible;constructor <;> omega
  obtain ⟨h,m,t⟩ := untouched r false clip many
  obtain ⟨_,lo,hi⟩ := Finset.mem_filter.mp m
  change start w h+w.mark.length ≤ (r.a.arm false).hi at hi
  have hj : h<j := by
    by_contra! ge
    have z := Nat.mul_le_mul_right w.V.length ge
    have le : start w j ≤ start w h := by unfold start;omega
    rw [sp.2] at hi;omega
  have zj := Nat.mul_le_mul_right w.V.length (show h≤j-1 by omega)
  have le : start w h≤start w (j-1) := by unfold start;omega
  have near := marks_order (w:=w) (show j-1<j by omega)
  change (r.a.arm false).lo+r.trims.outer false≤start w h at t
  rw [sp.1] at t
  refine ⟨by omega,?_⟩
  intro i v occ before _
  have org : r.a.armOrigin false = r.a.cuts.pp+(w.q-r.a.cuts.raw) := by simp [Layout.armOrigin,sp.1]
  apply outer_limits r (d:=false) clip (show OccAt _ 53 (r.a.rawWord false) i v from occ) (by rw [org];exact before)
  · rw [org];omega
  · rw [org,Span.size,sp.1,sp.2];omega

open private bd0 bd6 from BurnsideOdd.Tau10.EqualityRows_edges in
theorem right_entry {p} (r : RealizedRow w p) {c : Ordinary r.a.cuts r.a.ops.A r.a.ops.B}
    (on : Ordinary.OnRow r.a c) {j} (pa : PosAt c j) (lr : r.a.cuts.raw ≤ start w j)
    (clip : r.a.clipped true) (many : 2≤net r.trims true) :
    start w (j+5)+w.mark.length≤stop w ∧ EntryR r.a.cuts j := by
  have b := (cut_arms r on pa).2
  change r.a.bd 5<stop w ∧ stop w<r.a.cuts.rawEnd at clip
  have cross := pa.2.2.2.2.2.2.2.2.2
  have sp : (r.a.arm true).lo=rawCut r.a.cuts c.e ∧ (r.a.arm true).hi=stop w := by
    change visible w (r.a.bd 5)=_ ∧ visible w (r.a.bd 6)=_
    rw [b,bd6]
    have le := marks_order (w:=w) (show j<j+4 by omega)
    have low := pa.2.2.1
    rw [b] at clip
    change start w (j+4)<rawCut r.a.cuts c.e ∧ rawCut r.a.cuts c.e<start w (j+4)+w.mark.length at cross
    unfold visible;constructor <;> omega
  obtain ⟨h,m,t⟩ := untouched r true clip many
  obtain ⟨_,lo,hi⟩ := Finset.mem_filter.mp m
  change (r.a.arm true).lo≤start w h at lo
  change start w h+w.mark.length≤(r.a.arm true).hi at hi
  rw [sp.1] at lo
  rw [sp.2] at hi
  have lt : j+4<h := by
    by_contra! ge
    have z := Nat.mul_le_mul_right w.V.length ge
    have le : start w h≤start w (j+4) := by unfold start;omega
    omega
  have z := Nat.mul_le_mul_right w.V.length (show j+5≤h by omega)
  have le : start w (j+5)≤start w h := by unfold start;omega
  change start w h+w.mark.length≤(r.a.arm true).hi-r.trims.outer true at t
  rw [sp.2] at t
  have vp := mark_positive (w:=w)
  have width := mark_width (w:=w)
  have gap := marks_order (w:=w) (show j+4<j+5 by omega)
  have before5 := marks_order (w:=w) (show j<j+5 by omega)
  have span := raw_coordinates r.a.cuts

  have endraw : r.a.cuts.rawEnd=r.a.cuts.raw+(r.a.cuts.qq-r.a.cuts.pp) := rfl
  have sl : w.q≤stop w := Nat.le_add_right ..
  change r.a.cuts.raw≤start w j at lr
  have sz : w.q+10*w.V.length=stop w := rfl
  refine ⟨by omega,?_⟩
  intro i v occ before _
  have org : r.a.armOrigin true=r.a.cuts.X.length-(r.a.cuts.pp+(stop w-r.a.cuts.raw)) := by simp [Layout.armOrigin,sp.2]
  have oc : OccAt (ctxR s.val) 53 (r.a.rawWord true) i v := by
    simpa [Layout.rawWord,inverseWord,ctxR_winv] using occ
  apply outer_limits r (d:=true) clip oc (by rw [org];exact before)
  · rw [org];omega
  · rw [org,Span.size,sp.1,sp.2];omega

end BurnsideOdd.TenRows.EqualityRows
