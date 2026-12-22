import BurnsideOdd.Tau10.EqualityRows_extraL
import BurnsideOdd.Tau10.EqualityRows_extraR
import BurnsideOdd.Tau10.EqualityRows_p6anchors

namespace BurnsideOdd.TenRows.EqualityRows

open WindowBranches RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {A B : Wd m}

theorem anchor_band {p} (r : RealizedRow w p) (floor : 377≤n) {c : Ordinary r.a.cuts r.a.ops.A r.a.ops.B}
    {j} (pa : PosAt c j) (raw : r.a.cuts.raw ≤ start w j)
    (ender : start w (j+4)+w.mark.length ≤ r.a.cuts.rawEnd) (d : Bool)
    (edge : if d then r.a.cuts.rawEnd≤stop w else w.q≤r.a.cuts.raw) :
    let a := r.a
    let Q := nearEdge a d
    Q+2*w.V.length≤(a.rawWord d).length ∧ S47.Short (ctxR s.val) 12 (seg (a.rawWord d) Q (Q+2*w.V.length)) := by
  have coords := raw_coordinates r.a.cuts
  have endraw : r.a.cuts.rawEnd=r.a.cuts.raw+(r.a.cuts.qq-r.a.cuts.pp) := rfl
  have end4 := pa.2.2.2.1
  have first := pa.2.2.1
  have z : start w (j+4)=start w j+4*w.V.length := by simp [start,Nat.add_mul];omega
  cases d
  · change _ ∧ S47.Short _ 12 (seg r.a.cuts.X r.a.cuts.pp (r.a.cuts.pp+2*w.V.length))
    change w.q≤r.a.cuts.raw at edge
    constructor
    · change r.a.cuts.pp+2*w.V.length≤r.a.cuts.X.length;omega
    · exact (stream_facts floor r.hypotheses.1 le_rfl (Nat.le_add_right ..) (by omega)
        (by unfold rawCut;omega) (by unfold rawCut;omega)).1
  · let t := r.a.cuts.X.length-r.a.cuts.qq
    change r.a.cuts.rawEnd≤stop w at edge
    have eq : stop w=w.q+10*w.V.length := rfl
    have ax := (hyps s.val (by omega) (by decide) (by omega)).1
    have ex := (stream_facts (g:=r.a.cuts) floor r.hypotheses.1 (a:=r.a.cuts.qq-2*w.V.length)
      (b:=r.a.cuts.qq) (by omega) (by omega) le_rfl (by unfold rawCut;omega) (by unfold rawCut;omega)).1
    constructor
    · change t+2*w.V.length≤(FreeGroup.invRev r.a.cuts.X).length;rw [FreeGroup.invRev_length];dsimp [t];omega
    · change S47.Short _ 12 (seg (FreeGroup.invRev r.a.cuts.X) t (t+2*w.V.length))
      rw [←ctxR_winv s.val,LayLarge.seg_winv _ _ (Nat.le_add_right ..) (by dsimp [t];omega)]
      dsimp [t]
      rw [show r.a.cuts.X.length-(r.a.cuts.X.length-r.a.cuts.qq+2*w.V.length)=r.a.cuts.qq-2*w.V.length by omega,
        show r.a.cuts.X.length-(r.a.cuts.X.length-r.a.cuts.qq)=r.a.cuts.qq by omega]
      exact LayoutOrdinary.short_winv ax ex

theorem mixed_marked_anchor (r : RealizedRow w true) (odd : n%2=1) (floor : 377≤n) (full : Full r.b)
    (kind : r.kind=.P) (sides : r.b.sides=2) (per : r.b.periodic=1)
    (d : Bool) (nc : ¬r.a.clipped d) (has : ((r.a.arm d).marks w).Nonempty) : False := by
  obtain ⟨c,on⟩ := Ordinary.on_row r floor full kind sides per
  obtain ⟨pos,j,pa,lraw,rraw⟩ := placed_five r floor full kind sides per on
  have tight := r.hypotheses.1
  have orig := original_visible r floor full kind sides per
  obtain ⟨⟨fL⟩,⟨fR⟩⟩ := c.both_factor_turns odd floor tight pos
  obtain ⟨ls,rs⟩ := both_scans85 odd floor tight c pos ⟨j,pa,lraw,rraw⟩ fL fR
  obtain ⟨ca,cb,_⟩ := c.selected
  obtain ⟨_,_,lx,ly⟩ := c.seam_lengths floor tight pos
  have loc := anchor_mark_location r on pa d nc has
  cases d
  · obtain ⟨P,u,S,D,S',guard,_,_,len,keep,_⟩ := original_guard_L c odd floor tight pos orig pa.1 pa.2.1 fL
    obtain ⟨_,wc⟩ := left_common c odd floor tight pos fL
    change 1≤j ∧ w.q≤r.a.cuts.raw ∧ r.a.cuts.raw≤start w (j-1) at loc
    have ⟨fit,stream⟩ := anchor_band r floor pa lraw rraw false loc.2.1
    have entry : EntryL r.a.cuts j := by
      intro i v occ hi he
      rw [Nat.sub_eq_zero_of_le loc.2.1,Nat.add_zero] at hi he
      have lim := anchor_outer_limit r floor full nc fit stream occ hi he.le
      change i+v.length≤r.a.cuts.pp at lim
      omega
    exact clip_conflict85 floor (scanX _) ls (commonL_X c) wc (factor_return85 fL odd floor ca lx ls)
      guard keep (marked_left odd floor tight c pos pa rraw loc.2 loc.1 fL guard len entry)
  · have nf : ¬(ctxR s.val).IsFrac (seg r.a.cuts.X r.a.cuts.pp r.a.cuts.qq) :=
      fun ⟨b,hb,fb⟩ => raw_not_fraction r floor hb fb
    obtain ⟨P,u,S,S',guard,qq,_,_,guardI,keep,_⟩ := original_guard_R c odd floor tight pos orig pa.1 pa.2.1 nf fR
    obtain ⟨_,wc⟩ := right_common c odd floor tight pos fR
    change start w (j+5)+w.mark.length≤r.a.cuts.rawEnd ∧ r.a.cuts.rawEnd≤stop w at loc
    have ⟨fit,stream⟩ := anchor_band r floor pa lraw rraw true loc.2
    have sx := GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) (scanX r.a.cuts)
    have seed : 11*c.reflectedRoot.length≤(inverseWord s c.y).length := by
      simpa [Ordinary.reflectedRoot,inverseWord,winv_length] using ly
    apply clip_conflict85 floor sx rs (commonR_X c) wc (factor_return85 fR odd floor
      (ordinary_inverse_can odd floor cb) seed rs) guardI keep
    apply marked_right odd floor tight c pos pa lraw loc (loc.1.trans loc.2) fR guard qq
    intro i v occ hi he
    have oc : OccAt (ctxR s.val) 53 (r.a.rawWord true) i v := by
      simpa [Layout.rawWord,inverseWord,ctxR_winv] using occ
    have lim := anchor_outer_limit r floor full nc fit stream oc hi he.le
    change i+v.length≤r.a.cuts.X.length-r.a.cuts.qq at lim
    have en : r.a.cuts.rawEnd=r.a.cuts.raw+(r.a.cuts.qq-r.a.cuts.pp) := rfl
    have z := marks_order (w:=w) (show j<j+5 by omega)
    have pq := (raw_coordinates r.a.cuts).1
    omega

theorem ordinary_mixed (odd : n%2=1) (floor : 377≤n) : PLeaf10 m n (.P,0,1,2,2,1,2) := by
  classical
  intro k s w r key
  have full := full_of_group r (Or.inr (Or.inl (by simp [ledger,key])))
  simp only [Budget.tuple,Prod.mk.injEq] at key
  obtain ⟨kind,_,clips,_,side,per,marks⟩ := key
  have ct := r.counts
  simp only [Budget.tuple,Prod.mk.injEq] at ct
  have count := ct.2.1
  have tot := ct.2.2.2.2.2
  have use (d : Bool) (p : 0<net r.trims d) : False := by
    by_cases cl : r.a.clipped d
    · by_cases other : 0<net r.trims (!d)
      · have nc : ¬r.a.clipped (!d) := by intro opp;cases d <;> simp_all [bit]
        apply mixed_marked_anchor r odd floor full kind side per (!d) nc
        exact Finset.card_pos.mp (by unfold net at other;omega)
      · exact specified_clip r odd floor full kind side per d cl (by cases d <;> simp at other <;> omega)
    · apply mixed_marked_anchor r odd floor full kind side per d cl
      exact Finset.card_pos.mp (by unfold net at p;omega)
  by_cases positive : 0<net r.trims false
  · exact use false positive
  · exact use true (by omega)

theorem p6P (odd : n%2=1) (floor : 377≤n) : PGroup10 m n .p6P := by
  intro z hz
  simp only [ledger,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact ordinary_mixed odd floor
  · exact ordinary_two_anchors odd floor

end BurnsideOdd.TenRows.EqualityRows
