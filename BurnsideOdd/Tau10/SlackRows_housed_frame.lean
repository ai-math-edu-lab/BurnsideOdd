import BurnsideOdd.Tau10.SlackRows_incident
import BurnsideOdd.Tau10.SlackRows_protected
import BurnsideOdd.Tau10.EqualityRows_equalityF

namespace BurnsideOdd.TenRows.SlackRows

open Classical RankCtx RankR Ind S71d GapMid WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem reflected_guard (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (floor : 377≤n) : ∃ P u S, Turned s.val (tieCR s.val) (EqualityRows.inverseWord s r.a.cuts.X) P u S ∧
      P.length≤r.a.cuts.X.length-r.a.cuts.qq ∧ P++u <+: EqualityRows.inverseWord s r.a.ops.B := by
  have src := r.source
  rw [(parameters r key).1] at src
  obtain ⟨P,u,S,on,before,_⟩ := RowConstruction.guards r.a floor (RowConstruction.original_p _ src.2.2.2) true (both_arms r key).2
  have h := (interior_visible r key).2.1
  have sp := congrArg List.length r.a.spell
  simp only [Spelling.words,List.flatten_cons,List.flatten_nil,List.append_nil,List.length_append] at sp
  simp only [interior,List.length_append] at h
  have z := congrArg List.length on.1.1
  simp only [List.length_append] at z
  have keep := (List.suffix_of_suffix_length_le
    (show u++S <:+ r.a.cuts.X from ⟨P,by simpa only [List.append_assoc] using on.1.1.symm⟩)
    (RowConstruction.raw_ends r.a).2 (by rw [List.length_append];omega)).trans r.a.sharedR
  let inv := EqualityRows.inverseWord s
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have hyp := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) (EqualityRows.scanX r.a.cuts)
  refine ⟨inv S,inv u,inv P,⟨longOcc_winv ax on.1,?_⟩,?_,?_⟩
  · rw [show (inv S).length=S.length from winv_length ..]
    exact (GapMid.turned_winv s.val (by decide) (by omega) hyp on.1).mp on.2
  · change (winv _ S).length≤_;rw [winv_length];omega
  · obtain ⟨t,eq⟩ := keep
    exact ⟨inv t,by simp only [inv,EqualityRows.inverseWord,←eq,winv_append,List.append_assoc]⟩

open private no_housing_empty from BurnsideOdd.Tau10.SlackRows_housed in
theorem donor_frame (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (both : ∀ d,r.a.clipped d) (used : r.a.middleHousing=1)
    {c : EqualityRows.Ordinary r.a.cuts r.a.ops.A r.a.ops.B} (on : EqualityRows.Ordinary.OnRow r.a c) :
    ∃ v, v∈(r.a.slot 2).marks w ∧ c.Positioned ∧ EqualityRows.ScanBand c ∧
      c.d≤EqualityRows.rawPos r.a (start w v) ∧ EqualityRows.rawPos r.a (start w v+w.mark.length)≤c.p := by
  let a := r.a
  let g := a.cuts
  let p := EqualityRows.rawPos a
  have sp : r.a.p=⟨c.armL,c.sideL,c.center,c.sideR,[],c.armR⟩ := on
  have nil := no_housing_empty r 4 (slot_zero_of_nil _ (by simp [sp,Spelling.words]))
  change ((r.a.slot 2).marks w ∪ (r.a.slot 4).marks w).card=1 at used
  rw [nil,Finset.union_empty] at used
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<((r.a.slot 2).marks w).card by omega)
  have gv := (Finset.mem_filter.mp hv).1
  have lo := (both false).1
  have hi := (both true).2
  change g.raw<w.q at lo
  change stop w<g.rawEnd at hi
  have sv : w.q≤start w v := by unfold start;omega
  have endv := (Finset.mem_filter.mp gv).2
  let e := start w v+w.mark.length
  have marks := (Finset.mem_filter.mp hv).2
  have uv : c.d≤p (start w v) ∧ p e≤c.p := by
    have cut₂ : visible w (a.bd 2)=visible w (project g c.d) := by simp [a,g,Layout.bd,Spelling.words,sp,EqualityRows.Ordinary.d,EqualityRows.Ordinary.l,Nat.add_assoc]
    have cut₃ : visible w (a.bd 3)=visible w (project g c.p) := by simp [a,g,Layout.bd,Spelling.words,sp,EqualityRows.Ordinary.p,EqualityRows.Ordinary.d,EqualityRows.Ordinary.l,Nat.add_assoc]
    change visible w (a.bd 2)≤start w v ∧ start w v+w.mark.length≤visible w (a.bd 3) at marks
    rw [cut₂,cut₃] at marks
    have bounds := interior_visible r key
    dsimp only at bounds
    rw [sp] at bounds
    change g.pp<c.l ∧ c.l+(interior _).length<g.qq ∧ _ at bounds
    have len : c.l+(interior (⟨c.armL,c.sideL,c.center,c.sideR,[],c.armR⟩ : Spelling m)).length=c.e := by simp [interior,EqualityRows.Ordinary.e,EqualityRows.Ordinary.p,EqualityRows.Ordinary.d,Nat.add_assoc]
    rw [len] at bounds
    have ⟨ld,dp,pe,_⟩ := c.recut_lengths
    unfold visible project at marks
    have mpos := RowConstruction.mark_pos w
    change c.d≤g.pp+(start w v-g.raw) ∧ g.pp+(start w v+w.mark.length-g.raw)≤c.p
    omega
  have pm {i j} (h : i≤j) : p i≤p j := Nat.add_le_add_left (Nat.sub_le_sub_right h _) _
  have pq := g.win.1.2.2.2.1.2.1.1.2.2.1
  have qe := g.win.1.2.2.2.1.2.1.1.2.2.2.1
  have raw : g.rawEnd=g.raw+(g.qq-g.pp) := rfl
  have last : p (stop w)≤g.X.length := by change g.pp+(stop w-g.raw)≤g.X.length;omega
  have midShort := (interior_short r key floor).infix (show c.center <:+: interior a.p from
    ⟨c.sideL,c.sideR,by simp [a,sp,interior,List.append_assoc]⟩)
  have fullMark := RowConstruction.slot_read r.a 2 (by simp [Spelling.words]) (by
    have := RowConstruction.mark_pos w;exact Nat.lt_add_of_pos_right this) marks.1 marks.2
  rw [r.reads v gv] at fullMark
  have pos : c.Positioned := ⟨by simpa [sp,Spelling.words] using fullMark,midShort⟩
  have low (d) : 1<((a.arm d).marks w).card := by
    have count := (two_clip_counts r key odd floor both d).1
    have eq := RowConstruction.net_add_debit a r.trims d
    change net r.trims d+_=((a.arm d).marks w).card at eq;omega
  have subset (J K : Span) (l : K.lo≤J.lo) (h : J.hi≤K.hi) : J.marks w⊆K.marks w := by
    intro i mem;obtain ⟨t,lo,hi⟩ := Finset.mem_filter.mp mem;exact Finset.mem_filter.mpr ⟨t,l.trans lo,hi.trans h⟩
  have lI : (a.arm false).hi≤e := by
    have o := (RowConstruction.bd_mono a (by decide : 1≤2))
    change visible w (a.bd 1)≤_;change visible w (a.bd 2)≤start w v ∧ _ at marks
    exact ((max_le_max_left _ (min_le_min_right _ o)).trans marks.1).trans (Nat.le_add_right ..)
  have rI : start w v≤(a.arm true).lo := by
    have o := (RowConstruction.bd_mono a (by decide : 3≤5))
    change _≤visible w (a.bd 5);change _ ∧ start w v+w.mark.length≤visible w (a.bd 3) at marks
    exact ((Nat.le_add_right ..).trans marks.2).trans (max_le_max_left _ (min_le_min_right _ o))
  have nL := EqualityRows.housed_nonfraction a floor (I:=⟨w.q,e⟩)
    ((low false).trans_le (Finset.card_le_card (subset _ _ (le_max_left ..) lI))) lo.le (endv.trans hi.le)
  have nR := EqualityRows.housed_nonfraction a floor (I:=⟨start w v,stop w⟩)
    ((low true).trans_le (Finset.card_le_card (subset _ _ rI (by change visible w (a.bd 6)≤stop w;unfold visible stop;omega))))
    (lo.le.trans sv) hi.le
  have near := (interior_visible r key).2.2.1
  have beyond := (interior_visible r key).2.2.2
  rw [sp] at near beyond
  change w.q<g.raw+(c.l-g.pp) at near
  change g.raw+(c.l+(interior (⟨c.armL,c.sideL,c.center,c.sideR,[],c.armR⟩ : Spelling m)).length-g.pp)<stop w at beyond
  have boundL : p w.q≤c.d := by
    have z := (interior_visible r key).1
    rw [sp] at z;change g.pp<c.l at z;change g.pp+(w.q-g.raw)≤c.d;have := c.recut_lengths.1;omega
  have boundR : c.p≤p (stop w) := by
    have lim : c.p≤c.l+(interior (⟨c.armL,c.sideL,c.center,c.sideR,[],c.armR⟩ : Spelling m)).length :=
      by simp [interior,EqualityRows.Ordinary.p,EqualityRows.Ordinary.d,Nat.add_assoc]
    change c.p≤g.pp+(stop w-g.raw);omega
  exact ⟨v,hv,pos,⟨p w.q,p (start w v),p e,p (stop w),pm sv,pm (Nat.le_add_right ..),pm endv,last,
    boundL,uv.1,uv.2,boundR,EqualityRows.clipped_stream r floor lo.le (by unfold stop;omega) hi.le le_rfl le_rfl,nL,nR⟩,uv⟩

end BurnsideOdd.TenRows.SlackRows
