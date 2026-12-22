import BurnsideOdd.Tau10.EqualityRows_oneclip
import BurnsideOdd.Tau10.EqualityRows_bandL
import BurnsideOdd.Tau10.EqualityRows_bandR

namespace BurnsideOdd.TenRows.EqualityRows

open Classical RankR RankCtx Ind S71 S71c S71d GapMid WindowBranches S47h RunCls

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem visible_left_guard {p} (r : RealizedRow w p) (left : r.a.p.near=r.a.cuts.left)
    (before : r.a.cuts.pp<r.a.cuts.left.length) (inside : r.a.cuts.pp<r.a.cuts.qq) :
    ∃ P u S, Turned s.val (tieCR s.val) r.a.cuts.X P u S ∧ P.length≤r.a.cuts.pp ∧ P++u <+: r.a.ops.A := by
  let g := r.a.cuts
  have st := g.win.1.2.2.2.1.2.1
  obtain ⟨P,u,S,D,on,old,tail⟩ := st.2 before inside
  have eq := congrArg List.length on.1.1
  have ⟨pq,qX,_,_⟩ := raw_coordinates g
  rw [tail] at eq
  simp only [List.length_append,List.length_drop] at eq
  have xsp : g.X=g.left++g.middle++g.right := g.win.1.2.2.2.1.1.2.2.2.2.2.1.1
  have arm : g.left <+: g.X := ⟨g.middle++g.right,by rw [xsp];simp [List.append_assoc]⟩
  have keep := List.prefix_of_prefix_length_le (show P++u <+: g.X from ⟨S,on.1.1.symm⟩) arm
    (by rw [List.length_append];change g.pp<g.left.length at before;omega)
  exact ⟨P,u,S,on,by change _≤g.pp;omega,keep.trans (left ▸ r.a.sharedL)⟩

theorem visible_right_guard {p} (r : RealizedRow w p) (floor : 377≤n) (right : r.a.p.far=r.a.cuts.right)
    (after : r.a.cuts.left.length+r.a.cuts.middle.length<r.a.cuts.qq) (inside : r.a.cuts.pp<r.a.cuts.qq) :
    ∃ P u S, Turned s.val (tieCR s.val) (inverseWord s r.a.cuts.X) P u S ∧
      P.length≤r.a.cuts.X.length-r.a.cuts.qq ∧ P++u <+: inverseWord s r.a.ops.B := by
  let g := r.a.cuts
  change g.left.length+g.middle.length<g.qq at after
  change g.pp<g.qq at inside
  have st := g.win.1.2.2.2.1
  have gd := st.2.2.1.resolve_right (fun H => by rcases H with H|H <;> omega)
  obtain ⟨P,u,S,on,gap,loc⟩ := gd
  have afterPP : g.pp<P.length := by
    by_contra! bef
    rcases loc with past | ⟨_,_,b,root,fr⟩
    · omega
    exact raw_not_fraction r floor root (S47.frac_sub fr (seg_sub _ bef le_rfl))
  have qq := (gap afterPP).1
  have xsp : g.X=g.left++g.middle++g.right := g.win.1.2.2.2.1.1.2.2.2.2.2.1.1
  have arm : g.right <:+ g.X := ⟨_,xsp.symm⟩
  have suf : u++S <:+ g.X := ⟨P,by simpa only [List.append_assoc] using on.1.1.symm⟩
  have size := congrArg List.length on.1.1
  have armSize := congrArg List.length xsp
  simp only [List.length_append] at size armSize
  have keep := (List.suffix_of_suffix_length_le suf arm (by rw [List.length_append];omega)).trans
    (right ▸ r.a.sharedR)
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) (scanX g)
  refine ⟨inverseWord s S,inverseWord s u,inverseWord s P,⟨longOcc_winv ax on.1,?_⟩,?_,?_⟩
  · rw [inverseWord,winv_length];exact (GapMid.turned_winv s.val (by decide) (by omega) H on.1).mp on.2
  · rw [inverseWord,winv_length];change _≤g.X.length-g.qq;omega
  · obtain ⟨t,ht⟩ := keep
    exact ⟨inverseWord s t,by rw [←ht];simp only [inverseWord,winv_append,List.append_assoc]⟩

theorem equality_one_clip (odd : n%2=1) (floor : 377≤n) : PLeaf10 m n (.F,1,1,1,2,1,2) := by
  classical
  intro k s w r key
  have full := full_of_group r (Or.inr (Or.inr (by simp [ledger,key])))
  simp only [Budget.tuple,Prod.mk.injEq] at key
  obtain ⟨kind,_,clips,one,sides,per,num⟩ := key
  obtain ⟨c,pos,sp,fl,fr,sl,sr,bl,br⟩ := F_returns r odd floor full kind one sides per
  obtain ⟨v,hv⟩ := periodic_housed r full per 2 4 (Or.inl ⟨rfl,rfl⟩) (by simp [sp,Spelling.words])
  obtain ⟨i,t,_,_,iv,vt,l,h⟩ := unstripped_borders r full sides hv
  have gt := marks_order (w:=w) iv
  have lt := marks_order (w:=w) vt
  have mw := mark_positive (w:=w)
  have rawL : r.a.cuts.raw≤start w v := by omega
  have rawR : start w v+w.mark.length≤r.a.cuts.rawEnd := by omega
  have ⟨d,p⟩ := F_donor r sp hv rawL rawR
  have tight := r.hypotheses.1
  have ct := r.counts
  simp only [Budget.tuple,Prod.mk.injEq] at ct
  have count := ct.2.1
  have coord := raw_coordinates r.a.cuts
  have rawEnd : r.a.cuts.rawEnd=r.a.cuts.raw+(r.a.cuts.qq-r.a.cuts.pp) := rfl
  have inside : r.a.cuts.pp<r.a.cuts.qq := by omega
  by_cases cl : r.a.clipped false
  · have gap := arm_mark_gap r full sides hv (by simp [sp]) false cl
    obtain ⟨j,cross,apart⟩ := gap
    have before : r.a.cuts.pp<r.a.cuts.left.length := by
      change r.a.cuts.raw<w.q ∧ w.q<r.a.bd 1 at cl
      simp [Layout.bd,sp,Spelling.words,project] at cl;omega
    obtain ⟨P,u,S,on,lo,keep⟩ := visible_left_guard r (by simp [sp]) before inside
    obtain ⟨_,ew⟩ := left_common c odd floor tight pos fl
    apply clip_conflict85 floor (scanX _) sl (commonL_X c) ew bl on keep
    exact band_clip_L r floor cl (lone_clip r one num cl).ge cross (Finset.mem_filter.mp hv).1 apart rawR
      (commonL_X c) ew (by rwa [commonL_len]) lo
  · have cr : r.a.clipped true := by by_contra h;simp [bit,cl,h,clips] at count
    obtain ⟨j,cross,apart⟩ := arm_mark_gap r full sides hv (by simp [sp]) true cr
    have after : r.a.cuts.left.length+r.a.cuts.middle.length<r.a.cuts.qq := by
      change r.a.bd 5<stop w ∧ stop w<r.a.cuts.rawEnd at cr
      simp [Layout.bd,sp,Spelling.words,project,Nat.add_assoc] at cr
      have mid := congrArg List.length c.middle
      simp only [List.length_append] at mid
      omega
    obtain ⟨P,u,S,on,lo,keep⟩ := visible_right_guard r floor (by simp [sp]) after inside
    obtain ⟨_,ew⟩ := right_common c odd floor tight pos fr
    have sx := GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) (scanX r.a.cuts)
    apply clip_conflict85 floor sx sr (commonR_X c) ew br on keep
    exact band_clip_R r floor cr (lone_clip r one num cr).ge cross (Finset.mem_filter.mp hv).1 apart rawL
      (commonR_X c) ew (by rw [commonR_eq,inverseWord,winv_length,List.length_drop];omega) lo

end

end BurnsideOdd.TenRows.EqualityRows
