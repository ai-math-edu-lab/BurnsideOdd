import BurnsideOdd.Tau10.UnpreparedAndEmpty_corners
import BurnsideOdd.Tau10.EqualityRows_clear

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RankCtx RankR Ind S71 S71c S71d GapMid S47h RowConstruction WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def PairSquare {α : Type*} (C : RankCtx α) (A P z S Q : List α) : Prop :=
  ∃ b U g h c v d t L V L' V' B R T D,
    C.LongOcc 53 A Q b U ∧ c∈C.Root ∧ C.IsCompl c z v ∧ d∈C.Root ∧ C.IsCompl d b t ∧
    C.HatOcc P z S L g V ∧ C.HatOcc Q b U B h R ∧
    C.can (Q++t++U)=P++z++T ∧ C.MaxOcc P z T ∧ C.HatOcc P z T L' g V' ∧
    C.can (P++v++T)=D++h++R ∧ C.MaxOcc D h R ∧
    ∃ G, C.Sep G ∧ S=G++(b++U)

open private before_central from BurnsideOdd.Tau10.UnpreparedAndEmpty_cliphat in
open private facing_tenth from BurnsideOdd.Tau10.UnpreparedAndEmpty_prefix in
theorem actual_pair_square (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w false)
    (r : Bool) (site : UDonor row.a r) {i : ℕ} (mi : i∈(row.a.arm (!r)).marks w)
    {L z S Sf : Wd m} (rawOcc : (ctxR s.val).LongOcc 53 (row.a.rawWord (!r)) L z S)
    (fixedOcc : (ctxR s.val).LongOcc 53 (row.a.operand (!r)) L z Sf)
    (before : L.length+z.length≤(readerMark row.a (!r) i).lo) (display : Displayed row.a (!r)) :
    PairSquare (ctxR s.val) (row.a.operand (!r)) L z Sf (beforeTail row.a (!r)) := by
  let o := !r
  let C := ctxR s.val
  let W := row.a.operand o
  let A := beforeTail row.a o
  obtain ⟨j,gj,split,c,hc,m,d,U,v,pre,h,post,b,back,J,t,rest,many,word,turn,ret,bHat,bl,low,high,raw,stored,index⟩ :=
    protected_mark_for odd floor row r site true (fun _ => display)
  let u := GapMid.pw c m++d
  change TurnG C (A++u++U) (C.can (A++v++U)) A u U c v at turn
  change C.HatOcc A u U pre h post at bHat
  change W=A++u++U at word
  have can : W∈(rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can := by
    cases r
    · exact inverse_fixed row.a odd floor
    · exact row.a.ops.fixedA
  obtain ⟨H,_⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val _ s.property.1 odd (by decide) floor can
  let ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨u',P',S',hi,atQ⟩ := OccAt.of_label ax H display
  obtain ⟨p0,e,s0⟩ := C.maxOcc_eq_of_start hi.1 word hi.2.1 turn.max atQ
  have onset : C.LongOcc 53 W A u U := ⟨word,turn.max,e ▸ hi.2.2⟩
  obtain ⟨rt,bt,hbt,compB,bout⟩ := bHat.word
  let M := if !r then FreeGroup.invRev w.mark else w.mark
  obtain ⟨earlier,mark⟩ := before_central row r mi gj split
  change _=M at mark
  change row.a.rawWord o=J++M++t at raw
  change pre=J++M++rest at stored
  obtain ⟨a,ha,Q,mq⟩ := facing_tenth row floor r
  have mform : M=Q++GapMid.pw a 10 := by cases r <;> simpa [M] using mq
  have ci := mark_coords row.a o mi
  have ii : (readerMark row.a (!r) i).lo≤(readerMark row.a (!r) i).hi := by
    change (readerMark row.a o i).lo≤(readerMark row.a o i).hi
    rw [ci.2.1];omega
  have len : (L++z).length≤J.length := by
    rw [List.length_append,index];exact before.trans (ii.trans earlier)
  obtain ⟨X,cut⟩ := List.prefix_of_prefix_length_le (rawOcc.1 ▸ List.prefix_append (L++z) S)
    (raw ▸ ((List.prefix_append J M).trans (List.prefix_append _ t))) len
  have orig : row.a.rawWord o=L++z++X++(M++t) := by rw [raw,←cut];simp only [List.append_assoc]
  have suff : S=X++M++t := List.append_cancel_left (as:=L++z) (by rw [←rawOcc.1,orig];simp only [List.append_assoc])
  have xm : M <:+: X := by
    rw [←mark,←GapMid.seg_eq orig]
    apply seg_sub _ (by rw [List.length_append];omega) ?_
    have := congrArg List.length cut
    simp only [List.length_append] at this ⊢;omega
  have sep : C.Sep X := ⟨_,a,ha,⟨10,List.infix_refl _⟩,
    (mform ▸ (List.suffix_append Q _).isInfix).trans xm,by rw [GapMid.length_pw];rfl⟩
  obtain ⟨SF,rawP,fixedP,g,rawS,fixedR,fw,rawHat,fixedHat⟩ := clip_hats odd floor row r site mi rawOcc before
  have eqS := List.append_cancel_left (as:=L++z) (fw.symm.trans fixedOcc.1)
  subst SF
  have scan := EqualityRows.scanX row.a.cuts
  have Hraw : C.WordHyp 53 (row.a.rawWord o) := by
    apply GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith)
    cases r
    · simpa only [o,Layout.rawWord,Bool.not_false,ite_true,ctxR_winv] using
        GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) scan
    · exact scan
  obtain ⟨N,nn,s'⟩ := protected_next (ctxR_std s.val (by decide) (by omega)) (by change 52≤53;decide)
    Hraw rawOcc (Q:=[]) (first:=X) (rest:=M++t) (by simpa only [List.nil_append,List.append_assoc] using suff) sep rawHat
  let F := X++Q
  let pow := GapMid.pw a 10
  let T := F++pow++(rest++h++post)
  let V := N++Q
  have rawH : C.HatOcc L z (F++pow++t) rawP g (V++pow++t) := by
    simpa only [s',suff,mform,V,F,pow,List.append_assoc] using rawHat
  have rpre : pre=L++z++F++pow++rest := by simp only [stored,←cut,mform,F,pow,List.append_assoc]
  have hit : C.can (A++bt++U)=L++z++T := by
    rw [bout,rpre];simp only [T,List.append_assoc]
  have non : F≠[] := by simp [F,ax.sep_ne_nil (by change 1≤10;decide) sep]
  have mxz : C.MaxOcc L z T := by
    obtain ⟨f,l,rr⟩ := maxOcc_iff_neighbours.mp rawOcc.2.1
    refine maxOcc_iff_neighbours.mpr ⟨f,l,fun x hx => rr x ?_⟩
    have eq : S=F++pow++t := by simp only [suff,mform,F,pow,List.append_assoc]
    simpa only [eq,T,List.append_assoc,List.head?_append_of_ne_nil _ non] using hx
  obtain ⟨cg,vz,hcg,cvz,_⟩ := rawH.word
  obtain ⟨root,hr,fr,big⟩ := fixedOcc.2.2
  have eq := ax.root_length_eq hr hcg fr cvz.fracPower (by change 11*_≤_;omega)
  have budget := H.semi L z Sf root fixedOcc.1 fixedOcc.2.1 hr fr big
  change z.length+74*root.length≤n*root.length at budget
  obtain ⟨double,mh,gh⟩ := splice_corners floor ha hcg cvz (by omega)
    (by rw [eq];omega) rawH (by simp [V,nn]) rfl (by rw [←rpre];exact ret.hA ▸ ret.can)
    mxz (rpre ▸ ret.max)
  refine ⟨u,U,g,h,cg,vz,rt,bt,fixedP,fixedR,rawP,_,pre,post,T,_,onset,hcg,cvz,hbt,compB,
    fixedHat,bHat,hit,mxz,gh,double,mh,?_⟩
  let G := seg W (L.length+z.length) A.length
  have edge := BurnsideOdd.TenRows.RowConstruction.arm_edge row.a (BurnsideOdd.TenRows.RowConstruction.live_pair row.a ((congrArg (fun q : Tuple => q.2.2.1) row.counts).symm.trans (unprepared_tally row).2.1)) o
  have part : A=armPrefix row.a o++donorSide row.a o := by
    have slots := (unprepared_data row).2.1
    cases r <;> simp [A,o,armPrefix,donorSide,beforeTail,slots,FreeGroup.invRev_append]
  have al := congrArg List.length part
  rw [List.length_append] at al
  have fit : (readerMark row.a o i).hi≤A.length := by omega
  have gm : seg W (readerMark row.a o i).lo (readerMark row.a o i).hi=M := by
    obtain ⟨⟨R,eq⟩,⟨R',eq'⟩⟩ := arm_prefixes row.a o
    change seg (row.a.operand o) _ _=_
    have limit : (readerMark row.a o i).hi≤(armPrefix row.a o).length := by omega
    change seg (row.a.rawWord o) (readerMark row.a o i).lo (readerMark row.a o i).hi=M at mark
    unfold seg at mark ⊢
    rw [←eq,List.take_append_of_le_length limit] at mark
    rwa [←eq',List.take_append_of_le_length limit]
  have sg : C.Sep G := ⟨_,a,ha,⟨10,List.infix_refl _⟩,(mform ▸ (List.suffix_append Q _).isInfix).trans
    (gm ▸ seg_sub W before fit),by rw [GapMid.length_pw];rfl⟩
  have le : L.length+z.length≤A.length := before.trans (ii.trans fit)
  have drop := S71d.seg_drop W le
  have dropL : W.drop (L.length+z.length)=Sf := by
    change (row.a.operand (!r)).drop _=_;rw [fixedOcc.1,←List.length_append,List.drop_left]
  have dropA : W.drop A.length=u++U := by rw [word,List.append_assoc,List.drop_left]
  exact ⟨G,sg,by dsimp only [G];rw [←dropL,←dropA,drop]⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
