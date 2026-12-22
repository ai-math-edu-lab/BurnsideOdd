import BurnsideOdd.Tau10.SlackRows_forward_gap
import BurnsideOdd.Tau10.SlackRows_caps

namespace BurnsideOdd.TenRows.SlackRows

open Classical RankCtx RankR Ind GapMid S71c S71d RunCls WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem at_powers (floor : 377≤n) {X W B P z S A : Wd m}
    (px : B <+: X) (pw : B <+: W) (on : Turned s.val (tieCR s.val) X P z S)
    (common : P++z <+: A) (back : canRw s.val (tieCR s.val) W=A)
    (scanX : X∈S47.SCan (ctxR s.val) ((n:ℚ)-115)) (scanW : W∈S47.SCan (ctxR s.val) ((n:ℚ)-85))
    {c : Wd m} (hc : c∈(ctxR s.val).Root) {f g : ℕ}
    (left : seg B f (f+(GapMid.pw c 10).length)=GapMid.pw c 10)
    (right : seg B g (g+(GapMid.pw c 10).length)=GapMid.pw c 10)
    (sep : f+(GapMid.pw c 10).length≤g) (fit : g+(GapMid.pw c 10).length≤B.length)
    (before : P.length≤f)
    (cx : ∀ i v, OccAt (ctxR s.val) 53 X i v → i<g+(GapMid.pw c 10).length → i+v.length≤f)
    (cw : ∀ i v, OccAt (ctxR s.val) 53 W i v → i<g+(GapMid.pw c 10).length → i+v.length≤f) : False := by
  let H := GapMid.pw c 10
  let Z := B.take (g+H.length)
  let U := B.take f
  let F := seg B f g
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have hp : 0<H.length := by have := (ax.root_primitive _ hc).length_pos; change 0<(GapMid.pw c 10).length;rw [length_pw];omega
  have zl : Z.length=g+H.length := List.length_take.trans (Nat.min_eq_left fit)
  have ul : U.length=f := List.length_take.trans (Nat.min_eq_left (by change g+H.length≤_ at fit;omega))
  have eq : Z=U++F++H := by
    change B.take (g+H.length)=B.take f++seg B f g++H
    rw [S71d.take_seg B (by omega)]
    exact (S71d.take_seg B (Nat.le_add_right g H.length)).symm.trans (congrArg (B.take g ++ ·) right)
  have sf : (ctxR s.val).Sep F := by
    have sub := seg_sub B (i:=f) (i':=f) le_rfl sep
    rw [left] at sub
    exact ⟨H,c,hc,⟨10,List.infix_refl _⟩,sub,by rw [length_pw];rfl⟩
  have zp : Z <+: B := List.take_prefix ..
  obtain ⟨R,xw⟩ := zp.trans px
  obtain ⟨R',ww⟩ := zp.trans pw
  subst X;subst W
  have HX := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) scanX
  have HW := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-85+74≤n;linarith) scanW
  have pre : P.length<Z.length := by omega
  have won := (WindowGuard.two_separator_decision10 s.val floor eq sf hc HX HW on.1 pre
    (by simpa only [ul,zl,H] using cx) (by simpa only [ul,zl,H] using cw)).mp on.2
  have guard := cx _ _ ⟨P,S,on.1,rfl⟩ (zl ▸ pre)
  obtain ⟨_,occ⟩ := L519.longOcc_common_prefix (R':=R') on.1 (by omega)

  have image : P++z <+: canRw s.val (tieCR s.val) (Z++R') := by rwa [back]
  exact WindowGuard.kept_guard_of_common_prefix (tieCR s.val _) ax (rootNotInv_ctxR s.val (by omega) ax)
    HW (by change 10+10+1≤53;decide) occ image won

open private grid_gap from BurnsideOdd.Tau10.SlackRows_placement in
theorem vacant_clip_at (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (floor : 377≤n) (vac : r.a.middleHousing=0) (cl : r.a.clipped false) (two : 2≤net r.trims false)
    {B W q : Wd m} {q₀ : ℕ} (pw : B <+: W) (px : B <+: r.a.cuts.X)
    (limit : B.length≤(r.a.p.near++r.a.p.side₁).length)
    (reach : ∀ i, r.a.firstSplit i=some (visible w (r.a.bd 1)) →
      (readerMark r.a false i).hi≤(r.a.p.near++r.a.p.side₁).length → (readerMark r.a false i).hi≤B.length)
    (far : B.length≤q₀) (side : S47.Short (ctxR s.val) 10 (seg W B.length q₀))
    (high : OccAt (ctxR s.val) 53 W q₀ q) (scan : W∈S47.SCan (ctxR s.val) ((n:ℚ)-85))
    (back : canRw s.val (tieCR s.val) W=r.a.ops.A) : False := by
  let a := r.a
  let g := a.cuts
  let p := EqualityRows.rawPos a
  let e := g.raw+(B.length-g.pp)
  obtain ⟨i,splits,last,left,right⟩ := four_consecutive r key floor vac
  obtain ⟨ii,ig,split,mark,fit⟩ := first_protected r key floor vac
  have ci : a.firstSplit i=some (visible w (a.bd 1)) := (List.cons.inj splits).1
  have atCut {j} (hit : a.firstSplit j=some (visible w (a.bd 1))) :
      start w j<visible w (a.bd 1) ∧ visible w (a.bd 1)<start w j+w.mark.length := by
    simpa using List.find?_some (show (a.ordered.map Span.hi).find? _=some _ from hit)
  have xi := atCut ci
  have yi := atCut split
  have same : ii=i := by
    rcases lt_trichotomy ii i with lt|eq|gt
    · have := grid_gap (w:=w) lt;omega
    · exact eq
    · have := grid_gap (w:=w) gt;omega
  subst ii
  obtain ⟨j,hj,_,outer⟩ := exterior_clear r.trims cl two
  have jg := (Finset.mem_filter.mp hj).1
  have jlo := (Finset.mem_filter.mp hj).2.1
  have jhi := (Finset.mem_filter.mp hj).2.2
  change start w j+w.mark.length ≤ visible w (a.bd 1) at jhi
  have ji : start w j+w.mark.length ≤ start w i := by
    apply grid_gap
    by_contra! bad
    have := RowConstruction.start_mono w bad
    omega
  have raw : g.raw<w.q := cl.1
  have bounds := interior_visible r key
  have small : B.length≤a.p.near.length+(interior a.p).length := limit.trans (by simp [a,interior])
  have b0 := (RowConstruction.bd_ends a).1
  have org : a.armOrigin false=p w.q := by
    change g.pp+(visible w (a.bd 0)-g.raw)=p w.q;rw [b0]
    unfold visible;change g.pp+(max w.q (min g.raw (stop w))-g.raw)=g.pp+(w.q-g.raw);omega
  change g.pp<a.p.near.length ∧ a.p.near.length+(interior a.p).length<g.qq ∧
    w.q<g.raw+(a.p.near.length-g.pp) ∧ g.raw+(a.p.near.length+(interior a.p).length-g.pp)<stop w at bounds
  have fit' := reach i ci fit
  change g.pp+(start w i-g.raw)+w.mark.length≤B.length at fit'
  have cutEq : a.bd 1=project g a.p.near.length := by simp [Layout.bd,Spelling.words,g]
  have above : a.p.near.length≤B.length := by
    rw [cutEq] at xi
    unfold visible project at xi
    have b := (Finset.mem_filter.mp ig).2
    have t := left
    change g.raw≤start w i at t
    omega
  have pe : p e=B.length := by change g.pp+(g.raw+(B.length-g.pp)-g.raw)=B.length;omega
  have upper : e≤g.rawEnd := by change e≤g.raw+(g.qq-g.pp);dsimp only [e];omega
  have inside : w.q≤e ∧ e≤stop w := by dsimp only [e];omega
  have band := EqualityRows.clipped_stream r floor raw.le inside.1 upper le_rfl inside.2
  change S47.Short _ 12 (seg g.X (p w.q) (p e)) at band
  rw [pe,Sp12U.common_seg (b:=p w.q) px pw le_rfl] at band
  have armHi : (a.arm false).hi≤e := by
    change visible w (a.bd 1)≤e
    have eq : a.bd 1=project g a.p.near.length := by simp [Layout.bd,Spelling.words,g]
    rw [eq];unfold project visible;dsimp only [e];omega
  have phys := RowConstruction.net_add_debit a r.trims false
  have many : 1<((⟨w.q,e⟩ : Span).marks w).card := by
    have sub : (a.arm false).marks w ⊆ (⟨w.q,e⟩ : Span).marks w := by
      intro t ht;obtain ⟨tg,_,en⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨tg,by change w.q≤start w t;unfold start;omega,en.trans armHi⟩
    have := Finset.card_le_card sub;omega
  have cover := EqualityRows.housed_nonfraction a floor many raw.le upper
  change ¬(ctxR s.val).IsFrac (seg g.X (p w.q) (p e)) at cover
  rw [pe] at cover
  let I := readerMark a false i
  let J := readerMark a false j
  have il : I.lo=p (start w i) := rfl
  have jl : J.lo=p (start w j) := rfl
  have ih : I.hi=I.lo+w.mark.length := rfl
  have jh : J.hi=J.lo+w.mark.length := rfl
  have jr : w.q≤start w j := by unfold start;omega
  have sep : J.hi≤I.lo := by rw [jh,jl,il];change a.cuts.pp+(start w j-a.cuts.raw)+w.mark.length ≤ a.cuts.pp+(start w i-a.cuts.raw);have raw' : a.cuts.raw<w.q := raw;omega
  have jc : seg g.X J.lo J.hi=w.mark := raw_mark r jg (by omega : g.raw≤start w j)
    (by have := RowConstruction.start_mono w (Nat.le_add_right i 3);omega)
  have ic : seg g.X I.lo I.hi=w.mark := mark
  have fit : I.hi≤B.length := fit'
  have rx : ∀ b v, OccAt (ctxR s.val) 53 g.X b v → b<I.hi → b+v.length≤J.lo := by
    intro b v occ early
    by_cases past : a.armOrigin false≤b
    · exact False.elim (vacant_stream_clear r floor cl last left right b v occ past early)
    · obtain ⟨P,S,oc,rfl⟩ := occ
      exact outer false P v S oc (by change P.length≤a.armOrigin false;omega)
  have orgFit : p w.q≤B.length := by rw [←pe];dsimp [p,EqualityRows.rawPos];exact Nat.add_le_add_left (Nat.sub_le_sub_right inside.1 _) _
  have rw' := factor_clearance floor px pw cover orgFit rx fit far band side high
  obtain ⟨P,z,S,E,on,_,_,endp,common⟩ := left_guard r key
  let c := w.a₀++w.a₁
  let H := GapMid.pw c 10
  have wm : w.mark=H++w.a₀ := by change GapMid.pw c w.mm++w.a₀=_;rw [r.ten]
  have hl : H.length≤w.mark.length := wm ▸ (List.prefix_append _ _).length_le
  have read (K : Span) (part : seg g.X K.lo K.hi=w.mark) (len : K.hi=K.lo+w.mark.length)
      (endK : K.hi≤B.length) : seg B K.lo (K.lo+H.length)=H := by
    have text := Sp12U.common_seg (b:=K.lo) px (List.prefix_refl B) endK
    exact (GapMid.seg_split B H w.a₀ (by omega) endK ((text.symm.trans part).trans wm)).1
  apply at_powers floor px pw on common back (r.a.cuts.win.1.2.2.2.1.1.2.2.2.2.1) scan
    (c:=c) w.pre.2.2.1.1 (read J jc jh (by omega)) (read I ic ih fit) (by change J.lo+H.length≤I.lo;omega) (by change I.lo+H.length≤B.length;omega)
  · change P.length≤p (start w j);change P.length+z.length+E.length=g.pp at endp
    change P.length≤g.pp+_;omega
  · intro b v occ lim;exact rx b v occ (by change b<I.lo+H.length at lim;omega)
  · intro b v occ lim;exact rw' b v occ (by change b<I.lo+H.length at lim;omega)

theorem vacant_forward_clip (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (vac : r.a.middleHousing=0) (cl : r.a.clipped false)
    (two : 2≤net r.trims false) (h : PrepInput r.a.cuts r.a.ops) (fw : Forward r h) : False := by
  obtain ⟨W,q₀,q,pw,px,far,side,high,scan,back⟩ := forward_gap r h odd floor fw
  exact vacant_clip_at r key floor vac cl two pw px le_rfl (fun _ _ fit => fit) far side high scan back

end BurnsideOdd.TenRows.SlackRows
