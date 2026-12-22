import BurnsideOdd.Tau10.EqualityRows_ordinary_square
import BurnsideOdd.Tau10.SlackRows_strict

namespace BurnsideOdd.TenRows.EqualityRows

open Classical RankR RankCtx Ind S71c S71d GapMid Sp12U RunCls WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem left_comparison (r : RealizedRow w true) (odd : n%2=1) (floor : 377≤n) (full : Full r.b)
    (ends : r.b.flanks+r.b.clips=2) (anch : ¬r.a.clipped false) (arm : cut r.a 0<cut r.a 1)
    (c : Ordinary r.a.cuts r.a.ops.A r.a.ops.B) (pos : c.Positioned) {i : ℕ}
    (ei : chosenCut r.a i=cut r.a 1) (xi : Cross w (cut r.a 1) i)
    (hi : start w i+w.mark.length≤r.a.cuts.rawEnd) {K V E T : ℕ}
    (before : rawPos r.a (start w i+w.mark.length)≤K)
    (lo : c.d≤V) (high : E≤c.p) (band : S47.Short (ctxR s.val) 12 (seg r.a.cuts.X K T))
    (lb : ¬(ctxR s.val).IsFrac (seg r.a.cuts.X K E)) (rb : ¬(ctxR s.val).IsFrac (seg r.a.cuts.X V T))
    (streamEnd : c.d≤r.a.cuts.qq ∧ rawCut r.a.cuts c.d≤stop w)
    {loss : Wd m} (lost : c.P=r.a.p.near++loss) (shortLoss : S47.Short (ctxR s.val) 10 loss) : False := by
  let g := r.a.cuts
  let C := ctxR s.val
  let F := r.a.ops.A
  let Co := r.a.p.near
  let H := GapMid.pw (w.a₀++w.a₁) 10
  obtain ⟨P,u,a,v,N,Z,M,B,hat,U,tr,ha,cp,one,des,shape,edge,coord,bf,side⟩ :=
    left_singleton_at r floor full ends anch arm ei xi hi
  have tight := r.hypotheses.1
  obtain ⟨⟨f⟩,_⟩ := c.both_factor_turns odd floor tight pos
  obtain ⟨L,q,R,b,after,endL,lx,we,mx,hb,fr,long,inv⟩ :=
    left_band_inverse c odd floor tight pos f lo high band lb rb
  have nx : Co <+: g.X := (RowConstruction.arm_prefixes r.a false).1
  have na : Co <+: F := r.a.sharedL
  have gc := raw_coordinates g
  have rend : g.rawEnd=g.raw+(g.qq-g.pp) := rfl
  have ri := (left_restores r full ends anch arm ei xi hi).1
  have c0 : cut r.a 0=visible w g.raw := by rw [cut,(RowConstruction.bd_ends r.a).1]
  have c1 : cut r.a 1=visible w (project g Co.length) := by simp [cut,Layout.bd,Spelling.words,Co,g]
  have ar := arm
  rw [c0,c1] at ar
  have cx := xi.2.2
  have cx' := xi.2.1
  rw [c1] at cx cx'
  have fit := (Finset.mem_filter.mp xi.1).2
  have base : w.q≤start w i := by unfold start;omega
  have q0 : w.q≤g.raw := by
    change ¬(g.raw<w.q ∧ w.q<r.a.bd 1) at anch
    rw [c0] at arm
    change max w.q (min g.raw (stop w))<visible w (r.a.bd 1) at arm
    unfold visible at arm;omega
  have pp : g.pp<Co.length := by unfold visible project at ar;omega
  have sub : Co.length≤rawPos r.a (start w i+w.mark.length) := by
    have up := nx.length_le

    change start w i+w.mark.length≤g.rawEnd at hi
    change r.a.cuts.raw≤start w i at ri
    change g.pp+(start w i+w.mark.length-g.raw)≥Co.length
    unfold visible project at cx ar
    omega
  have lenCo : Co.length≤L.length := sub.trans (before.trans after.le)
  have hm : H.length≤w.mark.length := (show H <+: w.mark from by
    change H <+: GapMid.pw _ w.mm++_;rw [r.ten];exact List.prefix_append _ _).length_le
  have space : ((P++u++N)++H).length≤L.length := by
    rw [List.length_append,coord]
    change g.raw≤start w i at ri
    change g.pp+(start w i+w.mark.length-g.raw)≤K at before
    change g.pp+(start w i-g.raw)+H.length≤_;omega
  obtain ⟨J,_,A₀,A₁,guard,_,A₂,shared⟩ :=
    ordinary_shared odd floor r.a.ops.fixedA (scanX g) (factor_W_can f floor) w.pre.2.2.1.1
      ha cp tr one des shape edge nx na (bf.trans_lt pp) lx we mx space inv
  have lw : L <+: f.W := we ▸ (List.prefix_append _ _).trans (List.prefix_append _ _)
  have cw : Co <+: f.W := (List.prefix_of_prefix_length_le nx lx lenCo).trans lw
  obtain ⟨S',wEq,maxW⟩ := L510.maxOcc_prefix_transfer nx cw tr.1.1 tr.1.2.1 (bf.trans_lt pp)
  have iso : ∀ j, succOf P.length (TState.ofWord C 53 g.X).labels=some j →
      ¬(TState.ofWord C 53 g.X).EssNonIso C P.length j := by
    obtain ⟨p,far,sp,l,h,bound,short⟩ := RowConstruction.four_frame r.a floor tight false anch arm
    let Y := w.V.rotate w.kr
    let mark := Pat Y w.mark 3
    change seg g.X p (p+mark.length)=mark at sp
    change g.pp≤p at l
    change p+mark.length≤far at h
    change far≤g.X.length at bound
    change S47.Short C 12 (seg g.X g.pp far) at short
    have ts : (g.X.take p).length=p := by rw [List.length_take];omega
    have eq := L718.eq_of_seg sp (h.trans bound)
    have Hx := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) (scanX g)
    apply RowConstruction.iso_raw10 s.val floor (RowConstruction.pattern (w:=w) floor) eq Hx tr.1 (by rw [ts];exact bf.trans l)
    rw [List.length_append,ts,←seg_append g.X bf (by omega : g.pp≤p+mark.length) (h.trans bound)]
    exact side.append (short.infix (seg_sub _ le_rfl h))
  have can := r.a.ops.fixedA
  have dx := f.turn
  have len := congrArg List.length lost
  change c.P.length=(Co++loss).length at len
  rw [List.length_append] at len
  have rawShort := (stream_facts (g:=g) floor tight (a:=g.pp) (b:=L.length) le_rfl
    (pp.le.trans lenCo) (endL.trans streamEnd.1) (by simpa [rawCut] using q0)
    (show rawCut g L.length≤stop w from (Nat.add_le_add_left (Nat.sub_le_sub_right endL _) _).trans streamEnd.2)).1
  have lsize := lx.length_le
  have joined : S47.Short C 22 (seg g.X (P.length+u.length) L.length) := by
    rw [←seg_append g.X bf (pp.le.trans lenCo) lsize];exact side.append rawShort
  have gapW : S47.Short C 32 (seg f.W (P.length+u.length) L.length) :=
    (Sp12U.common_seg (b:=P.length+u.length) lx lw le_rfl) ▸ joined.mono (by decide)
  have oldgap : S47.Short C 22 (seg F (P.length+u.length) Co.length) :=
    (Sp12U.common_seg (b:=P.length+u.length) nx na le_rfl) ▸ joined.infix (seg_sub _ le_rfl lenCo)
  have ff : F=Co++loss++((c.x++f.t)++f.S) := f.above.trans (by simpa only [Co,List.append_assoc] using congrArg (fun t => t++(c.x++f.t)++f.S) lost)
  have eql : seg F Co.length c.P.length=loss := by rw [len];exact GapMid.seg_eq ff
  have seed : 53*c.b.length≤c.x.length := by
    obtain ⟨vb,_,_,_⟩ := c.seam_lengths floor tight pos
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,root,fu,_,inp,core,_,_,cap,_⟩ := c.selected
    have co := core _ root _ (List.infix_refl _) (S47.frac_sub fu ⟨c.x,c.y,inp.symm⟩)
    have mass := c.below_complement.length
    change c.u.length+c.v.length=n*c.b.length at mass
    have sz := congrArg List.length inp
    simp only [List.length_append] at sz
    change c.Q.length<40*c.b.length at co
    change (c.y.length:ℚ)≤((n:ℚ)/2+3*10+1)*c.b.length at cap
    have up : (n:ℚ)*c.b.length≤c.x.length+c.y.length+72*(c.b.length:ℚ) := by
      exact_mod_cast (show n*c.b.length≤c.x.length+c.y.length+72*c.b.length by omega)
    have nf : (377:ℚ)*c.b.length≤(n:ℚ)*c.b.length := by exact_mod_cast Nat.mul_le_mul_right c.b.length floor
    exact_mod_cast (show 53*(c.b.length:ℚ)≤c.x.length by linarith)
  have lenF := congrArg List.length f.above
  simp only [List.length_append] at lenF
  apply SlackRows.anchor_contradiction odd floor (scanX g) can tr guard shared iso dx f.negative
    ⟨f.above,f.turn.max,_,f.turn.root,f.negative.fracPower,by simp only [List.length_append];omega⟩
    ⟨P,S',⟨wEq,maxW,tr.1.2.2⟩,rfl⟩ ⟨L,R,⟨we,mx,b,hb,fr,long⟩,rfl⟩
    (bf.trans (pp.le.trans (by omega))) (bf.trans (pp.le.trans lenCo)) _ gapW
  rw [←seg_append F (bf.trans pp.le) (by omega : Co.length≤c.P.length) (by change _≤r.a.ops.A.length;omega),eql]
  exact oldgap.append shortLoss

end BurnsideOdd.TenRows.EqualityRows
