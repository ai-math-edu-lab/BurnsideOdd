import BurnsideOdd.Tau10.SlackRows_endpoint_comparison
import BurnsideOdd.Tau10.EqualityRows_reflected_inverse

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind S71c S71d GapMid EqualityRows RunCls WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem same_cross {i j t : ℕ} (x : Cross w t i) (y : Cross w t j) : i=j := by
  obtain ⟨_,il,ir⟩ := x
  obtain ⟨_,jl,jr⟩ := y
  rcases lt_trichotomy i j with h|h|h
  · have := marks_order (w:=w) h;omega
  · exact h
  · have := marks_order (w:=w) h;omega

abbrev NextBound (a : Layout w) :=
  a.edits.gap<(labels a.cuts).length → a.cuts.qq≤(labels a.cuts).getD a.edits.gap 0

theorem right_end (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (anch : ¬r.a.clipped true) (loc : NextBound r.a)
    (nd : (flankCuts r.a true).Nodup)
    (all : ∀ z∈flankCuts r.a true, ∃ j∈grid w, r.a.firstSplit j=some z ∧ Cross w z j)
    (c : EqualityRows.Ordinary r.a.cuts r.a.ops.A r.a.ops.B) (on : EqualityRows.Ordinary.OnRow r.a c)
    (f : FactorTurn s (inverseWord s r.a.ops.B) (inverseWord s c.S) (inverseWord s c.y) c.reflectedRoot)
    {i : ℕ} (xi : Cross w (visible w (r.a.bd 5)) i) (low : r.a.cuts.raw≤start w i)
    {L q Q b : Wd m} (seed : 53*c.b.length≤c.y.length)
    (fit : r.a.cuts.X.length-rawPos r.a (start w i)≤L.length) (cap : L.length≤r.a.cuts.X.length-c.p)
    (lp : L <+: inverseWord s r.a.cuts.X) (word : f.W=L++q++Q) (mx : (ctxR s.val).MaxOcc L q Q)
    (hb : b∈(ctxR s.val).Root) (fr : FracPower b q) (big : 53*b.length≤q.length)
    (inv : SiteInverse s L q Q (inverseWord s r.a.ops.B)) : False := by
  let g := r.a.cuts
  let rev := inverseWord s
  obtain ⟨i',j,gi',_,si',endI,jlo,_,_,ix,side,rest⟩ := right_restored r key anch nd all
  have cx : Cross w (visible w (r.a.bd 5)) i' := ⟨gi',by
    simpa using List.find?_some (show (r.a.ordered.map Span.hi).find? _=some _ from si')⟩
  obtain rfl := same_cross xi cx
  rw [←side] at rest
  have guard := right_singleton_at r floor xi.1 low (endI.trans jlo.le) ix (loc ix) rest
  have sp : r.a.p=⟨c.armL,c.sideL,c.center,c.sideR,[],c.armR⟩ := on
  have co : (RowConstruction.armPrefix r.a true).length=c.armR.length := by simp [RowConstruction.armPrefix,sp,Nat.add_comm]
  have xx : g.X.length=c.e+c.armR.length := X_len c
  obtain ⟨ld,dp,pe,_⟩ := c.recut_lengths
  have vis := interior_visible r key
  simp only [sp] at vis
  have ee : c.l+(interior (⟨c.armL,c.sideL,c.center,c.sideR,[],c.armR⟩ : Spelling m)).length=c.e := by
    simp [interior,EqualityRows.Ordinary.e,EqualityRows.Ordinary.p,EqualityRows.Ordinary.d,Nat.add_assoc]
  change g.pp<c.l ∧ c.l+_ < g.qq ∧ w.q<g.raw+(c.l-g.pp) ∧ _ at vis
  rw [ee] at vis
  have e5 : r.a.bd 5=project g c.e := by
    simp [Layout.bd,sp,Spelling.words,EqualityRows.Ordinary.e,EqualityRows.Ordinary.p,EqualityRows.Ordinary.d,EqualityRows.Ordinary.l,g,Nat.add_assoc]
  have right := xi.2.1
  rw [e5] at right
  have wq : w.q≤start w i := by unfold start;omega
  have re : g.rawEnd=g.raw+(g.qq-g.pp) := rfl
  have ar := (both_arms r key).2
  change ¬(r.a.bd 5<stop w ∧ stop w<g.rawEnd) at anch
  change visible w (r.a.bd 5)<visible w (r.a.bd 6) at ar
  have stopE : g.rawEnd≤stop w := by unfold visible at ar;omega
  have fitArm : (RowConstruction.armPrefix r.a true).length≤L.length := by
    change g.X.length-(g.pp+(start w i-g.raw))≤L.length at fit
    change g.raw≤start w i at low
    unfold visible project at right
    rw [co];omega
  have bound : g.qq≤g.X.length := (raw_coordinates g).2.1
  have stream := (stream_facts (g:=g) floor r.hypotheses.1 (a:=c.p) (b:=g.qq)
    (by omega) (by omega) le_rfl (by unfold rawCut;omega) (by change g.raw+(g.qq-g.pp)≤stop w;omega)).1
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have mirror : seg (rev g.X) (g.X.length-g.qq) (g.X.length-c.p)=rev (seg g.X c.p g.qq) := by
    dsimp only [rev,inverseWord]
    rw [seg_winv _ _ (by omega) (by omega),Nat.sub_sub_self (by omega : c.p≤g.X.length),Nat.sub_sub_self bound]
  obtain ⟨loss,lossEq⟩ := P719.dQ_suffix c.E₃ c.E₁ c.E₂
  have shape : c.S=loss++c.armR := by rw [c.two.hR,←lossEq];simp only [EqualityRows.Ordinary.armR,List.append_assoc]
  have lossShort := (S47.side_short ax (Blk.side_E₂ c.two)).infix
    (show loss <:+: c.E₂ from lossEq ▸ (List.prefix_append _ _).isInfix)
  apply incident_comparison r key odd floor true anch (raw:=rev g.X) (fixedWord:=rev r.a.ops.B)
    (by simp only [rev,inverseWord,Layout.rawWord,ite_true,ctxR_winv,g])
    (by simp only [rev,inverseWord,Layout.operand,ite_true,ctxR_winv])
    guard f (by simpa only [EqualityRows.Ordinary.reflectedRoot,inverseWord,winv_length,List.length_rotate] using seed)
    (loss:=rev loss) (by rw [shape];simp only [RowConstruction.armPrefix,sp,rev,inverseWord,winv_append,ctxR_winv,ite_true,EqualityRows.Ordinary.armR,FreeGroup.invRev_append])
    (LayoutOrdinary.short_winv ax lossShort) (by rw [co];change g.X.length-g.qq<c.armR.length;omega)
    fit fitArm _ lp word mx hb fr big inv
  exact ((mirror ▸ LayoutOrdinary.short_winv ax stream) : S47.Short _ 12 (seg (rev g.X) (g.X.length-g.qq) (g.X.length-c.p))).infix
    (seg_sub _ le_rfl cap)

end BurnsideOdd.TenRows.SlackRows
