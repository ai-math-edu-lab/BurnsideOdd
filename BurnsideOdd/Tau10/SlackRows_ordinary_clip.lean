import BurnsideOdd.Tau10.SlackRows_reflected_high

namespace BurnsideOdd.TenRows.SlackRows

open Classical RankCtx RankR Ind GapMid EqualityRows S71d WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem left_clip_before (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (vac : r.a.middleHousing=0) (cl : r.a.clipped false)
    {c : EqualityRows.Ordinary r.a.cuts r.a.ops.A r.a.ops.B} {a : Face s r.a.cuts.X c.P c.b c.center}
    (e : Extension a) {i : ℕ} (on : EqualityRows.Ordinary.OnRow r.a c) (pre : a.pre=c.armL++c.sideL)
    (g : [i,i+1,i+2,i+3].map r.a.firstSplit=(innerCuts r.a).map some) {W : Wd m}
    (high : HighReturn s W e.left (e.back++c.center++e.front) r.a.ops.A c.b.length) :
    e.left.length<rawPos r.a (start w i+w.mark.length) := by
  obtain ⟨q,Q,b,word,mx,ext,hb,fr,len,long,_,scan,image⟩ := high
  have two := selected_counts r key odd floor false
  have count : 2≤net r.trims false := by simpa [bit,cl] using two.ge
  have early : ¬rawPos r.a (start w i+w.mark.length)≤e.left.length := by
    intro fit
    have sp : r.a.p=⟨c.armL,c.sideL,c.center,c.sideR,[],c.armR⟩ := on
    have src : e.left <+: r.a.cuts.X := ⟨e.back++c.center++a.post,by calc
      _ = a.pre++c.center++a.post := by rw [e.nearX];simp only [List.append_assoc]
      _ = _ := a.word.symm⟩
    have pw : e.left <+: W := word ▸ (show e.left <+: e.left++q++Q from (List.prefix_append _ _).trans (List.prefix_append _ _))
    have cap : e.left.length≤(r.a.p.near++r.a.p.side₁).length := by
      rw [sp];change _≤(c.armL++c.sideL).length
      rw [←pre,e.nearX,List.length_append];omega
    have ax := (hyps s.val (by omega) (by decide) (by omega)).1
    apply vacant_clip_at r key floor vac cl count pw src cap _ le_rfl _ ⟨e.left,Q,⟨word,mx,b,hb,fr,long⟩,rfl⟩ scan image
    · intro j split _
      have ii : r.a.firstSplit i=some (visible w (r.a.bd 1)) := (List.cons.inj g).1
      have loc {k} (eq : r.a.firstSplit k=some (visible w (r.a.bd 1))) :
          start w k<visible w (r.a.bd 1) ∧ visible w (r.a.bd 1)<start w k+w.mark.length := by
        simpa using List.find?_some (show (r.a.ordered.map Span.hi).find? _=some _ from eq)
      have f₁ := loc ii
      have f₂ := loc split
      have id : i=j := by
        rcases lt_trichotomy i j with lt|eq|gt
        · have := marks_order (w:=w) lt;omega
        · exact eq
        · have := marks_order (w:=w) gt;omega
      subst j
      have lo := cl.1
      change r.a.cuts.raw<w.q at lo
      have beg : w.q≤start w i := by unfold start;omega
      change r.a.cuts.pp+(start w i-r.a.cuts.raw)+w.mark.length≤_
      change r.a.cuts.pp+(start w i+w.mark.length-r.a.cuts.raw)≤_ at fit;omega
    · have empty : seg W e.left.length e.left.length=[] := by simp [seg]
      rw [empty];exact S47.short_nil ax (by decide)
  exact Nat.lt_of_not_ge early

end BurnsideOdd.TenRows.SlackRows
