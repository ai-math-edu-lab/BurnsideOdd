import BurnsideOdd.Tau10.EqualityRows_stream

namespace BurnsideOdd.TenRows.EqualityRows

open Classical WindowBranches RankR Ind S71c S71d GapMid Sp12E RunCls

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def survivor (a : Layout w) (d : Bool) := if d then FreeGroup.invRev a.p.far else a.p.near

def farEdge (a : Layout w) (d : Bool) := if d then a.cuts.X.length-a.cuts.pp else a.cuts.qq

theorem shared_arm (a : Layout w) (d : Bool) :
    survivor a d <+: a.rawWord d ∧ survivor a d <+: a.operand d := by
  cases d
  · exact ⟨⟨_,by simpa [survivor,Layout.rawWord,Spelling.words,List.append_assoc] using a.spell.symm⟩,a.sharedL⟩
  · obtain ⟨t,et⟩ := a.sharedR
    have ex : a.cuts.X = (a.p.near++a.p.side₁++a.p.ordinary++a.p.side₂++a.p.forward)++a.p.far := by
      simpa [Spelling.words,List.append_assoc] using a.spell
    simp only [survivor,Layout.rawWord,Layout.operand,ite_true,ex,←et,FreeGroup.invRev_append]
    exact ⟨List.prefix_append _ _,List.prefix_append _ _⟩

structure ArmView (a : Layout w) (d : Bool) : Prop where
  endAt : a.armOrigin d + (a.arm d).size = (survivor a d).length
  before : (survivor a d).length ≤ farEdge a d
  stream : S47.Short (ctxR s.val) 12 (seg (a.rawWord d) (a.armOrigin d) (farEdge a d))
  covered : ¬(ctxR s.val).IsFrac (seg (a.rawWord d) (a.armOrigin d) (survivor a d).length)

private theorem reverse_cover {X : Wd m} {l u : ℕ} (_ax : (ctxR s.val).Axioms)
    (lu : l≤u) (fit : u≤X.length) :
    seg (FreeGroup.invRev X) (X.length-u) (X.length-l) =
      winv (ctxR s.val).inv (seg X l u) := by
  rw [←ctxR_winv s.val X,LayLarge.seg_winv _ _ (by omega) (by omega)]
  congr 2 <;> omega

theorem cut_mono (a : Layout w) : Monotone (cut a) := by
  intro i j ij
  have pref := List.take_prefix i (a.p.words.take j)
  rw [List.take_take,Nat.min_eq_left ij] at pref
  obtain ⟨rest,eq⟩ := pref
  unfold cut Layout.bd visible project
  rw [←eq,List.flatten_append,List.length_append]; omega

theorem two_separated {p} (r : RealizedRow w p) (side : r.b.sides=2) :
    cut r.a 1 < cut r.a 5 := by
  have c := r.counts
  simp only [Budget.tuple,Prod.mk.injEq] at c
  have h := c.2.2.2.1
  change _=(if cut r.a 1<cut r.a 2 then 1 else 0)+(if cut r.a 3<cut r.a 4 then 1 else 0) at h
  have le := cut_mono r.a (show 2≤5 by decide)
  split at h <;> split at h <;> omega

open private bd0 bd6 from BurnsideOdd.Tau10.EqualityRows_edges in
theorem separated_clip {p} (r : RealizedRow w p) (floor : 377≤n) (full : Full r.b)
    (sep : cut r.a 1<cut r.a 5) {d : Bool} (clip : r.a.clipped d) (other : ¬r.a.clipped (!d))
    (many : 1<((r.a.arm d).marks w).card) : ArmView r.a d := by
  let a := r.a
  let g := a.cuts
  have st := g.win.1.2.2.2.1.2.1.1
  have pq : g.pp≤g.qq := st.2.2.1
  have qq : g.qq≤g.X.length := st.2.2.2.1
  have bound (i) : w.q ≤ cut a i ∧ cut a i ≤ stop w := ⟨le_max_left ..,max_le (Nat.le_add_right ..) (min_le_right ..)⟩
  have epos := (facing_equality r full).1 (!d)
  have live : (facing a (!d)).lo < (facing a (!d)).hi := by
    by_contra no
    change (facing a (!d)).live+bit (a.clipped (!d))=1 at epos
    simp [Span.live,bit,no,show ¬a.clipped (!d) from other] at epos
  have endraw : g.rawEnd=g.raw+(g.qq-g.pp) := rfl
  have b1 : a.bd 1=project g a.p.near.length := by simp [Layout.bd,Spelling.words,g]
  have b5 : a.bd 5=project g (g.X.length-a.p.far.length) := by
    simp only [Layout.bd,g,a.spell,Spelling.words]
    simp
    congr 1 <;> omega
  have rawEnd : rawPos a g.rawEnd=g.qq := by change g.pp+(g.rawEnd-g.raw)=g.qq;omega
  have rawStart : rawPos a g.raw=g.pp := by simp [rawPos,g]
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  cases d
  · change g.raw < w.q ∧ w.q < a.bd 1 at clip
    change visible w g.rawEnd < visible w g.s₃ at live
    have stop' : g.rawEnd < stop w := by unfold visible at live;omega
    have edge : cut a 1 < cut a 5 := sep
    have lim := (bound 5).2
    have ed : cut a 1 < stop w := edge.trans_le lim
    have inner : a.bd 1 < g.rawEnd := by
      have second : a.bd 5 ≤ g.rawEnd := by change g.raw+(min _ g.qq-g.pp)≤g.rawEnd;omega
      unfold cut visible at edge; omega
    have un : cut a 1=a.bd 1 := by unfold cut visible at ed ⊢;omega
    have near : rawPos a (cut a 1)=a.p.near.length := by
      rw [un,b1];rw [b1] at inner clip
      change g.pp+(g.raw+(min a.p.near.length g.qq-g.pp)-g.raw)=_
      unfold project at inner clip;omega
    have spans : (a.arm false).lo=w.q ∧ (a.arm false).hi=cut a 1 := by
      change visible w (a.bd 0)=_ ∧ _;rw [bd0];unfold visible;exact ⟨by change max w.q (min g.raw (stop w))=_;omega,rfl⟩
    have cover := housed_nonfraction a floor many (by rw [spans.1];exact clip.1.le)
      (by rw [spans.2,un];exact inner.le)
    rw [spans.1,spans.2,near] at cover
    have origin : a.armOrigin false=rawPos a w.q := by simp [Layout.armOrigin,spans.1,rawPos]
    have thin := clipped_stream r floor clip.1.le (by omega : w.q≤g.rawEnd) le_rfl le_rfl stop'.le
    rw [rawEnd] at thin
    change ArmView a false
    refine ⟨?_,?_,?_,?_⟩
    · change _=a.p.near.length
      rw [origin,Span.size,spans.1,spans.2,←near]
      change g.pp+(w.q-g.raw)+(cut a 1-w.q)=g.pp+(cut a 1-g.raw);omega
    · change a.p.near.length≤g.qq
      rw [←near,un];change g.pp+(a.bd 1-g.raw)≤g.qq;omega
    · simpa only [origin,Layout.rawWord,farEdge,Bool.false_eq_true,ite_false] using thin
    · simpa only [origin,Layout.rawWord,survivor,Bool.false_eq_true,ite_false] using cover
  · change a.bd 5<stop w ∧ stop w<g.rawEnd at clip
    change visible w g.s₀<visible w g.raw at live
    have start' : w.q < g.raw := by unfold visible at live;omega
    have left : cut a 1 < cut a 5 := sep
    have below := (bound 1).1
    have pos5 : w.q < a.bd 5 := by unfold cut visible at left below; omega
    have above : g.raw < a.bd 5 := by
      have lim : g.raw ≤ a.bd 1 := by change _≤g.raw+_;omega
      unfold cut visible at left;omega
    have un : cut a 5=a.bd 5 := by unfold cut visible;omega
    let t := g.X.length-a.p.far.length
    have far : a.p.far.length≤g.X.length := by simp [g,a.spell,Spelling.words];omega
    have cut5 : rawPos a (cut a 5)=t := by
      rw [un,b5];rw [b5] at above clip
      change g.pp+(g.raw+(min t g.qq-g.pp)-g.raw)=t
      change g.raw < g.raw+(min t g.qq-g.pp) at above
      change g.raw+(min t g.qq-g.pp)<stop w ∧ _ at clip;omega
    have spans : (a.arm true).lo=cut a 5 ∧ (a.arm true).hi=stop w := by
      change _ ∧ visible w (a.bd 6)=_;rw [bd6];exact ⟨rfl,by unfold visible;change max w.q (min g.rawEnd (stop w))=_;omega⟩
    have b := housed_nonfraction a floor many (by rw [spans.1,un];exact above.le)
      (by rw [spans.2];exact clip.2.le)
    rw [spans.1,spans.2,cut5] at b
    have thin := clipped_stream r floor (b:=g.raw) (e:=stop w) le_rfl (by omega) clip.2.le start'.le le_rfl
    rw [rawStart] at thin
    have fit : rawPos a (stop w)≤g.X.length := by change g.pp+(stop w-g.raw)≤g.X.length;omega
    have ord : t≤rawPos a (stop w) := by rw [←cut5];unfold rawPos;exact Nat.add_le_add_left (Nat.sub_le_sub_right (bound 5).2 _) _
    have inv := LayLarge.short_winv s.val ax thin
    rw [←reverse_cover ax (show g.pp≤rawPos a (stop w) from Nat.le_add_right ..) fit] at inv
    have origin : a.armOrigin true=g.X.length-rawPos a (stop w) := by simp [Layout.armOrigin,spans.2,rawPos,g]
    have rev : g.X.length-t=a.p.far.length := by dsimp [t];omega
    change ArmView a true
    refine ⟨?_,?_,?_,?_⟩
    · simp only [origin,Span.size,spans,survivor,ite_true,FreeGroup.invRev_length]
      rw [←rev,←cut5]
      change g.X.length-(g.pp+(stop w-g.raw))+(stop w-cut a 5)=g.X.length-(g.pp+(cut a 5-g.raw))
      omega
    · simp only [survivor,farEdge,ite_true,FreeGroup.invRev_length]
      rw [←rev,←cut5]
      change _ ≤ g.X.length-g.pp; apply Nat.sub_le_sub_left;exact Nat.le_add_right ..
    · simpa only [origin,Layout.rawWord,farEdge,ite_true] using inv
    · simp only [origin,Layout.rawWord,survivor,ite_true,FreeGroup.invRev_length]
      rw [←rev,reverse_cover ax ord fit]
      intro hf
      exact b (by simpa only [winv_winv ax.inv_inv] using ax.isFrac_winv hf)

theorem clipped_view {p} (r : RealizedRow w p) (floor : 377≤n) (full : Full r.b)
    (side : r.b.sides=2) {d : Bool} (clip : r.a.clipped d) (other : ¬r.a.clipped (!d))
    (many : 1<((r.a.arm d).marks w).card) : ArmView r.a d :=
  separated_clip r floor full (two_separated r side) clip other many

end

end BurnsideOdd.TenRows.EqualityRows
