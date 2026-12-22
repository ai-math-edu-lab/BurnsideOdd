import BurnsideOdd.Tau10.SlackRows_extension
import BurnsideOdd.Tau10.EqualityRows_border
import BurnsideOdd.Tau10.SlackRows_clip

namespace BurnsideOdd.TenRows.SlackRows

open Classical RankCtx RankR GapMid S71d WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem grid_down {i j : ℕ} (ij : i≤j) (hj : j∈grid w) : i∈grid w := by
  obtain ⟨ran,en⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ij.trans_lt (Finset.mem_range.mp ran)),
    (Nat.add_le_add_right (RowConstruction.start_mono w ij) _).trans en⟩

theorem extension_band (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (floor : 377≤n) (vac : r.a.middleHousing=0) (mid : r.a.p.ordinary≠[])
    {l I R : Wd m} (word : r.a.cuts.X=l++I++R) (frac : (ctxR s.val).IsFrac I)
    (near : l.length≤(r.a.p.near++r.a.p.side₁).length)
    (far : (r.a.p.near++r.a.p.side₁++r.a.p.ordinary).length≤l.length+I.length) :
    ∃ i, [i,i+1,i+2,i+3].map r.a.firstSplit=(innerCuts r.a).map some ∧
      EqualityRows.rawPos r.a (start w i)<l.length ∧ l.length+I.length<EqualityRows.rawPos r.a (start w (i+3)+w.mark.length) ∧
      (EqualityRows.rawPos r.a (start w i+w.mark.length)≤l.length ∨ l.length+I.length≤EqualityRows.rawPos r.a (start w (i+3))) ∧
      (l.length<EqualityRows.rawPos r.a (start w i+w.mark.length) → GapMid.pw (w.a₀++w.a₁) 10 <:+: I) ∧
      S47.Short (ctxR s.val) 12 I := by
  obtain ⟨i,sp,last,left,right⟩ := four_consecutive r key floor vac
  let a := r.a
  let g := a.cuts
  let p := EqualityRows.rawPos a
  let lo := fun j => start w (i+j)
  let hi := fun j => lo j+w.mark.length
  have geo {j t : ℕ} (jt : j<t) : hi j≤lo t := EqualityRows.marks_order (by omega : i+j < i+t)
  have pp {j t : ℕ} (le : j≤t) : p j≤p t := Nat.add_le_add_left (Nat.sub_le_sub_right le _) _
  have pair (j t : ℕ) (jt : j<t) (tj : t≤3) (hl : l.length≤p (lo j)) (hr : p (hi t)≤l.length+I.length) : False := by
    have g₁ := grid_down (show i+j ≤ i+3 by omega) last
    have g₂ := grid_down (show i+t ≤ i+3 by omega) last
    have lbound : g.raw≤lo j := left.trans (RowConstruction.start_mono w (by omega))
    have rbound : hi t≤g.rawEnd := (Nat.add_le_add_right (RowConstruction.start_mono w (show i+t ≤ i+3 by omega)) _).trans right
    have nf := EqualityRows.mark_pair a floor g₁ g₂ (by omega) lbound rbound
    exact nf (isFrac_infix frac (GapMid.seg_eq word ▸ seg_sub _ hl hr))
  have sp₁ : a.firstSplit (i+1)=some (visible w (a.bd 2)) := (List.cons.inj (List.cons.inj sp).2).1
  have sp₂ : a.firstSplit (i+2)=some (visible w (a.bd 3)) := by
    have eq := congrArg (fun q : List (Option ℕ) => q[2]?) sp
    simpa [innerCuts,mid,a] using eq
  have split {j t} (z : a.firstSplit j=some t) : start w j<t ∧ t<start w j+w.mark.length := by
    simpa using List.find?_some (show (a.ordered.map Span.hi).find? _=some _ from z)
  have c₂ := split sp₁
  have c₃ := split sp₂
  have bv := interior_visible r key
  let N := a.p.near.length
  let U := N+a.p.side₁.length
  let V := U+a.p.ordinary.length
  have v₂ : a.bd 2=project g U := by simp [Layout.bd,Spelling.words,List.take,U,N,g]
  have v₃ : a.bd 3=project g V := by simp [Layout.bd,Spelling.words,List.take,V,U,N,g,Nat.add_assoc]
  change g.pp<N ∧ N+(interior a.p).length<g.qq ∧ w.q<g.raw+(N-g.pp) ∧ g.raw+(N+(interior a.p).length-g.pp)<stop w at bv
  simp only [interior,List.length_append] at bv
  have UL : N≤U := Nat.le_add_right ..
  have UV : U≤V := Nat.le_add_right ..
  have VL : V=N+a.p.side₁.length+a.p.ordinary.length := rfl
  have UL' : U=N+a.p.side₁.length := rfl
  have coords (j : ℕ) (nj : N≤j) (jv : j≤V) :
      visible w (project g j)=g.raw+(j-g.pp) := by unfold visible project;omega
  rw [v₂,coords _ UL UV] at c₂
  rw [v₃,coords _ (UL.trans UV) le_rfl] at c₃
  change l.length≤(a.p.near++a.p.side₁).length at near
  change (a.p.near++a.p.side₁++a.p.ordinary).length≤l.length+I.length at far
  simp only [List.length_append] at near far
  have n0 : a.p.near.length=N := rfl
  have on₁ : l.length≤p (hi 1) := by change _≤g.pp+(start w (i+1)+w.mark.length-g.raw);omega
  have on₂ : p (lo 2)≤l.length+I.length := by change g.pp+(start w (i+2)-g.raw)≤_;omega
  have e₁ := (pp (geo (show 1<2 by decide))).trans on₂
  have e₂ := on₁.trans (pp (geo (show 1<2 by decide)))
  have leftEdge : p (lo 0)<l.length := Nat.lt_of_not_ge (fun h => pair 0 1 (by decide) (by decide) h e₁)
  have rightEdge : l.length+I.length<p (hi 3) := Nat.lt_of_not_ge (fun h => pair 2 3 (by decide) le_rfl e₂ h)
  have separated : p (hi 0)≤l.length ∨ l.length+I.length≤p (lo 3) := by
    by_contra! hit
    exact pair 1 2 (by decide) (by decide) (hit.1.le.trans (pp (geo (show 0<1 by decide))))
      ((pp (geo (show 2<3 by decide))).trans hit.2.le)
  have start₀ : lo 0=start w i := rfl
  have stream := EqualityRows.clipped_stream r floor left
    ((RowConstruction.start_mono w (Nat.le_add_right i 3)).trans (Nat.le_add_right _ _)) right
    (by unfold start;omega) (Finset.mem_filter.mp last).2
  have mark₁ (early : l.length<p (hi 0)) : GapMid.pw (w.a₀++w.a₁) 10 <:+: I := by
    have gap := (pp (geo (show 0<1 by decide)))
    have low : g.raw≤lo 1 := left.trans (RowConstruction.start_mono w (by omega))
    have high : hi 1≤g.rawEnd := (Nat.add_le_add_right (RowConstruction.start_mono w (show i+1 ≤ i+3 by omega)) _).trans right
    have rd := raw_mark r (grid_down (show i+1 ≤ i+3 by omega) last) low high
    have sz : p (hi 1)=p (lo 1)+w.mark.length := by change g.pp+(lo 1+w.mark.length-g.raw)=g.pp+(lo 1-g.raw)+w.mark.length;omega
    have sub := seg_sub g.X (early.le.trans gap) e₁
    rw [sz,GapMid.seg_eq word] at sub
    change seg g.X (p (lo 1)) (p (lo 1)+w.mark.length)=w.mark at rd
    rw [rd] at sub
    have pat : GapMid.pw (w.a₀++w.a₁) 10 <+: w.mark := by change _ <+: GapMid.pw _ w.mm++w.a₀;rw [r.ten];exact List.prefix_append _ _
    exact pat.isInfix.trans sub
  refine ⟨i,sp,leftEdge,rightEdge,separated,mark₁,stream.infix ?_⟩
  rw [←GapMid.seg_eq word]
  exact seg_sub _ leftEdge.le rightEdge.le

end BurnsideOdd.TenRows.SlackRows
