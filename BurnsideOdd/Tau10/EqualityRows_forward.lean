import BurnsideOdd.Tau10.EqualityRows_middle
import BurnsideOdd.Tau11.LayoutPrepared_t3w

namespace BurnsideOdd.TenRows.EqualityRows

open Classical RankR RankCtx Ind S71d GapMid Sp12E S47h WindowBranches

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

open private short_frac_no_three three_free_no_three from BurnsideOdd.Tau11.LayoutPrepared_t3w in
theorem exclude_forward_three {p} (r : RealizedRow w p) (floor : 377≤n)
    (full : Full r.b) (arms : r.b.arms=2) (sides : r.b.sides=2) (per : r.b.periodic=1)
    (h : PrepInput r.a.cuts r.a.ops) {pre d e ρ : Wd m}
    (left : h.P = r.a.cuts.left++pre) (mid : r.a.cuts.middle=d++e++ρ)
    (spell : r.a.p=⟨r.a.cuts.left,d,[],e,ρ,r.a.cuts.right⟩)
    (tail : ρ <:+ h.u) (right : ρ=[] ∨ r.a.cuts.right=h.S)
    (piece : PieceT (ctxR s.val) h.a h.u h.S r.a.cuts.left d e (ρ++r.a.cuts.right) pre) : False := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have triple := forward_pattern r full arms sides per spell mid
  have ⟨_,side,_,_⟩ := active_middle r arms sides
  rcases piece with ⟨D₂,D₃,t,E₁,E₂,tri,old,_,tri'⟩ | ⟨nil,_⟩
  · have sd : (ctxR s.val).Side D₃ := ⟨_,_,_,tri,Or.inr (Or.inr rfl)⟩
    have se : (ctxR s.val).Side e := ⟨_,_,_,tri',Or.inr (Or.inr rfl)⟩
    have hit : w.mark <:+: ρ := by
      by_contra fail
      apply three_free_no_three pat.eq _ _ fail (mid ▸ triple)
      · intro hd
        exact GapMid.side_noPow s.val ax sd (show d <+: D₃ from ⟨t,old.symm⟩).isInfix
          pat.root (pat.pow.trans hd)
      · intro he
        exact GapMid.side_noPow s.val ax se (List.infix_refl _) pat.root (pat.pow.trans he)
    have rgt := right.resolve_left (fun nil => by
      have len := hit.length_le; rw [nil,List.length_nil] at len
      have := mark_positive (w:=w); omega)
    obtain ⟨_,_,_,_,_,_,_,orig,tg,_⟩ := h.seam
    let T := setData s.val (D0 s.val)
    have can : h.P++h.u++h.S ∈ T.Can (k+1) := tg.hA ▸ tg.can
    have maxL : ∀ (P : Wd m) (z : Fin m × Bool), h.P=P++[z] → ¬FracPower h.a ([z]++h.u) := by
      intro P z eq f
      exact List.cons_ne_nil _ _ (tg.max.2 [z] [] P h.S eq (by simp) ⟨_,tg.root,by simpa using f⟩).1
    have compl : TurnCompl n h.a h.u h.v := by
      rcases tg.compl with ⟨z,ez,ev⟩ | pos
      · exact Or.inl (by rw [ev,ctxR_inv,TowerGlue.winv_linv,FreeGroup.invRev_invRev]; exact ez)
      · exact Or.inr pos.1
    have big : 10*h.a.length ≤ h.u.length := by
      have := Nat.mul_le_mul_right h.a.length (show 10≤n-115 by omega)
      have := h.deep
      omega
    have output' : r.a.cuts.X=(r.a.cuts.left++d++e)++ρ++h.S := by
      rw [orig,mid,rgt]; simp only [List.append_assoc]
    obtain ⟨N,line⟩ := h.phase
    obtain ⟨exc,lit⟩ := LayoutStages.marked_forward_remnant T le_rfl (RankR.ih3 s.val (by omega))
      (by decide) tg.root pat.root can line big maxL compl (tg.hB.symm.trans output') tail
      (pat.pow.trans hit)
    have word := (tg.hB.trans lit).symm.trans orig
    rw [left,rgt] at word
    have middle : pre++h.v=r.a.cuts.middle :=
      List.append_cancel_left (by simpa only [List.append_assoc] using List.append_cancel_right word :
        r.a.cuts.left++(pre++h.v)=r.a.cuts.left++r.a.cuts.middle)
    have oldSide : (ctxR s.val).Side pre := ⟨_,_,_,tri,Or.inl rfl⟩
    exact short_frac_no_three ax pat (S47.side_short ax oldSide) tg.root
      (S47.frac_sub (compl_fracPower tg.compl) (show h.v <:+ h.u from ⟨_,exc.symm⟩).isInfix)
      (middle ▸ triple)
  · have z := slot_nil r.a (i:=1) (by simp [spell,Spelling.words,nil])
    simp [Span.live,bit,side] at z

theorem ordinary_only (r : RealizedRow w true) (floor : 377≤n) (full : Full r.b)
    (kind : r.kind=.P) (sides : r.b.sides=2) (per : r.b.periodic=1) :
    ∃ (h : PrepInput r.a.cuts r.a.ops) (d₁ d₂ d₃ rem e₁ e₂ e₃ v₀ Y : Wd m),
      s.val.TurnP1 (k+1) h.a h.P r.a.cuts.left d₁ d₂ d₃ v₀ Y ∧
      (ctxR s.val).Type2 h.P h.S h.v r.a.cuts.left d₁ d₂ d₃ rem e₁ e₂ e₃ r.a.cuts.right ∧
      r.a.cuts.middle=d₃++rem++e₃ ∧ h.u.length<n*h.a.length ∧
      (if twoOriginal r.a.cuts then
        r.a.p=⟨r.a.cuts.left++P719.lcp d₃ d₁,P719.dM d₃ d₁ d₂,
          P719.dQ d₃ d₁ d₂++rem++P719.lcp e₃ e₁,P719.dM e₃ e₁ e₂,[],P719.dQ e₃ e₁ e₂++r.a.cuts.right⟩
       else r.a.p=⟨r.a.cuts.left,d₃,rem,e₃,[],r.a.cuts.right⟩) := by
  have src := r.source
  rw [kind] at src
  obtain ⟨_,arms,_,h,literal|ordinary|forward⟩ := src
  · have side := (active_middle r arms sides).2.1
    obtain ⟨_,_,_,_,spell,_⟩ := literal
    have nil := slot_nil r.a (i:=1) (by simp [spell,Spelling.words])
    simp [Span.live,bit,side] at nil
  · obtain ⟨a,b,c,d,e,f,g,v,Y,_,first,ty,mid,low,spell⟩ := ordinary
    exact ⟨h,a,b,c,d,e,f,g,v,Y,first,ty,mid,low,spell⟩
  · obtain ⟨pre,d,e,ρ,left,mid,spell,tail,_,right,_,_,piece,_⟩ := forward
    exact (exclude_forward_three r floor full arms sides per h left mid spell tail right piece).elim

end

end BurnsideOdd.TenRows.EqualityRows
