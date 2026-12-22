import BurnsideOdd.Tau10.EqualityRows_positions

namespace BurnsideOdd.TenRows.EqualityRows

open Classical WindowBranches RankR Ind S71d GapMid Sp12E

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem visible_middle (a : Layout w)
    (left : cut a 1 < cut a 2) (right : cut a 3 < cut a 4) (ne : a.p.ordinary ≠ []) :
    cut a 2 < cut a 3 := by
  have l := List.length_pos_of_ne_nil ne
  simp [cut,Layout.bd,Spelling.words,project,visible] at left right ⊢
  omega

private theorem side_pair {p} (r : RealizedRow w p) (sides : r.b.sides=2) :
    cut r.a 1<cut r.a 2 ∧ cut r.a 3<cut r.a 4 := by
  have c := r.counts
  simp only [Budget.tuple,Prod.mk.injEq] at c
  have e : r.b.sides=(r.a.slot 1).live+(r.a.slot 3).live := c.2.2.2.1
  change _ = (if cut r.a 1<cut r.a 2 then 1 else 0)+(if cut r.a 3<cut r.a 4 then 1 else 0) at e
  split at e <;> split at e <;> omega

theorem type3_reserve {a : Layout w} (h : PrepInput a.cuts a.ops) (floor : 377≤n)
    (low : n*h.a.length<h.u.length+20*h.a.length) :
    11*h.a.length≤h.x.length ∧ 11*h.a.length≤h.y.length := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,root,frac,_,sum,small,_,lx,ly,_⟩ := h.seam
  have sub : h.core <:+: h.u := ⟨_,_,by simpa only [List.append_assoc] using sum.symm⟩
  have sc := small h.a root h.core (List.infix_refl _) (S47.frac_sub frac sub)
  have len := congrArg List.length sum
  simp only [List.length_append] at len
  change (h.x.length : ℚ) ≤ ((n:ℚ)/2+3*10+1)*h.a.length at lx
  change (h.y.length : ℚ) ≤ ((n:ℚ)/2+3*10+1)*h.a.length at ly
  change h.core.length < 40*h.a.length at sc
  have floor' := Nat.mul_le_mul_right h.a.length floor
  have hn : (377:ℚ)*h.a.length≤(n:ℚ)*h.a.length := by exact_mod_cast floor'
  have hc : (h.core.length:ℚ)<40*h.a.length := by exact_mod_cast sc
  have hu : (n:ℚ)*h.a.length<h.u.length+20*(h.a.length:ℚ) := by exact_mod_cast low
  have le : (h.u.length:ℚ)=h.x.length+h.core.length+h.y.length := by exact_mod_cast len
  constructor
  · exact_mod_cast (show (11:ℚ)*h.a.length ≤ h.x.length by nlinarith only [hn,hc,hu,le,ly,Nat.cast_nonneg (α:=ℚ) h.a.length])
  · exact_mod_cast (show (11:ℚ)*h.a.length ≤ h.y.length by nlinarith only [hn,hc,hu,le,lx,Nat.cast_nonneg (α:=ℚ) h.a.length])

theorem two_sides_no_period (r : RealizedRow w true) (floor : 377≤n)
    (kind : r.kind=.F) (side : r.b.sides=2) (per : r.b.periodic=0) :
    ∃ (h : PrepInput r.a.cuts r.a.ops) (pre d e ρ loss : Wd m),
      r.a.p=⟨r.a.cuts.left,d,[],e,ρ,r.a.cuts.right⟩ ∧
      d≠[] ∧ h.P=r.a.p.near++pre ∧ h.S=loss++r.a.p.far ∧
      S47.Short (ctxR s.val) 10 pre ∧ S47.Short (ctxR s.val) 20 loss ∧
      11*h.a.length≤h.x.length ∧ 11*h.a.length≤h.y.length := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨pl,pr⟩ := side_pair r side
  have src := r.source
  rw [kind] at src
  obtain ⟨_,_,none4,h,lit|ord|fwd⟩ := src
  · obtain ⟨_,_,_,_,sp,_⟩ := lit
    have zero := slot_nil r.a (i:=1) (by simp [sp,Spelling.words])
    change (if cut r.a 1<cut r.a 2 then 1 else 0)=0 at zero
    simp [pl] at zero
  · obtain ⟨a,b,c,d,e,f,g,v,Y,_,_,ty,_,_,sp⟩ := ord
    have non : r.a.p.ordinary≠[] := by
      split at sp <;> rw [sp] <;> simp [ty.hne]
    have vis := visible_middle r.a pl pr non
    have ct := r.counts
    simp only [Budget.tuple,Prod.mk.injEq] at ct
    have eq : r.b.periodic=(r.a.slot 2).live+(r.a.slot 4).live := ct.2.2.2.2.1
    change _=(if cut r.a 2<cut r.a 3 then 1 else 0)+_ at eq
    simp [vis,per] at eq
    omega
  · obtain ⟨pre,d,e,ρ,p,_,sp,_,_,right,low,_,piece,_,rtc,_⟩ := fwd
    have ne : d ≠ [] := by
      intro nil
      have z := slot_nil r.a (i:=1) (by simp [sp,nil,Spelling.words])
      change (if cut r.a 1<cut r.a 2 then 1 else 0)=0 at z
      simp [pl] at z
    obtain ⟨D₂,D₃,t,E₁,E₂,tr,_,_,_⟩ := piece.resolve_right (fun z => ne z.1)
    have spre := S47.side_short ax (show (ctxR s.val).Side pre from ⟨_,_,_,tr,Or.inl rfl⟩)
    have reserve := type3_reserve h floor low
    have loss : ∃ u, h.S=u++r.a.cuts.right ∧ S47.Short (ctxR s.val) 20 u := by
      rcases right with nil|same
      · obtain ⟨A,B,C,D,E,F,K,t,td,te,ks,eq,_⟩ := rtc nil ne
        obtain ⟨u,eu⟩ := h.seam.2.2.2.2.2.2.2.2.2.2.2.2.1
        have loss' : h.S=u++r.a.cuts.right := eu.symm
        rw [ctxR_winv] at eq
        exact ⟨u,loss',LossStageNs.rightLoss_short s.val ax ⟨_,_,_,td,Or.inr (Or.inr rfl)⟩
          ⟨_,_,_,te,Or.inr (Or.inl rfl)⟩ ks eq loss'⟩
      · exact ⟨[],by simpa using same.symm,S47.short_nil ax (by decide)⟩
    obtain ⟨u,eu,small⟩ := loss
    exact ⟨h,pre,d,e,ρ,u,sp,ne,by simpa [sp] using p,by simpa [sp] using eu,spre,small,reserve⟩

end

end BurnsideOdd.TenRows.EqualityRows
