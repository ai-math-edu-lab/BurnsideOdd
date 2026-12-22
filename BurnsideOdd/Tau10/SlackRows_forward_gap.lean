import BurnsideOdd.Tau10.SlackRows_clearance

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind GapMid S47h S71c S71d WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

open private seeds from BurnsideOdd.Tau10.SlackRows_turns in
theorem forward_pair (r : RealizedRow w true) (h : PrepInput r.a.cuts r.a.ops)
    (odd : n%2=1) (floor : 377≤n) (fw : Forward r h) :
    let B := r.a.p.near++r.a.p.side₁
    ∃ W g q, B <+: W ∧ B <+: r.a.cuts.X ∧ B.length≤g ∧
      S47.Short (ctxR s.val) 10 (seg W B.length g) ∧ OccAt (ctxR s.val) 53 W g q ∧
      W∈S47.SCan (ctxR s.val) ((n:ℚ)-85) ∧ canRw s.val (tieCR s.val) W=r.a.ops.A ∧
      ∃ U S b, TurnG (ctxR s.val) r.a.ops.A W h.P U S h.a b ∧ (ctxR s.val).IsCompl h.a U b ∧
        (ctxR s.val).LongOcc 53 r.a.ops.A h.P U S ∧ r.a.p.near.length≤h.P.length ∧
        S47.Short (ctxR s.val) 10 (seg r.a.ops.A r.a.p.near.length h.P.length) := by
  obtain ⟨pre,d,e,ρ,d₂,d₃,v₀,Y,e₁,e₂,K,tail,sp,_,mid,_,rp,_,depth,p,tri,orig,D,st,red⟩ := fw
  obtain ⟨t,S',v,W,rest,M,E₁,E₂,E₃,R,turn,two,_,_,far,Zlen⟩ :=
    factor_on_first h odd floor p ((seeds h floor (by omega)).1.le.trans' (by omega))
  obtain ⟨_,_,_,_,_,_,_,out,_,_,_,_,_,root,fu,_,spell,short,_,_,ly,_⟩ := h.seam
  let ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have ap := (ax.root_primitive _ root).length_pos
  have floorq : (377:ℚ)*h.a.length ≤ (n:ℚ)*h.a.length := by exact_mod_cast Nat.mul_le_mul_right h.a.length floor
  have room : (h.x++t).length + 74*h.a.length ≤ n*h.a.length := by
    exact_mod_cast (by nlinarith : ((h.x++t).length:ℚ)+74*h.a.length≤(n:ℚ)*h.a.length)
  have seed := (seeds h floor (by omega)).1
  have low : (h.x++t).length < n*h.a.length := by omega
  have comp : (ctxR s.val).IsCompl h.a (h.x++t) v := by
    rcases turn.compl with yes|ex
    · exact yes
    · have exlen := ex.length
      change (h.x++t).length = n*h.a.length+v.length at exlen; omega
  have mass := comp.length
  change (h.x++t).length+v.length=n*h.a.length at mass
  have mlen := congrArg List.length two.hv
  simp only [List.length_append] at mlen
  have near := p.hD₂
  have mlong : 53*h.a.length ≤ M.length := by omega
  have kt : FreeGroup.invRev K <+: tail := ⟨e₂++ρ,by rw [st,List.append_assoc]⟩
  have kl := congrArg List.length st
  simp only [List.length_append,FreeGroup.invRev_length] at kl
  have rp' := List.length_pos_of_ne_nil rp
  let Z := r.a.cuts.left++d++e₁
  have preK : r.a.cuts.left++d₃=Z++K := by simp [Z,D,List.append_assoc]
  obtain ⟨y,Q,farQ,eq,hq,frac,fy⟩ := forward_site h floor p turn two comp
    (by simp only [List.length_append]; omega) low (by omega) orig preK kt (by omega)
    (forward_backward_read D st red)
  have long : 53*h.a.length ≤ (K++M++y).length := by simp only [List.length_append]; omega
  have csize := short _ root _ (List.infix_refl _) (S47.frac_sub fu ⟨h.x,h.y,spell.symm⟩)
  change h.core.length < 40*h.a.length at csize
  have lens := congrArg List.length spell
  have pred := congrArg List.length orig
  have ray := congrArg List.length p.hv₀
  simp only [List.length_append,FreeGroup.invRev_length,length_flatten_replicate] at lens pred ray
  change (h.y.length:ℚ)≤((n:ℚ)/2+3*10+1)*h.a.length at ly
  have bound : (K++M++y).length < h.y.length+50*h.a.length := by
    simp only [List.length_append] at mass room ⊢; omega
  have bq : ((K++M++y).length:ℚ) < ((n:ℚ)/2+81)*h.a.length := by
    have cast : ((K++M++y).length:ℚ) < h.y.length+50*(h.a.length:ℚ) := by exact_mod_cast bound
    linarith
  have invroot := ax.root_inv _ root
  rw [ctxR_inv,TowerGlue.winv_linv] at invroot
  have scan := factor_scan (s:=s) odd floor r.a.ops.fixedA turn two eq
    (show Z <+: r.a.cuts.left++d₃ from ⟨K,preK.symm⟩)
    (show Q <:+ E₃++R from ⟨y,farQ.symm⟩) hq invroot frac
    (by rw [FreeGroup.invRev_length]; omega)
    (by rw [FreeGroup.invRev_length]; nlinarith [Nat.cast_nonneg (α:=ℚ) h.a.length])
  let B := r.a.cuts.left++d
  have bw : W=B++e₁++((K++M++y)++Q) := by simpa only [Z,B,List.append_assoc] using eq
  have bz : Z.length=B.length+e₁.length := List.length_append
  have read := GapMid.seg_eq bw
  have prefixX : B <+: r.a.cuts.X := by rw [out,mid];exact ⟨e++ρ++r.a.cuts.right,by simp only [B,List.append_assoc]⟩
  rw [sp]
  refine ⟨W,Z.length,K++M++y,⟨e₁++((K++M++y)++Q),by simpa only [B,List.append_assoc] using bw.symm⟩,
    prefixX,by change B.length≤Z.length;omega,?_,?_,scan,
    return_at_85 (s:=s) odd floor r.a.ops.fixedA turn (by simp only [List.length_append];omega) scan,?_⟩
  · change S47.Short _ 10 (seg W B.length Z.length)
    rw [bz,read]; exact S47.side_short ax ⟨_,_,_,tri,Or.inl rfl⟩
  · exact ⟨Z,Q,⟨eq,hq,_,invroot,frac,by simpa only [FreeGroup.invRev_length] using long⟩,rfl⟩

  · refine ⟨h.x++t,S',v,turn,comp,⟨turn.hA,turn.max,h.a,turn.root,comp.fracPower,by simp only [List.length_append];omega⟩,?_,?_⟩
    · change r.a.cuts.left.length≤h.P.length
      rw [p.hL,List.length_append];omega
    · have eq : r.a.ops.A=r.a.cuts.left++pre++((h.x++t)++S') := by rw [turn.hA,p.hL];simp only [List.append_assoc]
      change S47.Short _ 10 (seg r.a.ops.A r.a.cuts.left.length h.P.length)
      rw [p.hL,List.length_append,GapMid.seg_eq eq]
      exact S47.side_short ax (Blk.side_D₁ two)

theorem forward_gap (r : RealizedRow w true) (h : PrepInput r.a.cuts r.a.ops)
    (odd : n%2=1) (floor : 377≤n) (fw : Forward r h) :
    let B := r.a.p.near++r.a.p.side₁
    ∃ W g q, B <+: W ∧ B <+: r.a.cuts.X ∧ B.length≤g ∧
      S47.Short (ctxR s.val) 10 (seg W B.length g) ∧ OccAt (ctxR s.val) 53 W g q ∧
      W∈S47.SCan (ctxR s.val) ((n:ℚ)-85) ∧ canRw s.val (tieCR s.val) W=r.a.ops.A := by
  obtain ⟨W,g,q,h₁,h₂,h₃,h₄,h₅,h₆,h₇,_⟩ := forward_pair r h odd floor fw
  exact ⟨W,g,q,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

end BurnsideOdd.TenRows.SlackRows
