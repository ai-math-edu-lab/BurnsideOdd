import BurnsideOdd.Tau10.SlackRows_anchor_input

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind GapMid S47h S71c S71d WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

open private seeds from BurnsideOdd.Tau10.SlackRows_turns in
theorem forward_inverse (r : RealizedRow w true) (h : PrepInput r.a.cuts r.a.ops)
    (odd : n%2=1) (floor : 377≤n) (fw : Forward r h) :
    ∃ L q R c v, r.a.p.near++r.a.p.side₁ <+: L ∧
      L++q++R∈S47.SCan (ctxR s.val) ((n:ℚ)-85) ∧ (ctxR s.val).MaxOcc L q R ∧
      c∈(ctxR s.val).Root ∧ (ctxR s.val).IsCompl c q v ∧ 10*c.length≤q.length ∧
      q.length+2*(10*c.length)≤n*c.length ∧ (ctxR s.val).can (L++v++R)=r.a.ops.A := by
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
  let q := K++M++y
  have small := scan.2 _ invroot q (⟨Z,Q,eq.symm⟩ : q <:+: W) frac
  have roomQ : q.length+2*(10*h.a.length)≤n*h.a.length := by
    rw [FreeGroup.invRev_length] at small
    exact_mod_cast (by nlinarith [Nat.cast_nonneg (α:=ℚ) h.a.length] :
      (q.length:ℚ)+2*(10*(h.a.length:ℚ))≤(n:ℚ)*h.a.length)
  obtain ⟨c,hc,sz,inv,compl⟩ := ax.exists_compl invroot frac (by
    change q.length≤n*(FreeGroup.invRev h.a).length
    rw [FreeGroup.invRev_length];omega)
  rw [FreeGroup.invRev_length] at sz
  have ret := ax.inverse_turn_maxOcc turn.root (turn.hA ▸ turn.can) comp two
    (by change 11*h.a.length≤M.length;omega) preK farQ
    (isFrac_infix hq.1 (List.prefix_append (K++M) y).isInfix) hc compl
  refine ⟨Z,q,Q,c,inv,?_,eq ▸ scan,hq,hc,compl,?_,?_,ret.trans turn.hA.symm⟩
  · rw [sp];exact List.prefix_append _ _
  · rw [sz];change 10*h.a.length≤(K++M++y).length;omega
  · rwa [sz]

end BurnsideOdd.TenRows.SlackRows
