import BurnsideOdd.Tau10.SlackRows_turns
import BurnsideOdd.Tau10.SlackRows_placement

namespace BurnsideOdd.TenRows.SlackRows

open Classical RankCtx RankR Ind GapMid S47h WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def Ordinary (r : RealizedRow w true) (h : PrepInput r.a.cuts r.a.ops) : Prop :=
  ∃ d₁ d₂ d₃ M e₁ e₂ e₃ v₀ Y,
    s.val.TurnP1 (k+1) h.a h.P r.a.cuts.left d₁ d₂ d₃ v₀ Y ∧
    (ctxR s.val).Type2 h.P h.S h.v r.a.cuts.left d₁ d₂ d₃ M e₁ e₂ e₃ r.a.cuts.right ∧
    r.a.cuts.middle=d₃++M++e₃ ∧ h.u.length < n*h.a.length ∧
    r.a.p = ⟨r.a.cuts.left++P719.lcp d₃ d₁,P719.dM d₃ d₁ d₂,
      P719.dQ d₃ d₁ d₂ ++ M ++ P719.lcp e₃ e₁,P719.dM e₃ e₁ e₂,[],
      P719.dQ e₃ e₁ e₂ ++ r.a.cuts.right⟩

def Forward (r : RealizedRow w true) (h : PrepInput r.a.cuts r.a.ops) : Prop :=
  ∃ pre d e ρ d₂ d₃ v₀ Y e₁ e₂ K tail,
    r.a.p=⟨r.a.cuts.left,d,[],e,ρ,h.S⟩ ∧ r.a.cuts.right=h.S ∧
    r.a.cuts.middle=d++e++ρ ∧ ρ <:+ h.u ∧ ρ ≠ [] ∧ d ≠ [] ∧
    n*h.a.length < h.u.length+20*h.a.length ∧
    s.val.TurnP1 (k+1) h.a h.P r.a.cuts.left pre d₂ d₃ v₀ Y ∧
    (ctxR s.val).Tri e₁ e₂ e ∧ h.u=FreeGroup.invRev v₀++tail ∧
    d₃=d++e₁++K ∧ tail=FreeGroup.invRev K++e₂++ρ ∧
    FreeGroup.reduce (r.a.cuts.left++d++e₁++(e₂++(ρ++h.S))) =
      r.a.cuts.left++d++e₁++(e₂++(ρ++h.S))

theorem spellings (r : RealizedRow w true)
    (key : (r.kind,Budget.tuple r.b) ∈ ledger .p8Slack) :
    ∃ h : PrepInput r.a.cuts r.a.ops, Ordinary r h ∨ Forward r h := by
  have src := r.source
  rw [(parameters r key).1] at src
  obtain ⟨h,lit|ord|fw⟩ := src.2.2.2
  · exact False.elim ((visible_sides r key).2.2.1 (by rw [lit.2.2.2.2.1]))
  · obtain ⟨d₁,d₂,d₃,M,e₁,e₂,e₃,v₀,Y,_,p,two,mid,below,sp⟩ := ord
    refine ⟨h,Or.inl ⟨_,_,_,_,_,_,_,_,_,p,two,mid,below,?_⟩⟩
    split at sp
    · exact sp
    · rename_i no
      exact False.elim (no (two_original_of_unstripped r key mid sp))
  · obtain ⟨pre,d,e,ρ,_,mid,sp,tail,_,rs,depth,_,_,_,_,extra⟩ := fw
    have dp : d≠[] := by simpa only [sp] using (visible_sides r key).2.2.1
    have count := congrArg (fun t : Tuple => t.2.2.2.2.1) r.counts
    change r.b.periodic = (r.a.slot 2).live + (r.a.slot 4).live at count
    have one := (parameters r key).2.2.2.2.1
    have z := slot_zero_of_nil r.a (i:=2) (by simp [sp,Spelling.words])
    have rp : ρ≠[] := by
      intro nil
      have := slot_zero_of_nil r.a (i:=4) (by simp [sp,Spelling.words,nil])
      omega
    obtain ⟨d₂,d₃,v₀,Y,e₁,e₂,K,t,p,te,u,D,S,red⟩ := extra rp dp
    have right := rs.resolve_left rp
    exact ⟨h,Or.inr ⟨pre,d,e,ρ,d₂,d₃,v₀,Y,e₁,e₂,K,t,right ▸ sp,right,mid,tail,rp,dp,
      depth,p,te,u,D,S,red⟩⟩

theorem marked_extension {r : RealizedRow w true} (h : PrepInput r.a.cuts r.a.ops)
    (floor : 377 ≤ n) {K t c : Wd m} (out : r.a.cuts.X = K++t++h.S)
    (tail : t <:+ h.u) (hc : c ∈ (ctxR s.val).Root) (hit : GapMid.pw c 10 <:+: t) :
    h.u = (List.replicate n h.a).flatten++h.v ∧ r.a.cuts.X = h.P++h.v++h.S := by
  obtain ⟨_,_,_,_,_,_,_,_,tg,_⟩ := h.seam
  let T' := setData s.val (D0 s.val)
  have old : h.P++h.u++h.S ∈ T'.Can (k+1) := tg.hA ▸ tg.can
  have maxL : ∀ P z, h.P=P++[z] → ¬FracPower h.a ([z]++h.u) := by
    intro P z pe frac
    exact List.cons_ne_nil _ _ (tg.max.2 [z] [] P h.S pe (by simp) ⟨_,tg.root,by simpa using frac⟩).1
  have comp : TurnCompl n h.a h.u h.v := by
    rcases tg.compl with ⟨x,xray,hv⟩|ex
    · exact Or.inl (by rw [hv,ctxR_inv,TowerGlue.winv_linv,FreeGroup.invRev_invRev]; exact xray)
    · exact Or.inr ex.1
  obtain ⟨N,line⟩ := h.phase
  have big : 10*h.a.length ≤ h.u.length :=
    (Nat.mul_le_mul_right h.a.length (by omega : 10≤n-115)).trans h.deep.le
  obtain ⟨ex,lit⟩ := LayoutStages.marked_forward_remnant T' le_rfl (RankR.ih3 s.val (by omega))
    (by decide) tg.root hc old line big maxL comp (tg.hB.symm.trans out) tail hit
  exact ⟨ex,tg.hB.trans lit⟩

end BurnsideOdd.TenRows.SlackRows
