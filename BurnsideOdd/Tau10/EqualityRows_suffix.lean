import BurnsideOdd.Sp12EB
import BurnsideOdd.Tau11.LayoutRemnant

namespace BurnsideOdd.TenRows.EqualityRows

open RankCtx RankR Ind S47h

theorem forward_suffix_in_excess {α : Type*} {C : RankCtx α}
    {P u S a v K ρ : List α} {n N : ℕ} (root : a∈C.Root)
    (maximal : C.MaxOcc P u S)
    (line : u <+: (List.replicate N a).flatten)
    (ex : u=(List.replicate n a).flatten++v)
    (endEq : K++ρ=P++v) (tail : ρ <:+ u) : ρ <:+ v := by
  have sv : v <:+ u := ⟨_,ex.symm⟩
  rcases le_total ρ.length v.length with small|big
  · exact List.suffix_of_suffix_length_le tail sv small
  obtain ⟨F,hF⟩ := List.suffix_of_suffix_length_le sv tail big
  have hp : P=K++F := by
    rw [←hF,←List.append_assoc] at endEq
    exact (List.append_cancel_right endEq).symm
  obtain ⟨A,hA⟩ := tail
  have sf : F <:+ (List.replicate n a).flatten := by
    refine ⟨A,?_⟩
    rw [←hF,←List.append_assoc,ex] at hA
    exact List.append_cancel_right hA
  obtain ⟨H,hH⟩ := sf
  obtain ⟨R,hR⟩ := line
  have frac : FracPower a (F++u) := by
    refine ⟨n+N,H,R,?_⟩
    rw [List.replicate_add,List.flatten_append,←hH,←hR]
    simp only [List.append_assoc]
  have nil := (maximal.2 F [] K S hp (by simp) ⟨a,root,by simpa using frac⟩).1
  rw [nil,List.nil_append] at hF
  rw [←hF]

theorem marked_forward_suffix {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))
    (floor : 377≤n) {Y X P u S b v K ρ c : Wd m}
    (t : TurnG (ctxR T) Y X P u S b v) (big : 10*b.length≤u.length)
    (out : X=K++ρ++S) (tail : ρ <:+ u) (hc : c∈(ctxR T).Root)
    (hit : GapMid.pw c 10 <:+: ρ) :
    u=(List.replicate n b).flatten++v ∧ X=P++v++S ∧ ρ <:+ v := by
  let T' := setData T (D0 T)
  have old : P++u++S ∈ T'.Can k := by have h := t.can; rwa [t.hA] at h
  have maxL : ∀ (Q : Wd m) (z : Fin m × Bool), P=Q++[z] → ¬FracPower b ([z]++u) := by
    intro Q z eq frac
    exact List.cons_ne_nil _ _ (t.max.2 [z] [] Q S eq (by simp)
      ⟨b,t.root,by simpa using frac⟩).1
  obtain ⟨N,line,compl⟩ : ∃ N, u <+: (List.replicate N b).flatten ∧ TurnCompl n b u v := by
    rcases t.compl with ⟨r,hr,hv⟩|high
    · exact ⟨n,⟨r,hr⟩,Or.inl (by rw [hv,ctxR_inv,TowerGlue.winv_linv,FreeGroup.invRev_invRev]; exact hr)⟩
    · obtain ⟨N,line⟩ := high.prefix
      exact ⟨N,line,Or.inr high.1⟩
  obtain ⟨ex,lit⟩ := LayoutStages.marked_forward_remnant T' le_rfl (RankR.ih3 T (by omega))
    (by decide) t.root hc old line big maxL compl (t.hB.symm.trans out) tail hit
  have raw := t.hB.trans lit
  exact ⟨ex,raw,forward_suffix_in_excess t.root t.max line ex
    (List.append_cancel_right (out.symm.trans raw)) tail⟩

end BurnsideOdd.TenRows.EqualityRows
