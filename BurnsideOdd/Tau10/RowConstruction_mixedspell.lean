import BurnsideOdd.Tau10.RowConstruction_corners
import BurnsideOdd.Tau10.RowConstruction_exactfacing

namespace BurnsideOdd.TenRows.RowConstruction

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12C Sp12D Sp12U Sp12AZ

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

theorem mixed_guard (floor : 377≤n) {A P u Sa Sz Q d Wa Wz : Wd m} {lim cm : ℕ}
    (HA : (ctxR T).WordHyp 53 A) (og : (ctxR T).LongOcc 53 A P u Sa)
    (ref : ExactRef (ctxR T) u Sz lim cm) (limQ : lim≤Q.length) (hd : d ∈ (ctxR T).Root)
    (sz : Sz=Q++GapMid.pw d 10++Wz) (sa : Sa=Q++GapMid.pw d 10++Wa) (room : Q.length+10*d.length≤cm) :
    GuardSpell10 T A P.length (P.length+u.length+lim) := by
  have K := ctxR_std T (by decide) (by omega)
  have hC := K.ax
  obtain ⟨j,x₀,a₀,vv,L₀,L'₀,D₁₀,D₂₀,D₃₀,v'₀,E₁₀,E₂₀,E₃₀,R₀,Sr,ha₀,hK₀,hvv,price,T₀,cut,hcm,agree⟩ := ref
  have psize : (Q++GapMid.pw d 10).length≤cm := by rw [List.length_append,length_pw]; exact room
  have prf : Q++GapMid.pw d 10 <+: Sr := by
    apply List.IsPrefix.trans _ (List.take_prefix cm Sr)
    rw [agree,sz,List.take_append,List.take_of_length_le psize]
    exact List.prefix_append _ _
  obtain ⟨W₀,refWord⟩ := prf
  rw [←refWord] at T₀
  obtain ⟨_,x,k₀,y,bg,eu,occ⟩ := TState.ofWord_occ_of_long K.ax HA og
  obtain ⟨_,hbg,fbg,hkbg⟩ := occAux_data _ _ _ occ
  have hbd := TState.ofWord_bounded K.ax HA _ (occAux_mem _ _ _ occ) _ _ _ _ _ _ occ
  have hs := TState.ofWord_invG K.ax HA
  obtain ⟨_,yp,cl,hi⟩ := hs
  obtain ⟨c,hcore⟩ := occAux_coreG hC _ [] _ yp cl hi occ
  have hAc : (P++x)++k₀++(y++Sa) ∈ (ctxR T).Can := by
    rw [show (P++x)++k₀++(y++Sa)=P++(x++k₀++y)++Sa by simp only [List.append_assoc],←eu,←og.1]
    exact HA.can
  obtain ⟨P₁,S₁,a,v,L',D₁,D₂,D₃,v',E₁,E₂,E₃,R',hp,hs₁,_,_,ha,hv,h1,h2,T2,_,_,_,_,_⟩ :=
    hC.turnG K.τS hAc hcore
  have ep : P₁=P := (List.append_cancel_right hp).symm
  have es : S₁=Sa := (List.append_cancel_left hs₁).symm
  rw [ep,es,sa] at T2
  rw [←eu] at hv h1 h2
  have fu : FracPower bg u := eu ▸ fbg
  have bl : bg.length=a₀.length := hC.root_length_eq ha₀ hbg
    (S47.frac_sub (IsCompl.fracPower hvv) (List.suffix_append _ _).isInfix)
    (S47.frac_sub fu (List.drop_suffix j u).isInfix) hK₀
  have ul := congrArg List.length eu
  simp only [List.length_append] at ul
  have ok : P++u++(Q++GapMid.pw d 10++Wa) ∈ (ctxR T).Can := by rw [←sa,←og.1]; exact HA.can
  have pr := (hC.root_primitive _ hbg).length_pos
  rw [ctxR_S,ctxR_τ] at hbd
  rw [ctxR_τ] at hkbg
  obtain ⟨K',vm,_,meet,hvm⟩ := Sp12AZ.mixed_spell hC rfl hd ok hbg fu
    (by rw [ctxR_τ]; omega) (by rw [eu,ctxR_S,ctxR_τ]; omega)
    (List.take_append_drop j u).symm (by rw [bl]; exact hK₀) ha₀ hvv (by rw [bl]; exact price) T₀
    (cut.trans_le limQ) ha hv T2
  have ty : (ctxR T).Type2 P Sa v L' D₁ D₂ D₃ vm E₁₀ E₂₀ E₃₀ (K'++GapMid.pw d 10++Wa) := by
    rw [sa]; exact meet
  have hv₂ : (ctxR T).IsCompl a (x++k₀++y) v := eu ▸ hv
  have word := TState.step_word_of_occ hC K.S1 K.Sle K.τS _ (TState.ofWord_invG K.ax HA) occ ha hv₂
  refine ⟨a,u,v,P,Sa,L',D₁,D₂,D₃,vm,E₁₀,E₂₀,E₃₀,_,og,rfl,ha,hv,h1,h2,ty,hvm,?_,by omega⟩
  change ((TState.ofWord (ctxR T) 53 A).step (ctxR T) P.length).word=_
  rw [word,ty.hres]

end BurnsideOdd.TenRows.RowConstruction
