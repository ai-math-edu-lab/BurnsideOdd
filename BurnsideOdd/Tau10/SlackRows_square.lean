import BurnsideOdd.Tau10.SlackRows_return

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR GapMid

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)}

private theorem retain_before_power {α : Type*} {C : RankCtx α} (ax : C.Axioms)
    {M c G R v L d₁ d₂ d₃ rem e₁ e₂ e₃ F : List α} (root : c∈C.Root)
    (turn : C.Type2 (M++(List.replicate C.S c).flatten++G) R v L d₁ d₂ d₃ rem e₁ e₂ e₃ F) :
    M.length<L.length := by
  by_contra! le
  have inL : L <+: M++(List.replicate C.S c).flatten++G := ⟨d₁,turn.hL.symm⟩
  have inM : M <+: M++(List.replicate C.S c).flatten++G :=
    (List.prefix_append _ _).trans (List.prefix_append _ _)
  obtain ⟨t,ht⟩ := List.prefix_of_prefix_length_le inL inM le
  have eq := turn.hL
  rw [←ht] at eq
  have inside : t++(List.replicate C.S c).flatten++G=d₁ :=
    List.append_cancel_left (as:=L) (by simpa only [List.append_assoc] using eq)
  exact ax.side_runs _ ⟨_,_,_,turn.triD,Or.inl rfl⟩ _ root ⟨t,G,inside⟩

theorem anchor_square (floor : 377≤n) {P z v N c M T G q S back J d : Wd m}
    (hc : c∈(ctxR s.val).Root) (hd : d∈(ctxR s.val).Root)
    (single : (ctxR s.val).can (P++v++(N++GapMid.pw c 10++T))=M++GapMid.pw c 10++T)
    (oldW : (P++z++N)++GapMid.pw c 10++(G++q++S)∈(ctxR s.val).Can)
    (maxQ : (ctxR s.val).MaxOcc ((P++z++N)++GapMid.pw c 10++G) q S)
    (comp : (ctxR s.val).IsCompl d q back) (deep : 10*d.length≤q.length)
    (room : q.length+2*(10*d.length)≤n*d.length)
    (inverse : (ctxR s.val).can (((P++z++N)++GapMid.pw c 10++G)++back++S)=P++z++J)
    {B hat V : Wd m} (located : M++GapMid.pw c 10++T=B++hat++V)
    (maxHat : (ctxR s.val).MaxOcc B hat V) (edge : B.length+hat.length ≤ M.length) :
    let H := GapMid.pw c 10
    let outer := (ctxR s.val).can (P++v++(N++H++(G++q++S)))
    let returned := (ctxR s.val).can ((M++H++G)++back++S)
    outer=(M++H++G)++q++S ∧ (ctxR s.val).MaxOcc (M++H++G) q S ∧
      returned=(ctxR s.val).can (P++v++J) ∧
      M++H.take 1 <+: outer ∧ M++H.take 1 <+: returned ∧
      ∃ V₁ V₂, outer=B++hat++V₁ ∧ returned=B++hat++V₂ ∧
        (ctxR s.val).MaxOcc B hat V₁ ∧ (ctxR s.val).MaxOcc B hat V₂ := by
  let C := ctxR s.val
  let H := GapMid.pw c 10
  let Y := G++q++S
  let U := P++z++N
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have hp : 0<H.length := by
    have := (ax.root_primitive _ hc).length_pos
    change 0<(GapMid.pw c 10).length; rw [length_pw];omega
  have oldX := ax.can_mem (P++v++(N++H++T))
  rw [single] at oldX
  have mix : M++H++Y ∈ (ctxR s.val).Can := ax.ih_11 c hc M T U Y 10 le_rfl oldX oldW
  have vertex : (ctxR s.val).cls M=(ctxR s.val).cls (P++v++N) := by
    have eq := (ax.can_cls (P++v++(N++H++T))).symm
    rw [single] at eq
    simpa only [H,ax.cls_append,←mul_assoc,mul_left_inj] using eq.symm
  have outerEq : (ctxR s.val).can (P++v++(N++H++Y))=M++H++Y := by
    have eq : (ctxR s.val).cls (P++v++(N++H++Y))=(ctxR s.val).cls (M++H++Y) := by
      rw [show P++v++(N++H++Y)=(P++v++N)++H++Y by simp only [List.append_assoc]]
      rw [ax.cls_append,ax.cls_append (P++v++N),←vertex,←ax.cls_append,←ax.cls_append]
    exact (ax.can_eq_of_cls _ _ eq).trans (ax.can_of_mem _ mix)
  have site : (ctxR s.val).MaxOcc (M++H++G) q S := by
    obtain ⟨R,er,site,_⟩ := L510.maxOcc_common_suffix (L':=M) ax
      (show U++(H++Y)=(U++H++G)++q++S by simp only [Y,List.append_assoc])
      maxQ (by simp only [List.length_append];omega)
    have same : M++H++G=R := List.append_cancel_right (bs:=q++S) (by
      simpa only [Y,List.append_assoc] using er)
    rwa [same]
  have mixed : (M++H++G)++q++S ∈ (ctxR s.val).Can := by simpa only [Y,List.append_assoc] using mix
  obtain ⟨L,d₁,d₂,d₃,rem,e₁,e₂,e₃,F,turn⟩ :=
    ax.lemma_4_25 _ hd _ _ _ _ mixed site comp deep room
  have keep := retain_before_power ax hc turn
  have prefixL : L <+: M++H++G := ⟨_,turn.hL.symm⟩
  have first : M++H.take 1 <+: M++H := (List.prefix_append_right_inj M).mpr (List.take_prefix ..)
  have len : (M++H.take 1).length=M.length+1 := by simp only [List.length_append,List.length_take];omega
  have fit := List.prefix_of_prefix_length_le (first.trans (List.prefix_append _ _)) prefixL (by rw [len];omega)
  have kept : M++H.take 1 <+: (ctxR s.val).can ((M++H++G)++back++S) := by
    rw [turn.hres]; exact fit.trans ⟨d₃++rem++e₃++F,by simp only [List.append_assoc]⟩
  have sameReturn : (ctxR s.val).can ((M++H++G)++back++S)=(ctxR s.val).can (P++v++J) := by
    have eq := congrArg (ctxR s.val).cls inverse
    rw [ax.can_cls] at eq
    simp only [ax.cls_append,mul_assoc,mul_right_inj] at eq
    apply ax.can_eq_of_cls
    simp only [ax.cls_append,mul_assoc] at vertex ⊢
    rw [vertex]; simp only [H,mul_assoc,mul_right_inj] at eq ⊢; exact eq
  have orig := first.trans (List.prefix_append (M++H) T)
  have ow := first.trans (List.prefix_append (M++H) Y)
  have lim : B.length+hat.length<(M++H.take 1).length := by omega
  obtain ⟨V₁,w₁,h₁⟩ := L510.maxOcc_prefix_transfer orig ow located maxHat lim
  obtain ⟨V₂,w₂,h₂⟩ := L510.maxOcc_prefix_transfer orig kept located maxHat lim
  change (ctxR s.val).can (P++v++(N++H++Y))=_ ∧ _
  rw [outerEq]
  exact ⟨by simp only [Y,H,List.append_assoc],site,sameReturn,ow,kept,V₁,V₂,w₁,w₂,h₁,h₂⟩

end BurnsideOdd.TenRows.SlackRows
