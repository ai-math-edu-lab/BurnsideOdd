import BurnsideOdd.Tau10.SlackRows_signed

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR GapMid EqualityRows

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)}

structure Extension {X P b mid : Wd m} (a : Face s X P b mid) where
  left : Wd m
  back : Wd m
  front : Wd m
  right : Wd m
  rayLeft : Wd m
  rayRight : Wd m
  nearX : a.pre = left++back
  farX : a.post = front++right
  nearRay : GapMid.pw (inverseWord s b) 40++a.trim=rayLeft++back
  rayWord : GapMid.pw (inverseWord s b) (40+n)=rayLeft++back++mid++front++rayRight
  leftBlock : ∀ l, ¬([l] <:+ left ∧ [l] <:+ rayLeft)
  rightBlock : ∀ l, ¬([l] <+: right ∧ [l] <+: rayRight)

theorem positioned_extension {X P b mid : Wd m} (a : Face s X P b mid) : Nonempty (Extension a) := by
  let ray := inverseWord s b
  let near := GapMid.pw ray 40++a.trim
  obtain ⟨tail,rayEnd⟩ := a.ray
  let far := a.farTrim++tail
  let back := P719.lcs a.pre near
  let front := P719.lcp a.post far
  obtain ⟨left,hL⟩ := P719.lcs_suffix_left a.pre near
  obtain ⟨rayLeft,hD⟩ := P719.lcs_suffix_right a.pre near
  obtain ⟨right,hR⟩ := P719.lcp_prefix_left a.post far
  obtain ⟨rayRight,hT⟩ := P719.lcp_prefix_right a.post far
  change left++back=a.pre at hL
  change rayLeft++back=near at hD
  change front++right=a.post at hR
  change front++rayRight=far at hT
  refine ⟨⟨left,back,front,right,rayLeft,rayRight,hL.symm,hR.symm,hD.symm,?_,?_,?_⟩⟩
  · have rr : GapMid.pw ray (40+n)=GapMid.pw ray 40++GapMid.pw ray n :=
      (congrArg List.flatten (List.replicate_add 40 n ray)).trans List.flatten_append
    rw [rr,←rayEnd,a.split]
    change GapMid.pw ray 40++(a.trim++mid++a.farTrim++tail)=_
    simp only [List.append_assoc] at *
    calc
      _ = near++mid++far := by simp only [near,far,List.append_assoc]
      _ = _ := by rw [←hD,←hT];simp only [List.append_assoc]
  · rintro l ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    have m := P719.suffix_lcs (p:=[l]++back) (s:=a.pre) (t:=near)
      ⟨x,by rw [←hL,←hx];simp only [List.append_assoc]⟩
      ⟨y,by rw [←hD,←hy];simp only [List.append_assoc]⟩
    have size : ([l]++back).length≤back.length := m.length_le
    simp at size
  · rintro l ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    have m := P719.prefix_lcp (front++[l]) a.post far
      ⟨x,by rw [←hR,←hx];simp only [List.append_assoc]⟩
      ⟨y,by rw [←hT,←hy];simp only [List.append_assoc]⟩
    have size : (front++[l]).length≤front.length := m.length_le
    simp at size

theorem extension_splice {X F P x b mid : Wd m} (a : Face s X P b mid) (e : Extension a)
    (f : FactorTurn s F P x b) (odd : n%2=1) (floor : 377≤n)
    (can : F∈(rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can) (old : X∈(ctxR s.val).Can)
    (trim : a.trim.length<10*b.length) (short : (e.back++mid++e.front).length<12*b.length)
    {c : Wd m} (hc : c∈(ctxR s.val).Root) (don : GapMid.pw c 10 <:+: e.back++mid++e.front) :
    e.left++(e.back++mid++e.front) <+: f.W := by
  obtain ⟨u,j,mark⟩ := don
  have pos := congrArg List.length e.nearRay
  simp only [List.length_append,length_pw,inverseWord,winv_length] at pos
  have spelling : X=e.left++(e.back++mid++e.front)++e.right := a.word.trans (by rw [e.nearX,e.farX];simp only [List.append_assoc])
  exact (signed_splice a f odd floor can old spelling
    e.nearX (show e.back <+: e.back++mid++e.front from (List.prefix_append _ _).trans (List.prefix_append _ _))
    (show e.rayLeft++(e.back++mid++e.front) <+: _ from ⟨e.rayRight,by rw [e.rayWord];simp only [List.append_assoc]⟩)
    pos.symm trim short hc mark.symm).choose_spec.choose_spec.choose_spec.2.2.2.2

end BurnsideOdd.TenRows.SlackRows
