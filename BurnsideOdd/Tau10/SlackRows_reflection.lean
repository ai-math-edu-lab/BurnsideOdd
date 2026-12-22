import BurnsideOdd.Tau10.SlackRows_signed_high

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR GapMid EqualityRows

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)}

theorem reflect_extension {X P P' b b' mid : Wd m} (a : Face s X P b mid)
    (r : Face s (inverseWord s X) P' b' (inverseWord s mid)) (e : Extension a)
    (floor : 377≤n) (pre : r.pre=inverseWord s a.post) (tr : r.trim=inverseWord s a.farTrim)
    (left : GapMid.pw (inverseWord s b) 40++a.bare++inverseWord s (GapMid.pw (inverseWord s b') 40)
      <+: GapMid.pw (inverseWord s b) (40+n))
    (right : GapMid.pw (inverseWord s b') 40++inverseWord s a.bare++inverseWord s (GapMid.pw (inverseWord s b) 40)
      <+: GapMid.pw (inverseWord s b') (40+n))
    (sz : (e.back++mid++e.front).length<12*b.length) (rl : b'.length=b.length) :
    ∃ f : Extension r, f.left=inverseWord s e.right ∧ f.right=inverseWord s e.left ∧
      f.back=inverseWord s e.front ∧ f.front=inverseWord s e.back := by
  let inv := inverseWord s
  let D := GapMid.pw (inv b) 40
  let E := GapMid.pw (inv b') 40
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have inv₂ (w : Wd m) : inv (inv w)=w := winv_winv ax.inv_inv _
  have lens (w : Wd m) : (inv w).length=w.length := winv_length ..
  have ds : D.length=40*b.length := (length_pw _ _).trans (congrArg (40*·) (lens b))
  have es : E.length=40*b.length := (length_pw _ _).trans (congrArg (40*·) ((lens b').trans rl))
  obtain ⟨sl,lp⟩ := left
  obtain ⟨sr,rp⟩ := right
  have full : (D++a.trim)++mid++(a.farTrim++inv E++sl)=
      (e.rayLeft++e.back)++mid++(e.front++e.rayRight) := by
    calc
      _ = GapMid.pw (inv b) (40+n) := by simpa only [D,E,inv,a.split,List.append_assoc] using lp
      _ = _ := by rw [e.rayWord];simp only [List.append_assoc]
  rw [e.nearRay] at full
  have fac : (a.farTrim++inv E)++sl=e.front++e.rayRight := List.append_cancel_left full
  have le : e.front.length ≤ (a.farTrim++inv E).length := by
    rw [List.length_append,lens,es];simp only [List.length_append] at sz;omega
  have preF := List.prefix_of_prefix_length_le
    (show e.front <+: (a.farTrim++inv E)++sl from fac ▸ List.prefix_append _ _)
    (List.prefix_append (a.farTrim++inv E) sl) le
  obtain ⟨K,fk⟩ := preF
  have subK : K <+: e.rayRight := ⟨sl,List.append_cancel_left (as:=e.front) (by simpa only [←fk,List.append_assoc] using fac)⟩
  have post : r.post=inv a.pre := by
    have eq := r.word.symm.trans (congrArg inv a.word)
    rw [pre] at eq
    exact List.append_cancel_left (as:=inv a.post++inv mid) (by simpa only [inv,inverseWord,winv_append,List.append_assoc] using eq)
  have iK : E++r.trim=inv K++inv e.front := by
    have eq := congrArg inv fk
    rw [tr]
    simpa only [inv,inverseWord,winv_append,winv_winv ax.inv_inv] using eq.symm
  have iD : inv (D++a.trim)=inv e.back++inv e.rayLeft := by
    have eq := congrArg inv e.nearRay
    simpa only [inv,D,inverseWord,winv_append] using eq
  have fullR : GapMid.pw (inv b') (40+n) = (E++r.trim)++inv mid++(inv (D++a.trim)++sr) := by
    rw [tr]
    simpa only [E,D,inv,a.split,inverseWord,winv_append,List.append_assoc] using rp.symm
  have rayN : e.rayLeft≠[] := by
    have eq := congrArg List.length e.nearRay
    change (D++a.trim).length=_ at eq
    intro nil;rw [nil,List.nil_append] at eq;simp only [List.length_append,ds] at eq sz;omega
  have invOne (j : Fin m × Bool) : winv (ctxR s.val).inv [j]=[(ctxR s.val).inv j] := by simp [winv]
  have fromS {W : Wd m} {j} (h : [j] <:+ inv W) : [(ctxR s.val).inv j] <+: W := by
    obtain ⟨t,et⟩ := h
    refine ⟨inv t,?_⟩
    simpa only [inv,inverseWord,winv_append,winv_winv ax.inv_inv,invOne] using congrArg inv et
  have fromP {W : Wd m} {j} (h : [j] <+: inv W) : [(ctxR s.val).inv j] <:+ W := by
    obtain ⟨t,et⟩ := h
    refine ⟨inv t,?_⟩
    simpa only [inv,inverseWord,winv_append,winv_winv ax.inv_inv,invOne] using congrArg inv et
  refine ⟨⟨inv e.right,inv e.front,inv e.back,inv e.left,inv K,inv e.rayLeft++sr,?_,?_,iK,?_,?_,?_⟩,rfl,rfl,rfl,rfl⟩
  · rw [pre,e.farX];simp only [inv,inverseWord,winv_append]
  · rw [post,e.nearX];simp only [inv,inverseWord,winv_append]
  · rw [fullR,iK,iD];simp only [List.append_assoc,inv]
  · rintro j ⟨h,g⟩;exact e.rightBlock _ ⟨fromS h,(fromS g).trans subK⟩
  · rintro j ⟨h,g⟩
    have nz : 0<(inv e.rayLeft).length := by rw [lens];exact List.length_pos_iff.mpr rayN
    have inner := List.prefix_of_prefix_length_le g (List.prefix_append (inv e.rayLeft) sr) (by change 1≤(inv e.rayLeft).length;omega)
    exact e.leftBlock _ ⟨fromP h,fromP inner⟩

end BurnsideOdd.TenRows.SlackRows
