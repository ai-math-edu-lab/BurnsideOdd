import BurnsideOdd.Tau10.EqualityRows_turns
import BurnsideOdd.Tau11.AlignStage

namespace BurnsideOdd.TenRows.EqualityRows

open WindowBranches RankR RankCtx Ind Final GapMid Sp12C S71 S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)}

structure Face (s : Final5.Stage3 m n 10 (k+1)) (Z P b mid : Wd m) where
  pre : Wd m
  post : Wd m
  trim : Wd m
  farTrim : Wd m
  bare : Wd m
  word : Z = pre ++ mid ++ post
  split : bare = trim ++ mid ++ farTrim
  ray : bare <+: GapMid.pw (inverseWord s b) n
  vertex : (ctxR s.val).cls pre = (ctxR s.val).cls P * (ctxR s.val).cls trim

theorem factor_lengths {F P x b : Wd m} (f : FactorTurn s F P x b) (odd : n%2=1) (floor : 377 ≤ n) (can : F ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can) :
    f.D₂.length < 10*b.length ∧ f.E₁.length < 10*b.length ∧ 137*b.length < f.M.length := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have root := ax.root_inv _ f.turn.root
  have ray : f.v <+: GapMid.pw (inverseWord s b) n := ⟨_,f.negative.append_winv⟩
  have fv : FracPower (inverseWord s b) f.v := ⟨n,ray.isInfix⟩
  have dsub : f.D₂ <:+: f.v := ⟨[],f.M++f.E₁,by rw [f.two.hv]; simp only [List.nil_append,List.append_assoc]⟩
  have esub : f.E₁ <:+: f.v := by rw [f.two.hv]; exact (List.suffix_append _ _).isInfix
  have ld := S47.side_short ax f.two.side_D₂ _ root _ (List.infix_refl _) (S47.frac_sub fv dsub)
  have le := S47.side_short ax f.two.side_E₁ _ root _ (List.infix_refl _) (S47.frac_sub fv esub)
  change f.D₂.length < 10*(winv _ b).length at ld
  change f.E₁.length < 10*(winv _ b).length at le
  rw [winv_length] at ld le
  have h := (ordinary_factor_scan odd floor can).2 _ f.turn.root _ ⟨P,f.S,f.above.symm⟩ f.negative.fracPower
  have lv := congrArg List.length f.two.hv
  have sum := f.negative.length
  change (x++f.t).length + f.v.length = n*b.length at sum
  simp only [List.length_append] at lv
  have f413 := Nat.mul_le_mul_right b.length floor
  have ge : (377:ℚ)*b.length ≤ (n:ℚ)*b.length := by exact_mod_cast f413
  have eqv : ((x++f.t).length:ℚ) + f.D₂.length + f.M.length + f.E₁.length = (n:ℚ)*b.length := by
    exact_mod_cast (show (x++f.t).length+f.D₂.length+f.M.length+f.E₁.length = n*b.length by omega)
  have d' : (f.D₂.length:ℚ) < 10*b.length := by exact_mod_cast ld
  have e' : (f.E₁.length:ℚ) < 10*b.length := by exact_mod_cast le
  refine ⟨ld,le,?_⟩
  exact_mod_cast (show (137:ℚ)*b.length < f.M.length by nlinarith)

theorem Face.synchronize {Z F P x b mid : Wd m} (a : Face s Z P b mid) (f : FactorTurn s F P x b)
    (odd : n%2=1) (floor : 377 ≤ n) (can : F ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can)
    (old : Z ∈ (ctxR s.val).Can) (cap : a.bare.length < 32*b.length)
    (short : mid.length < 12*b.length)
    {d : Wd m} (root : d ∈ (ctxR s.val).Root) (mark : GapMid.pw d 10 <:+: mid) :
    ∃ trail, mid <+: trail ∧ a.trim ++ trail = f.D₂ ++ f.M ∧
      a.pre ++ trail = f.L ++ f.D₃ ++ f.M ∧ f.W = a.pre ++ trail ++ (f.E₃ ++ f.R) := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨small,_,large⟩ := factor_lengths f odd floor can
  obtain ⟨apre,apost,atrim,afar,abare,aword,asplit,aray,avertex⟩ := a
  obtain ⟨ft,fS,fv,fW,fL,fD₁,fD₂,fD₃,fM,fE₁,fE₂,fE₃,fR,fabove,fneg,fturn,ftwo⟩ := f
  simp only at small large cap ⊢
  obtain ⟨T,J,hm⟩ := mark
  subst hm
  subst asplit
  subst aword
  set H := GapMid.pw d 10 with hH
  let D := atrim ++ T
  have ray : D ++ H ++ J <+: GapMid.pw (inverseWord s b) n := by
    apply List.IsPrefix.trans _ aray
    exact ⟨afar,by simp only [D,H,List.append_assoc]⟩
  have donor : fD₂ ++ fM <+: GapMid.pw (inverseWord s b) n := by
    apply List.IsPrefix.trans _ (show fv <+: GapMid.pw (inverseWord s b) n from ⟨_,fneg.append_winv⟩)
    rw [ftwo.hv]; exact List.prefix_append _ _
  have midlen : (T ++ H ++ J).length = T.length + H.length + J.length := by
    simp only [List.length_append]
  simp only [List.length_append] at cap short
  obtain ⟨K,pre,tail,block1,block2,long,kpre⟩ := LayoutStageNs.displaced_cuts (k:=20) ray donor
    (by simp only [inverseWord,winv_length]; omega)
    (by simp only [inverseWord,winv_length,D,List.length_append]; omega)
    (by simp only [inverseWord,winv_length,D,List.length_append]; omega) (by omega)
  have old' : (apre++T) ++ H ++ (J++apost) ∈ (ctxR s.val).Can := by
    simpa only [H,List.append_assoc] using old
  have new' : (fL++fD₃++pre) ++ H ++ (K++H++(tail++fE₃++fR)) ∈ (ctxR s.val).Can := by
    have h := ax.can_mem (P++fv++fS)
    rw [ftwo.hres,long] at h
    simpa only [List.append_assoc] using h
  have rayEq := block1.trans block2.symm
  have vertex : (ctxR s.val).cls ((apre++T)++H++K) = (ctxR s.val).cls (fL++fD₃++pre) := by
    have tr := ax.tri_cls _ _ _ ftwo.triD
    have r := congrArg (ctxR s.val).cls rayEq
    simp only [D,ax.cls_append,mul_assoc] at r
    have hl := congrArg (ctxR s.val).cls ftwo.hL
    rw [ax.cls_append] at hl
    calc
      _ = (ctxR s.val).cls P * ((ctxR s.val).cls atrim * ((ctxR s.val).cls T *
          ((ctxR s.val).cls H * (ctxR s.val).cls K))) := by
            simp only [ax.cls_append,avertex,mul_assoc]
      _ = (ctxR s.val).cls P * ((ctxR s.val).cls fD₂ * (ctxR s.val).cls pre) := by rw [r]
      _ = _ := by rw [hl]; simp only [ax.cls_append,←tr,mul_assoc]
  have same := WindowGuard.displaced_mark ax root old' new' vertex
  let t := T ++ H ++ K ++ H ++ K ++ H ++ tail
  have base : atrim ++ t = fD₂ ++ fM := by
    rw [long]
    have := congrArg (· ++ (H++K++H++tail)) rayEq
    simp only [D,List.append_assoc] at this
    simp only [t,List.append_assoc]
    exact this
  have word : apre ++ t = fL ++ fD₃ ++ fM := by
    rw [long]
    have := congrArg (· ++ (H++K++H++tail)) same
    simp only [List.append_assoc] at this
    simp only [t,List.append_assoc]
    exact this
  refine ⟨t,?_,base,word,?_⟩
  · obtain ⟨r,hr⟩ := kpre
    refine ⟨r++H++K++H++tail,?_⟩
    simp only [t,List.append_assoc]
    rw [←hr]
    simp only [List.append_assoc]
  · rw [fturn.hB,ftwo.hres]
    have := congrArg (· ++ (fE₃++fR)) word.symm
    simp only [List.append_assoc] at this ⊢
    exact this

end BurnsideOdd.TenRows.EqualityRows
