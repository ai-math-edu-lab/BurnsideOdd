import BurnsideOdd.Tau10.EqualityRows_sync
import BurnsideOdd.Tau10.SlackRows_cases

set_option maxHeartbeats 1000000

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR GapMid EqualityRows

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)}

theorem signed_trail {X F P x b mid : Wd m} (a : Face s X P b mid)
    (f : FactorTurn s F P x b) (odd : n%2=1) (floor : 377 ≤ n)
    (can : F ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can)
    (old : X ∈ (ctxR s.val).Can) {L I post D back c u j : Wd m}
    (word : X=L++I++post) (near : a.pre=L++back) (ib : back <+: I)
    (phased : D++I <+: GapMid.pw (inverseWord s b) (40+n))
    (coord : D.length+back.length=40*b.length+a.trim.length)
    (trim : a.trim.length<10*b.length) (short : I.length<12*b.length)
    (root : c∈(ctxR s.val).Root) (mark : I=u++GapMid.pw c 10++j) :
    ∃ K pre tail, f.M=pre++GapMid.pw c 10++K++GapMid.pw c 10++tail ∧
      (GapMid.pw c 10++K).length=40*b.length ∧
      (ctxR s.val).cls ((L++u)++GapMid.pw c 10++K)=(ctxR s.val).cls (f.L++f.D₃++pre) ∧
      (L++u)++GapMid.pw c 10++K=f.L++f.D₃++pre ∧ L++I <+: f.W ∧
      ∃ T, I <+: T ∧ D++T=(GapMid.pw (inverseWord s b) 40++f.D₂)++f.M ∧
        L++T=(f.L++f.D₃)++f.M ∧ f.W=(L++T)++(f.E₃++f.R) := by

  let ray := inverseWord s b
  let pad := GapMid.pw ray 40
  let H := GapMid.pw c 10
  have pl : pad.length=40*b.length := by exact (length_pw ray 40).trans (congrArg (40 * ·) (winv_length ..))
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have rayEq : GapMid.pw ray (40+n)=pad++GapMid.pw ray n := by exact (congrArg List.flatten (List.replicate_add 40 n ray)).trans List.flatten_append
  have trimRay : a.trim <+: GapMid.pw ray n := by
    apply List.IsPrefix.trans _ a.ray
    rw [a.split]; exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  have db : D++back=pad++a.trim := by
    have p₁ := ((List.prefix_append_right_inj D).mpr ib).trans phased
    have p₂ : pad++a.trim <+: GapMid.pw ray (40+n) := rayEq ▸ (List.prefix_append_right_inj pad).mpr trimRay
    exact List.IsPrefix.eq_of_length (List.prefix_of_prefix_length_le p₁ p₂ (by simp only [List.length_append,pl];omega))
      (by simp only [List.length_append,pl];omega)
  have eqZ : (D++u)++H++j <+: GapMid.pw ray (40+n) := by simpa [H,ray,mark,List.append_assoc] using phased
  have vr : f.v <+: GapMid.pw ray n := ⟨_,f.negative.append_winv⟩
  have mr : f.D₂++f.M <+: f.v := f.two.hv ▸ List.prefix_append _ _
  have eqF : (pad++f.D₂)++f.M <+: GapMid.pw ray (40+n) := by
    rw [rayEq,List.append_assoc]; exact (List.prefix_append_right_inj pad).mpr (mr.trans vr)
  have lens := congrArg List.length mark
  change I.length=(u++H++j).length at lens
  have bi := ib.length_le
  obtain ⟨small,_,large⟩ := factor_lengths f odd floor can
  have bl : ray.length=b.length := winv_length ..
  simp only [List.length_append] at lens
  obtain ⟨K,pre,tail,first,second,copies,after⟩ := LayoutStageNs.displaced_cuts (k:=40) eqZ eqF
    (by rw [bl];omega) (by simp only [List.length_append,pl,bl];omega)
    (by simp only [List.length_append,pl,bl];omega) (by omega)
  have path := first.trans second.symm
  have vertexL : (ctxR s.val).cls L = (ctxR s.val).cls P * ((ctxR s.val).cls pad)⁻¹ * (ctxR s.val).cls D := by
    apply mul_right_cancel (b:=(ctxR s.val).cls back)
    calc
      _ = (ctxR s.val).cls a.pre := by rw [near,ax.cls_append]
      _ = (ctxR s.val).cls P*(ctxR s.val).cls a.trim := a.vertex
      _ = _ := by
        have eq := congrArg (ctxR s.val).cls db
        rw [ax.cls_append,ax.cls_append] at eq
        rw [mul_assoc,mul_assoc,eq];group
  have vertex : (ctxR s.val).cls ((L++u)++H++K)=(ctxR s.val).cls (f.L++f.D₃++pre) := by
    have v := congrArg (ctxR s.val).cls path
    simp only [ax.cls_append,mul_assoc] at v
    simp only [ax.cls_append,vertexL,←ax.tri_cls _ _ _ f.two.triD,mul_assoc]
    rw [←mul_assoc ((ctxR s.val).cls f.L),←ax.cls_append f.L f.D₁,←f.two.hL,v]
    group
  have old' : (L++u)++H++(j++post)∈(ctxR s.val).Can := by simpa [word,mark,H,List.append_assoc] using old
  have new' : (f.L++f.D₃++pre)++H++(K++H++(tail++f.E₃++f.R))∈(ctxR s.val).Can := by
    have q := ax.can_mem (P++f.v++f.S)
    rw [f.two.hres,copies] at q
    simpa [List.append_assoc] using q
  have same := WindowGuard.displaced_mark ax root old' new' vertex
  change (L++u)++H++K=f.L++f.D₃++pre at same
  have size := congrArg List.length first
  change ((D++u)++H++K).length=(pad++(D++u)).length at size
  simp only [List.length_append,pl] at size
  let T := u++H++K++H++K++H++tail
  obtain ⟨r,rest⟩ := after
  have plit : I <+: T := ⟨r++H++K++H++tail,by simp only [T,mark,←rest,H,List.append_assoc]⟩
  have rayfull : D++T=(pad++f.D₂)++f.M := by
    rw [copies]
    simpa only [T,H,List.append_assoc] using congrArg (· ++ (H++K++H++tail)) path
  have wordfull : L++T=(f.L++f.D₃)++f.M := by
    rw [copies]
    simpa only [T,H,List.append_assoc] using congrArg (· ++ (H++K++H++tail)) same
  have wr : f.W=(L++T)++(f.E₃++f.R) := by
    rw [wordfull,f.turn.hB,f.two.hres];simp only [List.append_assoc]
  refine ⟨K,pre,tail,copies,by change (H++K).length=_;rw [List.length_append];omega,vertex,same,?_,T,plit,rayfull,wordfull,wr⟩
  exact ((List.prefix_append_right_inj L).mpr plit).trans ⟨_,wr.symm⟩

theorem signed_splice {X F P x b mid : Wd m} (a : Face s X P b mid)
    (f : FactorTurn s F P x b) (odd : n%2=1) (floor : 377 ≤ n)
    (can : F ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can)
    (old : X ∈ (ctxR s.val).Can) {L I post D back c u j : Wd m}
    (word : X=L++I++post) (near : a.pre=L++back) (ib : back <+: I)
    (phased : D++I <+: GapMid.pw (inverseWord s b) (40+n))
    (coord : D.length+back.length=40*b.length+a.trim.length)
    (trim : a.trim.length<10*b.length) (short : I.length<12*b.length)
    (root : c∈(ctxR s.val).Root) (mark : I=u++GapMid.pw c 10++j) :
    ∃ K pre tail, f.M=pre++GapMid.pw c 10++K++GapMid.pw c 10++tail ∧
      (GapMid.pw c 10++K).length=40*b.length ∧
      (ctxR s.val).cls ((L++u)++GapMid.pw c 10++K)=(ctxR s.val).cls (f.L++f.D₃++pre) ∧
      (L++u)++GapMid.pw c 10++K=f.L++f.D₃++pre ∧ L++I <+: f.W := by
  obtain ⟨K,pre,tail,h₁,h₂,h₃,h₄,h₅,_⟩ := signed_trail a f odd floor can old word near ib phased coord trim short root mark
  exact ⟨K,pre,tail,h₁,h₂,h₃,h₄,h₅⟩

end BurnsideOdd.TenRows.SlackRows
