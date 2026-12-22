import BurnsideOdd.Tau10.SlackRows_signed_high
import BurnsideOdd.Tau10.SlackRows_housed_frame

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind GapMid EqualityRows WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def SiteInverse (s : Final5.Stage3 m n 10 (k+1)) (L q Q F : Wd m) : Prop :=
  ∃ d v, d∈(ctxR s.val).Root ∧ (ctxR s.val).IsCompl d q v ∧ 10*d.length≤q.length ∧
    q.length+2*(10*d.length)≤n*d.length ∧ (ctxR s.val).can (L++v++Q)=F

theorem calibrated_inverse {X F P x b mid : Wd m} (a : Face s X P b mid) (e : Extension a)
    (f : FactorTurn s F P x b) (odd : n%2=1) (floor : 377≤n)
    (fixed : F∈(rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can)
    (near : a.trim.length<10*b.length) (far : a.farTrim.length<10*b.length)
    (short : (e.back++mid++e.front).length<12*b.length) {coreLen farLen : ℕ}
    (eq : x.length+coreLen+farLen+a.bare.length=n*b.length)
    (cost : coreLen<40*b.length) (ly : (farLen:ℚ)≤((n:ℚ)/2+31)*b.length)
    {T : Wd m} (pre : e.back++mid++e.front <+: T)
    (rayW : e.rayLeft++T=(GapMid.pw (inverseWord s b) 40++f.D₂)++f.M)
    (word : e.left++T=(f.L++f.D₃)++f.M) (hw : f.W=(e.left++T)++(f.E₃++f.R)) :
    ∃ q Q g, f.W=e.left++q++Q ∧ (ctxR s.val).MaxOcc e.left q Q ∧
      e.back++mid++e.front <+: q ∧ g∈(ctxR s.val).Root ∧ FracPower g q ∧ g.length=b.length ∧
      53*g.length≤q.length ∧ (q.length:ℚ)<((n:ℚ)/2+103)*g.length ∧
      f.W∈S47.SCan (ctxR s.val) ((n:ℚ)-85) ∧ canRw s.val (tieCR s.val) f.W=F ∧ SiteInverse s e.left q Q F := by
  obtain ⟨T,y,Q,g,hI,sub,ray,word,hR,hW,mx,hg,fr,len⟩ := trail_high a e f odd floor fixed short pre rayW word hw
  let ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have hb := f.turn.root
  have bpos := (ax.root_primitive _ hb).length_pos
  have fv := f.negative.length
  change (x++f.t).length+f.v.length=n*b.length at fv
  have seed : 11*b.length ≤ x.length := by
    have eqv := congrArg List.length a.split
    simp only [List.length_append] at eqv short
    have floors : (377:ℚ)*b.length ≤ (n:ℚ)*b.length := by exact_mod_cast Nat.mul_le_mul_right b.length floor
    have bounds : n*b.length ≤ x.length+farLen+72*b.length := by omega
    have cast : (n:ℚ)*b.length ≤ x.length+farLen+72*(b.length:ℚ) := by exact_mod_cast bounds
    exact_mod_cast (show 11*(b.length:ℚ)≤x.length by nlinarith)
  have long := (factor_lengths f odd floor fixed).2.2
  have mass := congrArg List.length f.two.hv
  have hcan : P++(x++f.t)++f.S∈(ctxR s.val).Can := f.above ▸ f.turn.can
  obtain ⟨p,et⟩ := sub
  have fy := ax.no_swallow_right hb hcan f.turn.max f.negative
    (by change 10*b.length≤(x++f.t).length;simp;omega)
    (by change (x++f.t).length<n*b.length;simp only [List.length_append] at mass fv ⊢;omega) f.two
    (by change 11*b.length≤f.M.length;omega) (show y <+: f.E₃++f.R from ⟨Q,hR.symm⟩)
    (isFrac_infix mx.1 (show f.M++y <:+: T++y from ⟨p,[],by simp [←et,List.append_assoc]⟩))
  change y.length<10*b.length at fy
  have tn := congrArg List.length ray
  have v := congrArg List.length a.split
  have nr := congrArg List.length e.nearRay
  simp only [List.length_append,length_pw,inverseWord,winv_length] at tn nr
  simp only [List.length_append] at mass fv short v
  have budget : (T++y).length<farLen+72*b.length := by rw [List.length_append];omega
  have bound : ((T++y).length:ℚ)<((n:ℚ)/2+103)*g.length := by
    have bk : ((T++y).length:ℚ)<farLen+72*(b.length:ℚ) := by exact_mod_cast budget
    rw [len];linarith
  have pref : e.left <+: f.L++f.D₃ := ⟨p,List.append_cancel_right (bs:=f.M) (by simpa only [←et,List.append_assoc] using word)⟩
  have wscan := factor_scan (s:=s) odd floor fixed f.turn f.two hW pref (show Q <:+ _ from ⟨y,hR.symm⟩)
    mx hg fr (by rw [←et,len];simp only [List.length_append];omega) bound.le
  have small := wscan.2 _ hg _ (show T++y <:+: f.W from ⟨e.left,Q,hW.symm⟩) fr
  have room : (T++y).length+2*(10*g.length)≤n*g.length := by
    exact_mod_cast (show ((T++y).length:ℚ)+2*(10*(g.length:ℚ))≤(n:ℚ)*g.length by nlinarith [Nat.cast_nonneg (α:=ℚ) g.length])
  obtain ⟨d,hd,sz,v,cp⟩ := ax.exists_compl hg fr (by change (T++y).length≤n*g.length;omega)
  have lp : f.L++f.D₃=e.left++p := List.append_cancel_right (bs:=f.M) (by simpa only [←et,List.append_assoc] using word.symm)
  have ret := ax.inverse_turn_maxOcc hb hcan f.negative f.two (by change 11*b.length≤f.M.length;omega) lp hR
    (isFrac_infix mx.1 (show p++f.M <:+: T++y from et ▸ (List.prefix_append _ _).isInfix)) hd (et ▸ cp)
  exact ⟨_,Q,g,hW,mx,hI.trans (List.prefix_append _ _),hg,fr,len,(by rw [←et,len];simp only [List.length_append];omega),bound,wscan,
    factor_return85 f odd floor fixed seed wscan,d,v,hd,cp,(by rw [sz,len,←et];simp only [List.length_append];omega),
    sz ▸ room,ret.trans f.above.symm⟩

end BurnsideOdd.TenRows.SlackRows
