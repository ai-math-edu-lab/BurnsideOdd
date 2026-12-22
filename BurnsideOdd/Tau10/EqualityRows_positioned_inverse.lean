import BurnsideOdd.Tau10.EqualityRows_incident_clip
import BurnsideOdd.Tau10.SlackRows_ordinary_high

namespace BurnsideOdd.TenRows.EqualityRows

open Classical RankR RankCtx Ind GapMid S71d RunCls WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem signed_band_inverse {X F P x b mid : Wd m} (a : Face s X P b mid) (f : FactorTurn s F P x b)
    (odd : n%2=1) (floor : 377≤n) (fixed : F∈(rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can)
    (old : X∈(ctxR s.val).Can) (near : a.trim.length<10*b.length) (far : a.farTrim.length<10*b.length)
    {coreLen farLen : ℕ} (mass : x.length+coreLen+farLen+a.bare.length=n*b.length)
    (cost : coreLen<40*b.length) (endCap : (farLen:ℚ)≤((n:ℚ)/2+31)*b.length)
    {K V E T : ℕ} (low : a.pre.length≤V) (high : E≤a.pre.length+mid.length)
    (band : S47.Short (ctxR s.val) 12 (seg X K T))
    (lb : ¬(ctxR s.val).IsFrac (seg X K E)) (rb : ¬(ctxR s.val).IsFrac (seg X V T))
    {d : Wd m} (root : d∈(ctxR s.val).Root) (hit : GapMid.pw d 10 <:+: mid) :
    ∃ L q Q g, K<L.length ∧ L.length≤a.pre.length ∧ L <+: X ∧
      f.W=L++q++Q ∧ (ctxR s.val).MaxOcc L q Q ∧ g∈(ctxR s.val).Root ∧
      FracPower g q ∧ 53*g.length≤q.length ∧ SlackRows.SiteInverse s L q Q F := by
  obtain ⟨e⟩ := SlackRows.positioned_extension a
  let I := e.back++mid++e.front
  have spell : X=e.left++I++e.right := a.word.trans (by rw [e.nearX,e.farX];simp only [I,List.append_assoc])
  have fr : FracPower (inverseWord s b) I := ⟨40+n,e.rayLeft,e.rayRight,by simp only [I,e.rayWord,List.append_assoc]⟩
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have hr := ax.root_inv _ f.turn.root
  have inside := GapMid.seg_eq spell
  have en : I.length=e.back.length+mid.length+e.front.length := by simp [I,Nat.add_assoc]
  have sz := congrArg List.length e.nearX
  simp only [List.length_append] at sz
  have startLt : K<e.left.length := by
    by_contra! bad
    exact lb ⟨_,hr,S47.frac_sub fr (inside ▸ seg_sub _ bad (by omega))⟩
  have endLt : e.left.length+I.length<T := by
    by_contra! bad
    exact rb ⟨_,hr,S47.frac_sub fr (inside ▸ seg_sub _ (by omega) bad)⟩
  have sh := band _ hr I (inside ▸ seg_sub _ startLt.le endLt.le) fr
  change I.length<12*(inverseWord s b).length at sh
  rw [inverseWord,winv_length] at sh
  have donor := hit.trans (show mid <:+: I from ⟨e.back,e.front,rfl⟩)
  obtain ⟨W,ip,ray,lw,ww⟩ := SlackRows.marked_trail a e f odd floor fixed old near sh root donor
  obtain ⟨q,Q,g,we,mx,_,hg,frac,_,long,_,_,_,inv⟩ := SlackRows.calibrated_inverse a e f odd floor
    fixed near far sh mass cost endCap ip ray lw ww
  exact ⟨e.left,q,Q,g,startLt,by omega,⟨I++e.right,by simp [spell,List.append_assoc]⟩,we,mx,hg,frac,long,inv⟩

theorem left_band_inverse {g : ProductCuts w} {A B : Wd m} (c : Ordinary g A B)
    (odd : n%2=1) (floor : 377≤n) (tight : Tight s.val w.V) (pos : c.Positioned) (f : FactorTurn s A c.P c.x c.b)
    {K V E T : ℕ} (lo : c.d≤V) (hi : E≤c.p) (band : S47.Short (ctxR s.val) 12 (seg g.X K T))
    (lb : ¬(ctxR s.val).IsFrac (seg g.X K E)) (rb : ¬(ctxR s.val).IsFrac (seg g.X V T)) :
    ∃ L q Q root, K<L.length ∧ L.length≤c.d ∧ L <+: g.X ∧ f.W=L++q++Q ∧
      (ctxR s.val).MaxOcc L q Q ∧ root∈(ctxR s.val).Root ∧ FracPower root q ∧
      53*root.length≤q.length ∧ SlackRows.SiteInverse s L q Q A := by
  obtain ⟨l,dl⟩ := P719.dQ_suffix c.D₃ c.D₁ c.D₂
  obtain ⟨r,er⟩ := P719.lcp_prefix_right c.E₃ c.E₁
  obtain ⟨a,pre,bare,tr⟩ := left_face2 c floor dl er
  have dl' := congrArg List.length dl
  have er' := congrArg List.length er
  have vs := congrArg List.length (v_split c dl er)
  have bs := congrArg List.length a.split
  rw [bare,tr] at bs
  simp only [List.length_append] at dl' er' vs bs
  obtain ⟨de,ee,_⟩ := seam_basic c floor tight pos
  have d : a.pre.length=c.d := by rw [pre,List.length_append]
  obtain ⟨ca,_,_,_,_,_,_,_,_,_,_,_,_,hb,fu,_,eq,short,_,_,ly,_⟩ := c.selected
  have cost := short _ hb _ (List.infix_refl _) (S47.frac_sub fu ⟨c.x,c.y,eq.symm⟩)
  have size := congrArg List.length eq
  simp only [List.length_append] at size
  have sum := c.below_complement.length
  change c.u.length+c.v.length=n*c.b.length at sum
  have pat := Loc4.patD_rotV s.val (hyps s.val (by omega) (by decide) (by omega)).1 w.pre.2.1 w.pre.2.2.1
  rw [←d]
  apply signed_band_inverse (coreLen:=c.Q.length) (farLen:=c.y.length) a f odd floor ca (old_can c floor)
    (by rw [tr];omega) (by omega) (by rw [bare];omega) cost _ (by rwa [d]) _ band lb rb pat.root (pat.pow.trans pos.1)
  · change (c.y.length:ℚ)≤((n:ℚ)/2+3*10+1)*c.b.length at ly
    linarith
  · rwa [d]

end BurnsideOdd.TenRows.EqualityRows
