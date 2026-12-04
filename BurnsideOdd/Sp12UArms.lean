import BurnsideOdd.Sp12UBand

namespace BurnsideOdd.Sp12U.Window

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X

variable {m n r : ℕ} (d : Window m n r)

noncomputable def outer (clip marked : Prop) : ℕ := by
  classical
  exact if clip then (if marked then 2 else 1) else 0

noncomputable abbrev ol := outer (d.c<d.q) d.leftEnd
noncomputable abbrev orr := outer (d.ev<d.b) d.rightEnd

theorem left_test (odd : n%2=1) (hn : 449≤n) {A D tail : Wd m}
    (can : A ∈ (rankData d.T (tieCR d.T) d.dec).Can) (eq : A=d.l₀++D++tail)
    {K : ℕ} (pair : d.ol+1≤K)
    (inner : d.ol+3≤K ∨ (1<d.nr ∧ S47.Short (ctxR d.T) 12 D ∧ ¬ ReadsInto (ctxR d.T) (d.l₀++D) tail)) :
    d.nl ≤ K := by
  classical
  by_contra! many
  obtain ⟨p,pl,room⟩ := d.left_place hn many
  have len := length_pat d.Y d.w K
  have pos := Nat.mul_pos (by omega : 0<K) (d.patData hn).ypos
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have lo := pl.near_le
  have en := pl.le_far
  obtain ⟨P,u,S,tr,bf,sd⟩ := d.left_guard hn (by omega : 1≤K) (ppf.trans lo) (le_min (by omega) room)
  have lz : d.l₀ <+: d.X := ⟨_,by rw [d.fw.2.2.2.2.2.1.1,List.append_assoc]⟩
  apply arm_test d.T d.stage.property.1 odd hn (d.patData hn) pl.spell lz eq room en lo ppf (fe.trans qe)
    (d.raw_short hn (by omega)) d.fw.2.2.2.2.1 can tr bf sd pair
  · by_cases clip : d.c<d.q
    · by_cases mark : d.leftEnd
      · left;simp [ol,outer,clip,mark]
      · right;right
        exact ⟨by simp [ol,outer,clip,mark],fun c hc fc => mark (pl.left clip c hc fc)⟩
    · right;left;dsimp [near];omega
  · rcases inner with h|⟨two,ds,noread⟩
    · exact Or.inl h
    obtain ⟨t,other,after⟩ := d.right_place hn two
    have stop := other.le_far
    right;refine ⟨by omega,?_,ds,noread⟩
    intro c hc fc
    apply not_fraction (hyps d.T (by omega) (by decide) (by omega)).1 (d.patData hn) le_rfl hc
    rw [←other.spell]
    exact S47.frac_sub fc (seg_sub _ (by omega) stop)

theorem flipped_seg {i e : ℕ} (ord : i≤e) (stop : e≤d.X.length) :
    seg (d.inv d.X) (d.X.length-e) (d.X.length-i)=d.inv (seg d.X i e) := by
  rw [LayLarge.seg_winv _ _ (by omega) (by omega),
    show d.X.length-(d.X.length-i)=i by omega,show d.X.length-(d.X.length-e)=e by omega]

theorem right_test (odd : n%2=1) (hn : 449≤n) {B F tail : Wd m}
    (can : B ∈ (rankData d.T (tieCR d.T) d.dec).Can) (eq : d.inv B=d.inv d.r₀++F++tail)
    {K : ℕ} (pair : d.orr+1≤K)
    (inner : d.orr+3≤K ∨ (1<d.nl ∧ S47.Short (ctxR d.T) 12 F ∧ ¬ ReadsInto (ctxR d.T) (d.inv d.r₀++F) tail)) :
    d.nr ≤ K := by
  classical
  by_contra! many
  obtain ⟨p,pl,room⟩ := d.right_place hn many
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have lo := pl.near_le
  have en := pl.le_far
  have len := length_pat d.Y d.w K
  have D := d.patData hn
  have pos := Nat.mul_pos (by omega : 0<K) D.ypos
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have sc := d.fw.2.2.2.2.1
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-137+88≤n;linarith) sc
  obtain ⟨P,u,S,tr,bf,sd⟩ := d.right_guard hn (by omega : 1≤K) (max_le (by omega) room) (en.trans fe) pl.spell
  have tr' : Turned d.T (tieCR d.T) (d.inv d.X) (d.inv S) (d.inv u) (d.inv P) :=
    ⟨longOcc_winv ax tr.1,by rw [winv_length];exact (GapMid.turned_winv d.T (by decide) (by omega) H tr.1).mp tr.2⟩
  let Y' := d.inv (d.gap++d.w)
  let w' := d.inv d.w
  have wy : w'.length=d.w.length := winv_length ..
  have yl : Y'.length=d.Y.length := by rw [D.eq];simp only [Y',inv,winv_length,List.length_append];omega
  have flip (k : ℕ) : d.inv (Pat d.Y d.w k)=Pat Y' w' k := by
    have h := winv_pat (ctxR d.T).inv ax.inv_inv d.w d.gap k
    rw [← D.eq] at h
    rw [← h];exact winv_winv ax.inv_inv _
  have sl := congrArg List.length (flip K)
  rw [winv_length] at sl
  let p' := d.X.length-(p+(Pat d.Y d.w K).length)
  have ee : p'+(Pat Y' w' K).length=d.X.length-p := by dsimp [p'];omega
  have s' : seg (d.inv d.X) p' (p'+(Pat Y' w' K).length)=Pat Y' w' K := by
    rw [ee,d.flipped_seg (by omega) (by omega),pl.spell,flip]
  have hZ := d.fw.2.2.2.2.2.1.1
  have Xlen := congrArg List.length hZ
  simp only [List.length_append] at Xlen
  have lz : d.inv d.r₀ <+: d.inv d.X := ⟨_,by rw [hZ];exact (winv_append ..).symm⟩
  have lens := congrArg List.length tr.1.1
  simp only [List.length_append] at lens
  have ivS : (d.inv S).length=S.length := winv_length ..
  have ivu : (d.inv u).length=u.length := winv_length ..
  have rl : (d.inv d.r₀).length=d.r₀.length := winv_length ..
  let N := d.X.length
  have endS : (d.inv S).length+(d.inv u).length=N-P.length := by dsimp [N];omega
  have fseg := d.flipped_seg (by omega : d.near≤d.far) (fe.trans qe)
  have sh := LayLarge.short_winv d.T ax (d.raw_short hn (by omega))
  change S47.Short (ctxR d.T) 14 (d.inv _) at sh
  rw [←fseg] at sh
  have sc' := GapMid.scan_winv_ctxR d.T (by omega) (by decide) (by omega) sc
  apply arm_test d.T d.stage.property.1 odd hn (patD_inv d.T ax D) s' lz eq
    (by rw [ee,rl];omega) (far:=N-d.near) (by rw [ee];dsimp [N];omega)
    (near:=N-d.far) (by dsimp [N,p'];omega) (raw:=N-d.qq) (by dsimp [N];omega)
    (by rw [winv_length];dsimp [N];omega) sh sc' (inverse_can d.stage.property.1 odd hn can) tr'
    (by rw [endS];omega) (by rw [endS,d.flipped_seg bf (by omega)];exact LayLarge.short_winv d.T ax sd) pair
  · by_cases clip : d.ev<d.b
    · by_cases mark : d.rightEnd
      · left;simp [orr,outer,clip,mark]
      · right;right;refine ⟨by simp [orr,outer,clip,mark],?_⟩
        intro c hc fc
        have rel : p'+w'.length=N-(p+K*d.Y.length) := by dsimp [p',N];omega
        rw [rel,d.flipped_seg (by omega) (by omega)] at fc
        have back := fracPower_winv (ctxR d.T).inv fc
        simp only [inv,winv_winv ax.inv_inv] at back
        exact mark (pl.right clip _ (ax.root_inv _ hc) back)
    · right;left;dsimp [far,b,N] at *;omega
  · rcases inner with h|⟨two,fs,noread⟩
    · exact Or.inl h
    obtain ⟨t,other,otherL⟩ := d.left_place hn two
    have oldlo := other.near_le
    have cut : d.l₀.length+d.mid.length=N-d.r₀.length := by dsimp [N];omega
    right;refine ⟨by rw [rl];dsimp [N];omega,?_,fs,noread⟩
    intro c hc fc
    have e : (d.inv d.r₀).length=N-(d.l₀.length+d.mid.length) := by dsimp [N];omega
    rw [e,d.flipped_seg (by omega) (by omega)] at fc
    have back := fracPower_winv (ctxR d.T).inv fc
    simp only [inv,winv_winv ax.inv_inv] at back
    apply not_fraction ax D le_rfl (ax.root_inv _ hc)
    rw [←other.spell]
    exact S47.frac_sub back (seg_sub _ oldlo (by omega))

end BurnsideOdd.Sp12U.Window
