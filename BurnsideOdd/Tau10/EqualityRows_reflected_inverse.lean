import BurnsideOdd.Tau10.EqualityRows_positioned_inverse

namespace BurnsideOdd.TenRows.EqualityRows

open Classical RankR RankCtx Ind S71d GapMid RunCls WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem right_band_inverse {g : ProductCuts w} {A B : Wd m} (c : Ordinary g A B)
    (odd : n%2=1) (floor : 377≤n) (tight : Tight s.val w.V) (pos : c.Positioned)
    (f : FactorTurn s (inverseWord s B) (inverseWord s c.S) (inverseWord s c.y) c.reflectedRoot)
    {K V E T : ℕ} (kv : K≤V) (et : E≤T) (top : T≤g.X.length) (lo : c.d≤V) (hi : E≤c.p)
    (band : S47.Short (ctxR s.val) 12 (seg g.X K T))
    (lb : ¬(ctxR s.val).IsFrac (seg g.X K E)) (rb : ¬(ctxR s.val).IsFrac (seg g.X V T))
    (ve : V≤E) :
    ∃ L q Q root, g.X.length-T<L.length ∧ L.length≤g.X.length-c.p ∧ L <+: inverseWord s g.X ∧
      f.W=L++q++Q ∧ (ctxR s.val).MaxOcc L q Q ∧ root∈(ctxR s.val).Root ∧ FracPower root q ∧
      53*root.length≤q.length ∧ SlackRows.SiteInverse s L q Q (inverseWord s B) := by
  let inv := inverseWord s
  have iwl (t : Wd m) : (inv t).length=t.length := winv_length ..
  obtain ⟨l,dl⟩ := P719.dQ_suffix c.D₃ c.D₁ c.D₂
  obtain ⟨r,er⟩ := P719.lcp_prefix_right c.E₃ c.E₁
  obtain ⟨a,pre,bare,tr⟩ := right_face2 c floor dl er
  have l' := congrArg List.length dl
  have r' := congrArg List.length er
  have vs := congrArg List.length (v_split c dl er)
  have bs := congrArg List.length a.split
  rw [bare,tr] at bs
  simp only [List.length_append,inverseWord,winv_length] at l' r' vs bs
  obtain ⟨de,ee,_⟩ := seam_basic c floor tight pos
  have xx := X_len c
  have pp : c.p=c.d+c.center.length := rfl
  have pl : a.pre.length=g.X.length-c.p := by rw [pre,inverseWord,winv_length,List.length_append];omega
  obtain ⟨_,cb,_,_,_,_,_,_,_,_,_,_,_,hb,fu,_,eq,short,_,lx,_,_⟩ := c.selected
  have cost := short _ hb _ (List.infix_refl _) (S47.frac_sub fu ⟨c.x,c.y,eq.symm⟩)
  have size := congrArg List.length eq
  simp only [List.length_append] at size
  have sum := c.below_complement.length
  change c.u.length+c.v.length=n*c.b.length at sum
  have rot : c.reflectedRoot.length=c.b.length := by simp [Ordinary.reflectedRoot,inverseWord,winv_length]
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have don : GapMid.pw (inv (w.a₀++w.a₁)) 10 <:+: inv c.center := by
    simpa only [inv,inverseWord,GapMid.winv_pw,ctxR_τ] using S47.winv_infix (ctxR s.val).inv (pat.pow.trans pos.1)
  have flip (u z : ℕ) (uz : u≤z) (zt : z≤g.X.length) :
      seg (inverseWord s g.X) (g.X.length-z) (g.X.length-u)=inv (seg g.X u z) := by
    rw [seg_winv _ _ (by omega) (by omega),Nat.sub_sub_self (uz.trans zt),Nat.sub_sub_self zt]
  rw [←pl]
  apply signed_band_inverse (coreLen:=c.Q.length) (farLen:=c.x.length) a f odd floor
    (ordinary_inverse_can odd floor cb) (inv_old_can c floor) (by rw [tr,rot,inverseWord,winv_length];omega)
    (by rw [rot];omega) (by rw [bare,rot];simp only [inverseWord,winv_length];omega) (rot ▸ cost) _
    (T:=g.X.length-K) (V:=g.X.length-E) (E:=g.X.length-V) (by rw [pl];omega) _ _ _ _ (ax.root_inv _ pat.root) don
  · rw [rot]; change (c.x.length:ℚ)≤((n:ℚ)/2+3*10+1)*c.b.length at lx; linarith
  · rw [pl,inverseWord,winv_length];omega
  · rw [flip K T (by omega) top];exact LayoutOrdinary.short_winv ax band
  · rw [flip V T (by omega) top];exact LayoutOrdinary.notFrac_winv ax rb
  · rw [flip K E (by omega) (by omega)];exact LayoutOrdinary.notFrac_winv ax lb

end BurnsideOdd.TenRows.EqualityRows
