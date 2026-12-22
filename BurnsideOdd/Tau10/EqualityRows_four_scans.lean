import BurnsideOdd.Tau10.EqualityRows_splice_scan

namespace BurnsideOdd.TenRows.EqualityRows

open RunCls Classical RankR RankCtx Ind S71 S71d GapMid WindowBranches S47h

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {A B : Wd m}

theorem band_scans (c : Ordinary g A B) (odd : n%2=1) (floor : 377≤n)
    (tight : Tight s.val w.V) (pos : c.Positioned) (frame : ScanBand c)
    (fl : FactorTurn s A c.P c.x c.b)
    (fr : FactorTurn s (inverseWord s B) (inverseWord s c.S) (inverseWord s c.y) c.reflectedRoot) :
    fl.W∈S47.SCan (ctxR s.val) ((n:ℚ)-85) ∧ fr.W∈S47.SCan (ctxR s.val) ((n:ℚ)-85) := by
  obtain ⟨K,V,E,T,kv,ve,et,xt,kd,dv,ep,pt,band,nl,nr⟩ := frame
  obtain ⟨left,hL⟩ := P719.dQ_suffix c.D₃ c.D₁ c.D₂
  obtain ⟨right,hR⟩ := P719.lcp_prefix_right c.E₃ c.E₁
  obtain ⟨canA,canB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,xb,yb,_⟩ := c.selected
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have mark : GapMid.pw (w.a₀++w.a₁) 10 <:+: c.center := pat.pow.trans pos.1
  obtain ⟨vb,qs,lx,ly⟩ := c.seam_lengths floor tight pos
  obtain ⟨dl,er,_⟩ := seam_basic c floor tight pos
  have sl := v_split c hL hR
  have cs := congrArg List.length sl
  have us := congrArg List.length c.input_spelling
  have sz := c.below_complement.length
  change c.u.length+c.v.length=n*c.b.length at sz
  have hlt := congrArg List.length hL
  have hrt := congrArg List.length hR
  simp only [List.length_append] at cs us hlt hrt
  have top (a : Wd m) (le : (a.length:ℚ) ≤ ((n:ℚ)/2+31)*c.b.length) :
      2*a.length≤n*c.b.length+62*c.b.length := by
    exact_mod_cast (show (2:ℚ)*a.length ≤ (n:ℚ)*c.b.length+62*c.b.length by nlinarith)
  have x := top c.x (by convert xb using 2 <;> ring)
  have y := top c.y (by convert yb using 2 <;> ring)
  have sm := center_length c floor tight pos
  have iwl (t : Wd m) : (inverseWord s t).length=t.length := winv_length _ _
  have ilen : c.reflectedRoot.length=c.b.length := by simp [Ordinary.reflectedRoot,inverseWord,winv_length]
  constructor
  · obtain ⟨a,pre,bare,tr⟩ := left_face2 c floor hL hR
    have d : a.pre.length=c.d := by rw [pre,List.length_append]
    have p : (a.pre++c.center).length=c.p := by rw [List.length_append,d]
    have rest := congrArg List.length a.split
    rw [bare,tr] at rest
    simp only [List.length_append] at rest
    apply face_scan85 odd floor a fl canA (old_can c floor) (by rwa [bare]) sm pat.root mark
      (by rw [tr];omega) lx (by rw [bare];omega) (by omega) (kv.trans ve) (by rwa [p])
      nl
    rw [p];exact band.infix (seg_sub _ le_rfl pt)
  · obtain ⟨a,pre,bare,tr⟩ := right_face2 c floor hL hR
    have xx := X_len c
    have cen : c.p=c.d+c.center.length := rfl
    have d : a.pre.length=g.X.length-c.p := by rw [pre,iwl,List.length_append];omega
    have p : (a.pre++inverseWord s c.center).length=g.X.length-c.d := by rw [List.length_append,d,iwl];omega
    have rest := congrArg List.length a.split
    rw [bare,tr] at rest
    simp only [List.length_append,iwl] at rest
    have mh := Loc4.winv_inf (ctxR s.val).inv mark
    rw [GapMid.pw,winv_pow] at mh
    apply face_scan85 odd floor a fr (ordinary_inverse_can odd floor canB) (inv_old_can c floor)
      (by rwa [bare,iwl,ilen]) (by rwa [iwl,ilen]) (ax.root_inv _ pat.root) mh
      (by rw [tr,iwl,ilen];omega) (by simpa only [ilen,iwl] using ly) (by simp only [bare,ilen,iwl,List.length_rotate];omega)
      (by rw [ilen];omega) (K:=g.X.length-T) (E:=g.X.length-V) (by omega) (by rw [p];omega)
    · rw [seg_winv _ _ (by omega) (by omega),Nat.sub_sub_self (by omega : V≤g.X.length),Nat.sub_sub_self xt]
      exact LayoutOrdinary.notFrac_winv ax nr
    · rw [p,seg_winv _ _ (by omega) (by omega),Nat.sub_sub_self (by omega : c.d≤g.X.length),Nat.sub_sub_self xt]
      exact LayoutOrdinary.short_winv ax (band.infix (seg_sub _ kd le_rfl))

theorem F_returns (r : RealizedRow w true) (odd : n%2=1) (floor : 377≤n) (full : Full r.b)
    (kind : r.kind=.F) (one : r.b.arms=1) (sides : r.b.sides=2) (per : r.b.periodic=1) :
    ∃ c : Ordinary r.a.cuts r.a.ops.A r.a.ops.B, c.Positioned ∧
      r.a.p=⟨r.a.cuts.left,c.D₃,c.P₀,c.E₃,[],r.a.cuts.right⟩ ∧
      ∃ (fl : FactorTurn s r.a.ops.A c.P c.x c.b)
        (fr : FactorTurn s (inverseWord s r.a.ops.B) (inverseWord s c.S) (inverseWord s c.y) c.reflectedRoot),
      fl.W∈S47.SCan (ctxR s.val) ((n:ℚ)-85) ∧ fr.W∈S47.SCan (ctxR s.val) ((n:ℚ)-85) ∧
      canRw s.val (tieCR s.val) fl.W=r.a.ops.A ∧ canRw s.val (tieCR s.val) fr.W=inverseWord s r.a.ops.B := by
  obtain ⟨c,pos,sp,band⟩ := F_frame r floor full kind one sides per
  have tight := r.hypotheses.1
  obtain ⟨⟨fl⟩,⟨fr⟩⟩ := c.both_factor_turns odd floor tight pos
  obtain ⟨sl,sr⟩ := band_scans c odd floor tight pos band fl fr
  obtain ⟨ca,cb,_⟩ := c.selected
  obtain ⟨_,_,lx,ly⟩ := c.seam_lengths floor tight pos
  exact ⟨c,pos,sp,fl,fr,sl,sr,factor_return85 fl odd floor ca lx sl,
    factor_return85 fr odd floor (ordinary_inverse_can odd floor cb) (by
      simpa [Ordinary.reflectedRoot,inverseWord,winv_length] using ly) sr⟩

end

end BurnsideOdd.TenRows.EqualityRows
