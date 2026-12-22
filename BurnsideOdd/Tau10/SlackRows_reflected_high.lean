import BurnsideOdd.Tau10.SlackRows_first_trail
import BurnsideOdd.Tau10.SlackRows_reflection
import BurnsideOdd.Tau10.SlackRows_ordinary_high

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind GapMid EqualityRows WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem padded_pair {A B : Wd m} {g : ProductCuts w} (c : EqualityRows.Ordinary g A B)
    (floor : 377≤n) (cap : c.v.length<32*c.b.length) :
    let inv := inverseWord s
    let D := GapMid.pw (inv c.b) 40
    let E := GapMid.pw (inv c.reflectedRoot) 40
    (D++c.v++inv E <+: GapMid.pw (inv c.b) (40+n)) ∧
      (E++inv c.v++inv D <+: GapMid.pw (inv c.reflectedRoot) (40+n)) := by
  let inv := inverseWord s
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hb,_⟩ := c.selected
  obtain ⟨_,_,cycle⟩ := c.below_complement.rotate_pow (ax.root_primitive _ hb).length_pos
  have lp := c.below_complement.append_winv
  change c.v++inv c.u=GapMid.pw (inv c.b) n at lp
  change inv c.u++c.v=GapMid.pw c.reflectedRoot n at cycle
  have left := congrArg inv lp
  have right := congrArg inv cycle
  simp only [inv,inverseWord,winv_append,winv_winv ax.inv_inv,GapMid.winv_pw] at left right
  have size := c.below_complement.length
  change c.u.length+c.v.length=n*c.b.length at size
  have f := Nat.mul_le_mul_right c.b.length floor
  have turn (b v u d : Wd m) (ray : v++u=GapMid.pw b n) (face : u <+: GapMid.pw d n)
      (len : 40*d.length≤u.length) :
      (GapMid.pw b 40++v++GapMid.pw d 40) <+: GapMid.pw b (40+n) := by
    rw [GapMid.pw_add,←ray,List.append_assoc]
    apply (List.prefix_append_right_inj _).mpr
    exact (List.prefix_append_right_inj _).mpr (List.prefix_of_prefix_length_le
      (S41.pow_prefix_pow d (show 40≤n by omega)) face (by rwa [length_pw]))
  have rot : c.reflectedRoot.length=c.b.length := by simp [EqualityRows.Ordinary.reflectedRoot,inverseWord,winv_length]
  have irot : (inv c.reflectedRoot).length=c.b.length := (winv_length ..).trans rot
  have up : c.u <+: GapMid.pw c.b n := by
    obtain ⟨t,eq,_⟩ := c.below_complement;exact ⟨t,eq⟩
  have ip : inv c.u <+: GapMid.pw c.reflectedRoot n := ⟨_,cycle⟩
  have p₁ := turn _ _ _ _ lp ip (by rw [rot,show (inv c.u).length=c.u.length from winv_length ..];omega)
  have rev : inv c.v++c.u=GapMid.pw (inv c.reflectedRoot) n := by simpa only [inv,EqualityRows.Ordinary.reflectedRoot,inverseWord,winv_winv ax.inv_inv] using right
  have p₂ := turn _ _ _ _ rev up (by omega)
  simpa only [inv,inverseWord,GapMid.winv_pw,winv_winv ax.inv_inv] using And.intro p₁ p₂

def HighReturn (s : Final5.Stage3 m n 10 (k+1)) (W L I F : Wd m) (len : ℕ) : Prop :=
  ∃ q Q b, W=L++q++Q ∧ (ctxR s.val).MaxOcc L q Q ∧ I <+: q ∧
    b∈(ctxR s.val).Root ∧ FracPower b q ∧ b.length=len ∧ 53*b.length≤q.length ∧
    (q.length:ℚ)<((n:ℚ)/2+103)*b.length ∧ W∈S47.SCan (ctxR s.val) ((n:ℚ)-85) ∧ canRw s.val (tieCR s.val) W=F

def HighInverse (s : Final5.Stage3 m n 10 (k+1)) (W L I F : Wd m) (len : ℕ) : Prop :=
  ∃ q Q b, W=L++q++Q ∧ (ctxR s.val).MaxOcc L q Q ∧ I <+: q ∧
    b∈(ctxR s.val).Root ∧ FracPower b q ∧ b.length=len ∧ 53*b.length≤q.length ∧
    (q.length:ℚ)<((n:ℚ)/2+103)*b.length ∧ W∈S47.SCan (ctxR s.val) ((n:ℚ)-85) ∧ canRw s.val (tieCR s.val) W=F ∧ SiteInverse s L q Q F

private theorem highReturn_of_inverse {F W L I : Wd m} {len : ℕ}
    (h : HighInverse s W L I F len) : HighReturn s W L I F len := by
  obtain ⟨q,Q,b,eq,mx,inc,hb,fr,sz,lg,cap,scan,ret,_⟩ := h
  exact ⟨q,Q,b,eq,mx,inc,hb,fr,sz,lg,cap,scan,ret⟩

theorem ordinary_reflected_inverse (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (vac : r.a.middleHousing=0)
    (h : PrepInput r.a.cuts r.a.ops) (ord : SlackRows.Ordinary r h) :
    ∃ (c : EqualityRows.Ordinary r.a.cuts r.a.ops.A r.a.ops.B) (a : Face s r.a.cuts.X c.P c.b c.center)
      (e : Extension a) (fl : FactorTurn s r.a.ops.A c.P c.x c.b) (f : FactorTurn s (inverseWord s r.a.ops.B) (inverseWord s c.S)
        (inverseWord s c.y) c.reflectedRoot) (i : ℕ),
      let inv := inverseWord s
      let I := e.back++c.center++e.front
      EqualityRows.Ordinary.OnRow r.a c ∧ a.pre=c.armL++c.sideL ∧
      [i,i+1,i+2,i+3].map r.a.firstSplit=(innerCuts r.a).map some ∧
      (rawPos r.a (start w i+w.mark.length)≤e.left.length ∨ e.left.length+I.length≤rawPos r.a (start w (i+3))) ∧
      (e.left.length<rawPos r.a (start w i+w.mark.length) → GapMid.pw (w.a₀++w.a₁) 10 <:+: I) ∧
      53*c.b.length≤c.x.length ∧ 53*c.b.length≤c.y.length ∧
      HighInverse s fl.W e.left I r.a.ops.A c.b.length ∧
      ∀ d∈(ctxR s.val).Root, GapMid.pw d 10 <:+: I → HighInverse s f.W (inv e.right) (inv I) (inv r.a.ops.B) c.b.length := by
  obtain ⟨c,a,e,fl,i,on,pre,grid,bare,near,far,dl,er,⟨f⟩,flL,flD,flE,short,sep,edgeMark,_⟩ := ordinary_signed_left r key odd floor vac h ord
  obtain ⟨rface,rpre,rbare,rtr⟩ := right_face2 c floor dl er
  let inv := inverseWord s
  let I := e.back++c.center++e.front
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have rot : c.reflectedRoot.length=c.b.length := by simp [EqualityRows.Ordinary.reflectedRoot,inverseWord,winv_length]
  have cap : c.v.length<32*c.b.length := by
    rw [←bare,a.split];simp only [List.length_append] at short ⊢;omega
  obtain ⟨lp,rp⟩ := padded_pair c floor cap
  have apost : a.post=c.sideR++c.armR := List.append_cancel_left (as:=(c.armL++c.sideL)++c.center) (by
    have z := a.word.symm.trans c.split
    simpa only [pre,List.append_assoc] using z)
  obtain ⟨e',l,r',b,fr⟩ := reflect_extension a rface e floor (apost ▸ rpre) rtr (bare ▸ lp) (bare ▸ rp) short rot
  have eq : e'.back++inv c.center++e'.front=inv I := by rw [b,fr];simp only [I,inv,inverseWord,winv_append,List.append_assoc]
  have hshort : (e'.back++inv c.center++e'.front).length<12*c.reflectedRoot.length := by
    rw [eq,rot,show (inv I).length=I.length from winv_length ..];exact short
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hb,fu,_,spell,core,_,lx,ly,_⟩ := c.selected
  have cost := core _ hb _ (List.infix_refl _) (S47.frac_sub fu ⟨c.x,c.y,spell.symm⟩)
  change c.Q.length<40*c.b.length at cost
  change (c.y.length:ℚ)≤((n:ℚ)/2+3*10+1)*c.b.length at ly
  change (c.x.length:ℚ)≤((n:ℚ)/2+3*10+1)*c.b.length at lx
  have sum := c.below_complement.length
  change c.u.length+c.v.length=n*c.b.length at sum
  have us := congrArg List.length spell
  simp only [List.length_append] at us
  have eqfar : rface.farTrim.length=a.trim.length := by
    have v := congrArg List.length a.split
    have w := congrArg List.length rface.split
    rw [bare] at v
    rw [rbare,rtr] at w
    simp only [List.length_append,inverseWord,winv_length] at v w;omega
  have rc := ordinary_inverse_can odd floor r.a.ops.fixedB
  refine ⟨c,a,e,fl,f,i,on,pre,grid,sep,edgeMark,?_,?_,?_,?_⟩
  · have f : (377:ℚ)*c.b.length≤(n:ℚ)*c.b.length := by exact_mod_cast Nat.mul_le_mul_right c.b.length floor
    have q : n*c.b.length≤c.x.length+c.y.length+72*c.b.length := by omega
    exact_mod_cast (show 53*(c.b.length:ℚ)≤c.x.length by linarith [show (n:ℚ)*c.b.length≤c.x.length+c.y.length+72*(c.b.length:ℚ) by exact_mod_cast q])
  · have f : (377:ℚ)*c.b.length≤(n:ℚ)*c.b.length := by exact_mod_cast Nat.mul_le_mul_right c.b.length floor
    have q : n*c.b.length≤c.x.length+c.y.length+72*c.b.length := by omega
    exact_mod_cast (show 53*(c.b.length:ℚ)≤c.y.length by linarith [show (n:ℚ)*c.b.length≤c.x.length+c.y.length+72*(c.b.length:ℚ) by exact_mod_cast q])
  · obtain ⟨T,hI,ray,word,hw⟩ := first_trail c a e fl odd floor r.a.ops.fixedA pre dl near short flL flD flE
    exact calibrated_inverse (coreLen:=c.Q.length) (farLen:=c.y.length) a e fl odd floor r.a.ops.fixedA
      near far short (by rw [bare];omega) cost (by linarith) hI ray word hw
  · intro d hd don
    have hdon : GapMid.pw (inv d) 10 <:+: e'.back++inv c.center++e'.front := by
      rw [eq];simpa only [inv,inverseWord,GapMid.winv_pw] using S47.winv_infix (ctxR s.val).inv don
    have near' : rface.trim.length<10*c.reflectedRoot.length := by rw [rtr,rot,inverseWord,winv_length];exact far
    obtain ⟨T,sub,ray,word,hw⟩ := marked_trail rface e' f odd floor rc (inv_old_can c floor) near' hshort (ax.root_inv _ hd) hdon
    have rr := calibrated_inverse (coreLen:=c.Q.length) (farLen:=c.x.length) rface e' f odd floor rc
      near' (by rwa [eqfar,rot]) hshort (by rw [rbare,rot];simp only [inverseWord,winv_length];omega)
      (rot ▸ cost) (by rw [rot];linarith) sub ray word hw
    rw [l,eq,rot] at rr
    exact rr

theorem ordinary_reflected_high (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (vac : r.a.middleHousing=0)
    (h : PrepInput r.a.cuts r.a.ops) (ord : SlackRows.Ordinary r h) :
    ∃ (c : EqualityRows.Ordinary r.a.cuts r.a.ops.A r.a.ops.B) (a : Face s r.a.cuts.X c.P c.b c.center)
      (e : Extension a) (fl : FactorTurn s r.a.ops.A c.P c.x c.b) (f : FactorTurn s (inverseWord s r.a.ops.B) (inverseWord s c.S)
        (inverseWord s c.y) c.reflectedRoot) (i : ℕ),
      let inv := inverseWord s
      let I := e.back++c.center++e.front
      EqualityRows.Ordinary.OnRow r.a c ∧ a.pre=c.armL++c.sideL ∧
      [i,i+1,i+2,i+3].map r.a.firstSplit=(innerCuts r.a).map some ∧
      (rawPos r.a (start w i+w.mark.length)≤e.left.length ∨ e.left.length+I.length≤rawPos r.a (start w (i+3))) ∧
      (e.left.length<rawPos r.a (start w i+w.mark.length) → GapMid.pw (w.a₀++w.a₁) 10 <:+: I) ∧
      HighReturn s fl.W e.left I r.a.ops.A c.b.length ∧
      ∀ d∈(ctxR s.val).Root, GapMid.pw d 10 <:+: I → HighReturn s f.W (inv e.right) (inv I) (inv r.a.ops.B) c.b.length := by
  obtain ⟨c,a,e,fl,fr,i,on,pre,grid,sep,edge,_,_,one,two⟩ := ordinary_reflected_inverse r key odd floor vac h ord
  exact ⟨c,a,e,fl,fr,i,on,pre,grid,sep,edge,highReturn_of_inverse one,fun d hd dn => highReturn_of_inverse (two d hd dn)⟩

end BurnsideOdd.TenRows.SlackRows
