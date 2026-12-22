import BurnsideOdd.Tau10.SlackRows_extension_band

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind GapMid S47h WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

open private seeds from BurnsideOdd.Tau10.SlackRows_turns in
theorem ordinary_first_faces (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (h : PrepInput r.a.cuts r.a.ops) (ord : Ordinary r h) :
    ∃ c : EqualityRows.Ordinary r.a.cuts r.a.ops.A r.a.ops.B, EqualityRows.Ordinary.OnRow r.a c ∧
      c.center≠[] ∧ c.v.length<32*c.b.length ∧
      ∃ (f : EqualityRows.FactorTurn s r.a.ops.A c.P c.x c.b)
        (g : EqualityRows.FactorTurn s (EqualityRows.inverseWord s r.a.ops.B) (EqualityRows.inverseWord s c.S)
          (EqualityRows.inverseWord s c.y) c.reflectedRoot),
        c.D₂.length<10*c.b.length ∧ c.E₁.length<10*c.b.length ∧ f.L=r.a.cuts.left ∧ f.D₂=c.D₂ ∧ f.D₃=c.D₃ := by
  obtain ⟨d₁,d₂,d₃,M,e₁,e₂,e₃,v,Y,p,two,mid,below,sp⟩ := ord
  let c : EqualityRows.Ordinary r.a.cuts r.a.ops.A r.a.ops.B :=
    ⟨h.P,h.x,h.t,h.u,h.S,h.y,h.z,h.a,h.v,h.Y,h.core,d₁,d₂,d₃,M,e₁,e₂,e₃,h.seam,below,two,mid⟩
  have on : EqualityRows.Ordinary.OnRow r.a c := sp
  obtain ⟨t,S,vf,W,Mf,E₁,E₂,E₃,R,turn,tw,_,_,_,cap⟩ := ordinary_factor r key odd floor h p two mid below sp
  have neg := c.below_complement
  have size := neg.length
  change h.u.length+h.v.length=n*h.a.length at size
  obtain ⟨x,y⟩ := seeds h floor (by omega)
  obtain ⟨_,⟨g⟩⟩ := EqualityRows.selected_factor_turns (a:=r.a) h odd floor below (by omega) (by omega)
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have sc := (EqualityRows.ordinary_factor_scan odd floor r.a.ops.fixedA).2 _ turn.root _
    (⟨h.P,S,turn.hA.symm⟩ : h.x++t <:+: r.a.ops.A) (compl_fracPower turn.compl)
  have pos := (ax.root_primitive _ turn.root).length_pos
  have fl : (377:ℚ)*h.a.length ≤ (n:ℚ)*h.a.length := by exact_mod_cast Nat.mul_le_mul_right h.a.length floor
  have lt : (h.x++t).length<n*h.a.length := by
    exact_mod_cast (show ((h.x++t).length:ℚ)<(n:ℚ)*h.a.length by
      have zp : (0:ℚ)<h.a.length := by exact_mod_cast pos
      nlinarith)
  have nc : (ctxR s.val).IsCompl h.a (h.x++t) vf := by
    rcases turn.compl with neg|extra
    · exact neg
    · have le := extra.length
      change (h.x++t).length=n*h.a.length+vf.length at le;omega
  let f : EqualityRows.FactorTurn s r.a.ops.A c.P c.x c.b :=
    ⟨t,S,vf,W,r.a.cuts.left,d₁,d₂,d₃,Mf,E₁,E₂,E₃,R,turn.hA,nc,turn,tw⟩
  have ir := ax.root_inv _ c.selected.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have fv : FracPower (winv (ctxR s.val).inv c.b) c.v :=
    ⟨n,(show c.v <+: _ from ⟨_,neg.append_winv⟩).isInfix⟩
  have far := (S47.side_short ax c.two.side_E₁) _ ir _ (List.infix_refl _) (S47.frac_sub fv
    (c.two.hv ▸ (List.suffix_append _ _).isInfix))
  change c.E₁.length<10*(winv _ c.b).length at far
  rw [winv_length] at far
  refine ⟨c,on,?_,cap,f,g,p.hD₂,far,rfl,rfl,rfl⟩
  intro empty
  have num := congrArg (fun t : Tuple => t.2.2.2.2.1) r.counts
  change r.b.periodic=(r.a.slot 2).live+(r.a.slot 4).live at num
  have m := slot_zero_of_nil r.a (i:=2) (by rw [sp];change some c.center=some [];rw [empty])
  have j := slot_zero_of_nil r.a (i:=4) (by simp [sp,Spelling.words])
  have := (parameters r key).2.2.2.2.1
  omega

theorem ordinary_faces (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (h : PrepInput r.a.cuts r.a.ops) (ord : Ordinary r h) :
    ∃ c : EqualityRows.Ordinary r.a.cuts r.a.ops.A r.a.ops.B, EqualityRows.Ordinary.OnRow r.a c ∧
      c.center≠[] ∧ c.v.length<32*c.b.length ∧
      ∃ (f : EqualityRows.FactorTurn s r.a.ops.A c.P c.x c.b)
        (g : EqualityRows.FactorTurn s (EqualityRows.inverseWord s r.a.ops.B) (EqualityRows.inverseWord s c.S)
          (EqualityRows.inverseWord s c.y) c.reflectedRoot),
        c.D₂.length<10*c.b.length ∧ c.E₁.length<10*c.b.length := by
  obtain ⟨c,h₁,h₂,h₃,f,g,h₄,h₅,_⟩ := ordinary_first_faces r key odd floor h ord
  exact ⟨c,h₁,h₂,h₃,f,g,h₄,h₅⟩

theorem ordinary_signed_left (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (vac : r.a.middleHousing=0)
    (h : PrepInput r.a.cuts r.a.ops) (ord : Ordinary r h) :
    ∃ (c : EqualityRows.Ordinary r.a.cuts r.a.ops.A r.a.ops.B) (a : EqualityRows.Face s r.a.cuts.X c.P c.b c.center)
      (e : Extension a) (f : EqualityRows.FactorTurn s r.a.ops.A c.P c.x c.b) (i : ℕ),
      let I := e.back++c.center++e.front
      EqualityRows.Ordinary.OnRow r.a c ∧ a.pre=c.armL++c.sideL ∧
      [i,i+1,i+2,i+3].map r.a.firstSplit=(innerCuts r.a).map some ∧
      a.bare=c.v ∧ a.trim.length<10*c.b.length ∧ a.farTrim.length<10*c.b.length ∧
      a.trim++P719.dQ c.D₃ c.D₁ c.D₂=c.D₂ ∧ P719.lcp c.E₃ c.E₁++a.farTrim=c.E₁ ∧
      Nonempty (EqualityRows.FactorTurn s (EqualityRows.inverseWord s r.a.ops.B) (EqualityRows.inverseWord s c.S)
        (EqualityRows.inverseWord s c.y) c.reflectedRoot) ∧ f.L=r.a.cuts.left ∧ f.D₂=c.D₂ ∧ f.D₃=c.D₃ ∧ I.length<12*c.b.length ∧
      (EqualityRows.rawPos r.a (start w i+w.mark.length)≤e.left.length ∨
        e.left.length+I.length≤EqualityRows.rawPos r.a (start w (i+3))) ∧
      (e.left.length<EqualityRows.rawPos r.a (start w i+w.mark.length) → GapMid.pw (w.a₀++w.a₁) 10 <:+: I) ∧
      ∀ d∈(ctxR s.val).Root, GapMid.pw d 10 <:+: I → e.left++I <+: f.W := by
  obtain ⟨c,on,ne,cap,f,g,small,smallF,fL,fD,fE⟩ := ordinary_first_faces r key odd floor h ord
  obtain ⟨l,sl⟩ := P719.dQ_suffix c.D₃ c.D₁ c.D₂
  obtain ⟨q,sr⟩ := P719.lcp_prefix_right c.E₃ c.E₁
  obtain ⟨a,pre,bare,trim⟩ := EqualityRows.left_face2 c floor sl sr
  obtain ⟨e⟩ := positioned_extension a
  let I := e.back++c.center++e.front
  have word : r.a.cuts.X=e.left++I++e.right := a.word.trans (by rw [e.nearX,e.farX];simp only [I,List.append_assoc])
  have root := (hyps s.val (by omega) (by decide) (by omega)).1.root_inv _ f.turn.root
  have frac : FracPower (EqualityRows.inverseWord s c.b) I := ⟨40+n,e.rayLeft,e.rayRight,by simpa only [I,List.append_assoc] using e.rayWord.symm⟩
  have pos := congrArg List.length (pre.symm.trans e.nearX)
  rw [List.length_append] at pos
  have edge : (c.armL++c.sideL).length=e.left.length+e.back.length := (congrArg List.length (pre.symm.trans e.nearX)).trans List.length_append
  have sp : r.a.p=⟨c.armL,c.sideL,c.center,c.sideR,[],c.armR⟩ := on
  have band := extension_band r key floor vac (by simpa only [sp] using ne) word ⟨_,root,frac⟩
    (by rw [sp];change e.left.length≤(c.armL++c.sideL).length;omega)
    (by rw [sp];change ((c.armL++c.sideL)++c.center).length≤e.left.length+I.length
        rw [List.length_append,edge];simp only [I,List.length_append];omega)
  obtain ⟨i,ij,_,_,sep,edgeMark,short⟩ := band
  have size := short _ root _ (List.infix_refl _) frac
  change I.length<12*(EqualityRows.inverseWord s c.b).length at size
  rw [EqualityRows.inverseWord,winv_length] at size
  have ltN : a.trim.length<10*c.b.length := by rw [trim];have z := congrArg List.length sl;rw [List.length_append] at z;omega
  have ltF : a.farTrim.length<10*c.b.length := by
    have z := congrArg List.length a.split
    have t := congrArg List.length (EqualityRows.v_split c sl sr)
    have u := congrArg List.length sr
    rw [bare,trim] at z
    simp only [List.length_append] at z t u;omega
  have farEq : a.farTrim=q := List.append_cancel_left (as:=l++c.center) (by
    have z := a.split.symm.trans (bare.trans (EqualityRows.v_split c sl sr))
    rwa [trim] at z)
  refine ⟨c,a,e,f,i,on,pre,ij,bare,ltN,ltF,trim ▸ sl,farEq ▸ sr,⟨g⟩,fL,fD,fE,size,sep,edgeMark,?_⟩
  intro d hd don
  exact extension_splice a e f odd floor r.a.ops.fixedA (EqualityRows.old_can c floor)
    (by rw [trim];have z := congrArg List.length sl;rw [List.length_append] at z;omega) size hd don

end BurnsideOdd.TenRows.SlackRows
