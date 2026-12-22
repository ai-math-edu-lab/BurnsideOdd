import BurnsideOdd.Tau10.PreparedLayout_anchor
import BurnsideOdd.Sp12YPositions

namespace BurnsideOdd.PreparedLayout

open RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C RunCls

open WindowBranches

open Sp12X (seg_concat CellCap midSlice window_eq leftWing rightWing)

variable {α : Type*}

theorem cap_append {Y L R : List α} {a b : ℕ}
    (l : CellCap Y L a) (r : CellCap Y R b) : CellCap Y (L++R) (a+b+1) := by
  have eq (i : ℕ) : Pat Y Y i = GapMid.pw Y (i+1) := (GapMid.pw_succ' Y i).symm
  exact (by simpa only [eq] using (GapMid.concat_budget (X₁ := []) (by simp : Y=Y++[])
    (w₁ := a) (w₂ := b) (by rwa [eq]) (by rwa [eq])) : ¬ _ <:+: _)

theorem cap_left {Y W : List α} {b : ℕ} (ws : List (List α))
    (free : ∀ t ∈ ws, ¬ Y <:+: t) (cap : CellCap Y W b) :
    CellCap Y (ws.flatten ++ W) (ws.length+b) := by
  induction ws with
  | nil => simpa using cap
  | cons t ts ih =>
    have no : CellCap Y t 0 := by simpa [CellCap,GapMid.pw] using free t (by simp)
    have h := cap_append no (ih (fun z hz => free z (by simp [hz])))
    simpa only [List.flatten_cons,List.length_cons,List.append_assoc,Nat.zero_add,
      Nat.add_right_comm] using h

theorem cap_right {Y W : List α} {b : ℕ} (ws : List (List α))
    (free : ∀ t ∈ ws, ¬ Y <:+: t) (cap : CellCap Y W b) :
    CellCap Y (W ++ ws.flatten) (b+ws.length) := by
  induction ws generalizing b W with
  | nil => simpa using cap
  | cons t ts ih =>
    have no : CellCap Y t 0 := by simpa [CellCap,GapMid.pw] using free t (by simp)
    have h := ih (fun z hz => free z (by simp [hz])) (cap_append cap no)
    simpa only [List.flatten_cons,List.length_cons,List.append_assoc,Nat.add_zero,
      Nat.add_assoc,Nat.add_comm 1] using h

def PS (C : RankCtx α) (W : List α) : Prop :=
  (∃ b ∈ C.Root, FracPower b W) ∨ ∀ b ∈ C.Root, ¬ GapMid.pw b 10 <:+: W

private theorem passing_not_in {C : RankCtx α} {Y W : List α}
    (p : Passes C Y) (t : PS C W) : ¬ Y <:+: W := by
  intro hit
  rcases t with ⟨b,hb,hf⟩ | free
  · exact p.2 b hb (S47.frac_sub hf hit)
  · obtain ⟨b,hb,sub⟩ := p.1
    exact free b hb (sub.trans hit)

structure GridRow (C : RankCtx α) (V L R : List α) where
  before : List (List α)
  between : List (List α)
  afterArm : List (List α)
  leftArm : List α
  rightArm : List α
  inLeft : leftArm <:+: L
  inRight : rightArm <:+: R
  word : GapMid.pw V 10 = before.flatten ++ leftArm ++ between.flatten ++ rightArm ++ afterArm.flatten
  other : ∀ t ∈ before ++ between ++ afterArm, PS C t

def GridRow.boundaries {C : RankCtx α} {V L R : List α} (g : GridRow C V L R) : ℕ := g.before.length+g.between.length+g.afterArm.length+1

theorem row_count {C : RankCtx α} {V L R : List α} (g : GridRow C V L R) {i l r : ℕ}
    (p : Passes C (V.rotate i))
    (hl : CellCap (V.rotate i) g.leftArm l) (hr : CellCap (V.rotate i) g.rightArm r) :
    9 ≤ g.boundaries+l+r := by
  have free (t) (mem : t ∈ g.before ++ g.between ++ g.afterArm) := passing_not_in p (g.other t mem)
  have left := cap_left g.before (fun t ht => free t (by simp [ht])) hl
  have middle := cap_right g.between (fun t ht => free t (by simp [ht])) left
  have both := cap_append middle hr
  have all := cap_right g.afterArm (fun t ht => free t (by simp [ht])) both
  rw [← g.word] at all
  unfold CellCap at all
  by_contra! small
  have bound : g.before.length+l+g.between.length+r+1+g.afterArm.length+1 ≤ 9 := by
    unfold GridRow.boundaries at small; omega
  apply all
  exact (TowerFull.pow_prefix_le bound).isInfix.trans ⟨_,_,(GapMid.pw_rotate V i 9).symm⟩

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

def SeamSavings (A' B' X L M R : Wd m) (gL gR : ℕ) : Prop :=
  (gL=0 ∧ gR=0) ∨
  ∃ P w S a v Y x Q y, SeamInput T A' B' X P w S a v Y x Q y ∧
    Cuts (ctxR T) P w S a L M R ∧
    (0<gL → ∃ D, P=L++D ∧ P719a.SideBitC (ctxR T) D) ∧
    (0<gR → ∃ D, S=D++R ∧ P719a.SideBitC (ctxR T) D)

private theorem side_slot (ax : (ctxR T).Axioms) {w : Wd m} (bit : P719a.SideBitC (ctxR T) w) :
    PS (ctxR T) w := by
  right
  intro a ha
  rcases bit with rfl | ⟨s,hs,sub⟩
  · exact pw_nil_free (List.ne_nil_of_length_pos (ax.root_primitive a ha).length_pos) (by decide)
  · exact side_noPow T ax hs sub ha

theorem middle_price {A B A' E B' X L M R : Wd m} (hk : 1≤k) (hn : 377≤n)
    (inst : Inst T (tieCR T) (T.dec k) A B A' E B') (anch : Anchor11 T A' E B' X L M R) :
    ∃ (pieces : List (Wd m)) (gL gR : ℕ), M=pieces.flatten ∧
      (∀ u∈pieces, PS (ctxR T) u) ∧ gL≤1 ∧ gR≤1 ∧ pieces.length≤1+gL+gR ∧
      SeamSavings T A' B' X L M R gL gR := by
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  by_cases same : M=E
  · subst E
    have ok : PS (ctxR T) M := Or.inr (fun c hc => E_noPow T hk (by omega) ax inst.1.2.2.2.2.1 hc)
    exact ⟨[M],0,0,by simp,by simpa using ok,by decide,by decide,by simp,Or.inl ⟨rfl,rfl⟩⟩
  obtain h | ⟨P,w,S,a,v,Y,x,Q,y,d,_,_,cuts⟩ := anch.2.2.2.2.2
  · exact (same h.2.2.1).elim
  have data := cuts
  rcases cuts with ⟨D,E',U,V',F,b,el,er,dl,dr,word,hu,hf,hb,fv,_,_⟩ |
      ⟨U,F,ρ,word,hu,hf,hρ,ll,rr,_⟩
  · have ps : PS (ctxR T) V' := Or.inl ⟨b,hb,fv⟩
    exact ⟨[U,V',F],1,1,by simpa using word,by
      simpa using And.intro (side_slot T ax hu) (And.intro ps (side_slot T ax hf)),le_rfl,le_rfl,by simp,
      Or.inr ⟨P,w,S,a,v,Y,x,Q,y,d,data,fun _ => ⟨D,el,dl⟩,fun _ => ⟨E',er,dr⟩⟩⟩
  · have psU := side_slot T ax hu
    have psF := side_slot T ax (Or.inr ⟨F,hf,List.infix_refl _⟩)
    have psR : PS (ctxR T) ρ := Or.inl ⟨a,d.turn.root,S47.frac_sub (S47h.compl_fracPower d.turn.compl) hρ.isInfix⟩
    have left (ne : U≠[]) : ∃ D, P=L++D ∧ P719a.SideBitC (ctxR T) D := by
      obtain ⟨D,hd,e⟩ := ll ne
      exact ⟨D,e,Or.inr ⟨D,hd,List.infix_refl _⟩⟩
    have right (ne : ρ≠[]) : ∃ D, S=D++R ∧ P719a.SideBitC (ctxR T) D :=
      ⟨[],by simpa using (rr ne).symm,Or.inl rfl⟩
    by_cases ul : U=[]
    · by_cases tl : ρ=[]
      · exact ⟨[F],0,0,by simpa [ul,tl] using word,by simpa using psF,by decide,by decide,by simp,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨[F,ρ],0,1,by simpa [ul] using word,by simpa using And.intro psF psR,by decide,le_rfl,by simp,
          Or.inr ⟨P,w,S,a,v,Y,x,Q,y,d,data,by omega,fun _ => right tl⟩⟩
    · by_cases tl : ρ=[]
      · exact ⟨[U,F],1,0,by simpa [tl] using word,by simpa using And.intro psU psF,le_rfl,by decide,by simp,
          Or.inr ⟨P,w,S,a,v,Y,x,Q,y,d,data,fun _ => left ul,by omega⟩⟩
      · exact ⟨[U,F,ρ],1,1,by simpa using word,by simpa using And.intro psU (And.intro psF psR),
          le_rfl,le_rfl,by simp,Or.inr ⟨P,w,S,a,v,Y,x,Q,y,d,data,fun _ => left ul,fun _ => right tl⟩⟩

theorem comparison_inputs (hn : 377≤n) {A' E B' X L M R : Wd m}
    (prod : ProdInst T (T.dec k) A' E B') (anchor : Anchor11 T A' E B' X L M R) :
    ∃ A B, A∈(rankData T (tieCR T) (T.dec k)).Can ∧ B∈(rankData T (tieCR T) (T.dec k)).Can ∧
      (T.dec k A B).A'=A' ∧ (T.dec k A B).D₃=E ∧ (T.dec k A B).B'=B' ∧ L <+: A ∧ R <:+ B := by
  obtain ⟨A,B,hA,hB,rfl,rfl,rfl⟩ := prod
  have comp := Final.comp_ih2 T (T.dec k) (by decide) (by omega)
  obtain ⟨_,ea,eb,_,_⟩ := T.ih10 k le_rfl A B (comp hA) (comp hB)
  have la : (T.dec k A B).A' <+: A := ⟨_,by conv_rhs => rw [ea];simp only [List.append_assoc]⟩
  have rb : (T.dec k A B).B' <:+ B := ⟨_,eb.symm⟩
  exact ⟨A,B,hA,hB,rfl,rfl,rfl,anchor.2.2.2.1.trans la,anchor.2.2.2.2.1.trans rb⟩

theorem left_guard_cut {X L M C D F : Wd m} {s e pp qq : ℕ}
    (stretch : Align.StretchE T (tieCR T) X L M C s e pp qq D F)
    (left : pp < L.length) (pos : pp < qq) :
    ∃ P u S I, Turned T (tieCR T) X P u S ∧ (ctxR T).Side I ∧
      P.length+u.length+I.length=pp ∧ S=I++X.drop pp := by
  obtain ⟨P,u,S,I,turn,side,spell⟩ := stretch.2 left pos
  have end_le : qq≤X.length := stretch.1.2.2.2.1
  have lengths := congrArg List.length turn.1.1
  rw [spell] at lengths
  simp only [List.length_append,List.length_drop] at lengths
  exact ⟨P,u,S,I,turn,side,by omega,spell⟩

theorem right_guard_cut {X L M Y : Wd m} {pp qq : ℕ}
    (guard : CoreWide.RightS T X L M pp qq) (right : L.length+M.length < qq) (pos : pp < qq)
    (pass : Passes (ctxR T) Y) (cell : Y <:+: seg X pp qq) :
    ∃ P u S, Turned T (tieCR T) X P u S ∧ qq≤P.length ∧ SideBit T (seg X qq P.length) := by
  rcases guard with ⟨P,u,S,turn,gap,cut⟩ | empty | before
  · by_cases starts : pp < P.length
    · exact ⟨P,u,S,turn,gap starts⟩
    · rcases cut with le | ⟨_,_,c,hc,fc⟩
      · omega
      · have sub : seg X pp qq <:+: seg X P.length qq := seg_sub X (by omega) le_rfl
        exact (pass.2 c hc (S47.frac_sub fc (cell.trans sub))).elim
  · omega
  · omega

variable {C : RankCtx α}

private theorem subPS {A B : List α} (h : PS C B) (s : A <:+: B) : PS C A := by
  rcases h with ⟨c,hc,f⟩ | free
  · exact Or.inl ⟨c,hc,S47.frac_sub f s⟩
  · exact Or.inr (fun c hc sub => free c hc (sub.trans s))

def cutSlots : List (List α) → ℕ → ℕ → List (List α)
  | [],_,_ => []
  | a::as,i,j => seg a i j :: cutSlots as (i-a.length) (j-a.length)

theorem cutSlots_eq (as : List (List α)) {i j : ℕ} (le : i ≤ j) :
    (cutSlots as i j).flatten = seg as.flatten i j := by
  induction as generalizing i j with
  | nil => simp [cutSlots,seg]
  | cons a as ih =>
    simp only [cutSlots,List.flatten_cons,seg_concat _ _ le,ih (Nat.sub_le_sub_right le _)]

theorem cutSlots_good {as : List (List α)} (h : ∀ a ∈ as, PS C a) (i j : ℕ) :
    ∀ a ∈ cutSlots as i j, PS C a := by
  induction as generalizing i j with
  | nil => simp [cutSlots]
  | cons a as ih =>
    intro w hw
    rcases List.mem_cons.mp hw with eq | mem
    · exact eq ▸ subPS (h a (by simp)) (seg_infix a i j)
    · exact ih (fun a mem => h a (by simp [mem])) _ _ w mem

theorem cutSlots_len (as : List (List α)) (i j : ℕ) : (cutSlots as i j).length=as.length := by
  induction as generalizing i j with
  | nil => rfl
  | cons a as ih => simp [cutSlots,ih]

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

structure PricedRow (A' E B' V X L M R : Wd m) (q : ℕ) where
  row : GridRow (ctxR T) V L R
  s : ℕ
  e : ℕ
  pp : ℕ
  qq : ℕ
  D : Wd m
  F : Wd m
  stretch : Align.StretchE T (tieCR T) X L M (Cw T (T.dec k) A' E B') s e pp qq D F
  guard : CoreWide.RightS T X L M pp qq
  leftEdit : Sp12AO.LeftSp T (tieCR T) X L pp qq
  rightEdit : Sp12AO.RightSp T (tieCR T) X L M pp qq
  eL : ℕ
  eR : ℕ
  gL : ℕ
  gR : ℕ
  leftFlag : eL≤1
  rightFlag : eR≤1
  leftGain : gL≤1
  rightGain : gR≤1
  price : row.boundaries+2*eL+2*eR ≤ 6+gL+gR
  rawFrac : eL=0 → eR=0 → FracPower V (seg X pp qq)
  rawCells : ∀ i, Passes (ctxR T) (V.rotate i) → GapMid.pw (V.rotate i) 3 <:+: seg X pp qq
  savings : SeamSavings T A' B' X L M R gL gR
  placed :
    let C := Cw T (T.dec k) A' E B'
    let i := q-min q s
    let j := q+10*V.length-min q s
    let u := (seg C (min q s) s ++ D).length
    let A := seg L pp qq
    let w := u+A.length+(midSlice L M pp qq).length
    let B := seg R (pp-(L.length+M.length)) (qq-(L.length+M.length))
    row.leftArm=seg A (i-u) (j-u) ∧ row.rightArm=seg B (i-w) (j-w) ∧
      (u < i → eL=1) ∧ (j < w+B.length → eR=1)

private theorem parts (W : List α) {i j : ℕ} (ij : i≤j) :
    W=W.take i++seg W i j++W.drop j := by
  unfold seg
  have sub : (W.take j).take i=W.take i := by simp [List.take_take,Nat.min_eq_left ij]
  rw [←sub]
  simp only [List.take_append_drop]

private theorem clip_layout {W U A N B K L M R l r : List α} {i j p q e f : ℕ}
    (pq : p≤q) (endq : q≤L.length+M.length+R.length) (ij : i≤j)
    (al : A=seg L p q) (nm : N=midSlice L M p q)
    (br : B=seg R (p-(L.length+M.length)) (q-(L.length+M.length)))
    (frame : W=seg (U++A++N++B++K) i j)
    (left : l=seg A (i-U.length) (j-U.length))
    (right : r=seg B (i-(U.length+A.length+N.length)) (j-(U.length+A.length+N.length)))
    (lp : U.length < i → e=1) (rp : j < U.length+A.length+N.length+B.length → f=1) :
    ∃ GL HL GR HR,
    L=GL++l++HL ∧ R=HR++r++GR ∧
    (l≠[] → p≤GL.length ∧ p<L.length ∧ p<q ∧ (e=0 → GL.length=p)) ∧
    (r≠[] → L.length+M.length+R.length-q≤GR.length ∧ L.length+M.length<q ∧ p<q ∧
      (f=0 → GR.length=L.length+M.length+R.length-q)) ∧
    (l≠[] → r≠[] → HL=[] ∧ HR=[] ∧ l++M++r <:+: W) := by
  let h := L.length+M.length
  let w := U.length+A.length+N.length
  change B=seg R (p-h) (q-h) at br
  change r=seg B (i-w) (j-w) at right
  change j<w+B.length → f=1 at rp
  let GL := L.take p++A.take (i-U.length)
  let HL := A.drop (j-U.length)++L.drop q
  let HR := R.take (p-h)++B.take (i-w)
  let GR := B.drop (j-w)++R.drop (q-h)
  have sl := parts L pq
  have sr := parts R (Nat.sub_le_sub_right pq h)
  have sa := parts A (Nat.sub_le_sub_right ij U.length)
  have sb := parts B (Nat.sub_le_sub_right ij w)
  rw [←al] at sl
  rw [←br] at sr
  rw [←left] at sa
  rw [←right] at sb
  refine ⟨GL,HL,GR,HR,?_,?_,?_,?_,?_⟩
  · conv_lhs => rw [sl,sa]
    simp only [GL,HL,List.append_assoc]
  · conv_lhs => rw [sr,sb]
    simp only [GR,HR,List.append_assoc]
  · intro ne
    have pos := List.length_pos_of_ne_nil ne
    rw [left,seg,List.length_drop,List.length_take] at pos
    have len : A.length=min q L.length-p := by rw [al,seg,List.length_drop,List.length_take]
    simp only [GL,List.length_append,List.length_take]
    refine ⟨by omega,by omega,by omega,?_⟩
    intro off
    have : i≤U.length := by by_contra! bad;have := lp bad;omega
    omega
  · intro ne
    have pos := List.length_pos_of_ne_nil ne
    rw [right,seg,List.length_drop,List.length_take] at pos
    have len : B.length=min (q-h) R.length-(p-h) := by rw [br,seg,List.length_drop,List.length_take]
    change q≤h+R.length at endq
    change h+R.length-q≤GR.length ∧ h<q ∧ _
    simp only [GR,List.length_append,List.length_drop]
    refine ⟨by omega,by omega,by omega,?_⟩
    intro off
    have : w+B.length≤j := by by_contra! bad;have := rp bad;omega
    change _=h+R.length-q
    omega
  · intro ll rr
    have pl := List.length_pos_of_ne_nil ll
    have pr := List.length_pos_of_ne_nil rr
    rw [left,seg,List.length_drop,List.length_take] at pl
    rw [right,seg,List.length_drop,List.length_take] at pr
    have lena : A.length=min q L.length-p := by rw [al,seg,List.length_drop,List.length_take]
    have lenb : B.length=min (q-h) R.length-(p-h) := by rw [br,seg,List.length_drop,List.length_take]
    have wv : w=U.length+A.length+N.length := rfl
    have hv : h=L.length+M.length := rfl
    have before : i≤U.length+A.length := by omega
    have beyond : w≤j := by omega
    have eqN : N=M := by
      rw [nm,midSlice,seg,Nat.sub_eq_zero_of_le (by omega : p≤L.length),List.drop_zero,List.take_of_length_le (by omega)]
    refine ⟨by simp [HL,List.drop_eq_nil_of_le (by omega : A.length≤j-U.length),List.drop_eq_nil_of_le (by omega : L.length≤q)],
      by simp [HR,Nat.sub_eq_zero_of_le (by omega : p≤h),Nat.sub_eq_zero_of_le (by omega : i≤w)],?_⟩
    rw [frame,seg_concat _ _ ij,seg_concat _ _ ij,seg_concat _ _ ij,seg_concat _ _ ij]
    rw [wv] at right beyond
    simp only [List.length_append,←left,←right]
    have mid : seg N (i-(U.length+A.length)) (j-(U.length+A.length))=M := by
      rw [seg,Nat.sub_eq_zero_of_le before,List.drop_zero,List.take_of_length_le (by omega),eqN]
    rw [mid]
    exact ⟨seg U i j,seg K (i-(w+B.length)) (j-(w+B.length)),by simp only [w,List.append_assoc]⟩

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}

theorem arm_positions {A B A' E B' V a₀ a₁ G pre suf X L M R : Wd m} {kr mm}
    (h : Pre T (tieCR T) (T.dec k) A B A' E B' V a₀ a₁ G kr mm 10 pre suf)
    (anc : Anchor11 T A' E B' X L M R)
    (g : PricedRow T A' E B' V X L M R (q0 T (T.dec k) A' E B' pre)) :
    ∃ GL HL GR HR, L=GL++g.row.leftArm++HL ∧ R=HR++g.row.rightArm++GR ∧
    (g.row.leftArm≠[] → g.pp≤GL.length ∧ g.pp<L.length ∧ g.pp<g.qq ∧ (g.eL=0 → GL.length=g.pp)) ∧
    (g.row.rightArm≠[] → X.length-g.qq≤GR.length ∧ L.length+M.length<g.qq ∧ g.pp<g.qq ∧
      (g.eR=0 → GR.length=X.length-g.qq)) ∧
    (g.row.leftArm≠[] → g.row.rightArm≠[] → HL=[] ∧ HR=[] ∧ g.row.leftArm++M++g.row.rightArm <:+: GapMid.pw V 10) := by
  obtain ⟨la,ra,lp,rp⟩ := g.placed
  obtain ⟨se,ec,pq,qx,spell,_⟩ := g.stretch.1
  obtain ⟨win,len⟩ := pre_window T h
  have layout := window_eq win (by omega) len se ec pq spell anc.2.2.1
  have size : X.length=L.length+M.length+R.length := by rw [anc.2.2.1];simp only [List.length_append]
  rw [size] at qx ⊢
  apply clip_layout (K:=g.F ++ seg (Cw T (T.dec k) A' E B') g.e (max (q0 T (T.dec k) A' E B' pre + 10*V.length) g.e)) pq qx (Nat.sub_le_sub_right (by omega) _) rfl rfl rfl _ la ra lp rp
  simpa only [leftWing,rightWing,List.append_assoc] using layout

end BurnsideOdd.PreparedLayout
