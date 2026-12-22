import BurnsideOdd.Tau10.LongPrepared_barriers

namespace BurnsideOdd.LongPrepared

open RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C RunCls

open Sp12X (seg_concat midSlice window_eq leftWing rightWing)

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

inductive Kind | flank | side | arm | seam

def Flank (W : Wd m) := W=[] ∨ ∃ c∈(ctxR T).Root, FracPower c W

def Side (W : Wd m) := ∀ c∈(ctxR T).Root, ¬GapMid.pw c 10 <:+: W

def Fits : Kind → Wd m → Prop
  | .flank, W => Flank T W
  | .side, W => Side T W
  | .arm, W => ∀ Y, Protected T Y → ¬Y <:+: W
  | .seam, W => Flank T W ∨ Side T W

theorem fits_sub {K : Kind} {W U : Wd m} (h : Fits T K W) (sub : U <:+: W) : Fits T K U := by
  have flank : Flank T W → Flank T U := by
    rintro (rfl | ⟨c,hc,f⟩)
    · exact Or.inl (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero sub.length_le))
    · exact Or.inr ⟨c,hc,S47.frac_sub f sub⟩
  have side : Side T W → Side T U := fun z c hc p => z c hc (p.trans sub)
  cases K with
  | flank => exact flank h
  | side => exact side h
  | arm => exact fun Y b p => h Y b (p.trans sub)
  | seam => exact Or.imp flank side h

inductive Row : List Kind → Wd m → Prop
  | nil : Row [] []
  | cons {K Ks U W} : Fits T K U → Row Ks W → Row (K::Ks) (U++W)

theorem Row.clip {Ks W} (h : Row T Ks W) {i j : ℕ} (ij : i≤j) : Row T Ks (seg W i j) := by
  induction h generalizing i j with
  | nil => simpa [seg] using Row.nil (T:=T)
  | @cons K Ks U W f _ ih =>
    rw [seg_concat _ _ ij]
    exact .cons (fits_sub T f (seg_infix ..)) (ih (Nat.sub_le_sub_right ij _))

theorem Row.join {Ks Js W U} (h : Row T Ks W) (g : Row T Js U) : Row T (Ks++Js) (W++U) := by
  induction h with
  | nil => simpa using g
  | cons f _ ih => simpa only [List.cons_append,List.append_assoc] using Row.cons f ih

def layout := [Kind.flank,.side,.arm,.seam,.seam,.seam,.arm,.side,.flank]

private theorem side_bit (ax : (ctxR T).Axioms) {W : Wd m} (bit : P719a.SideBitC (ctxR T) W) :
    Side T W := by
  intro c hc
  rcases bit with rfl | ⟨d,hd,sub⟩
  · exact pw_nil_free (List.ne_nil_of_length_pos (ax.root_primitive c hc).length_pos) (by decide)
  · exact side_noPow T ax hd sub hc

private theorem middle_row {A B a E b X L M R : Wd m} (hk : 1≤k) (hn : 377≤n)
    (inst : Inst T (tieCR T) (T.dec k) A B a E b)
    (anc : AnchorD T 115 a E b X L M R) : Row T [.seam,.seam,.seam] M := by
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have row {U V F : Wd m} (u : Fits T .seam U) (v : Fits T .seam V) (f : Fits T .seam F) :
      Row T [.seam,.seam,.seam] (U++V++F) := by
    simpa only [List.append_nil,List.append_assoc] using Row.cons u (.cons v (.cons f .nil))
  rcases anc.2.2.2 with ⟨_,_,rfl,_⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,s,t,ρ,f,c,word,empty,hs,ht,hf,hc,frac⟩
  · have free : Side T M := fun c hc => E_noPow T hk (by omega) ax inst.1.2.2.2.2.1 hc
    simpa using row (U:=M) (V:=[]) (F:=[]) (Or.inr free) (Or.inl (Or.inl rfl)) (Or.inl (Or.inl rfl))
  · rcases empty with rfl | rfl
    · simpa [word] using row (U:=s) (V:=ρ) (F:=f) (Or.inr (side_bit T ax hs))
        (Or.inl (Or.inr ⟨c,hc,frac⟩)) (Or.inr (side_bit T ax hf))
    · simpa [word] using row (U:=s) (V:=t) (F:=ρ) (Or.inr (side_bit T ax hs))
        (Or.inr (side_bit T ax ht)) (Or.inl (Or.inr ⟨c,hc,frac⟩))

theorem common_suffix_pair {X B Y R P u S : Wd m} {cut : ℕ}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377≤n)
    (block : Protected T Y)
    (scan : X∈S47.SCan (ctxR T) ((n:ℚ)-115))
    (can : B∈(rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) X P u S) (rx : R <:+ X) (rb : R <:+ B)
    (afterGuard : S.length≤cut) (bound : cut≤R.length) :
    ¬Y <:+: R.take (R.length-cut) := by
  let inv := (ctxR T).inv
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have sc := GapMid.scan_winv_ctxR T (by omega) (by decide) (by omega) scan
  have H := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-115+74≤n;linarith) scan
  have tr : Turned T (tieCR T) (winv inv X) (winv inv S) (winv inv u) (winv inv P) :=
    ⟨longOcc_winv ax turn.1,by rw [winv_length];exact (GapMid.turned_winv T (by decide) (by omega) H turn.1).mp turn.2⟩
  have ci : winv inv B∈(rankData T (tieCR T) (T.dec k)).Can := by
    obtain ⟨W,rfl⟩ := can
    rw [show inv=(ctxR T).inv from rfl,ctxR_winv]
    exact ⟨FreeGroup.invRev W,R557.Floor.N37.W.N37.S.Final.comp_ih7 T (T.dec k) (by decide) (by omega) odd spec W⟩
  have rp {W : Wd m} (suf : R <:+ W) : winv inv R <+: winv inv W := by
    obtain ⟨K,rfl⟩ := suf
    rw [winv_append]
    exact List.prefix_append _ _
  have cap := common_prefix_pair T (cut:=cut) spec odd hn (block_inv T ax block)
    sc ci tr (rp rx) (rp rb) (by simpa only [winv_length] using afterGuard) (by simpa only [winv_length] using bound)
  intro hit
  have rev := S47.winv_infix inv hit
  apply cap
  rw [S71c.winv_drop]
  simpa only [GapMid.pw,winv_pow] using rev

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

theorem arm_bounds {a E b X L M R C D F : Wd m} {s e pp qq : ℕ}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377≤n)
    (prod : ProdInst T (T.dec k) a E b) (anc : AnchorD T 115 a E b X L M R)
    (scan : X∈S47.SCan (ctxR T) ((n:ℚ)-115))
    (st : Align.StretchE T (tieCR T) X L M C s e pp qq D F) (guard : CoreWide.RightS T X L M pp qq) :
    Fits T .arm (seg L pp qq) ∧ Fits T .arm (seg R (pp-(L.length+M.length)) (qq-(L.length+M.length))) := by
  obtain ⟨A,B,hA,hB,rfl,rfl,rfl⟩ := prod
  have comp := Final.comp_ih2 T (T.dec k) (by decide) (by omega)
  obtain ⟨_,ea,eb,_,_⟩ := T.ih10 k le_rfl A B (comp hA) (comp hB)
  have la : (T.dec k A B).A' <+: A := ⟨_,by conv_rhs => rw [ea];simp only [List.append_assoc]⟩
  have rb : (T.dec k A B).B' <:+ B := ⟨_,eb.symm⟩
  have old := anc.1
  have pq := st.1.2.2.1
  have qx := st.1.2.2.2.1
  let h := L.length+M.length
  have lenX : X.length=h+R.length := by rw [old];simp only [h,List.length_append]
  have pos {Y} (blk : Protected T Y) : 0<Y.length := by
    obtain ⟨_,_,_,_,_,_,_,rfl,_⟩ := blk
    simp
  constructor
  · intro Y blk hit
    have sz := hit.length_le
    have yp := pos blk
    simp only [seg,List.length_drop,List.length_take] at sz
    obtain ⟨P,u,S,I,tr,_,p,_⟩ := left_guard_cut T st (by omega) (by omega)
    have lx : L <+: X := ⟨M++R,by rw [old,List.append_assoc]⟩
    apply common_prefix_pair T (cut:=pp) spec odd hn blk scan hA tr lx (anc.2.1.trans la) (by omega) (by omega)
    apply hit.trans
    unfold seg
    rw [List.drop_take]
    exact (List.take_prefix ..).isInfix
  · intro Y blk hit
    have len := hit.length_le
    have yp := pos blk
    change Y <:+: seg R (pp-h) (qq-h) at hit
    change Y.length ≤ (seg R (pp-h) (qq-h)).length at len
    simp only [seg,List.length_drop,List.length_take] at len
    have rr : h<qq := by omega
    have ps : pp<qq := by omega
    have inside : seg R (pp-h) (qq-h) <:+: seg X pp qq := by
      rw [old,seg_concat (L++M) R pq,List.length_append]
      exact List.infix_append_right
    obtain ⟨P,u,S,turn,after⟩ : ∃ P u S, Turned T (tieCR T) X P u S ∧ qq ≤ P.length := by
      rcases guard with ⟨P,u,S,turn,gap,cut⟩ | empty | before
      · by_cases starts : pp < P.length
        · exact ⟨P,u,S,turn,(gap starts).1⟩
        · rcases cut with le | ⟨_,_,c,hc,fc⟩
          · omega
          · have sub := seg_sub X (i:=P.length) (i':=pp) (by omega : P.length≤pp) (le_refl qq)
            exact ((Protected.unreadable T blk) c hc (S47.frac_sub fc ((hit.trans inside).trans sub))).elim
      · omega
      · change qq≤h at before;omega
    have rx : R <:+ X := ⟨L++M,old.symm⟩
    have lens := congrArg List.length turn.1.1
    simp only [List.length_append] at lens
    have cap := common_suffix_pair T (cut:=X.length-qq) spec odd hn blk scan hB turn rx (anc.2.2.1.trans rb)
      (by omega) (by omega)
    apply cap
    rw [show R.length-(X.length-qq)=qq-h by omega]
    exact hit.trans (List.drop_suffix ..).isInfix

theorem physical_row {s : Final5.Stage3 m n 10 (k+2)} (hn : 377≤n) (odd : n%2=1)
    (w : WindowBranches.Window s) (g : WindowBranches.ProductCuts w) :
    Row s.val layout (GapMid.pw w.V 10) := by
  let T := s.val
  let C := Cw T (T.dec (k+2)) w.left w.side w.right
  let q := w.q
  let t := q+10*w.V.length
  obtain ⟨win,len⟩ := WindowStream.pre_window s.val w.pre
  obtain ⟨fw,st,guard,_,_,rf,lf,_⟩ := g.win.1.2.2.2.1
  obtain ⟨_,_,_,_,scan,anc,_⟩ := fw
  obtain ⟨se,ec,pq,_,spell,hd,hf,_⟩ := st.1
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  let f₀ := seg C (min q g.s₀) g.s₀
  let f₁ := seg C g.s₃ (max t g.s₃)
  have ps₀ : Fits T .flank f₀ := by
    by_cases l : q<g.s₀
    · exact Or.inr (by simpa only [f₀,min_eq_left l.le] using lf l)
    · exact Or.inl (by simp [f₀,min_eq_right (by omega : g.s₀≤q),seg_empty C le_rfl])
  have ps₁ : Fits T .flank f₁ := by
    by_cases l : g.s₃≤t
    · exact Or.inr (by simpa only [f₁,max_eq_left l] using rf l)
    · exact Or.inl (by simp [f₁,max_eq_right (by omega : t≤g.s₃),seg_empty C le_rfl])
  have arms := arm_bounds T s.property.1 odd hn g.win.1.2.1 anc scan st guard
  have med := (middle_row T (by omega) hn w.pre.1 anc).clip T
      (Nat.sub_le_sub_right pq g.left.length)
  have back : Row T [.arm,.side,.flank] (rightWing C g.sR g.left g.middle g.right t g.s₃ g.pp g.qq) := by
    simpa only [rightWing,f₁,List.append_nil,List.append_assoc] using
      (Row.cons arms.2 (.cons (show Fits T .side g.sR from side_bit T ax hf) (.cons ps₁ .nil)))
  have front : Row T [.flank,.side,.arm] (leftWing C g.sL g.left q g.s₀ g.pp g.qq) := by
    simpa only [leftWing,f₀,List.append_nil,List.append_assoc] using
      (Row.cons ps₀ (.cons (show Fits T .side g.sL from side_bit T ax hd) (.cons arms.1 .nil)))
  have eq := window_eq win (by change q≤t;dsimp [t];omega) len se ec pq spell anc.1
  rw [eq]
  exact ((front.join T med).join T back).clip T (Nat.sub_le_sub_right (by dsimp [t];omega : q≤t) _)

end BurnsideOdd.LongPrepared
