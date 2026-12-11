import BurnsideOdd.Tau11.AssemblyGeometry
import BurnsideOdd.Sp12XLayout

namespace BurnsideOdd.LayoutAnchors
open RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C RunCls
open S47 S47h P719a Final
variable {α : Type*}

def Cuts (C : RankCtx α) (P w S a L M R : List α) : Prop :=
  (∃ D E U v F b, P = L ++ D ∧ S = E ++ R ∧ SideBitC C D ∧ SideBitC C E ∧
    M = U ++ v ++ F ∧ SideBitC C U ∧ SideBitC C F ∧ b ∈ C.Root ∧
    FracPower b v ∧ b.length = a.length ∧ C.n * a.length < w.length + v.length + 22*a.length) ∨
  (∃ U F ρ, M = U ++ F ++ ρ ∧ SideBitC C U ∧ C.Side F ∧ ρ <:+ w ∧
    (U ≠ [] → ∃ D, C.Side D ∧ P = L ++ D) ∧ (ρ ≠ [] → R = S) ∧
    C.n * a.length < w.length + 22*a.length)

private theorem split_tail {m n τ : ℕ} {a w S Rt : Wd m} (ht : TurnTail n τ a w S Rt) :
    ∃ ρ R, Rt = ρ ++ R ∧ ρ <:+ w ∧ R <:+ S ∧ (ρ ≠ [] → R = S) := by
  obtain ⟨s, hs, _, h⟩ := ht
  rcases suffix_append_cases h with h | ⟨r, hr, eq⟩
  · exact ⟨[], Rt, by simp, List.nil_suffix, h, fun ne => (ne rfl).elim⟩
  · exact ⟨r, S, eq, hr.trans hs, List.suffix_refl _, fun _ => rfl⟩

variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))

theorem turn_cuts (hn : 413 ≤ n) {Y X P w S a v : Wd m} (t : TurnG (ctxR T) Y X P w S a v)
    (hw : 11 * a.length ≤ w.length) :
    ∃ L M R, X = L ++ M ++ R ∧ L <+: P ∧ R <:+ S ∧ Cuts (ctxR T) P w S a L M R := by
  let C := ctxR T
  let T' := setData T (D0 T)
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have can : P ++ w ++ S ∈ C.Can := by rw [← t.hA]; exact t.can
  have ha := t.root
  have ap := (ax.root_primitive a ha).length_pos
  have triBit {D : Wd m} (hd : C.Side D) : SideBitC C D := Or.inr ⟨D, hd, List.infix_refl _⟩
  have third {L U F Rt : Wd m} (res : X = L ++ U ++ F ++ Rt) (lp : L <+: P)
      (hu : SideBitC C U) (hf : C.Side F) (tail : TurnTail n 11 a w S Rt)
      (loss : U ≠ [] → ∃ D, C.Side D ∧ P = L ++ D) (big : n*a.length < w.length+22*a.length) :
      ∃ L M R, X = L ++ M ++ R ∧ L <+: P ∧ R <:+ S ∧ Cuts C P w S a L M R := by
    obtain ⟨ρ, R, eq, sub, rs, save⟩ := split_tail tail
    exact ⟨L, U ++ F ++ ρ, R, by rw [res, eq]; simp [List.append_assoc], lp, rs,
      Or.inr ⟨U, F, ρ, rfl, hu, hf, sub, loss, save, big⟩⟩
  obtain ⟨b, hb, fv, bl, mass⟩ : ∃ b ∈ C.Root, FracPower b v ∧ b.length = a.length ∧
      n*a.length ≤ w.length+v.length := by
    rcases t.compl with h | h
    · exact ⟨winv C.inv a, ax.root_inv _ ha, ⟨C.n, (show v <+: GapMid.pw (winv C.inv a) C.n
        from ⟨_, h.append_winv⟩).isInfix⟩, winv_length .., h.length.ge⟩
    · obtain ⟨eq, j, hj⟩ := h
      exact ⟨a, ha, ⟨j, hj.isInfix⟩, rfl, by rw [eq, List.length_append, length_flatten_replicate, ctxR_n]; omega⟩
  have second {L D₁ D₂ D₃ v' E₁ E₂ E₃ R : Wd m}
      (h : C.Type2 P S v L D₁ D₂ D₃ v' E₁ E₂ E₃ R) :
      ∃ L M R, X = L ++ M ++ R ∧ L <+: P ∧ R <:+ S ∧ Cuts C P w S a L M R := by
    have sd : C.Side D₂ := ⟨_, _, _, h.triD, Or.inr (Or.inl rfl)⟩
    have se : C.Side E₁ := ⟨_, _, _, h.triE, Or.inl rfl⟩
    have iD : D₂ <:+: v := h.hv ▸ (List.prefix_append _ _).isInfix.trans (List.prefix_append _ _).isInfix
    have iE : E₁ <:+: v := h.hv ▸ (List.suffix_append _ _).isInfix
    have ld := CanAlt.frac_in_side ax sd hb (S47.frac_sub fv iD) (List.infix_refl _)
    have le := CanAlt.frac_in_side ax se hb (S47.frac_sub fv iE) (List.infix_refl _)
    change D₂.length < 11*b.length at ld
    change E₁.length < 11*b.length at le
    rw [bl] at ld le
    have len := congrArg List.length h.hv
    simp only [List.length_append] at len
    exact ⟨L, D₃ ++ v' ++ E₃, R, by rw [t.hB, h.hres]; simp [List.append_assoc],
      ⟨D₁, h.hL.symm⟩, ⟨E₂, h.hR.symm⟩,
      Or.inl ⟨D₁, E₂, D₃, v', E₃, b, h.hL, h.hR, triBit ⟨_,_,_,h.triD,Or.inl rfl⟩,
        triBit ⟨_,_,_,h.triE,Or.inr (Or.inl rfl)⟩, rfl,
        triBit ⟨_,_,_,h.triD,Or.inr (Or.inr rfl)⟩, triBit ⟨_,_,_,h.triE,Or.inr (Or.inr rfl)⟩,
        hb, S47.frac_sub fv ⟨D₂,E₁,h.hv.symm⟩, bl, by change n*_ < _; omega⟩⟩
  by_cases small : w.length + 22*a.length ≤ n*a.length
  · rcases t.compl with hv | hv
    · obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := ax.lemma_4_25 a ha P w S v can t.max hv hw (by
        change w.length + 2*(11*a.length) ≤ n*a.length; omega)
      exact second h
    · have eq := hv.length
      change w.length = n*a.length + v.length at eq
      omega
  have big : n*a.length < w.length+22*a.length := by omega
  obtain ⟨N, pref, compl⟩ : ∃ N, w <+: GapMid.pw a N ∧ TurnCompl n a w v := by
    rcases t.compl with ⟨z, wz, vz⟩ | hv
    · refine ⟨n, ⟨z,wz⟩, Or.inl ?_⟩
      rw [vz, ctxR_inv, TowerGlue.winv_linv, FreeGroup.invRev_invRev]; exact wz
    · obtain ⟨N, pref⟩ := hv.prefix
      exact ⟨N, pref, Or.inr hv.1⟩
  have leftBlock : ∀ P₀ c, P = P₀ ++ [c] → ¬ FracPower a ([c] ++ w) := by
    intro P₀ c eq hf
    exact List.cons_ne_nil _ _ (t.max.2 [c] [] P₀ S eq (by simp) ⟨a,ha,by simpa using hf⟩).1
  have rightBlock : ∀ S₀ c, S = [c] ++ S₀ → ¬ FracPower a (w ++ [c]) := by
    intro S₀ c eq hf
    exact List.cons_ne_nil _ _ (t.max.2 [] [c] P S₀ (by simp) eq ⟨a,ha,by simpa using hf⟩).2
  have h3 := RankR.ih3 T (by omega)
  rcases FinWide.lemma_4_25_i_genZ T' (sub_cast k) h3 (T'.toTower.sideFree_zero k h3) (by omega)
      ha can leftBlock rightBlock pref hw compl with
      ⟨_,_,_,_,_,_,_,_,_,h⟩ | ⟨L,D,U,F,Rt,h⟩ | ⟨L,F,Rt,h,_⟩
  · exact second ⟨h.hL,h.hR,h.hv,h.hres,h.hne,h.triD,h.triE⟩
  · obtain ⟨D₂,D₃,t₀,tr,eq⟩ := h.triD
    obtain ⟨E₁,E₂,te⟩ := h.triE
    exact third (t.hB.trans h.hres) ⟨D,h.hL.symm⟩
      (Or.inr ⟨D₃,⟨_,_,_,tr,Or.inr (Or.inr rfl)⟩, (show U <+: D₃ from ⟨t₀,eq.symm⟩).isInfix⟩)
      ⟨_,_,_,te,Or.inr (Or.inr rfl)⟩ h.tail (fun _ => ⟨D,⟨_,_,_,tr,Or.inl rfl⟩,h.hL⟩) big
  · obtain ⟨E₁,E₂,te⟩ := h.triE
    exact third (U := []) (by simpa using t.hB.trans h.hres) h.hL (Or.inl rfl)
      ⟨_,_,_,te,Or.inr (Or.inr rfl)⟩ h.tail (fun ne => (ne rfl).elim) big

structure SeamInput (A' B' X P w S a v Y x Q y : Wd m) : Prop where
  turn : TurnG (ctxR T) Y X P w S a v
  left : P ++ x <+: A'
  right : y ++ S <:+ B'
  split : w = x ++ Q ++ y
  short : S47.Short (ctxR T) 44 Q
  left_le : (x.length : ℚ) ≤ ((n : ℚ)/2+34)*a.length
  right_le : (y.length : ℚ) ≤ ((n : ℚ)/2+34)*a.length
  long : 11*a.length ≤ w.length

theorem prepared_input (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 413 ≤ n)
    {A B A' E B' : Wd m} (inst : Inst T (tieCR T) (T.dec k) A B A' E B')
    (prod : ProdInst T (T.dec k) A' E B') (bad : Prep T A' E B') :
    ∃ X P w S a v Y x Q y, X ∈ S47.SCan (ctxR T) ((n:ℚ)-126) ∧
      Cw T (T.dec k) A' E B' = canRw T (tieCR T) X ∧ SeamInput T A' B' X P w S a v Y x Q y := by
  obtain ⟨A₀,B₀,hA,hB,rfl,rfl,rfl⟩ := prod
  obtain ⟨c,hc,xa,xb,hxa,hxb,hf,hlt,_,_⟩ :=
    N37.S.GapMid.seamThrough_d T (tieCR T) (T.dec k)
      (N37.hyp_tieCRB T (by decide) (by omega) odd spec) (by decide) (by omega) 126
      (by omega) inst.1 bad
  obtain ⟨X,_,_,_,P,x,t,w,S,y,u,a,v,Y,Q,scan,_,_,_,can,ae,be,_,_,_,_,tg,ha,_,_,_,_,sum,lx,ly,_,
    eq,short,_⟩ := FinWide.seam_shapeZ T (by decide) 126 (by decide) (by omega) (by omega) odd spec
      hA hB ⟨c,hc,xa,xb,hxa,hxb,hf,hlt⟩
  have i2 := Final.comp_ih2 T (T.dec k) (by decide) (by omega)
  obtain ⟨_,_,_,_,ec⟩ := T.ih10 k le_rfl A₀ B₀ (i2 hA) (i2 hB)
  refine ⟨X,P,w,S,a,v,Y,x,Q,y,scan,?_,tg,⟨t,ae.symm⟩,⟨u,by rw [be,List.append_assoc]⟩,
    eq,short,by convert lx using 1 <;> push_cast <;> ring,by convert ly using 1 <;> push_cast <;> ring,?_⟩
  · rw [← can]
    change (rankData T (tieCR T) (T.dec k)).can _ = (DF T).can _
    rw [Final.comp_can_ext T (T.dec k) (A₀ ++ B₀), ec]
  · have hnq : (413:ℚ) ≤ n := by exact_mod_cast hn
    have low : (11:ℚ)*a.length ≤ ((n:ℚ)-126-4*11)*a.length :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have hl : (11:ℚ)*a.length ≤ (x.length:ℚ)+y.length := low.trans sum.le
    have hl' : 11*a.length ≤ x.length+y.length := by exact_mod_cast hl
    rw [eq]; simp only [List.length_append]; omega

def Anchor11 (A' E B' X L M R : Wd m) : Prop :=
  X ∈ S47.SCan (ctxR T) ((n:ℚ)-126) ∧ Cw T (T.dec k) A' E B' = canRw T (tieCR T) X ∧
  X = L ++ M ++ R ∧ L <+: A' ∧ R <:+ B' ∧
  ((¬ Prep T A' E B' ∧ L=A' ∧ M=E ∧ R=B') ∨
   ∃ P w S a v Y x Q y, SeamInput T A' B' X P w S a v Y x Q y ∧
    L <+: P ∧ R <:+ S ∧ Cuts (ctxR T) P w S a L M R)

theorem product_anchor (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 413 ≤ n)
    {A B A' E B' : Wd m} (inst : Inst T (tieCR T) (T.dec k) A B A' E B')
    (prod : ProdInst T (T.dec k) A' E B') : ∃ X L M R, Anchor11 T A' E B' X L M R := by
  by_cases bad : Prep T A' E B'
  · obtain ⟨X,P,w,S,a,v,Y,x,Q,y,scan,can,d⟩ := prepared_input T spec odd hn inst prod bad
    obtain ⟨L,M,R,eq,lp,rs,cuts⟩ := turn_cuts T hn d.turn d.long
    exact ⟨X,L,M,R,scan,can,eq,lp.trans ((List.prefix_append _ _).trans d.left),
      rs.trans ((List.suffix_append _ _).trans d.right),
      Or.inr ⟨P,w,S,a,v,Y,x,Q,y,d,lp,rs,cuts⟩⟩
  · have scan : A' ++ E ++ B' ∈ S47.SCan (ctxR T) ((n:ℚ)-126) := not_not.mp bad
    have can := R557.Floor.N37.W.N37.S.P719a.canEqAt_ext T (T.dec k) (by decide) (by omega)
      odd spec _ (S47.scan_mono (by change (n:ℚ)-126 ≤ n-(9*(11:ℚ)+5); linarith) scan)
    exact ⟨_,A',E,B',scan,can,rfl,List.prefix_refl _,List.suffix_refl _,Or.inl ⟨bad,rfl,rfl,rfl⟩⟩

theorem seam_lengths {A' B' X P w S a v Y x Q y L M R : Wd m}
    (d : SeamInput T A' B' X P w S a v Y x Q y) (cuts : Cuts (ctxR T) P w S a L M R)
    (short : S47.Short (ctxR T) 35 M) (hn : 413 ≤ n) :
    n*a.length < w.length + 57*a.length ∧
    143*a.length < 2*x.length ∧ 143*a.length < 2*y.length := by
  have ha := d.turn.root
  have ap := ((hyps T (by omega) (by decide) (by omega)).1.root_primitive a ha).length_pos
  have hw : n*a.length < w.length + 57*a.length := by
    rcases cuts with ⟨_,_,U,v',F,b,_,_,_,_,eq,_,_,hb,hf,bl,big⟩ |
      ⟨_,_,_,_,_,_,_,_,_,big⟩
    · have sub : v' <:+: M := ⟨U,F,eq.symm⟩
      have lt := short b hb v' sub hf
      rw [bl] at lt
      change n*a.length < _ at big
      omega
    · change n*a.length < _ at big
      omega
  have fq : FracPower a Q := S47.frac_sub (S47h.compl_fracPower d.turn.compl) ⟨x,y,d.split.symm⟩
  have qlt := d.short a ha Q (List.infix_refl _) fq
  refine ⟨hw,?_⟩
  rw [d.split] at hw
  simp only [List.length_append] at hw
  have bound := Nat.mul_le_mul_right a.length hn
  have lx := d.left_le
  have ly := d.right_le
  have hwq : (n:ℚ)*a.length < x.length + Q.length + y.length + 57*a.length := by exact_mod_cast hw
  have qlt' : (Q.length:ℚ) < 44*a.length := by exact_mod_cast qlt
  have floor' : (413:ℚ)*a.length ≤ n*a.length := by exact_mod_cast bound
  constructor
  · exact_mod_cast (show (143:ℚ)*a.length < 2*x.length by nlinarith)
  · exact_mod_cast (show (143:ℚ)*a.length < 2*y.length by nlinarith)

theorem pre_window {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))
    {A B A' E B' V a₀ a₁ G L R : Wd m} {kr mm}
    (h : Pre T (tieCR T) (T.dec k) A B A' E B' V a₀ a₁ G kr mm 11 L R) :
    let C := Cw T (T.dec k) A' E B'
    let q := q0 T (T.dec k) A' E B' L
    seg C q (q+11*V.length)=GapMid.pw V 11 ∧ q+11*V.length ≤ C.length := by
  let C := Cw T (T.dec k) A' E B'
  have eq := P719.decomp C A' B'
  have mid : P719.dM C A' B' = L ++ GapMid.pw V 11 ++ R := h.2.2.2.1
  rw [mid] at eq
  have word : C = (P719.lcp C A' ++ L) ++ GapMid.pw V 11 ++ (R ++ P719.dQ C A' B') := by
    conv_lhs => rw [eq]
    simp only [List.append_assoc]
  have segw := GapMid.seg_eq word
  have size := congrArg List.length word
  change seg C ((P719.lcp C A').length+L.length) _ = _ ∧ _ ≤ C.length
  simp only [List.length_append,length_pw] at segw size
  exact ⟨segw, by change (P719.lcp C A').length+L.length+11*V.length ≤ C.length; omega⟩

theorem stream_short {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞)) (hn : 413 ≤ n)
    {A B A' E B' V a₀ a₁ G pre suf : Wd m} {kr mm}
    (h : Pre T (tieCR T) (T.dec k) A B A' E B' V a₀ a₁ G kr mm 11 pre suf) :
    ∀ W, FracPower V W → S47.Short (ctxR T) 58 W := by
  let C := Cw T (T.dec k) A' E B'
  let q := q0 T (T.dec k) A' E B' pre
  let a := a₀++a₁
  have nr := h.2.1
  have mark := h.2.2.1
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have vr : V ∉ (ctxR T).Root := fun r => nr.2.2.2 ((mem_root T).1 r)
  have vp := nr.1.length_pos
  have pref : GapMid.pw a 11 <:+: V.rotate kr := by
    rw [mark.2.2.2.1]
    exact (GapMid.pw_infix_of_le a mark.2.2.1 a₀).trans (List.prefix_append _ _).isInfix
  have size := pref.length_le
  rw [length_pw,List.length_rotate] at size
  obtain ⟨word,len⟩ := pre_window T h
  change seg C q (q+11*V.length)=GapMid.pw V 11 at word
  change q+11*V.length ≤ C.length at len
  intro W f c hc z sub fc
  have fz := S47.frac_sub f sub
  have small := frac_window_lt_two ax nr.1 vr mark.1 pref hc fz fc
  obtain ⟨r,letters⟩ := fz.letters
  have pos := Nat.mod_lt r vp
  have middle : z <:+: GapMid.pw V 3 := by
    apply infix_of_getElem (o:=r%V.length) (by rw [length_pw];omega)
    intro j hj
    rw [letters j hj,S71.getElem?_pow (by omega : r%V.length+j < 3*V.length)]
    apply pw_congr
    simp [Nat.add_mod]
  obtain ⟨L,R,eq⟩ := middle
  have full := GapMid.split3 C (i:=q) (j:=q+11*V.length) (by omega) len
  rw [word] at full
  let U := C.take q ++ GapMid.pw V 4 ++ L
  let F := R ++ GapMid.pw V 4 ++ C.drop (q+11*V.length)
  have cz : C=U++z++F := by
    conv_lhs => rw [full]
    rw [show GapMid.pw V 11=GapMid.pw V 4 ++ GapMid.pw V 3 ++ GapMid.pw V 4 by
      rw [← GapMid.pw_add,← GapMid.pw_add]]
    rw [← eq]
    simp only [U,F,List.append_assoc]
  have left : U.length=q+4*V.length+L.length := by
    simp only [U,List.length_append,length_pw,List.length_take,Nat.min_eq_left (by omega : q≤C.length)]
  have lr := congrArg List.length eq
  simp only [List.length_append,length_pw] at lr
  have ee : U.length+z.length ≤ C.length := by rw [cz];simp
  by_contra! big
  have hit := GapMid.flank T ax nr.1 vr mark.1 pref (N:=11) (by decide) size word len h.2.2.2.2
    hc (s:=U.length) (e:=U.length+z.length) (by omega) ee
    (by rwa [GapMid.seg_eq cz]) (by omega) (by omega) (by omega)
  dsimp only [a] at size
  rcases hit with ⟨lt,_⟩ | ⟨lt,_⟩ <;> omega

end BurnsideOdd.LayoutAnchors
