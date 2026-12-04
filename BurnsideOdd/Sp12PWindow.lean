import BurnsideOdd.Sp12UFinal
import BurnsideOdd.Sp12EH

namespace BurnsideOdd.Sp12P
open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Loc4 Sp12X Sp12E Sp12U
structure Window (m n rank : ℕ) where
  stage : Final5.Stage3 m n 12 (rank+1+1)
  (A B left middle right V a₀ a₁ gap L R X l₀ mid r₀ S₀ S₁ : Wd m)
  (kr mm s₀ s₃ pp qq : ℕ)
  valid : ProdWin stage.val A B left middle right V a₀ a₁ gap L R kr mm X l₀ mid r₀ s₀ s₃ pp qq S₀ S₁
  tight : Tight stage.val V

namespace Window
variable {m n r : ℕ} (d : Window m n r)
abbrev T := d.stage.val
noncomputable abbrev dec := d.T.dec (r+1+1)
noncomputable abbrev q := q0 d.T d.dec d.left d.middle d.right d.L
noncomputable abbrev C := Cw d.T d.dec d.left d.middle d.right
abbrev Y := d.V.rotate d.kr
abbrev w := w0 d.a₀ d.a₁ d.mm
abbrev c := d.s₀+d.S₀.length
abbrev b := d.c+(d.qq-d.pp)
abbrev k₁ := WinLow.cut1 d.l₀ d.pp d.qq
abbrev k₂ := WinLow.cut2 d.l₀ d.mid d.pp d.qq
noncomputable abbrev count (l h : ℕ) := coresIn d.T d.dec d.left d.middle d.right d.V d.a₀ d.a₁ d.L d.kr d.mm l h
noncomputable abbrev nl := d.count d.c (d.s₀+(d.S₀.length+(d.k₁-d.pp)))
noncomputable abbrev nr := d.count (d.c+(d.k₂-d.pp)) d.b
abbrev fw := d.valid.2.2.2.1.1
abbrev stretch := d.valid.2.2.2.1.2.1
theorem align {x len : ℕ} (lo : d.c ≤ x) (hi : x+len ≤ d.b) :
    seg d.C x (x+len) = seg d.X (d.pp+(x-d.c)) (d.pp+(x-d.c)+len) := by
  obtain ⟨hs,he,pq,qe,sp,_⟩ := d.stretch.1
  change d.s₃ ≤ d.C.length at he
  have parts : seg d.C d.s₀ d.s₃=d.S₀++(seg d.X d.pp d.qq++d.S₁) := by
    simpa only [List.append_assoc] using sp
  obtain ⟨_,rest⟩ := GapMid.seg_split _ d.S₀ _ hs he parts
  have sl := GapMid.length_seg d.X pq qe
  have lenS := GapMid.length_seg _ hs he
  rw [parts,List.length_append,List.length_append,sl] at lenS
  obtain ⟨old,_⟩ := GapMid.seg_split _ (seg d.X d.pp d.qq) _ (by omega) he rest
  rw [sl] at old
  apply L718.seg_aligned (g:=d.pp) (by change d.s₀+d.S₀.length+(d.qq-d.pp) ≤ _;omega : d.b ≤ d.C.length)
    (Nat.le_add_right ..) _ _ lo hi
  all_goals rw [Nat.add_sub_cancel_left,Nat.add_sub_of_le pq]
  · exact qe
  · exact old

theorem patData (hn : 449 ≤ n) : PatD (ctxR d.T) d.Y d.w d.gap (d.a₀++d.a₁) :=
  patD_rotV d.T (hyps d.T (by omega) (by decide) (by omega)).1 d.fw.2.1 d.fw.2.2.1

theorem span (hn : 449 ≤ n) {K l h : ℕ} (many : K < d.count l h) :
    ∃ j x, j+K ≤ 10 ∧ x=d.q+d.kr%d.V.length+j*d.V.length ∧ l ≤ x ∧
      x+(Pat d.Y d.w K).length ≤ h ∧ seg d.C x (x+(Pat d.Y d.w K).length) = Pat d.Y d.w K := by
  let z := fun j => d.q+d.kr%d.V.length+j*d.V.length
  have step (j : ℕ) : z (j+1)=z j+d.V.length := by simp [z,Nat.add_mul,Nat.add_assoc]
  have D := d.patData hn
  have yl : d.Y.length=d.V.length := List.length_rotate ..
  have vp := d.fw.2.1.1.length_pos
  have off := Nat.mod_lt d.kr vp
  have wp : 0<d.w.length := by
    have := ((hyps d.T (by omega) (by decide) (by omega)).1.root_primitive _ D.root).length_pos
    have ht := D.t_le
    rw [ctxR_τ] at ht
    omega
  have mono (i j : ℕ) (le : i≤j) := z_mono step le
  have hpos (j : ℕ) (hj : j≤10) : d.q ≤ z j ∧ z j+d.w.length ≤ d.q+12*d.V.length := by
    have := Nat.mul_le_mul_right d.V.length hj
    have := D.w_le
    dsimp [z]; omega
  have ex : ∃ j, j+K ≤ 10 ∧ clamp d.q (d.q+12*d.V.length) l ≤ z j ∧
      z (j+K)+d.w.length ≤ clamp d.q (d.q+12*d.V.length) h := by
    by_contra! miss
    exact (Nat.not_le_of_lt many) (inside_card_le step (fun j hj a b => (miss j hj a).not_ge b))
  obtain ⟨j,hj,lo,hi⟩ := ex
  have ⟨low,endp⟩ := unclamp (hpos j (by omega)).1 (hpos j (by omega)).2 wp lo
    (by have := mono j (j+K) (by omega);omega : z j+d.w.length ≤ clamp d.q (d.q+12*d.V.length) h)
  have hh := (unclamp (hpos _ hj).1 (hpos _ hj).2 wp
    (le_trans lo (mono j (j+K) (by omega))) hi).2
  obtain ⟨U,W,frame,offset⟩ := CoreWide.block_of_midWide d.T d.dec (N:=11) d.kr vp d.fw.2.2.2.1
  obtain ⟨S,word,len⟩ := CoreWide.core_word frame D.eq (by omega : j+K+1 ≤ 11)
  have spell := GapMid.seg_eq word
  change U.length=d.q+d.kr%d.V.length at offset
  rw [len,yl,offset] at spell
  refine ⟨j,z j,hj,rfl,low,?_,spell⟩
  rw [length_pat,yl]
  dsimp [z] at hh ⊢
  rw [Nat.add_mul] at hh
  omega

theorem left_span (hn : 449 ≤ n) {K : ℕ} (many : K<d.nl) :
    ∃ p, d.pp ≤ p ∧ p+(Pat d.Y d.w K).length ≤ min d.qq d.l₀.length ∧
      seg d.X p (p+(Pat d.Y d.w K).length)=Pat d.Y d.w K := by
  obtain ⟨j,x,hj,hx,lo,hi,sp⟩ := d.span hn many
  have pq := d.stretch.1.2.2.1
  have wp := (d.patData hn).ypos
  have wl := (d.patData hn).t_le
  have ap := ((hyps d.T (by omega) (by decide) (by omega)).1.root_primitive _ (d.patData hn).root).length_pos
  rw [ctxR_τ] at wl
  have len := length_pat d.Y d.w K
  change x+(Pat d.Y d.w K).length ≤ d.s₀+(d.S₀.length+(max d.pp (min d.l₀.length d.qq)-d.pp)) at hi
  change d.s₀+d.S₀.length ≤ x at lo
  let p := d.pp+(x-d.c)
  have ord : d.pp≤p ∧ p+(Pat d.Y d.w K).length ≤ min d.qq d.l₀.length := by dsimp [p,c];omega
  exact ⟨p,ord.1,ord.2,(d.align lo (by dsimp [b,c];omega)).symm.trans sp⟩

theorem right_span (hn : 449 ≤ n) {K : ℕ} (many : K<d.nr) :
    ∃ p, max d.pp (d.l₀.length+d.mid.length) ≤ p ∧ p+(Pat d.Y d.w K).length ≤ d.qq ∧
      seg d.X p (p+(Pat d.Y d.w K).length)=Pat d.Y d.w K := by
  obtain ⟨j,x,hj,hx,lo,hi,sp⟩ := d.span hn many
  have pq := d.stretch.1.2.2.1
  have wl := (d.patData hn).t_le
  have ap := ((hyps d.T (by omega) (by decide) (by omega)).1.root_primitive _ (d.patData hn).root).length_pos
  rw [ctxR_τ] at wl
  have len := length_pat d.Y d.w K
  change d.c+(max (max d.pp (min d.l₀.length d.qq)) (min (d.l₀.length+d.mid.length) d.qq)-d.pp) ≤ x at lo
  change x+(Pat d.Y d.w K).length ≤ d.c+(d.qq-d.pp) at hi
  let p := d.pp+(x-d.c)
  have ord : max d.pp (d.l₀.length+d.mid.length) ≤ p ∧ p+(Pat d.Y d.w K).length ≤ d.qq := by dsimp [p];omega
  exact ⟨p,ord.1,ord.2,(d.align (by omega) hi).symm.trans sp⟩

noncomputable abbrev inv := winv (ctxR d.T).inv

theorem left_guard {K p : ℕ} (hn : 449 ≤ n) (one : 1 ≤ K) (lo : d.pp≤p)
    (hi : p+(Pat d.Y d.w K).length ≤ min d.qq d.l₀.length) :
    ∃ P u S, Turned d.T (tieCR d.T) d.X P u S ∧ P.length+u.length ≤ d.pp ∧
      S47.Short (ctxR d.T) 12 (seg d.X (P.length+u.length) d.pp) := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have len := length_pat d.Y d.w K
  have pos := Nat.mul_pos (by omega : 0<K) (d.patData hn).ypos
  obtain ⟨P,u,S,D,tr,side,eq⟩ := d.stretch.2 (by omega) (by omega)
  have h := congrArg List.length tr.1.1
  rw [eq] at h
  simp only [List.length_append,List.length_drop] at h
  have qe := d.stretch.1.2.2.2.1
  have pq := d.stretch.1.2.2.1
  have stop : P.length+u.length+D.length=d.pp := by omega
  have old : seg d.X (P.length+u.length) d.pp=D := by
    apply S71d.seg_eq (P:=P++u) (Q:=d.X.drop d.pp)
    · simpa only [List.append_assoc,eq] using tr.1.1
    · exact List.length_append.symm
    · simpa only [List.length_append] using stop.symm
  exact ⟨P,u,S,tr,by omega,old ▸ FinWide.sideBit_short ax (by change 1≤12;decide) le_rfl (Or.inr ⟨D,side,List.infix_refl _⟩)⟩

theorem right_guard {K p : ℕ} (hn : 449 ≤ n) (one : 1 ≤ K) (lo : max d.pp (d.l₀.length+d.mid.length)≤p)
    (hi : p+(Pat d.Y d.w K).length ≤ d.qq) (sp : seg d.X p (p+(Pat d.Y d.w K).length)=Pat d.Y d.w K) :
    ∃ P u S, Turned d.T (tieCR d.T) d.X P u S ∧ d.qq ≤ P.length ∧
      S47.Short (ctxR d.T) 12 (seg d.X d.qq P.length) := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have pos := Nat.mul_pos (by omega : 0<K) (d.patData hn).ypos
  have len := length_pat d.Y d.w K
  rcases d.valid.2.2.2.1.2.2.1 with ⟨P,u,S,tr,side,hpos⟩|empty|early
  · have bf : d.pp < P.length := by
      rcases hpos with h|⟨_,_,c,hc,fc⟩
      · omega
      · by_contra! bad
        apply not_fraction ax (d.patData hn) one hc
        rw [← sp]
        exact S47.frac_sub fc (seg_sub _ (by omega) hi)
    obtain ⟨after,sd⟩ := side bf
    exact ⟨P,u,S,tr,after,FinWide.sideBit_short ax (by change 1≤12;decide) le_rfl sd⟩
  all_goals omega

noncomputable abbrev ev := d.q+12*d.V.length
noncomputable abbrev near := d.pp+(max d.q d.c-d.c)
noncomputable abbrev far := d.pp+(min d.ev d.b-d.c)
noncomputable abbrev leftEnd := LeftEnd d.T d.dec d.left d.middle d.right d.V d.a₀ d.a₁ d.L d.kr d.mm
noncomputable abbrev rightEnd := RightEnd d.T d.dec d.left d.middle d.right d.V d.L d.kr

structure Placement (K p : ℕ) : Prop where
  near_le : d.near≤p
  le_far : p+(Pat d.Y d.w K).length≤d.far
  spell : seg d.X p (p+(Pat d.Y d.w K).length)=Pat d.Y d.w K
  left : d.c<d.q → ∀ c ∈ (ctxR d.T).Root, FracPower c (seg d.X d.near (p+d.w.length)) → d.leftEnd
  right : d.ev<d.b → ∀ c ∈ (ctxR d.T).Root,
    FracPower c (seg d.X (p+K*d.Y.length) d.far) → d.rightEnd

theorem bounds : d.pp ≤ d.near ∧ d.far ≤ d.qq ∧ d.qq ≤ d.X.length := by
  have pq := d.stretch.1.2.2.1
  exact ⟨Nat.le_add_right ..,by dsimp [far,b];omega,d.stretch.1.2.2.2.1⟩

theorem mapped {i e : ℕ} (lo : d.c≤ i) (ord : i≤e) (hi : e≤d.b) :
    seg d.C i e = seg d.X (d.pp+(i-d.c)) (d.pp+(e-d.c)) := by
  have h := d.align (len:=e-i) lo (by omega)
  rwa [Nat.add_sub_of_le ord,show d.pp+(i-d.c)+(e-i)=d.pp+(e-d.c) by omega] at h

theorem raw_short (hn : 449≤n) (live : d.near<d.far) : S47.Short (ctxR d.T) 14 (seg d.X d.near d.far) := by
  have op : max d.q d.c≤min d.ev d.b := by unfold near far at live;omega
  have same := d.mapped (le_max_right d.q d.c) op (min_le_right d.ev d.b)
  change _=seg d.X d.near d.far at same
  rw [←same]
  have window := (pre_window d.T d.valid.1).1
  have f : FracPower d.V (seg d.C (max d.q d.c) (min d.ev d.b)) := by
    apply S47.frac_sub (show FracPower d.V (GapMid.pw d.V 12) from ⟨_,List.infix_refl _⟩)
    rw [←window];exact seg_sub _ (le_max_left ..) (min_le_left ..)
  have nr := d.fw.2.1
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  intro c hc w sub fc
  by_contra! big
  exact not_tight_of_frac d.T ax nr.1 (fun h => nr.2.2.2 ((mem_root d.T).1 h)) 0 hc
    (by rw [List.rotate_zero];exact S47.frac_sub f sub) fc big d.tight

theorem place (hn : 449≤n) {K j x : ℕ} (hj : j+K≤10)
    (eq : x=d.q+d.kr%d.V.length+j*d.V.length) (lo : d.c≤x)
    (hi : x+(Pat d.Y d.w K).length≤d.b) (sp : seg d.C x (x+(Pat d.Y d.w K).length)=Pat d.Y d.w K) :
    Placement d K (d.pp+(x-d.c)) := by
  let p := d.pp+(x-d.c)
  have yl : d.Y.length=d.V.length := List.length_rotate ..
  have wv := (d.patData hn).w_le
  rw [yl] at wv
  have off := Nat.mod_lt d.kr d.fw.2.1.1.length_pos
  have last := Nat.mul_le_mul_right d.V.length hj
  rw [Nat.add_mul] at last
  have pl := length_pat d.Y d.w K
  rw [yl] at pl
  have xq : d.q≤x := by omega
  have xe : x+(Pat d.Y d.w K).length≤d.ev := by dsimp [ev];omega
  refine ⟨by dsimp [near];omega,by dsimp [far];omega,(d.align lo hi).symm.trans sp,?_,?_⟩
  · intro clip c hc fc
    have equ := d.mapped (i:=d.q) (e:=x+d.w.length) clip.le (by omega) (by omega)
    change FracPower c (seg d.X d.near (p+d.w.length)) at fc
    rw [show d.near=d.pp+(d.q-d.c) by dsimp [near];omega,
      show p+d.w.length=d.pp+(x+d.w.length-d.c) by dsimp [p];omega,←equ] at fc
    exact ⟨x+d.w.length,by change d.q+d.kr%d.V.length+d.w.length≤_;omega,by change _≤d.ev;omega,c,hc,fc⟩
  · intro clip c hc fc
    have equ := d.mapped (i:=x+K*d.V.length) (e:=d.ev) (by omega) (by omega) clip.le
    change FracPower c (seg d.X (p+K*d.Y.length) d.far) at fc
    rw [yl,show d.far=d.pp+(d.ev-d.c) by dsimp [far];omega,
      show p+K*d.V.length=d.pp+(x+K*d.V.length-d.c) by dsimp [p];omega,←equ] at fc
    exact ⟨x+K*d.V.length,by change _≤d.q+d.kr%d.V.length+10*d.V.length;omega,c,hc,fc⟩

theorem left_place (hn : 449≤n) {K : ℕ} (many : K<d.nl) :
    ∃ p, Placement d K p ∧ p+(Pat d.Y d.w K).length≤d.l₀.length := by
  obtain ⟨j,x,hj,eq,lo,hi,sp⟩ := d.span hn many
  have pq := d.stretch.1.2.2.1
  have wl := (d.patData hn).t_le
  rw [ctxR_τ] at wl
  have ap := ((hyps d.T (by omega) (by decide) (by omega)).1.root_primitive _ (d.patData hn).root).length_pos
  have len := length_pat d.Y d.w K
  change x+(Pat d.Y d.w K).length≤d.s₀+(d.S₀.length+(max d.pp (min d.l₀.length d.qq)-d.pp)) at hi
  change d.s₀+d.S₀.length≤x at lo
  exact ⟨_,d.place hn hj eq lo (by dsimp [b,c];omega) sp,by dsimp [c];omega⟩

theorem right_place (hn : 449≤n) {K : ℕ} (many : K<d.nr) :
    ∃ p, Placement d K p ∧ d.l₀.length+d.mid.length≤p := by
  obtain ⟨j,x,hj,eq,lo,hi,sp⟩ := d.span hn many
  have pq := d.stretch.1.2.2.1
  have wl := (d.patData hn).t_le
  rw [ctxR_τ] at wl
  have ap := ((hyps d.T (by omega) (by decide) (by omega)).1.root_primitive _ (d.patData hn).root).length_pos
  have len := length_pat d.Y d.w K
  change d.c+(max (max d.pp (min d.l₀.length d.qq)) (min (d.l₀.length+d.mid.length) d.qq)-d.pp) ≤ x at lo
  change x+(Pat d.Y d.w K).length ≤ d.c+(d.qq-d.pp) at hi
  exact ⟨_,d.place hn hj eq (by omega) hi sp,by omega⟩

noncomputable abbrev outer := Sp12U.Window.outer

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
      · left;simp [ol,outer,Sp12U.Window.outer,clip,mark]
      · right;right
        exact ⟨by simp [ol,outer,Sp12U.Window.outer,clip,mark],fun c hc fc => mark (pl.left clip c hc fc)⟩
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
      · left;simp [orr,outer,Sp12U.Window.outer,clip,mark]
      · right;right;refine ⟨by simp [orr,outer,Sp12U.Window.outer,clip,mark],?_⟩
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

end Window
end BurnsideOdd.Sp12P
