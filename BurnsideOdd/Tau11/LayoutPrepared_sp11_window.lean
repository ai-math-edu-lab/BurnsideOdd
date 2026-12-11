import BurnsideOdd.Tau11.LayoutPrepared_sp11_guard
import BurnsideOdd.Tau11.StreamStage

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPREP.Sp11

open L510 RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X

section Implicit
variable {m n k : ℕ} {T : TowerFull m n 11 0 (k : ℕ∞)}
theorem not_fraction {Y w G a c : Wd m} (ax : (ctxR T).Axioms)
    (D : PatD (ctxR T) Y w G a) {K : ℕ} (one : 1≤K) (hc : c ∈ (ctxR T).Root) :
    ¬ FracPower c (Pat Y w K) := by
  intro fc
  have h := frac_window_lt ax D.prim D.notRoot D.root (k:=0) (by rw [List.rotate_zero];exact D.powY)
    hc (D.frac K) fc
  rw [length_pat] at h
  have := D.t_le
  have := Nat.le_mul_of_pos_left Y.length one
  omega
end Implicit

structure PWin (m n rank : ℕ) where
  stage : Final5.Stage3 m n 11 (rank+1+1)
  (A B left middle right V a₀ a₁ gap L R X l₀ mid r₀ S₀ S₁ : Wd m)
  (kr mm s₀ s₃ pp qq : ℕ)
  valid : ProdWin stage.val A B left middle right V a₀ a₁ gap L R kr mm X l₀ mid r₀ s₀ s₃ pp qq S₀ S₁
  tight : Tight stage.val V

namespace PWin
variable {m n r : ℕ} (d : PWin m n r)
abbrev T := d.stage.val
noncomputable abbrev dec := d.T.dec (r+1+1)
noncomputable abbrev q := q0 d.T d.dec d.left d.middle d.right d.L
abbrev c := d.s₀+d.S₀.length
abbrev b := d.c+(d.qq-d.pp)
noncomputable abbrev ev := d.q+11*d.V.length
noncomputable abbrev nl := coresIn d.T d.dec d.left d.middle d.right d.V d.a₀ d.a₁ d.L d.kr d.mm
  (d.s₀ + d.S₀.length) (d.s₀ + (d.S₀.length + (WinLow.cut1 d.l₀ d.pp d.qq - d.pp)))
noncomputable abbrev nr := coresIn d.T d.dec d.left d.middle d.right d.V d.a₀ d.a₁ d.L d.kr d.mm
  (d.s₀ + d.S₀.length + (WinLow.cut2 d.l₀ d.mid d.pp d.qq - d.pp)) (d.s₀ + d.S₀.length + (d.qq - d.pp))
abbrev leftEnd := Sp12D.LeftEnd d.T d.dec d.left d.middle d.right d.V d.a₀ d.a₁ d.L d.kr d.mm
abbrev rightEnd := Sp12D.RightEnd d.T d.dec d.left d.middle d.right d.V d.L d.kr
noncomputable abbrev C := Cw d.T d.dec d.left d.middle d.right
abbrev Y := d.V.rotate d.kr
abbrev w := w0 d.a₀ d.a₁ d.mm
abbrev k₁ := WinLow.cut1 d.l₀ d.pp d.qq
abbrev k₂ := WinLow.cut2 d.l₀ d.mid d.pp d.qq
noncomputable abbrev count (l h : ℕ) :=
  coresIn d.T d.dec d.left d.middle d.right d.V d.a₀ d.a₁ d.L d.kr d.mm l h
abbrev fw := d.valid.2.2.2.1.1
abbrev stretch := d.valid.2.2.2.1.2.1
noncomputable abbrev near := d.pp+(max d.q d.c-d.c)
noncomputable abbrev far := d.pp+(min d.ev d.b-d.c)
noncomputable abbrev inv := winv (ctxR d.T).inv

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

theorem patData (hn : 413 ≤ n) : PatD (ctxR d.T) d.Y d.w d.gap (d.a₀++d.a₁) :=
  patD_rotV d.T (hyps d.T (by omega) (by decide) (by omega)).1 d.fw.2.1 d.fw.2.2.1

theorem span (hn : 413 ≤ n) {K l h : ℕ} (many : K < d.count l h) :
    ∃ j x, j+K ≤ 9 ∧ x=d.q+d.kr%d.V.length+j*d.V.length ∧ l ≤ x ∧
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
  have hpos (j : ℕ) (hj : j≤9) : d.q ≤ z j ∧ z j+d.w.length ≤ d.q+11*d.V.length := by
    have := Nat.mul_le_mul_right d.V.length hj
    have := D.w_le
    dsimp [z]; omega
  have ex : ∃ j, j+K ≤ 9 ∧ clamp d.q (d.q+11*d.V.length) l ≤ z j ∧
      z (j+K)+d.w.length ≤ clamp d.q (d.q+11*d.V.length) h := by
    by_contra! miss
    exact (Nat.not_le_of_lt many) (inside_card_le step (fun j hj a b => (miss j hj a).not_ge b))
  obtain ⟨j,hj,lo,hi⟩ := ex
  have ⟨low,endp⟩ := unclamp (hpos j (by omega)).1 (hpos j (by omega)).2 wp lo
    (by have := mono j (j+K) (by omega);omega : z j+d.w.length ≤ clamp d.q (d.q+11*d.V.length) h)
  have hh := (unclamp (hpos _ hj).1 (hpos _ hj).2 wp
    (le_trans lo (mono j (j+K) (by omega))) hi).2
  obtain ⟨U,W,frame,offset⟩ := CoreWide.block_of_midWide d.T d.dec (N:=10) d.kr vp d.fw.2.2.2.1
  obtain ⟨S,word,len⟩ := CoreWide.core_word frame D.eq (by omega : j+K+1 ≤ 10)
  have spell := GapMid.seg_eq word
  change U.length=d.q+d.kr%d.V.length at offset
  rw [len,yl,offset] at spell
  refine ⟨j,z j,hj,rfl,low,?_,spell⟩
  rw [length_pat,yl]
  dsimp [z] at hh ⊢
  rw [Nat.add_mul] at hh
  omega

theorem left_span (hn : 413 ≤ n) {K : ℕ} (many : K<d.nl) :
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

theorem right_span (hn : 413 ≤ n) {K : ℕ} (many : K<d.nr) :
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

theorem left_guard {K p : ℕ} (hn : 413 ≤ n) (one : 1 ≤ K) (lo : d.pp≤p)
    (hi : p+(Pat d.Y d.w K).length ≤ min d.qq d.l₀.length) :
    ∃ P u S, Turned d.T (tieCR d.T) d.X P u S ∧ P.length+u.length ≤ d.pp ∧
      S47.Short (ctxR d.T) 11 (seg d.X (P.length+u.length) d.pp) := by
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
  exact ⟨P,u,S,tr,by omega,old ▸ FinWide.sideBit_short ax (by change 1≤11;decide) le_rfl (Or.inr ⟨D,side,List.infix_refl _⟩)⟩

theorem right_guard {K p : ℕ} (hn : 413 ≤ n) (one : 1 ≤ K) (lo : max d.pp (d.l₀.length+d.mid.length)≤p)
    (hi : p+(Pat d.Y d.w K).length ≤ d.qq) (sp : seg d.X p (p+(Pat d.Y d.w K).length)=Pat d.Y d.w K) :
    ∃ P u S, Turned d.T (tieCR d.T) d.X P u S ∧ d.qq ≤ P.length ∧
      S47.Short (ctxR d.T) 11 (seg d.X d.qq P.length) := by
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
    exact ⟨P,u,S,tr,after,FinWide.sideBit_short ax (by change 1≤11;decide) le_rfl sd⟩
  all_goals omega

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

theorem raw_short (hn : 413≤n) (live : d.near<d.far) : S47.Short (ctxR d.T) 13 (seg d.X d.near d.far) := by
  have op : max d.q d.c≤min d.ev d.b := by unfold near far at live;omega
  have same := d.mapped (le_max_right d.q d.c) op (min_le_right d.ev d.b)
  change _=seg d.X d.near d.far at same
  rw [←same]
  have window := (LossStageNs.pre_window d.T d.valid.1).1
  have f : FracPower d.V (seg d.C (max d.q d.c) (min d.ev d.b)) := by
    apply S47.frac_sub (show FracPower d.V (GapMid.pw d.V 11) from ⟨_,List.infix_refl _⟩)
    rw [←window];exact seg_sub _ (le_max_left ..) (min_le_left ..)
  have nr := d.fw.2.1
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  intro c hc w sub fc
  by_contra! big
  exact not_tight_of_frac d.T ax nr.1 (fun h => nr.2.2.2 ((mem_root d.T).1 h)) 0 hc
    (by rw [List.rotate_zero];exact S47.frac_sub f sub) fc big d.tight

theorem place (hn : 413≤n) {K j x : ℕ} (hj : j+K≤9)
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
    exact ⟨x+K*d.V.length,by change _≤d.q+d.kr%d.V.length+9*d.V.length;omega,c,hc,fc⟩

theorem left_place (hn : 413≤n) {K : ℕ} (many : K<d.nl) :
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

theorem right_place (hn : 413≤n) {K : ℕ} (many : K<d.nr) :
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

noncomputable abbrev start (j : ℕ) := d.q+d.kr%d.V.length+j*d.V.length

theorem start_add (j k : ℕ) : d.start (j+k)=d.start j+k*d.V.length := by
  simp only [start,Nat.add_mul,Nat.add_assoc]

theorem grid_place (hn : 413≤n) {j K : ℕ} (hj : j+K≤9) (lo : d.c≤d.start j)
    (hi : d.start j+(Pat d.Y d.w K).length≤d.b) : Placement d K (d.pp+(d.start j-d.c)) := by
  apply d.place hn hj rfl lo hi
  obtain ⟨U,W,frame,offset⟩ := CoreWide.block_of_midWide d.T d.dec (N:=10) d.kr d.fw.2.1.1.length_pos d.fw.2.2.2.1
  obtain ⟨S,word,len⟩ := CoreWide.core_word frame (d.patData hn).eq (by omega : j+K+1≤10)
  have sp := GapMid.seg_eq word
  have yl : d.Y.length=d.V.length := List.length_rotate ..
  change U.length=d.q+d.kr%d.V.length at offset
  rwa [len,yl,offset] at sp

theorem raw_four (hn : 413≤n) :
    ∃ g, g+3≤9 ∧ d.c≤d.start g ∧ d.start g+(Pat d.Y d.w 3).length≤d.b := by
  obtain ⟨i,j,ij,jbound,many,hit⟩ := d.valid.2.2.2.1.2.2.2.2.2.2.2
  obtain ⟨U,W,frame,off⟩ := CoreWide.block_of_midWide d.T d.dec (N:=10) d.kr d.fw.2.1.1.length_pos d.fw.2.2.2.1
  obtain ⟨R,word,len⟩ := CoreWide.core_word frame (d.patData hn).eq (j:=i) (K:=6) (by omega : i+6+1≤10)
  have lo := (hit i le_rfl (by omega)).1
  have hi := (hit (i+6) (by omega) (by omega)).2
  change U.length=d.q+d.kr%d.V.length at off
  have yl : d.Y.length=d.V.length := List.length_rotate ..
  rw [show (d.V.rotate d.kr).length=d.V.length from yl,off] at len
  have ob := CoreWide.old_bounds d.T d.dec (by decide) (by omega) d.fw d.stretch.1 word
    (by rw [len];exact lo) (by rw [len,length_pat,List.length_rotate];simpa only [Nat.add_mul,Nat.add_assoc] using hi)
  have wl := (d.patData hn).w_le
  rw [yl] at wl
  rw [len] at ob
  change d.c<d.q+d.kr%d.V.length+i*d.V.length+d.w.length ∧ d.q+d.kr%d.V.length+i*d.V.length+6*d.V.length<d.b at ob
  refine ⟨i+1,by omega,?_,?_⟩
  all_goals simp only [start,length_pat,yl,Nat.add_mul,Nat.one_mul] <;> omega

theorem left_four (hn : 413≤n) {j : ℕ} (hj : j+2≤10) (lo : d.c≤d.start j)
    (hi : d.start j+(Pat d.Y d.w 2).length ≤ d.s₀+(d.S₀.length+(max d.pp (min d.l₀.length d.qq)-d.pp))) :
    ∃ p, Placement d 3 p ∧ p+(Pat d.Y d.w 2).length≤d.l₀.length := by
  obtain ⟨g,hg,gl,gr⟩ := d.raw_four hn
  let i := min j g
  have leJ := Nat.mul_le_mul_right d.V.length (min_le_left j g)
  have leG := Nat.mul_le_mul_right d.V.length (min_le_right j g)
  have yl : d.Y.length=d.V.length := List.length_rotate ..
  have ci : d.c≤d.start i := by rcases min_cases j g with h|h <;> rw [show i=_ from h.1] <;> assumption
  have room : d.start i+(Pat d.Y d.w 3).length≤d.b := by
    simp only [i,start,length_pat,yl] at gr ⊢; omega
  refine ⟨_,d.grid_place hn (j:=i) (by dsimp [i];omega) ci room,?_⟩
  have pl := (d.patData hn).t_le
  have ap := ((hyps d.T (by omega) (by decide) (by omega)).1.root_primitive _ (d.patData hn).root).length_pos
  rw [ctxR_τ] at pl
  have plen := length_pat d.Y d.w 2
  have pq := d.stretch.1.2.2.1
  dsimp only [i,start,c] at *;omega

theorem left_three_false (odd : n%2=1) (hn : 413≤n) (fl : d.q≤d.c) {j : ℕ} (hj : j+2≤10)
    (lo : d.c≤d.start j)
    (hi : d.start j+(Pat d.Y d.w 2).length ≤ d.s₀+(d.S₀.length+(max d.pp (min d.l₀.length d.qq)-d.pp))) :
    False := by
  obtain ⟨p,pl,room⟩ := d.left_four hn hj lo hi
  have bd := d.bounds
  have low := pl.near_le
  have high := pl.le_far
  have len := length_pat d.Y d.w 3
  have len2 := length_pat d.Y d.w 2
  obtain ⟨P,u,S,tr,bf,sd⟩ := d.left_guard hn (K:=2) (p:=p) (by decide : 1≤2) (by omega) (by omega)
  have near : d.near=d.pp := by dsimp only [PWin.near];rw [max_eq_right fl];omega
  have vp := (d.patData hn).ypos
  have sh := d.raw_short hn (by omega)
  rw [near] at sh low
  have anc := d.fw.2.2.2.2.2.1
  have inst := d.fw.1.1
  have lz : d.l₀ <+: d.X := ⟨_,by rw [anc.1,List.append_assoc]⟩
  exact oriented_three11 d.T d.stage.property.1 odd hn (d.patData hn) pl.spell lz
    (anc.2.1.trans inst.2.2.1) room low high (d.bounds.2.1.trans d.bounds.2.2)
    d.fw.2.2.2.2.1 inst.1 tr bf sd sh

theorem flipped_seg {i e : ℕ} (ord : i≤e) (stop : e≤d.X.length) :
    seg (d.inv d.X) (d.X.length-e) (d.X.length-i)=d.inv (seg d.X i e) := by
  rw [LayLarge.seg_winv _ _ (by omega) (by omega),
    show d.X.length-(d.X.length-i)=i by omega,show d.X.length-(d.X.length-e)=e by omega]

theorem pat_spell (hn : 413 ≤ n) {j K : ℕ}
    (fits : d.start j+(Pat d.Y d.w K).length ≤ d.ev) :
    seg d.C (d.start j) (d.start j+(Pat d.Y d.w K).length) = Pat d.Y d.w K := by
  have vp : 0 < d.V.length := d.fw.2.1.1.length_pos
  let i := d.kr % d.V.length + j*d.V.length
  have zi : d.start j = d.q+i := by dsimp [i,start]; omega
  have bound : i+(Pat d.Y d.w K).length ≤ 11*d.V.length := by dsimp [ev] at fits; omega
  obtain ⟨win,lim⟩ := LossStageNs.pre_window d.T d.valid.1
  change seg d.C d.q (d.q+11*d.V.length) = GapMid.pw d.V 11 at win
  change d.q+11*d.V.length ≤ d.C.length at lim
  have h := GapMid.split3 d.C (show d.q ≤ d.q+11*d.V.length by omega) lim
  rw [win] at h
  have qlen : (d.C.take d.q).length = d.q := by simp only [List.length_take]; omega
  have shifted := GapMid.seg_shift h (r:=i) (l:=(Pat d.Y d.w K).length) (by rwa [length_pw])
  rw [qlen,←zi] at shifted
  rw [shifted]
  have D := d.patData hn
  have wy : d.w <+: d.Y := ⟨d.gap, D.eq.symm⟩
  have yl : d.Y.length=d.V.length := List.length_rotate ..
  have plen := length_pat d.Y d.w K
  apply List.ext_getElem?
  intro t
  by_cases ht : t < (Pat d.Y d.w K).length
  · rw [seg,List.getElem?_drop,List.getElem?_take_of_lt (by omega),S71.getElem?_pow (by omega)]
    have e1 : (Pat d.Y d.w K)[t]? = BurnsideOdd.pw d.Y t := by
      unfold Pat GapMid.pw
      exact getElem?_power_prefix K wy (by rw [plen] at ht; exact ht)
    rw [e1, BurnsideOdd.pw_rotate vp]
    unfold BurnsideOdd.pw
    congr 1
    simp only [i, Nat.add_mod, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]
  · rw [List.getElem?_eq_none (by rw [GapMid.length_seg _ (by omega) (by rw [length_pw]; omega)]; omega),
      List.getElem?_eq_none (by omega)]

theorem place3 (hn : 413 ≤ n) {i : ℕ} (ci : d.c ≤ d.start i)
    (room : d.start i+(Pat d.Y d.w 3).length ≤ d.b) (fits : d.start i+(Pat d.Y d.w 3).length ≤ d.ev) :
    d.near ≤ d.pp+(d.start i-d.c) ∧ d.pp+(d.start i-d.c)+(Pat d.Y d.w 3).length ≤ d.far ∧
      seg d.X (d.pp+(d.start i-d.c)) (d.pp+(d.start i-d.c)+(Pat d.Y d.w 3).length) = Pat d.Y d.w 3 := by
  have qs : d.q ≤ d.start i := by dsimp only [start]; omega
  refine ⟨by dsimp only [near]; omega, by dsimp only [far]; omega, ?_⟩
  exact (d.align ci room).symm.trans (d.pat_spell hn fits)

theorem right_four (hn : 413≤n) {j : ℕ} (hj : j+2≤10)
    (lo : d.c+(max (max d.pp (min d.l₀.length d.qq)) (min (d.l₀.length+d.mid.length) d.qq)-d.pp)≤d.start j)
    (hi : d.start j+(Pat d.Y d.w 2).length≤d.b) (fe : d.start j+(Pat d.Y d.w 2).length≤d.ev) :
    ∃ p, d.near ≤ p ∧ p+(Pat d.Y d.w 3).length ≤ d.far ∧
      seg d.X p (p+(Pat d.Y d.w 3).length) = Pat d.Y d.w 3 ∧
      d.l₀.length+d.mid.length≤p+d.Y.length := by
  obtain ⟨g,hg,gl,gr⟩ := d.raw_four hn
  have yl : d.Y.length=d.V.length := List.length_rotate ..
  have D := d.patData hn
  have wv := D.w_le
  rw [yl] at wv
  obtain ⟨i, idef⟩ : ∃ i, i = max (j-1) g := ⟨_, rfl⟩
  have g_le : g ≤ i := idef ▸ le_max_right ..
  have j_le : j ≤ i+1 := by rw [idef];omega
  have mg := Nat.mul_le_mul_right d.V.length g_le
  have mj := Nat.mul_le_mul_right d.V.length j_le
  rw [Nat.add_mul,Nat.one_mul] at mj
  have ci : d.c≤d.start i := by dsimp only [start] at gl ⊢; omega
  have len2 := length_pat d.Y d.w 2
  have len3 := length_pat d.Y d.w 3
  rw [yl] at len2 len3
  have room : d.start i+(Pat d.Y d.w 3).length≤d.b ∧ d.start i+(Pat d.Y d.w 3).length≤d.ev := by
    by_cases h : j-1≤g
    · have ig : i = g := idef.trans (max_eq_right h)
      have hev : d.start g + (Pat d.Y d.w 3).length ≤ d.ev := by
        have hBase := Nat.mul_le_mul_right d.V.length hg
        have hm := Nat.mod_lt d.kr d.fw.2.1.1.length_pos
        rw [Nat.add_mul] at hBase
        dsimp only [start, PWin.ev]; omega
      rw [ig]; exact ⟨gr, hev⟩
    · have ij : i = j-1 := idef.trans (max_eq_left (by omega))
      have jpos : j-1+1=j := by omega
      have eql := congrArg (· *d.V.length) jpos
      simp only [Nat.add_mul,Nat.one_mul] at eql
      rw [ij]; dsimp only [start] at hi fe ⊢; constructor <;> omega
  obtain ⟨a1,a2,a3⟩ := d.place3 hn ci room.1 room.2
  refine ⟨_,a1,a2,a3,?_⟩
  have pq := d.stretch.1.2.2.1
  rw [yl]
  have si : d.start i = d.q+d.kr%d.V.length+i*d.V.length := rfl
  have sj : d.start j = d.q+d.kr%d.V.length+j*d.V.length := rfl
  have bdef : d.b = d.c+(d.qq-d.pp) := rfl
  have h1 : d.start j ≤ d.start i + d.V.length := by rw [si, sj]; omega
  have ypos := D.ypos
  rw [yl] at ypos

  clear idef si sj mg mj room a1 a2 a3 gl gr
  omega

theorem inverse_can' (spec : d.T.toTower.RelSpecUpTo (r+1+1)) (odd : n%2=1) (hn : 413 ≤ n)
    {A : Wd m} (can : A ∈ (rankData d.T (tieCR d.T) (d.T.dec (r+1+1))).Can) :
    winv (ctxR d.T).inv A ∈ (rankData d.T (tieCR d.T) (d.T.dec (r+1+1))).Can := by
  obtain ⟨B,rfl⟩ := can
  rw [ctxR_winv]
  exact ⟨FreeGroup.invRev B,R557.Floor.N37.W.N37.S.Final.comp_ih7 d.T (d.T.dec (r+1+1)) (by decide) (by omega) odd spec B⟩

theorem right_three_false (odd : n%2=1) (hn : 413≤n) (fr : d.b≤d.ev) {j : ℕ} (hj : j+2≤10)
    (lo : d.c+(max (max d.pp (min d.l₀.length d.qq)) (min (d.l₀.length+d.mid.length) d.qq)-d.pp)≤d.start j)
    (hi : d.start j+(Pat d.Y d.w 2).length≤d.b) : False := by
  obtain ⟨p,low,high,pspell,room⟩ := d.right_four hn hj lo hi (by omega)
  have pq := d.stretch.1.2.2.1
  have len2 := length_pat d.Y d.w 2
  have ypos := (d.patData hn).ypos
  have bdef : d.b = d.c+(d.qq-d.pp) := rfl
  have cj : d.c ≤ d.start j := by omega
  have sp2 : seg d.X (d.pp+(d.start j-d.c)) (d.pp+(d.start j-d.c)+(Pat d.Y d.w 2).length) =
      Pat d.Y d.w 2 := (d.align cj hi).symm.trans (d.pat_spell hn (by omega))
  obtain ⟨P,u,S,tr,bf,sd⟩ := d.right_guard hn (K:=2) (p:=d.pp+(d.start j-d.c)) (by decide : 1≤2)
    (by omega) (by omega) sp2
  have far : d.far=d.qq := by dsimp only [PWin.far];rw [min_eq_right (show d.b≤d.ev by omega)];dsimp [b];omega
  have qe := d.bounds.2.2
  have D := d.patData hn
  have len := length_pat d.Y d.w 3
  have vp := D.ypos
  have sh := d.raw_short hn (by omega)
  rw [far] at high sh
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have sc := d.fw.2.2.2.2.1
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-126+81≤n;linarith) sc
  have tr' : Turned d.T (tieCR d.T) (d.inv d.X) (d.inv S) (d.inv u) (d.inv P) :=
    ⟨longOcc_winv ax tr.1,by rw [winv_length];exact (GapMid.turned_winv d.T (by decide) (by omega) H tr.1).mp tr.2⟩
  let Y' := d.inv (d.gap++d.w)
  let w' := d.inv d.w
  have flip (k : ℕ) : d.inv (Pat d.Y d.w k)=Pat Y' w' k := by
    have h := winv_pat (ctxR d.T).inv ax.inv_inv d.w d.gap k
    rw [←D.eq] at h
    rw [←h];exact winv_winv ax.inv_inv _
  have sl (k : ℕ) : (Pat Y' w' k).length=(Pat d.Y d.w k).length := by rw [←flip,winv_length]
  let N := d.X.length
  let p' := N-(p+(Pat d.Y d.w 3).length)
  have ee : p'+(Pat Y' w' 3).length=N-p := by rw [sl];dsimp [N,p'];omega
  have s' : seg (d.inv d.X) p' (p'+(Pat Y' w' 3).length)=Pat Y' w' 3 := by
    rw [ee,d.flipped_seg (by omega) (by omega),pspell,flip]
  have anc := d.fw.2.2.2.2.2.1
  have inst := d.fw.1.1
  have hZ := anc.1
  have Xlen := congrArg List.length hZ
  simp only [List.length_append] at Xlen
  have lz : d.inv d.r₀ <+: d.inv d.X := ⟨_,by rw [hZ];exact (winv_append ..).symm⟩
  obtain ⟨g,hg⟩ := anc.2.2.1.trans inst.2.2.2.1
  have la : d.inv d.r₀ <+: d.inv d.B := ⟨d.inv g,by rw [←hg];exact (winv_append ..).symm⟩
  have lens := congrArg List.length tr.1.1
  simp only [List.length_append] at lens
  have endS : (d.inv S).length+(d.inv u).length=N-P.length := by simp only [inv,winv_length];dsimp [N];omega
  have sc' := GapMid.scan_winv_ctxR d.T (by omega) (by decide) (by omega) sc
  have low' := d.bounds.1
  apply oriented_three11 d.T d.stage.property.1 odd hn (patD_inv d.T ax D) s' lz la
    (by rw [sl,winv_length,length_pat];dsimp [p',N];omega) (raw:=N-d.qq) (far:=N-d.near)
    (by dsimp [p',N];omega) (by rw [ee];omega) (by rw [winv_length];dsimp [N];omega)
    sc' (d.inverse_can' d.stage.property.1 odd hn inst.2.1) tr' (by rw [endS];omega)
  · rw [endS,d.flipped_seg bf (by omega)];exact LayLarge.short_winv d.T ax sd
  · rw [d.flipped_seg (by omega) qe];exact LayLarge.short_winv d.T ax sh

end PWin

end BurnsideOdd.CLPREP.Sp11
