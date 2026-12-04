import BurnsideOdd.Sp12UTest

namespace BurnsideOdd.Sp12U.Window

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X

variable {m n r : ℕ} (d : Window m n r)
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

end BurnsideOdd.Sp12U.Window
