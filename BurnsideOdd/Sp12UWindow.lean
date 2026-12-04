import BurnsideOdd.Sp12U

namespace BurnsideOdd.Sp12U

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Loc4 Sp12X

structure Window (m n rank : ℕ) where
  stage : Final5.Stage3 m n 12 (rank+1+1)
  (A B left middle right V a₀ a₁ gap L R X l₀ mid r₀ S₀ S₁ : Wd m)
  (kr mm s₀ s₃ pp qq : ℕ)
  valid : ProdWin stage.val A B left middle right V a₀ a₁ gap L R kr mm X l₀ mid r₀ s₀ s₃ pp qq S₀ S₁
  tight : Tight stage.val V
  direct : ¬ Prep stage.val left middle right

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
theorem anchor : d.l₀=d.left ∧ d.mid=d.middle ∧ d.r₀=d.right := by
  rcases d.fw.2.2.2.2.2.1.2.2.2 with ⟨_,h⟩|⟨h,_⟩
  · exact h
  · exact (d.direct h).elim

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

end Window
end BurnsideOdd.Sp12U
