import BurnsideOdd.Sp12UThree

namespace BurnsideOdd.Sp12U.Window

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X
variable {m n r : ℕ} (d : Window m n r)

noncomputable abbrev start (j : ℕ) := d.q+d.kr%d.V.length+j*d.V.length

theorem start_add (j k : ℕ) : d.start (j+k)=d.start j+k*d.V.length := by
  simp only [start,Nat.add_mul,Nat.add_assoc]

theorem grid_place (hn : 449≤n) {j K : ℕ} (hj : j+K≤10) (lo : d.c≤d.start j)
    (hi : d.start j+(Pat d.Y d.w K).length≤d.b) : Placement d K (d.pp+(d.start j-d.c)) := by
  apply d.place hn hj rfl lo hi
  obtain ⟨U,W,frame,offset⟩ := CoreWide.block_of_midWide d.T d.dec (N:=11) d.kr d.fw.2.1.1.length_pos d.fw.2.2.2.1
  obtain ⟨S,word,len⟩ := CoreWide.core_word frame (d.patData hn).eq (by omega : j+K+1≤11)
  have sp := GapMid.seg_eq word
  have yl : d.Y.length=d.V.length := List.length_rotate ..
  change U.length=d.q+d.kr%d.V.length at offset
  rwa [len,yl,offset] at sp

theorem indices (hn : 449≤n) {l h : ℕ} (hl : l<d.nl) (hr : h<d.nr) :
    ∃ j t, j+l<t ∧ t+h≤10 ∧ d.c≤d.start j ∧ d.start t+(Pat d.Y d.w h).length≤d.b ∧
      d.pp+(d.start j-d.c)+(Pat d.Y d.w l).length≤d.l₀.length ∧
      d.l₀.length+d.mid.length≤d.pp+(d.start t-d.c) := by
  obtain ⟨j,_,hj,rfl,lo,hi,_⟩ := d.span hn hl
  obtain ⟨t,_,ht,rfl,lo',hi',_⟩ := d.span hn hr
  change d.c ≤ d.start j at lo
  rw [← Nat.add_assoc] at hi
  change d.start j+(Pat d.Y d.w l).length≤d.c+(max d.pp (min d.l₀.length d.qq)-d.pp) at hi
  change d.c+(max (max d.pp (min d.l₀.length d.qq)) (min (d.l₀.length+d.mid.length) d.qq)-d.pp)≤d.start t at lo'
  change d.start t+(Pat d.Y d.w h).length≤d.b at hi'
  have pq := d.stretch.1.2.2.1
  have yl : d.Y.length=d.V.length := List.length_rotate ..
  have wp : 0<d.w.length := by
    have t := (d.patData hn).t_le
    have pos := ((hyps d.T (by omega) (by decide) (by omega)).1.root_primitive _ (d.patData hn).root).length_pos
    rw [ctxR_τ] at t;omega
  have len := length_pat d.Y d.w l
  have len' := length_pat d.Y d.w h
  rw [yl] at len len'
  have ord : j+l<t := by
    by_contra! bad
    have mono := Nat.mul_le_mul_right d.V.length bad
    rw [Nat.add_mul] at mono
    dsimp [start] at hi lo'
    omega
  refine ⟨j,t,ord,ht,lo,hi',by omega,?_⟩
  change d.start t+(Pat d.Y d.w h).length≤d.c+(d.qq-d.pp) at hi'
  omega

theorem four_left (hn : 449≤n) (hl : 2<d.nl) (hr : 0<d.nr) :
    ∃ p, Placement d 3 p ∧ p+(Pat d.Y d.w 2).length≤d.l₀.length := by
  obtain ⟨j,t,ord,ht,lo,hi,room,_⟩ := d.indices hn hl hr
  have mono := Nat.mul_le_mul_right d.V.length (show j+3≤t by omega)
  rw [Nat.add_mul] at mono
  refine ⟨_,d.grid_place hn (j:=j) (by omega) lo ?_,room⟩
  have yl : d.Y.length=d.V.length := List.length_rotate ..
  simp only [start,length_pat,yl] at hi ⊢
  omega

theorem four_right (hn : 449≤n) (hl : 0<d.nl) (hr : 2<d.nr) :
    ∃ p, Placement d 3 p ∧ d.l₀.length+d.mid.length≤p+d.Y.length := by
  obtain ⟨j,t,ord,ht,lo,hi,_,room⟩ := d.indices hn hl hr
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
  have step := d.start_add i 1
  rw [Nat.one_mul] at step
  have mono := Nat.mul_le_mul_right d.V.length (show j ≤ i by omega)
  have ci : d.c≤d.start i := by dsimp [start] at lo ⊢;omega
  have yl : d.Y.length=d.V.length := List.length_rotate ..
  rw [step] at hi room
  refine ⟨_,d.grid_place hn (j:=i) (by omega) ci ?_,?_⟩
  · simp only [length_pat,yl] at hi ⊢;omega
  · rw [yl];omega

end BurnsideOdd.Sp12U.Window
