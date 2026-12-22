import BurnsideOdd.Tau10.RankPlacement_bounds

namespace BurnsideOdd.RankPlacement

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12X Sp12Y Sp12Z

variable {m n : ℕ} {s : Final5.Stage3 m n 10 1}

structure Frame (C : RankCtx (Fin m × Bool)) (W X : Wd m) (pp qq : ℕ) where
  a : ℕ
  b : ℕ
  F : Wd m
  D : Wd m
  E : Wd m
  G : Wd m
  bounds : pp≤a ∧ a≤b ∧ b≤qq
  word : W=F++D++seg X a b++E++G
  leftP : PeriodSlot C F
  leftU : P719a.Lr D
  rightU : P719a.Lr E
  rightP : PeriodSlot C G
  leftClip : pp<a → F=[] ∧ D=[]
  rightClip : b<qq → E=[] ∧ G=[]

private theorem clip_raw {C : RankCtx (Fin m × Bool)} {W X P D E Q : Wd m} {p q i j : ℕ}
    (pj : p≤q) (qx : q≤X.length) (ij : i≤j)
    (word : W=seg ((P++D)++seg X p q++(E++Q)) i j)
    (pp : PeriodSlot C P) (du : P719a.Lr D) (eu : P719a.Lr E) (qp : PeriodSlot C Q) :
    Nonempty (Frame C W X p q) := by
  let l := (P++D).length
  let u := (seg X p q).length
  let a := min q (p+(i-l))
  let b := min q (p+(j-l))
  have ab : a≤b := by dsimp [a,b];omega
  have takeRaw : seg (seg X p q) (i-l) (j-l) = seg X a b := by
    rw [seg_seg']
    by_cases e : p+(i-l)≤q
    · simp only [a,b,min_eq_right e]
    · rw [GapMid.seg_empty _ (by omega), GapMid.seg_empty _ (by dsimp [a,b];omega)]
  obtain ⟨x,hx,fx⟩ := pp
  obtain ⟨y,hy,fy⟩ := qp
  refine ⟨⟨a,b,seg P i j,seg D (i-P.length) (j-P.length),
    seg E (i-(l+u)) (j-(l+u)),seg Q (i-(l+u)-E.length) (j-(l+u)-E.length),
    ⟨by dsimp [a];omega,ab,min_le_left ..⟩,?_,
    ⟨x,hx,S47.frac_sub fx (seg_infix ..)⟩,P719a.lr_infix du (seg_infix ..),
    P719a.lr_infix eu (seg_infix ..),⟨y,hy,S47.frac_sub fy (seg_infix ..)⟩,?_,?_⟩⟩
  · rw [word,seg_concat _ _ ij,seg_concat _ _ ij]
    rw [show (P++D++seg X p q).length = l+u from List.length_append]
    change (_++seg (seg X p q) (i-l) (j-l))++seg (E++Q) (i-(l+u)) (j-(l+u))=_
    rw [seg_concat P D ij, takeRaw,seg_concat E Q (Nat.sub_le_sub_right ij _)]
    simp only [List.append_assoc]
  · intro h
    have il : l < i := by dsimp [a] at h;omega
    simp only [l,List.length_append] at il
    exact ⟨seg_nil_of_le (by omega),seg_nil_of_le (by omega)⟩
  · intro h
    have ul : u=q-p := S71d.length_seg X qx
    have jl : j≤l+u := by dsimp [b] at h;omega
    simp [Nat.sub_eq_zero_of_le jl,Nat.sub_eq_zero_of_le (ij.trans jl),seg]

theorem frame (w : WindowBranches.Window s)
    (g : RankPlacement10 s.val w.left w.side w.right w.V w.q) :
    Nonempty (Frame (ctxR s.val) (GapMid.pw w.V 10) g.X g.pp g.qq) := by
  let C := Cw s.val (s.val.dec 1) w.left w.side w.right
  let t := w.q+10*w.V.length
  let q := w.q
  obtain ⟨win,len⟩ := WindowStream.pre_window s.val w.pre
  obtain ⟨st,tc,_,_,pq,qx,raw,dr,er,fl,fr,_⟩ := g.cut
  let P := seg C (min q g.s) g.s
  let Q := seg C g.t (max t g.t)
  let nil : PeriodSlot (ctxR s.val) [] := ⟨_,w.pre.2.2.1.1,0,List.nil_infix⟩
  have hp : PeriodSlot (ctxR s.val) P := by
    dsimp [P];by_cases h : q<g.s
    · rw [min_eq_left h.le];exact fl h
    · rw [min_eq_right (by omega : g.s≤q),GapMid.seg_empty _ le_rfl];exact nil
  have hq : PeriodSlot (ctxR s.val) Q := by
    dsimp [Q];by_cases h : g.t≤t
    · rw [max_eq_left h];exact fr h
    · rw [max_eq_right (by omega : t≤g.t),GapMid.seg_empty _ le_rfl];exact nil
  have eq := window_eq (C:=C) win (by omega) len st tc pq raw
    (L:=[]) (M:=g.X) (R:=[]) (by simp)
  change GapMid.pw w.V 10 = seg _ (q-min q g.s) (t-min q g.s) at eq
  have spell : GapMid.pw w.V 10=seg ((P++g.D₀)++seg g.X g.pp g.qq++(g.D₁++Q))
      (q-min q g.s) (t-min q g.s) := by
    simpa [P,Q,q,t,C,leftWing,midSlice,rightWing,seg,List.append_assoc] using eq
  exact clip_raw pq qx (by dsimp [q,t];omega) spell hp dr er hq

end BurnsideOdd.RankPlacement
