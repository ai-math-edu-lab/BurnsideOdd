import BurnsideOdd.Tau10.UnpreparedAndEmpty_recurrence

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx S71 S71b S71c S71d GapMid

variable {α : Type*} {C : RankCtx α}

private theorem stop_recurrent (ax : C.Axioms) (tau : C.τ=10) (side : C.S=10)
    {A P x rest w S d b a : List α} (word : A=P++x++rest) (pre : x <+: w)
    (mx : C.MaxOcc P w S) (hd : d∈C.Root) (fd : FracPower d w) (long : 11*d.length≤x.length)
    (ha : a∈C.Root) (hb : b∈C.Root) (tenth : FracPower b (GapMid.pw a 10))
    {st z : ℕ} (sl : st<P.length) (rd : FracPower b (seg A st z)) :
    z<P.length+(b.length+10*a.length) := by
  by_contra! bad
  have pos := (ax.root_primitive b hb).length_pos
  let j := min (z-P.length) x.length
  have fit : j≤x.length := Nat.min_le_right ..
  have fitz : j≤z-P.length := Nat.min_le_left ..
  obtain ⟨R,r⟩ := pre
  have ne : P≠[] := by rintro rfl;simp at sl
  obtain ⟨D,l,lp⟩ : ∃ D l, P=D++[l] := ⟨P.dropLast,P.getLast ne,(List.dropLast_append_getLast ne).symm⟩
  have dl := congrArg List.length lp
  simp only [List.length_append,List.length_singleton] at dl
  have eqA : A=D++([l]++x.take j)++(x.drop j++rest) := by
    rw [word,lp];simp only [List.append_assoc,←List.append_assoc (List.take j _) (List.drop j _) _,List.take_append_drop]
  have eqx : w.take j=x.take j := by rw [←r,List.take_append_of_le_length fit]
  have le : (x.take j).length=j := by rw [List.length_take];omega
  have fy : FracPower b ([l]++w.take j) := by
    rw [eqx,←GapMid.seg_eq eqA]
    apply S47.frac_sub rd (seg_sub _ (by omega) (by simp only [List.length_append,List.length_singleton,le];omega))
  have mz : C.MaxOcc (D++[l]) (w.take j++w.drop j) S := by rwa [←lp,List.take_append_drop]
  have dz : FracPower d (w.take j++w.drop j) := by rwa [List.take_append_drop]
  have cf := S47.frac_sub fy (List.suffix_append _ _).isInfix
  have cost := recurrent_cost ax tau side ha hb tenth cf (Or.inr
    ⟨D,[l],w.drop j,S,d,mz,List.cons_ne_nil _ _,hd,dz,fy⟩)
  have lim := (ax.overlap_lt_left mz (List.cons_ne_nil _ _) hd dz hb fy).2
  rw [eqx,le,tau] at lim
  rw [eqx,le] at cost
  have := Nat.min_le_left d.length b.length
  dsimp only [j] at cost lim
  omega

theorem long_read_at (ax : C.Axioms) (tau : C.τ=10) (side : C.S=10)
    {A L F K G P x rest w S d b a : List α}
    (inputPre : L++F++K++G <+: A) (sF : C.Side F) (sG : C.Side G)
    (word : A=P++x++rest) (pre : x <+: w) (mx : C.MaxOcc P w S)
    (hd : d∈C.Root) (fd : FracPower d w) (long : 11*d.length≤x.length)
    (startLo : L.length≤P.length) (startHi : P.length≤L.length+F.length+K.length+G.length)
    (ha : a∈C.Root) (hb : b∈C.Root) (tenth : FracPower b (GapMid.pw a 10)) (period : 9*a.length<b.length)
    {st z : ℕ} (sl : st<L.length) (za : z≤A.length) (rd : FracPower b (seg A st z))
    (big : 53*b.length≤z-st) (stream : S47.Short C 12 (seg A st L.length)) :
    ∃ U l j, L++F=U++[l] ∧ j≤K.length ∧ 3*j>104*b.length ∧ FracPower b ([l]++K.take j) ∧
      j=min (L.length+F.length+K.length) z-(L.length+F.length) ∧
      L.length+F.length-st<22*b.length := by
  let B := b.length+10*a.length
  have pos := (ax.root_primitive b hb).length_pos
  have lim := stop_recurrent ax tau side word pre mx hd fd long ha hb tenth (sl.trans_le startLo) rd
  have s₁ := piece ax hb rd (lo:=st) (hi:=L.length) rfl stream le_rfl
    ((List.prefix_append L F).trans ((List.prefix_append _ K).trans ((List.prefix_append _ G).trans inputPre))).length_le
  obtain ⟨tail,eqA⟩ := inputPre
  have lens := congrArg List.length eqA
  simp only [List.length_append] at lens
  have pieceBound (lo hi : ℕ) (D : List α) (sd : C.Side D) (ss : st≤lo) (ea : hi≤A.length)
      (sg : seg A lo hi=D) : min hi z-lo<B := by
    have f := S47.frac_sub rd (seg_sub A ss (Nat.min_le_right hi z))
    have sub : seg A lo (min hi z) <:+: D := sg ▸ seg_sub A le_rfl (Nat.min_le_left hi z)
    have c := recurrent_cost ax tau side ha hb tenth f (Or.inl ⟨D,sd,sub⟩)
    rwa [S71d.length_seg _ ((Nat.min_le_left hi z).trans ea)] at c
  have priceF := pieceBound L.length (L.length+F.length) F sF sl.le (by omega)
    (S71d.seg_eq (P:=L) (M:=F) (Q:=K++G++tail) (by rw [←eqA];simp only [List.append_assoc]) rfl rfl)
  have priceG := pieceBound (L.length+F.length+K.length) (L.length+F.length+K.length+G.length)
    G sG (by omega) (by omega) (S71d.seg_eq (P:=L++F++K) (M:=G) (Q:=tail) eqA.symm
      (by simp only [List.length_append]) (by simp only [List.length_append]))
  let j := min (L.length+F.length+K.length) z-(L.length+F.length)
  have len : j≤K.length := by dsimp only [j];omega
  have read : 3*j>104*b.length := by dsimp only [B,j] at *;omega
  have ne : L++F≠[] := by intro eq;have := congrArg List.length eq;simp only [List.length_append,List.length_nil] at this;omega
  let U := (L++F).dropLast
  let l := (L++F).getLast ne
  have endL : L++F=U++[l] := (List.dropLast_append_getLast ne).symm
  have hU := congrArg List.length endL
  simp only [List.length_append,List.length_singleton] at hU
  have slice : A=U++([l]++K.take j)++(K.drop j++G++tail) := by
    rw [←eqA,endL];simp only [List.append_assoc,←List.append_assoc (List.take j _) (List.drop j _) _,List.take_append_drop]
  have leF : L.length+F.length≤z := by dsimp only [j] at read;omega
  have price := sF
  have fF : FracPower b F := by
    have takeF : seg A L.length (L.length+F.length)=F := S71d.seg_eq (P:=L) (M:=F) (Q:=K++G++tail)
      (by rw [←eqA];simp only [List.append_assoc]) rfl rfl
    rw [←takeF];exact S47.frac_sub rd (seg_sub A sl.le leF)
  have f10 := S47.side_short ax sF b hb F (List.infix_refl _) fF
  rw [side] at f10
  refine ⟨U,l,j,endL,len,read,?_,rfl,by omega⟩
  rw [←GapMid.seg_eq slice]
  apply S47.frac_sub rd (seg_sub _ (by omega) ?_)
  simp only [List.length_append,List.length_singleton,List.length_take]
  dsimp only [j] at *
  omega

end BurnsideOdd.TenRows.UnpreparedAndEmpty
