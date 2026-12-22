import BurnsideOdd.Tau10.UnpreparedAndEmpty_ray

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open RankCtx S71 S71b S71c S71d GapMid S47h

variable {α : Type*} {C : RankCtx α}

private theorem shift_copy (c : List α) {n x z k : ℕ} (bound : x+z+k*c.length ≤ n*c.length) :
    L519.seg (GapMid.pw c n) (x+k*c.length) z = L519.seg (GapMid.pw c n) x z := by
  have h := LayLarge.seg_pw_shift c k x (x+z) (by omega) bound
  simpa only [S71d.seg,L519.seg,List.drop_take,show x+z+k*c.length-(x+k*c.length)=z by omega,
    Nat.add_sub_cancel_left] using h

private theorem on_prefix {A B : List α} {x z : ℕ} (pre : A <+: B) (room : x+z≤A.length) :
    L519.seg B x z=L519.seg A x z := by
  obtain ⟨t,eq⟩ := pre
  rw [←eq,L519.seg_append_left room]

theorem displaced_copies_reserve (ax : C.Axioms) (side : C.S=10) (floor : 377≤C.n)
    {c d U P v W K L d₁ d₂ d₃ rem e₁ e₂ e₃ R : List α} {m x : ℕ} {u : List α}
    (hc : c ∈ C.Root) (reserve : 74*c.length≤v.length) (many : 31≤m)
    (word : W=P++(GapMid.pw c m++d)++U)
    (comp : C.IsCompl c u v)
    (ty : C.Type2 P U v L d₁ d₂ d₃ rem e₁ e₂ e₃ R)
    (first : L519.seg v x K.length=K) (ends : x+K.length<22*c.length)
    (kl : K.length≤10*c.length) :
    ∃ I J hostL hostR before after,
      v.take x=I ∧ (winv C.inv W)=hostL++K++(J++K++hostR) ∧
      rem=before++K++after ∧ d₂++before=I++K++J ∧
      before≠[] ∧ after≠[] := by
  let b := winv C.inv c
  let p := c.length
  let z := x+12*p
  let width := 12*p+K.length
  have bp : b.length=p := winv_length ..
  have pos : 0<p := (ax.root_primitive _ hc).length_pos
  have vpre : v <+: GapMid.pw b C.n := ⟨_,comp.append_winv⟩
  have ⟨dl,er,vl⟩ := ax.cost_sides hc comp ty
  rw [side] at dl er
  have big := Nat.mul_le_mul_right c.length floor
  change d₂.length<10*p at dl
  change e₁.length<10*p at er
  change x+K.length<22*p at ends
  change K.length≤10*p at kl
  change 74*p≤v.length at reserve
  change 377*p≤C.n*p at big
  have room : z+K.length<v.length-e₁.length := by dsimp [z];omega
  have zroom : x+width≤v.length := by dsimp [width,z] at *;omega
  have second : L519.seg v z K.length=K := by
    apply Eq.trans _ first
    rw [←on_prefix vpre (by omega : z+K.length≤v.length),←on_prefix vpre (by omega : x+K.length≤v.length)]
    change L519.seg (GapMid.pw b C.n) (x+12*p) K.length=_
    rw [←bp]
    apply shift_copy
    rw [bp];dsimp [z] at room;omega
  let g := 12*p-K.length
  let J := L519.seg v (x+K.length) g
  have chunks : L519.seg v x width=K++J++K := by
    have gap : K.length+g=12*p := by dsimp [g];omega
    change L519.seg v x (12*p+K.length)=_
    conv_lhs => rw [←gap,L519.seg_add,L519.seg_add]
    simp only [first,gap,←show z=x+12*p from rfl,second,J]
  have inside : L519.seg v x width <:+: GapMid.pw b m := by
    let o := x%p
    have small : o<p := Nat.mod_lt _ pos
    have div : o+(x/p)*p=x := by simpa only [Nat.mul_comm (x/p)] using Nat.mod_add_div x p
    have shift := shift_copy b (n:=C.n) (x:=o) (k:=x/p) (z:=width) (by rw [bp];omega)
    rw [bp,div] at shift
    have bound : o+width≤31*p := by dsimp [width];omega
    have head (N : ℕ) (ge : 31≤N) : GapMid.pw b 31 <+: GapMid.pw b N :=
      ⟨GapMid.pw b (N-31),by rw [←GapMid.pw_add,show 31+(N-31)=N by omega]⟩
    rw [←on_prefix vpre zroom,shift,on_prefix (head _ (by omega)) (by rwa [GapMid.length_pw,bp])]
    exact (L519.seg_infix _ _ _).trans (head m many).isInfix
  have host : GapMid.pw b m <:+: winv C.inv W := by
    rw [word];simp only [winv_append,GapMid.winv_pw,List.append_assoc]
    exact ⟨winv C.inv U++winv C.inv d,winv C.inv P,by simp only [b,List.append_assoc]⟩
  obtain ⟨hostL,hostR,whole⟩ := (chunks ▸ inside).trans host
  let before := rem.take (z-d₂.length)
  let after := rem.drop (z-d₂.length+K.length)
  have start : d₂.length<z := by dsimp [z];omega
  have span : z-d₂.length+K.length<rem.length := by omega
  have saved := second
  rw [ty.hv,L519.seg_append_left (by rw [List.length_append];omega),L519.seg_append_right start.le] at saved
  have rest : rem=before++K++after := by
    simpa only [saved,before,after] using L519.seg_split (W:=rem) span.le
  have earlier : d₂++before=v.take z := by
    rw [ty.hv,List.take_append_of_le_length (by rw [List.length_append];omega),
      List.take_append,List.take_of_length_le start.le]
  have eq : v.take z=v.take x++K++J := by
    have step₁ := L519.take_add_seg v x K.length
    have step₂ := L519.take_add_seg v (x+K.length) g
    rw [first] at step₁
    have endp : x+K.length+g=z := by dsimp [g,z];omega
    dsimp only [J]
    rw [step₁,step₂,endp]
  exact ⟨v.take x,J,hostL,hostR,before,after,rfl,by simpa only [List.append_assoc] using whole.symm,
    rest,earlier.trans eq,fun nil => by
      have := congrArg List.length nil;simp only [before,List.length_take,List.length_nil] at this;omega,
    fun nil => by have := congrArg List.length nil;simp only [after,List.length_drop,List.length_nil] at this;omega⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
