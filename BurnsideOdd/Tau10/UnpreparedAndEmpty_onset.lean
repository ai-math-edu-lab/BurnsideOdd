import BurnsideOdd.Tau10.UnpreparedAndEmpty_copies

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71c S71d GapMid S47h WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def Displayed (a : Layout w) (o : Bool) : Prop :=
  (beforeTail a o).length ∈ (TState.ofWord (ctxR s.val) 53 (a.operand o)).labels

theorem actual_onset_at (odd : n%2=1) (floor : 377≤n) (a : Layout w) (o : Bool)
    {P : Wd m} (display : P.length∈(TState.ofWord (ctxR s.val) 53 (a.operand o)).labels) {c d U : Wd m} {l : ℕ} (hc : c∈(ctxR s.val).Root)
    (pd : d <+: c) (many : 31≤l)
    (word : a.operand o=P++(GapMid.pw c l++d)++U)
    (mx : (ctxR s.val).MaxOcc (P) (GapMid.pw c l++d) U) :
    let C := ctxR s.val
    let u := GapMid.pw c l++d
    53*c.length≤u.length ∧ u.length+74*c.length≤n*c.length ∧
      ∃ v, C.IsCompl c u v ∧ TurnG C (a.operand o) (C.can (P++v++U)) P u U c v ∧
        74*c.length≤v.length := by
  let C := ctxR s.val
  let u := GapMid.pw c l++d
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have can : a.operand o∈(rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can := by
    cases o
    · exact a.ops.fixedA
    · exact inverse_fixed a odd floor
  obtain ⟨H,_⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val _ s.property.1 odd (by decide) floor can
  obtain ⟨u',P',S',occ,ord⟩ := OccAt.of_label ax H display
  have same := (C.maxOcc_eq_of_start occ.1 word occ.2.1 mx ord).2.1
  obtain ⟨b,hb,fb,price⟩ := occ.2.2
  rw [same] at fb price
  have fr := fracPower_block l pd
  have eq := ax.root_length_eq hb hc fb fr (by change 11*b.length≤_;omega)
  rw [←eq] at price
  have room := H.semi P u U c word mx hc fr price
  change u.length+74*c.length≤n*c.length at room
  have pos := (ax.root_primitive _ hc).length_pos
  have low : l<n := by
    by_contra! bad
    have := Nat.mul_le_mul_right c.length bad
    simp only [u,List.length_append,GapMid.length_pw] at room
    omega
  obtain ⟨t,ct⟩ := pd
  let tail := t++GapMid.pw c (n-(l+1))
  have pow : u++tail=GapMid.pw c n := by
    conv_rhs => rw [show n=(l+1)+(n-(l+1)) by omega,GapMid.pw_add,GapMid.pw_add]
    simp only [u,tail,GapMid.pw,List.replicate_one,List.flatten_cons,List.flatten_nil,List.append_nil,
      List.append_assoc,←ct]
  have comp : C.IsCompl c u (winv C.inv tail) := ⟨tail,pow,rfl⟩
  have mass := comp.length
  change u.length+_=n*c.length at mass
  exact ⟨price,room,_,comp,⟨word,H.can,mx,hc,Or.inl comp,rfl⟩,by omega⟩

theorem actual_onset (odd : n%2=1) (floor : 377≤n) (a : Layout w) (o : Bool)
    (display : Displayed a o) {c d U : Wd m} {l : ℕ} (hc : c∈(ctxR s.val).Root)
    (pd : d <+: c) (many : 31≤l)
    (word : a.operand o=beforeTail a o++(GapMid.pw c l++d)++U)
    (mx : (ctxR s.val).MaxOcc (beforeTail a o) (GapMid.pw c l++d) U) :
    let C := ctxR s.val
    let P := beforeTail a o
    let u := GapMid.pw c l++d
    53*c.length≤u.length ∧ u.length+74*c.length≤n*c.length ∧
      ∃ v, C.IsCompl c u v ∧ TurnG C (a.operand o) (C.can (P++v++U)) P u U c v ∧
        74*c.length≤v.length :=
  actual_onset_at odd floor a o display hc pd many word mx

theorem actual_inverse {α : Type*} {C : RankCtx α} (ax : C.Axioms)
    (tau : C.τ=10) (side : C.S=10) {W hit P u U c v : List α}
    (turn : TurnG C W hit P u U c v) (high : 53*c.length≤u.length)
    (room : u.length+74*c.length≤C.n*c.length) :
    ∃ L d₁ d₂ d₃ rem e₁ e₂ e₃ R pre x y post b back,
      C.Type2 P U v L d₁ d₂ d₃ rem e₁ e₂ e₃ R ∧ L++d₃=pre++x ∧ e₃++R=y++post ∧
      hit=pre++(x++rem++y)++post ∧ TurnG C hit W pre (x++rem++y) post b back ∧
      b.length=c.length ∧ 54*c.length<(x++rem++y).length ∧
      (x++rem++y).length+33*c.length<C.n*c.length := by
  obtain ⟨_,L,d₁,d₂,d₃,rem,e₁,e₂,e₃,R,ty,_,pre,x,y,post,b,back,le,re,word,_,ret,len,lb,ub⟩ :=
    S47i.cor_4_36 ax (by omega) turn (by rw [tau];omega) (by rw [tau];omega)
  rw [side] at lb ub
  exact ⟨L,d₁,d₂,d₃,rem,e₁,e₂,e₃,R,pre,x,y,post,b,back,ty,le,re,word,ret,len,by omega,by omega⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
