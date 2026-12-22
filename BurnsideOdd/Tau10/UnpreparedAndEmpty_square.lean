import BurnsideOdd.Tau10.UnpreparedAndEmpty_guard

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open RankCtx GapMid S71 S47h

variable {α : Type*} {C : RankCtx α}

private theorem return_cut {α : Type*} {C : RankCtx α} (ax : C.Axioms)
    {c I G P S v L D₁ D₂ D₃ rem E₁ E₂ E₃ R : List α}
    (root : c ∈ C.Root) (pre : P=I++(List.replicate C.S c).flatten++G)
    (turn : C.Type2 P S v L D₁ D₂ D₃ rem E₁ E₂ E₃ R) :
    I.length<L.length ∧ I <+: L := by
  have a : L <+: P := ⟨D₁,turn.hL.symm⟩
  have b : I <+: P := ⟨(List.replicate C.S c).flatten ++ G, by simpa only [List.append_assoc] using pre.symm⟩
  have lim : I.length<L.length := by
    by_contra! bad
    obtain ⟨u,hu⟩ := List.prefix_of_prefix_length_le a b bad
    have eq := pre.symm.trans turn.hL
    rw [←hu] at eq
    have ext : u++((List.replicate C.S c).flatten++G)=D₁ :=
      List.append_cancel_left (by simpa only [List.append_assoc] using eq : L++(u++((List.replicate C.S c).flatten++G))=L++D₁)
    exact ax.side_runs _ ⟨_,_,_,turn.triD,Or.inl rfl⟩ _ root ⟨u,G,by simpa only [List.append_assoc] using ext⟩
  exact ⟨lim,List.prefix_of_prefix_length_le b a lim.le⟩

private theorem literal_return {α : Type*} {C : RankCtx α} (ax : C.Axioms)
    {P u v J K A A' h s w : List α}
    (sameBefore : P++u++K = A++h++s)
    (sameAfter : C.can (P++v++K) = A'++h++s)
    (inverse : C.can (A++w++s) = P++u++J) :
    C.can (A'++w++s) = C.can (P++v++J) := by
  let left : C.G := C.cls (P++v) * (C.cls (P++u))⁻¹
  let right : C.G := (C.cls (h++s))⁻¹ * C.cls (w++s)
  have lmul (D : List α) : C.cls (P++v++D) = left * C.cls (P++u++D) := by
    simp only [left,ax.cls_append,mul_inv_rev]
    group
  have rmul (D : List α) : C.cls (D++w++s) = C.cls (D++h++s) * right := by
    simp only [right,ax.cls_append,mul_inv_rev]
    group
  apply ax.can_eq_of_cls
  calc
    _ = C.cls (C.can (P++v++K)) * right := by rw [sameAfter,rmul]
    _ = left * (C.cls (P++u++K)*right) := by rw [ax.can_cls,lmul,mul_assoc]
    _ = left * C.cls (A++w++s) := by rw [sameBefore,←rmul]
    _ = left * C.cls (P++u++J) := by rw [←inverse,ax.can_cls]
    _ = _ := (lmul _).symm

theorem protected_square (ax : C.Axioms) (tau : C.τ=10) (side : C.S=10) (floor : 377≤C.n)
    {a b P z v J A G h S back H rawTail recvTail : List α}
    (root : a ∈ C.Root)
    (raw : C.can (P++v++(J++GapMid.pw a 10++rawTail)) = A++GapMid.pw a 10++rawTail)
    (ret : TurnG C ((P++z++J++GapMid.pw a 10++G)++h++S) H
      (P++z++J++GapMid.pw a 10++G) h S b back)
    (Hword : H=P++z++recvTail)
    (lower : (C.n-101)*b.length<h.length) (upper : h.length<(C.n-60)*b.length) :
    C.can (P++v++(J++GapMid.pw a 10++G++h++S)) = (A++GapMid.pw a 10++G)++h++S ∧
    TurnG C ((A++GapMid.pw a 10++G)++h++S) (C.can (P++v++recvTail)) (A++GapMid.pw a 10++G) h S b back ∧
    ∃ L d₁ d₂ d₃ rem e₁ e₂ e₃ R, C.Type2 (A++GapMid.pw a 10++G) S back L d₁ d₂ d₃ rem e₁ e₂ e₃ R ∧
      A.length<L.length ∧ A <+: L := by
  have moved := ax.can_mem (P++v++(J++GapMid.pw a 10++rawTail))
  rw [raw] at moved
  have first : A++GapMid.pw a C.τ++rawTail ∈ C.Can := by rwa [tau]
  have second : (P++z++J)++GapMid.pw a C.τ++(G++h++S) ∈ C.Can := by
    simpa only [tau,List.append_assoc] using ret.can
  have mixed : (A++GapMid.pw a 10++G)++h++S ∈ C.Can := by
    simpa only [List.append_assoc] using ax.ih_11 a root _ _ _ _ 10 (by omega) first second
  have cls := congrArg C.cls raw
  rw [ax.can_cls] at cls
  simp only [ax.cls_append,←mul_assoc,mul_left_inj] at cls
  have hit : C.can (P++v++(J++GapMid.pw a 10++G++h++S)) = (A++GapMid.pw a 10++G)++h++S := by
    rw [←ax.can_of_mem _ mixed]
    apply ax.can_eq_of_cls
    simp only [ax.cls_append,←mul_assoc,cls]
  have inv := Hword.symm.trans ret.hB
  have square := literal_return ax (u:=z) (J:=recvTail)
    (K:=J++GapMid.pw a 10++G++h++S) (P:=P) (v:=v) (h:=h) (s:=S)
    (A:=P++z++J++GapMid.pw a 10++G) (A':=A++GapMid.pw a 10++G)
    (by simp only [List.append_assoc]) hit inv.symm
  have ne : GapMid.pw a 10++G ≠ [] := by
    intro eq
    have e := congrArg List.length eq
    have := (ax.root_primitive _ root).length_pos
    simp only [List.length_append,length_pw,List.length_nil] at e
    omega
  have last : (A++GapMid.pw a 10++G).getLast? = (P++z++J++GapMid.pw a 10++G).getLast? := by
    rw [List.append_assoc A,List.append_assoc (P++z++J),
      List.getLast?_append_of_ne_nil _ ne,List.getLast?_append_of_ne_nil _ ne]
  have ⟨frac,left,right⟩ := maxOcc_iff_neighbours.mp ret.max
  have maxB : C.MaxOcc (A++GapMid.pw a 10++G) h S := maxOcc_iff_neighbours.mpr ⟨frac,fun x hx => left x (last ▸ hx),right⟩
  have bound := Nat.mul_le_mul_right b.length floor
  rw [Nat.sub_mul] at lower upper
  have comp := ret.compl.resolve_right (fun hi => by have := hi.length; omega)
  obtain ⟨L,d₁,d₂,d₃,rem,e₁,e₂,e₃,R,T⟩ := ax.lemma_4_25 b ret.root _ _ _ _ mixed maxB comp
    (by rw [tau]; omega) (by rw [tau]; omega)
  exact ⟨hit,⟨rfl,mixed,maxB,ret.root,ret.compl,square.symm⟩,L,d₁,d₂,d₃,rem,e₁,e₂,e₃,R,T,
    return_cut ax root (by rw [side]) T⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
