import BurnsideOdd.Tau10.UnpreparedAndEmpty_facing

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RankCtx S71 GapMid S47h

variable {α : Type*} {C : RankCtx α}

private theorem same_max {L f g S T : List α} (left : C.MaxOcc L f S) (right : C.MaxOcc L g T)
    (word : f++S=g++T) : f=g := by
  rcases List.append_eq_append_iff.mp word with ⟨p,lg,rs⟩ | ⟨p,lf,rt⟩
  · have np := (left.2 [] p L T (by simp) rs (by simpa only [List.nil_append,←lg] using right.1)).2
    simpa [np] using lg.symm
  · have np := (right.2 [] p L S (by simp) rt (by simpa only [List.nil_append,←lf] using left.1)).2
    simpa [np] using lf

theorem square_hats (ax : C.Axioms) (tau : C.τ=10) (side : C.S=10) (floor : 377≤C.n)
    {a b P z J G h post back H rawTail recvTail : List α} (ha : a∈C.Root)
    (ret : TurnG C ((P++z++J++GapMid.pw a 10++G)++h++post) H
      (P++z++J++GapMid.pw a 10++G) h post b back)
    (hword : H=P++z++recvTail) (low : (C.n-101)*b.length<h.length) (high : h.length<(C.n-60)*b.length)
    {t rawP rawHat rawS hostP hostHat hostS B : List α} (ht : t∈C.Root) (fz : FracPower t z)
    (big : 11*t.length≤z.length) (room : z.length+31*t.length≤C.n*t.length)
    (raw : C.HatOcc P z (J++GapMid.pw a 10++rawTail) rawP rawHat rawS)
    (host : C.HatOcc P z recvTail hostP hostHat hostS)
    (kept : rawS=B++GapMid.pw a 10++rawTail) (blocker : B≠[]) :
    rawP=hostP ∧ rawHat=hostHat := by
  have start : rawP=hostP := TC.hat_same_start (x:=[]) (k:=z) (y:=[]) (y₂:=[]) ax ht
    (by simpa using fz) (by rwa [tau]) (by simpa [tau,side] using room)
    (by simpa [tau,side] using room) (by simpa using raw) (by simpa using host)
  subst hostP
  obtain ⟨c,v,hc,cv,form⟩ := host.word
  have len := ax.root_length_eq ht hc fz cv.fracPower (by rwa [tau])
  have eq := TC.hatOcc_word_eq ax hc cv (by rw [tau,len];exact big) raw
  have rawWord : C.can (P++v++(J++GapMid.pw a 10++rawTail))=
      (rawP++rawHat++B)++GapMid.pw a 10++rawTail := by simpa only [kept,List.append_assoc] using eq
  obtain ⟨_,ret',L,d₁,d₂,d₃,rest,e₁,e₂,e₃,R,ty,_,⟨tail,ext⟩⟩ :=
    protected_square ax tau side floor ha rawWord ret hword low high
  let T := B++(tail++d₃++rest++e₃++R)
  have join : rawHat++T=hostHat++hostS := by
    have old := ret'.hB.trans ty.hres
    rw [form,←ext] at old
    apply List.append_cancel_left (as:=rawP)
    simpa only [T,List.append_assoc] using old.symm
  have sameHead : T.head?=rawS.head? := by
    simp only [T,kept,List.append_assoc,List.head?_append_of_ne_nil _ blocker]
  have rawMax : C.MaxOcc rawP rawHat rawS := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,x⟩ := raw;exact x
  have hostMax : C.MaxOcc rawP hostHat hostS := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,x⟩ := host;exact x
  have ⟨is,left,right⟩ := maxOcc_iff_neighbours.mp rawMax
  exact ⟨rfl,same_max (maxOcc_iff_neighbours.mpr ⟨is,left,fun l eq => right l (sameHead ▸ eq)⟩) hostMax join⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
