import BurnsideOdd.Tau10.SlackRows_inverse

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind GapMid WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem same_at_start {α : Type*} {C : RankCtx α} {P u v S T : List α}
    (eu : u++S=v++T) (mu : C.MaxOcc P u S) (mv : C.MaxOcc P v T) : u=v ∧ S=T := by
  have one {u v S T : List α} (eq : u++S=v++T) (a : C.MaxOcc P u S)
      (b : C.MaxOcc P v T) (le : u.length≤v.length) : u=v := by
    obtain ⟨K,e⟩ := List.prefix_of_prefix_length_le (List.prefix_append u S)
      (show v <+: u++S from eq ▸ List.prefix_append v T) le
    have ss : S=K++T := List.append_cancel_left (as:=u) (by simpa [←e,List.append_assoc] using eq)
    have frac : C.IsFrac ([]++u++K) := by simpa [e] using b.1
    have empty := (a.2 [] K P T (by simp) ss frac).2
    simpa [empty] using e
  have e := (le_total u.length v.length).elim (one eu mu mv) (fun h => (one eu.symm mv mu h).symm)
  subst v
  exact ⟨rfl,List.append_cancel_left eu⟩

theorem designated_hat {P u S J a v B hat V U : Wd m} (floor : 377≤n)
    (root : a∈(ctxR s.val).Root) (comp : (ctxR s.val).IsCompl a u v)
    (long : 11*a.length≤u.length) (room : u.length+31*a.length≤n*a.length)
    (old : P++u++J ∈ (ctxR s.val).Can) (mx : (ctxR s.val).MaxOcc P u J)
    (raw : (ctxR s.val).HatOcc P u S B hat V)
    (word : (ctxR s.val).can (P++v++J)=B++hat++U) (held : (ctxR s.val).MaxOcc B hat U) :
    (ctxR s.val).HatOcc P u J B hat U := by
  let C := ctxR s.val
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨D,z,T,h⟩ := ax.hatOcc_exists old mx root comp.fracPower long
    (by change u.length+2*(10*a.length)≤n*a.length;omega)
  have pre : B=D := TC.hat_same_start (x:=[]) (k:=u) (y:=[]) (y₂:=[]) ax root
    (by simpa using comp.fracPower) long (by simpa [ctxR_S,ctxR_τ,ctxR_n] using room) (by simpa [ctxR_S,ctxR_τ,ctxR_n] using room)
    (by simpa using raw) (by simpa using h)
  subst D
  have same := word.symm.trans (TC.hatOcc_word_eq ax root comp long h)
  have eq : hat++U=z++T := List.append_cancel_left (as:=B) (by simpa only [List.append_assoc] using same)
  have keep := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,other⟩ := h
  obtain ⟨rfl,rfl⟩ := same_at_start eq held other
  assumption

end BurnsideOdd.TenRows.SlackRows
