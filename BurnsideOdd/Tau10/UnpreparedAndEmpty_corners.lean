import BurnsideOdd.Tau10.UnpreparedAndEmpty_edge
import BurnsideOdd.Tau10.SlackRows_designated

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RankCtx RankR Ind S71 S71c S71d GapMid S47h RowConstruction WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem splice_corners (floor : 377≤n) {P z F d T G h R M B g N c v : Wd m}
    (hd : d∈(ctxR s.val).Root) (hc : c∈(ctxR s.val).Root)
    (cv : (ctxR s.val).IsCompl c z v) (big : 11*c.length≤z.length)
    (room : z.length+31*c.length≤n*c.length)
    (raw : (ctxR s.val).HatOcc P z (F++GapMid.pw d 10++T) B g (N++GapMid.pw d 10++T))
    (nn : N≠[]) (left : M=B++g++N)
    (hit : (P++z++F++GapMid.pw d 10++G)++h++R ∈ (ctxR s.val).Can)
    (mz : (ctxR s.val).MaxOcc P z (F++GapMid.pw d 10++(G++h++R)))
    (mh : (ctxR s.val).MaxOcc (P++z++F++GapMid.pw d 10++G) h R) :
    let C := ctxR s.val
    let H := GapMid.pw d 10
    let S := F++H++(G++h++R)
    C.can (P++v++S)=(M++H++G)++h++R ∧ C.MaxOcc (M++H++G) h R ∧
      C.HatOcc P z S B g (N++H++(G++h++R)) := by
  let C := ctxR s.val
  let H := GapMid.pw d 10
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have old := TC.hatOcc_word_eq ax hc cv big raw
  have eq : C.can (P++v++(F++H++T))=M++H++T := by
    simpa only [left,H,List.append_assoc] using old
  have can₁ : M++H++T ∈ C.Can := eq ▸ ax.can_mem _
  have can₂ : (P++z++F)++H++(G++h++R) ∈ C.Can := by
    simpa only [List.append_assoc,H] using hit
  have mixed := ax.ih_11 d hd _ _ _ _ 10 (by exact le_rfl) can₁ can₂
  have cls := congrArg C.cls eq
  dsimp only [C] at cls
  rw [ax.can_cls] at cls
  simp only [ax.cls_append,←mul_assoc,mul_left_inj] at cls
  have word : C.can (P++v++(F++H++(G++h++R)))=(M++H++G)++h++R := by
    rw [←ax.can_of_mem _ (show (M++H++G)++h++R ∈ C.Can by simpa only [H,List.append_assoc] using mixed)]
    apply ax.can_eq_of_cls
    simp only [ax.cls_append,←mul_assoc,cls]
  have ne : H++G≠[] := by
    have p := (ax.root_primitive _ hd).length_pos
    intro nil
    have len := congrArg List.length nil
    simp only [H,List.length_append,GapMid.length_pw,List.length_nil] at len;omega
  have m : C.MaxOcc (M++H++G) h R := by
    obtain ⟨f,l,r⟩ := maxOcc_iff_neighbours.mp mh
    apply maxOcc_iff_neighbours.mpr
    refine ⟨f,?_,r⟩
    intro x hx
    apply l x
    change (P++z++F++H++G).getLast?=some x
    rw [List.append_assoc (P++z++F),List.getLast?_append_of_ne_nil _ ne]
    rwa [List.append_assoc M,List.getLast?_append_of_ne_nil _ ne] at hx
  have copy := raw
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,gm⟩ := copy
  have keep : C.MaxOcc B g (N++H++(G++h++R)) := by
    obtain ⟨f,l,r⟩ := maxOcc_iff_neighbours.mp gm
    refine maxOcc_iff_neighbours.mpr ⟨f,l,fun x hx => r x ?_⟩
    simpa only [List.append_assoc,List.head?_append_of_ne_nil _ nn] using hx
  refine ⟨word,m,SlackRows.designated_hat floor hc cv big room (by simpa only [List.append_assoc,H] using hit)
    mz raw ?_ keep⟩
  simpa only [left,List.append_assoc,H] using word

end BurnsideOdd.TenRows.UnpreparedAndEmpty
