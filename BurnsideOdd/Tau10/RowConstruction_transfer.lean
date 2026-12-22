import BurnsideOdd.Tau10.RowConstruction_partition

namespace BurnsideOdd.TenRows.RowConstruction

open WindowBranches RankCtx RankR Ind S71 S71c S71d GapMid RunCls Sp12C Sp12E

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  (a : Layout w)

private theorem prefix_read {α : Type*} {X Y P : List α} (hx : P <+: X) (hy : P <+: Y)
    {l r : ℕ} (endp : r ≤ P.length) : seg X l r = seg Y l r := by
  obtain ⟨x,eq⟩ := hx
  obtain ⟨y,eq'⟩ := hy
  simp only [seg,← eq,← eq',List.take_append_of_le_length endp]

theorem raw_read {x y : ℕ} (near : a.cuts.raw ≤ x) (xy : x ≤ y) (far : y ≤ a.cuts.rawEnd) :
    seg (output w) x y =
      seg a.cuts.X (a.cuts.pp+(x-a.cuts.raw)) (a.cuts.pp+(y-a.cuts.raw)) := by
  obtain ⟨_,st,_⟩ := a.cuts.win.1.2.2.2.1
  obtain ⟨_,endp,pq,qend,_⟩ := st.1
  change a.cuts.s₃ ≤ (output w).length at endp
  have eq := a.copy
  have len : a.cuts.pp + (a.cuts.rawEnd - a.cuts.raw) = a.cuts.qq := by
    unfold ProductCuts.rawEnd; omega
  have cap : a.cuts.rawEnd ≤ (output w).length := by have := a.endSide; omega
  have aligned := L718.seg_aligned (g:=a.cuts.pp) cap
    (by unfold ProductCuts.rawEnd; omega) (by rwa [len]) (by rwa [len]) (ℓ:=y-x) near (by omega)
  rwa [show x+(y-x)=y by omega,show a.cuts.pp+(x-a.cuts.raw)+(y-x)=a.cuts.pp+(y-a.cuts.raw) by omega] at aligned

private theorem input_arms :
    a.bd 1 = project a.cuts a.p.near.length ∧
    a.bd 5 = project a.cuts (a.cuts.X.length-a.p.far.length) ∧
    a.p.near <+: a.cuts.X ∧ a.p.far <:+ a.cuts.X := by
  have eq := a.spell
  simp only [Spelling.words,List.flatten_cons,List.flatten_nil,List.append_nil] at eq
  have len := congrArg List.length eq
  simp only [List.length_append] at len
  refine ⟨by simp [Layout.bd,Spelling.words],?_,⟨_,eq.symm⟩,?_⟩
  · unfold Layout.bd
    congr 1
    simp [Spelling.words]
    omega
  · exact ⟨a.p.near++a.p.side₁++a.p.ordinary++a.p.side₂++a.p.forward,
      by simpa only [List.append_assoc] using eq.symm⟩

theorem arm_read (r fixed : Bool) {x y : ℕ}
    (left : (a.arm r).lo ≤ x) (pos : x < y) (right : y ≤ (a.arm r).hi) :
    let A := a.arm r
    let O := a.armOrigin r
    let Z := if fixed then a.operand r else a.rawWord r
    (if r then FreeGroup.invRev (seg (output w) x y) else seg (output w) x y) =
      seg Z (O + (if r then A.hi-y else x-A.lo)) (O + (if r then A.hi-x else y-A.lo)) := by
  obtain ⟨b0,b6⟩ := bd_ends a
  obtain ⟨b1,b5,pref,suff⟩ := input_arms a
  obtain ⟨_,st,_⟩ := a.cuts.win.1.2.2.2.1
  obtain ⟨_,_,pq,qend,_⟩ := st.1
  cases r
  · change visible w (a.bd 0) ≤ x at left
    change y ≤ visible w (a.bd 1) at right
    have a0 : a.cuts.raw ≤ a.bd 1 := by rw [← b0]; exact bd_mono a (by decide : 0≤1)
    rw [b0] at left
    have v0 : a.cuts.raw ≤ visible w a.cuts.raw := by unfold visible at *; omega
    have v1 : y ≤ a.bd 1 := by unfold visible at *; omega
    have far : a.bd 1 ≤ a.cuts.rawEnd := by rw [← b6]; exact bd_mono a (by decide : 1≤6)
    have read := raw_read a (v0.trans left) pos.le (v1.trans far)
    have upper : a.cuts.pp+(y-a.cuts.raw) ≤ a.p.near.length := by
      rw [b1] at v1
      unfold project at v1
      omega
    change seg (output w) x y = seg (if fixed then a.ops.A else a.cuts.X) _ _
    have endpoints (z : ℕ) (hz : visible w a.cuts.raw ≤ z) :
        a.armOrigin false + (z-(a.arm false).lo) = a.cuts.pp+(z-a.cuts.raw) := by
      change a.cuts.pp + (visible w (a.bd 0)-a.cuts.raw) + (z-visible w (a.bd 0)) = _
      rw [b0]; omega
    simp only [Bool.false_eq_true,ite_false]
    rw [endpoints x left,endpoints y (left.trans pos.le),read]
    cases fixed
    · rfl
    · exact prefix_read pref a.sharedL upper
  · change visible w (a.bd 5) ≤ x at left
    change y ≤ visible w (a.bd 6) at right
    rw [b6] at right
    have ord : a.bd 5 ≤ a.cuts.rawEnd := by rw [← b6]; exact bd_mono a (by decide : 5≤6)
    have v5 : a.bd 5 ≤ x := by unfold visible at *; omega
    have v6 : visible w a.cuts.rawEnd ≤ a.cuts.rawEnd := by unfold visible at *; omega
    have lower : a.cuts.raw ≤ a.bd 5 := by rw [← b0]; exact bd_mono a (by decide : 0≤5)
    have read := raw_read a (lower.trans v5) pos.le (right.trans v6)
    have endbound : a.cuts.pp + (visible w a.cuts.rawEnd-a.cuts.raw) ≤ a.cuts.X.length := by
      unfold ProductCuts.rawEnd at v6 ⊢; omega
    have toward : a.cuts.X.length-a.p.far.length ≤ a.cuts.pp+(x-a.cuts.raw) := by
      rw [b5] at v5
      unfold project at v5
      have last : x < a.cuts.rawEnd := pos.trans_le (right.trans v6)
      unfold ProductCuts.rawEnd at last
      omega
    have eps (z : ℕ) (zl : a.cuts.raw ≤ z) (zr : z ≤ visible w a.cuts.rawEnd) :
        a.armOrigin true + ((a.arm true).hi-z) = a.cuts.X.length-(a.cuts.pp+(z-a.cuts.raw)) := by
      change a.cuts.X.length-(a.cuts.pp+(visible w (a.bd 6)-a.cuts.raw)) + (visible w (a.bd 6)-z) = _
      rw [b6]; omega
    change FreeGroup.invRev (seg (output w) x y) = seg
      (if fixed then FreeGroup.invRev a.ops.B else FreeGroup.invRev a.cuts.X) _ _
    have zx := lower.trans v5
    simp only [ite_true]
    rw [eps y (zx.trans pos.le) right,eps x zx (pos.le.trans right),read]
    let V := a.cuts.X
    have rev := LayLarge.seg_winv (ctxR s.val).inv V
      (i:=V.length-(a.cuts.pp+(y-a.cuts.raw))) (j:=V.length-(a.cuts.pp+(x-a.cuts.raw)))
      (by omega) (by omega)
    have lx : V.length-(V.length-(a.cuts.pp+(x-a.cuts.raw))) = a.cuts.pp+(x-a.cuts.raw) := by
      dsimp [V]; omega
    have ly : V.length-(V.length-(a.cuts.pp+(y-a.cuts.raw))) = a.cuts.pp+(y-a.cuts.raw) := by
      dsimp [V]; omega
    rw [lx,ly,ctxR_winv,ctxR_winv] at rev
    rw [← rev]
    cases fixed
    · rfl
    · have ip {L H : Wd m} (hh : L <:+ H) : FreeGroup.invRev L <+: FreeGroup.invRev H := by
        obtain ⟨u,hu⟩ := hh
        rw [← hu,FreeGroup.invRev_append]; exact List.prefix_append _ _
      exact prefix_read (ip suff) (ip a.sharedR) (by rw [FreeGroup.invRev_length]; dsimp [V]; omega)

end BurnsideOdd.TenRows.RowConstruction
