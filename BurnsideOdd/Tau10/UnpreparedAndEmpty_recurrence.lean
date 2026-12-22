import BurnsideOdd.Tau10.UnpreparedAndEmpty_period

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C WindowBranches

variable {α : Type*} {C : RankCtx α}

private theorem recurrent {b x y : List α} (pos : 0<b.length)
    (fx : FracPower b x) (fy : FracPower b y) (room : b.length+x.length≤y.length) : x <:+: y := by
  obtain ⟨t,xt⟩ := fx.letters
  obtain ⟨s,ys⟩ := fy.letters
  obtain ⟨i,lt,ph⟩ := exists_phase pos s t
  apply infix_of_getElem (o:=i) (by omega)
  intro j hj
  rw [xt j hj,ys (i+j) (by omega)]
  apply pw_congr
  rw [←Nat.add_assoc,Nat.add_mod (s+i) j,ph,←Nat.add_mod t j]

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem donor_tenth (floor : 377≤n) (row : RealizedRow w true) (e : ℕ)
    (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e)) (r : Bool)
    {b : Wd m} (loc : Located row.a r b) :
    ∃ a ∈ (ctxR s.val).Root, a.length=(w.a₀++w.a₁).length ∧ FracPower b (GapMid.pw a 10) := by
  obtain ⟨_,fg⟩ := donor_gap floor row e key r loc
  let a := w.a₀++w.a₁
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have root : a ∈ (ctxR s.val).Root := w.pre.2.2.1.1
  have mark : w.mark=GapMid.pw a 10++w.a₀ := by change GapMid.pw _ w.mm++_= _;rw [row.ten]
  cases r
  · exact ⟨a,root,rfl,S47.frac_sub fg ((mark ▸ (List.prefix_append _ _).isInfix).trans
      (List.prefix_append w.mark w.G).isInfix)⟩
  · have f : FracPower (FreeGroup.invRev b) (GapMid.pw a 10) := S47.frac_sub fg
        ((mark ▸ (List.prefix_append _ _).isInfix).trans (List.suffix_append w.G w.mark).isInfix)
    refine ⟨FreeGroup.invRev a,by simpa only [ctxR_winv] using ax.root_inv _ root,FreeGroup.invRev_length,?_⟩
    have g := fracPower_invRev f
    rw [FreeGroup.invRev_invRev,←ctxR_winv s.val (GapMid.pw a 10),GapMid.winv_pw] at g
    simpa only [ctxR_winv] using g

theorem recurrent_cost (ax : C.Axioms) (tau : C.τ=10) (side : C.S=10)
    {a b x : List α} (ha : a∈C.Root) (hb : b∈C.Root) (tenth : FracPower b (GapMid.pw a 10))
    (fx : FracPower b x)
    (whereRead : (∃ D, C.Side D ∧ x <:+: D) ∨
      ∃ Y q p Z d, C.MaxOcc (Y++q) (x++p) Z ∧ q≠[] ∧ d∈C.Root ∧
        FracPower d (x++p) ∧ FracPower b (q++x)) : x.length<b.length+10*a.length := by
  by_contra! large
  have hit := recurrent (ax.root_primitive b hb).length_pos tenth fx (by simpa only [GapMid.length_pw] using large)
  rcases whereRead with ⟨D,sd,sub⟩ | ⟨Y,q,p,Z,d,mx,qn,hd,df,bf⟩
  · apply ax.side_runs D sd a ha
    rw [side]
    exact hit.trans sub
  · have dx := S47.frac_sub df (List.prefix_append x p).isInfix
    have dt := S47.frac_sub dx hit
    have upper : d.length<10*a.length := length_lt_of_cor_4_6
      (fun j => by simpa only [tau] using ax.cor_4_6 a ha _ (ax.root_rotate d hd j)) dt
    by_cases eq : b.length=d.length
    · have := ax.overlap_lt_left_eqlen mx qn df hb bf eq
      omega
    · have ne (j : ℕ) : d≠b.rotate j := by
        intro rot;apply eq;simp only [rot,List.length_rotate]
      obtain ⟨_,segment⟩ := fx
      have := remark_7_2_length (ax.root_primitive b hb) (ax.root_primitive d hd) ne segment dx
      omega

end BurnsideOdd.TenRows.UnpreparedAndEmpty
