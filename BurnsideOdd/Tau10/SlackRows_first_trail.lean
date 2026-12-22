import BurnsideOdd.Tau10.SlackRows_signed_high

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR GapMid EqualityRows WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem first_trail {cuts : ProductCuts w} {A B : Wd m} (c : EqualityRows.Ordinary cuts A B)
    (a : Face s cuts.X c.P c.b c.center) (e : Extension a) (f : FactorTurn s A c.P c.x c.b)
    (odd : n%2=1) (floor : 377≤n) (fixed : A∈(rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can)
    (pre : a.pre=c.armL++c.sideL) (trim : a.trim++P719.dQ c.D₃ c.D₁ c.D₂=c.D₂)
    (small : a.trim.length<10*c.b.length) (short : (e.back++c.center++e.front).length<12*c.b.length)
    (L : f.L=cuts.left) (D : f.D₂=c.D₂) (E : f.D₃=c.D₃) :
    ∃ T, e.back++c.center++e.front <+: T ∧
      e.rayLeft++T=(GapMid.pw (inverseWord s c.b) 40++f.D₂)++f.M ∧
      e.left++T=(f.L++f.D₃)++f.M ∧ f.W=(e.left++T)++(f.E₃++f.R) := by
  let Z := P719.dQ c.D₃ c.D₁ c.D₂
  let T := e.back++Z++f.M
  let pad := GapMid.pw (inverseWord s c.b) 40
  let I := e.back++c.center++e.front
  have word : e.left++T=(f.L++f.D₃)++f.M := by
    rw [L,E];change e.left++(e.back++Z++f.M)=(cuts.left++c.D₃)++f.M
    calc
      _ = (a.pre++Z)++f.M := by rw [e.nearX];simp only [List.append_assoc]
      _ = _ := by rw [pre];conv_rhs => rw [P719.decomp c.D₃ c.D₁ c.D₂]
                  simp only [EqualityRows.Ordinary.armL,EqualityRows.Ordinary.sideL,Z,List.append_assoc]
  have ray : e.rayLeft++T=(pad++f.D₂)++f.M := by
    calc
      _ = (e.rayLeft++e.back)++(Z++f.M) := by simp only [T,List.append_assoc]
      _ = _ := by rw [←e.nearRay,D,←trim];simp only [Z,pad,List.append_assoc]
  have long := (factor_lengths f odd floor fixed).2.2
  have le : I.length≤T.length := by simp only [I,T,List.length_append] at short ⊢;omega
  have iR : e.rayLeft++I <+: GapMid.pw (inverseWord s c.b) (40+n) :=
    ⟨e.rayRight,by simp only [I,e.rayWord,List.append_assoc]⟩
  have tR : e.rayLeft++T <+: GapMid.pw (inverseWord s c.b) (40+n) := by
    rw [ray,GapMid.pw_add,List.append_assoc]
    exact (List.prefix_append_right_inj pad).mpr ((show f.D₂++f.M <+: f.v from f.two.hv ▸ List.prefix_append _ _).trans ⟨_,f.negative.append_winv⟩)
  have sub := List.prefix_of_prefix_length_le iR tR (by simp [le])
  refine ⟨T,(List.prefix_append_right_inj _).mp sub,ray,word,?_⟩
  rw [word,f.turn.hB,f.two.hres];simp only [List.append_assoc]

end BurnsideOdd.TenRows.SlackRows
