import BurnsideOdd.Tau10.RowConstruction_joint
import BurnsideOdd.Tau10.RowConstruction_budget

namespace BurnsideOdd.TenRows.RowConstruction

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E S47h WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {a : Layout w}

theorem seam_reserve (h : PrepInput a.cuts a.ops) (B : ℕ)
    (price : n*h.a.length ≤ h.u.length + B*h.a.length) :
    ((n:ℚ)/2-71-B)*h.a.length < h.x.length ∧
    ((n:ℚ)/2-71-B)*h.a.length < h.y.length := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ha,fu,_,eq,short,_,lx,ly,_⟩ := h.seam
  have q := short _ ha _ (List.infix_refl _) (S47.frac_sub fu ⟨h.x,h.y,eq.symm⟩)
  have len := congrArg List.length eq
  simp only [List.length_append] at len
  have core : (h.core.length : ℚ) < 40*h.a.length := by exact_mod_cast q
  have input : (h.u.length : ℚ) = h.x.length+h.core.length+h.y.length := by exact_mod_cast len
  have bound : (n:ℚ)*h.a.length ≤ h.u.length+(B:ℚ)*h.a.length := by exact_mod_cast price
  constructor <;> nlinarith

theorem ends_eleven (floor : 377 ≤ n) (h : PrepInput a.cuts a.ops)
    (d : n*h.a.length ≤ h.u.length+53*h.a.length) :
    11*h.a.length ≤ h.x.length ∧ 11*h.a.length ≤ h.y.length := by
  obtain ⟨l,r⟩ := seam_reserve h 53 d
  have prod : (377 : ℚ)*h.a.length ≤ (n:ℚ)*h.a.length :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast floor) (Nat.cast_nonneg _)
  have lx : (11:ℚ)*h.a.length ≤ h.x.length := by nlinarith
  have ly : (11:ℚ)*h.a.length ≤ h.y.length := by nlinarith
  exact ⟨by exact_mod_cast lx,by exact_mod_cast ly⟩

theorem empty4_readers (floor : 377 ≤ n) (sp : PreparedSpelling a.cuts a.ops a.p true) :
    ¬ (Reader (ctxR s.val) a.ops.A a.p.near ∧
       Reader (ctxR s.val) (FreeGroup.invRev a.ops.B) (FreeGroup.invRev a.p.far)) := by
  obtain ⟨h,br⟩ := sp
  rcases br with ⟨bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
    ⟨pre,d,e,ρ,left,mid,spell,_,_,_,large,small,pc,flag,_⟩
  · contradiction
  · contradiction
  obtain ⟨rfl,rfl⟩ := flag.mp rfl
  simp only [List.nil_append,List.append_nil] at mid pc
  have rs := h.seam.2.2.2.2.2.2.2.2.2.2.2.2.1
  have eq : a.p.near=a.cuts.left ∧ a.p.far=a.cuts.right := by rw [spell]; exact ⟨rfl,rfl⟩
  rw [eq.1,eq.2]
  intro ⟨rl,rr⟩
  rcases pc with ⟨_,_,_,_,_,_,_,bad,_⟩ | ⟨_,e',d₁,d₂,d₃,e₁,e₂,td,te,p,loss⟩
  · exact bad rfl
  rcases loss with short | ⟨K,s',eqK,suf,right,bound,maxK⟩
  · have b : ShapeB4 (ctxR s.val) h.P a.cuts.left a.cuts.middle a.cuts.right h.u h.S h.a h.v
        [] [] e [] := ⟨pre,e',d₁,d₂,d₃,e₁,e₂,left,mid,rfl,rfl,rfl,rs,small,td,te,p,short⟩
    exact noReader_B4 s.val floor h.seam b (ends_eleven floor h (by omega)).1 rl
  · have c : ShapeC (ctxR s.val) h.P a.cuts.left a.cuts.middle a.cuts.right h.u h.S h.a h.v
        [] [] e [] := ⟨pre,e',d₁,d₂,d₃,e₁,e₂,K,s',left,mid,rfl,rfl,rfl,rs,small,td,te,p,
          eqK,suf,right,bound,maxK⟩
    exact joint_seam s.val floor h.seam c rl (by simpa only [ctxR_winv] using rr)

end BurnsideOdd.TenRows.RowConstruction
