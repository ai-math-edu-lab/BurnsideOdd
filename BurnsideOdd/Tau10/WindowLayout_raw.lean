import BurnsideOdd.Sp12AOData2
import BurnsideOdd.Sp12D

namespace BurnsideOdd.WindowLayout

open RankCtx RankR Ind S71 GapMid RunCls Sp12C

theorem raw_four {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))
    (dec : Wd m → Wd m → Dec10 m) (floor : 377 ≤ n)
    {A B a E b V a₀ a₁ G L R X l M r S₀ S₁ : Wd m}
    {kr mm s₀ s₃ pp qq : ℕ}
    (win : Win T dec A B a E b V a₀ a₁ G L R kr mm X l M r s₀ s₃ pp qq S₀ S₁) :
    let z := fun i => q0 T dec a E b L + kr % V.length + i*V.length
    ∃ g, g+3≤8 ∧ s₀+S₀.length≤z g ∧
      z (g+3)+(w0 a₀ a₁ mm).length ≤ s₀+S₀.length+(qq-pp) := by
  obtain ⟨fw,st,_,_,_,_,_,i,j,ij,jb,many,hit⟩ := win
  have ax := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have pat := Loc4.patD_rotV T ax fw.2.1 fw.2.2.1
  obtain ⟨U,W,frame,off⟩ := CoreWide.block_of_midWide T dec (N:=9) kr
    fw.2.1.1.length_pos fw.2.2.2.1
  obtain ⟨S,word,len⟩ := CoreWide.core_word frame pat.eq (j:=i) (K:=5) (by omega)
  have lo := (hit i le_rfl (by omega)).1
  have hi := (hit (i+5) (by omega) (by omega)).2
  change U.length = q0 T dec a E b L + kr % V.length at off
  rw [List.length_rotate,off] at len
  have ob := CoreWide.old_bounds T dec (by decide) (by omega) fw st.1 word
    (by rw [len];exact lo) (by rw [len,length_pat,List.length_rotate];simpa [Nat.add_mul,Nat.add_assoc] using hi)
  rw [len] at ob
  have wl := pat.w_le
  rw [List.length_rotate] at wl
  change (w0 a₀ a₁ mm).length ≤ V.length at wl
  refine ⟨i+1,by omega,?_,?_⟩ <;> simp only [Nat.add_mul,Nat.one_mul] <;> omega

theorem unprepared_residue {f e k s w : ℕ} (ends : f+e≤2) (arms : k≤2)
    (side : s≤1) (cap : w≤2+2*e)
    (demand : 8+e ≤ w+f+k+s+min 1 (f+e)) :
    f+e=2 ∧ k=2 ∧ s=1 ∧ w=2+2*e := by omega

theorem long_passing_order {q a v d B x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ stop : ℤ}
    (start : q < a) (next : a ≤ q+v) (pos : 0<d)
    (long : 32*d≤B) (fw : B<v+d)
    (flankL : q<a → x₁≤a+11*d)
    (sideL : x₁≤a+11*d → x₂≤a+21*d)
    (armL : x₂≤a+B-11*d → x₃≤a+2*v+11*d)
    (mid₁ : x₃≤a+2*v+B-11*d → x₄≤a+2*v+B)
    (mid₂ : x₄≤a+3*v+B-11*d → x₅≤a+3*v+B)
    (mid₃ : x₅≤a+4*v+B-11*d → x₆≤a+4*v+B)
    (armR : x₆≤a+5*v+B-11*d → x₇≤a+7*v+11*d)
    (sideR : x₇≤a+7*v+11*d → x₈≤a+7*v+21*d)
    (flankR : x₈≤a+7*v+B-11*d → stop≤a+7*v+B) :
    stop < q+10*v := by
  have h₁ := flankL start
  have h₂ := sideL h₁
  have h₃ := armL (by omega)
  have h₄ := mid₁ (by omega)
  have h₅ := mid₂ (by omega)
  have h₆ := mid₃ (by omega)
  have h₇ := armR (by omega)
  have h₈ := sideR h₇
  have h₉ := flankR (by omega)
  omega

end BurnsideOdd.WindowLayout
