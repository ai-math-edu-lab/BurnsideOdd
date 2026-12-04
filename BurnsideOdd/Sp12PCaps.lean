import BurnsideOdd.Sp12PGrid

namespace BurnsideOdd.Sp12P
open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Loc4 Sp12X Sp12E Sp12U

theorem Window.ordinary {m n r : ℕ} (d : Window m n r) (odd : n%2=1) (hn : 449≤n) :
    d.nl≤d.ol+3 ∧ d.nr≤d.orr+3 := by
  have anc := d.fw.2.2.2.2.2.1
  have inst := d.fw.1.1
  obtain ⟨rest,eq⟩ := anc.2.1.trans inst.2.2.1
  obtain ⟨pre,eq'⟩ := anc.2.2.1.trans inst.2.2.2.1
  have rhs : d.inv d.B=d.inv d.r₀++[]++d.inv pre := by rw [←eq'];simp [Window.inv,winv_append]
  exact ⟨d.left_test odd hn inst.1 (D:=[]) (tail:=rest) (by simpa only [List.append_nil] using eq.symm)
      (by omega) (Or.inl le_rfl),
    d.right_test odd hn inst.2.1 rhs (by omega) (Or.inl le_rfl)⟩

theorem prepAnchorTwo {m n : ℕ} (odd : n%2=1) (hn : 449≤n) : PrepAnchorTwo m n 12 := by
  intro r s A B left mid right V a₀ a₁ G L R kr mm X l₀ M r₀ s₀ s₃ pp qq S₀ S₁ P w S a v W₁ W₂ W₃ W₄ slot
  let d : Window m n r := ⟨s,A,B,left,mid,right,V,a₀,a₁,G,L,R,X,l₀,M,r₀,S₀,S₁,kr,mm,s₀,s₃,pp,qq,slot.1.1,slot.2.1⟩
  intro _
  exact ⟨fun anch => Nat.le_of_not_gt (d.left_three_false odd hn anch),
    fun anch => Nat.le_of_not_gt (d.right_three_false odd hn anch)⟩

theorem prepClipFour {m n : ℕ} (odd : n%2=1) (hn : 449≤n) : PrepClipFour m n 12 := by
  classical
  intro r s A B left mid right V a₀ a₁ G L R kr mm X l₀ M r₀ s₀ s₃ pp qq S₀ S₁ P w S a v W₁ W₂ W₃ W₄ slot
  let d : Window m n r := ⟨s,A,B,left,mid,right,V,a₀,a₁,G,L,R,X,l₀,M,r₀,S₀,S₁,kr,mm,s₀,s₃,pp,qq,slot.1.1,slot.2.1⟩
  have ⟨lc,rc⟩ := d.ordinary odd hn
  change (¬d.q≤d.c → d.s₃<d.ev → d.nl≤5 ∧ (d.nl=5 → d.leftEnd)) ∧
    (¬d.b≤d.ev → d.q<d.s₀ → d.nr≤5 ∧ (d.nr=5 → d.rightEnd))
  simp only [Window.ol,Window.orr,Window.outer,Sp12U.Window.outer] at lc rc
  constructor
  · intro _ _;split_ifs at lc <;> first | exact ⟨by omega,fun _ => by assumption⟩ | exact ⟨by omega,by omega⟩
  · intro _ _;split_ifs at rc <;> first | exact ⟨by omega,fun _ => by assumption⟩ | exact ⟨by omega,by omega⟩

end BurnsideOdd.Sp12P
