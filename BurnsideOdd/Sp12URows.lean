import BurnsideOdd.Sp12UArms

namespace BurnsideOdd.Sp12U
open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X

namespace Window
variable {m n r : ℕ} (d : Window m n r)

theorem normalized (odd : n%2=1) (hn : 449≤n) :
    d.nl≤d.ol+3 ∧ d.nr≤d.orr+3 ∧
    (1<d.nl → 1<d.nr → d.nl≤d.ol+1 ∨ d.nr≤d.orr+1) := by
  obtain ⟨A,B,D,F,t,ca,cb,ea,eb,ds,fs,saved⟩ := selected_suffix hn d.valid.2.1
  obtain ⟨l,_,r⟩ := d.anchor
  rw [←l] at ea saved
  rw [←r] at eb saved
  refine ⟨d.left_test odd hn ca ea (by omega) (Or.inl le_rfl),
    d.right_test odd hn cb eb (by omega) (Or.inl le_rfl),?_⟩
  intro twoL twoR
  rcases saved with h|h
  · exact Or.inl (d.left_test odd hn ca ea le_rfl (Or.inr ⟨twoR,ds,h⟩))
  · exact Or.inr (d.right_test odd hn cb eb le_rfl (Or.inr ⟨twoL,fs,h⟩))

theorem total (odd : n%2=1) (hn : 449≤n) : d.nl+d.nr≤4+d.ol+d.orr := by
  obtain ⟨l,r,s⟩ := d.normalized odd hn
  by_cases ml : 1<d.nl
  · by_cases mr : 1<d.nr
    · rcases s ml mr with h|h <;> omega
    · omega
  · omega

theorem b_le_s₃ : d.b≤d.s₃ := by
  obtain ⟨hs,he,pq,qe,sp,_⟩ := d.stretch.1
  have len := GapMid.length_seg d.C hs he
  rw [sp,List.length_append,List.length_append,GapMid.length_seg _ pq qe] at len
  dsimp [b,c];omega

end Window

theorem commonSuffix {m n : ℕ} (odd : n%2=1) (hn : 449≤n) : CommonSuffix m n 12 := by
  classical
  intro r s A B left mid right V a₀ a₁ G L R kr mm X l₀ M r₀ s₀ s₃ pp qq S₀ S₁ pw ht hp
  let d : Window m n r := ⟨s,A,B,left,mid,right,V,a₀,a₁,G,L,R,X,l₀,M,r₀,S₀,S₁,kr,mm,s₀,s₃,pp,qq,pw,ht,hp⟩
  change 2≤d.nl → 2≤d.nr → d.nl≤1+2*(if d.c<d.q then 1 else 0) ∨ d.nr≤1+2*(if d.ev<d.b then 1 else 0)
  intro lft rgt
  rcases (d.normalized odd hn).2.2 lft rgt with h|h
  · left;unfold Window.ol Window.outer at h;split_ifs at h ⊢ <;> omega
  · right;unfold Window.orr Window.outer at h;split_ifs at h ⊢ <;> omega

theorem unprepCap {m n : ℕ} (odd : n%2=1) (hn : 449≤n) : UnprepCap m n 12 :=
  unprepCap_of le_rfl odd (by omega) (clipCap odd hn) (commonSuffix odd hn)

theorem unprepClipTrim {m n : ℕ} (odd : n%2=1) (hn : 449≤n) : UnprepClipTrim m n 12 := by
  classical
  intro r s A B left mid right V a₀ a₁ G L R kr mm X l₀ M r₀ s₀ s₃ pp qq S₀ S₁ pw ht hp
  let d : Window m n r := ⟨s,A,B,left,mid,right,V,a₀,a₁,G,L,R,X,l₀,M,r₀,S₀,S₁,kr,mm,s₀,s₃,pp,qq,pw,ht,hp⟩
  change 6≤d.nl+d.nr → (d.c<d.q → d.s₃<d.ev → d.leftEnd) ∧ (d.ev<d.b → d.q<d.s₀ → d.rightEnd)
  intro many
  have cap := d.total odd hn
  have bs := d.b_le_s₃
  have sc : d.s₀≤d.c := Nat.le_add_right ..
  constructor
  · intro clip fl
    by_contra no
    simp only [Window.ol,Window.orr,Window.outer,if_pos clip,if_neg no,if_neg (show ¬d.ev<d.b by omega)] at cap
    omega
  · intro clip fl
    by_contra no
    simp only [Window.ol,Window.orr,Window.outer,if_pos clip,if_neg no,if_neg (show ¬d.c<d.q by omega)] at cap
    omega

def OneSidedThree (m n : ℕ) : Prop :=
  ∀ (r : ℕ) (d : Window m n r), d.q<d.s₀ → d.s₃<d.ev →
    (d.nl=1 ∧ d.nr=3 ∨ d.nl=3 ∧ d.nr=1) → False

theorem unprepTwoFlank_of_oneSided {m n : ℕ} (odd : n%2=1) (hn : 449≤n)
    (one : OneSidedThree m n) : UnprepTwoFlank m n 12 := by
  classical
  intro r s A B left mid right V a₀ a₁ G L R kr mm X l₀ M r₀ s₀ s₃ pp qq S₀ S₁ pw ht hp
  let d : Window m n r := ⟨s,A,B,left,mid,right,V,a₀,a₁,G,L,R,X,l₀,M,r₀,S₀,S₁,kr,mm,s₀,s₃,pp,qq,pw,ht,hp⟩
  change d.q<d.s₀ → d.s₃<d.ev → d.nl+d.nr≤3
  intro fl fr
  have bs := d.b_le_s₃
  have sc : d.s₀≤d.c := Nat.le_add_right ..
  obtain ⟨l,h,saved⟩ := d.normalized odd hn
  simp only [Window.ol,Window.orr,Window.outer,if_neg (show ¬d.c<d.q by omega),
    if_neg (show ¬d.ev<d.b by omega)] at l h saved
  by_contra! bad
  apply one r d fl fr
  omega

end BurnsideOdd.Sp12U
