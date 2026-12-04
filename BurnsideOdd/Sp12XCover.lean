import BurnsideOdd.Sp12XLayout

namespace BurnsideOdd.Sp12X

open RankCtx RankR Ind S71d GapMid Sp12C RunCls

variable {m : ℕ} {C : RankCtx (Fin m × Bool)}

def PeriodSlot (C : RankCtx (Fin m × Bool)) (W : Wd m) : Prop :=
  ∃ c ∈ C.Root, FracPower c W

structure Slot (F : Wd m → Prop) (W : Wd m) where
  start : ℕ
  stop : ℕ
  ordered : start ≤ stop
  bound : stop ≤ W.length
  text : F (seg W start stop)

def Slot.hits {F : Wd m → Prop} {W : Wd m} (w : Slot F W) (x : ℕ) := w.start ≤ x ∧ x < w.stop

def Cover (C : RankCtx (Fin m × Bool)) (W : Wd m) (p r : ℕ) : Prop :=
  ∃ (P : Fin p → Slot (PeriodSlot C) W) (R : Fin r → Slot P719a.Lr W),
    ∀ x < W.length, (∃ j, (P j).hits x) ∨ (∃ j, (R j).hits x)

private def Slot.left {F : Wd m → Prop} {A : Wd m} (B : Wd m) (s : Slot F A) : Slot F (A++B) :=
  ⟨s.start,s.stop,s.ordered,by simp; have := s.bound; omega,by
    rw [seg_concat A B s.ordered,seg_empty B (by have := s.bound; have := s.ordered; omega),List.append_nil]
    exact s.text⟩

private def Slot.right {F : Wd m → Prop} {B : Wd m} (A : Wd m) (s : Slot F B) : Slot F (A++B) :=
  ⟨A.length+s.start,A.length+s.stop,by have := s.ordered; omega,by simp [s.bound],by
    rw [seg_concat A B (by have := s.ordered; omega)]
    simp only [seg,List.take_of_length_le (by omega : A.length ≤ A.length+s.stop),
      List.drop_eq_nil_of_le (by omega : A.length ≤ A.length+s.start),List.nil_append,Nat.add_sub_cancel_left]
    exact s.text⟩

theorem Cover.append {A B : Wd m} {p r p' r'} (a : Cover C A p r) (b : Cover C B p' r') :
    Cover C (A++B) (p+p') (r+r') := by
  obtain ⟨Pa,Ra,ha⟩ := a
  obtain ⟨Pb,Rb,hb⟩ := b
  refine ⟨Fin.addCases (fun j => (Pa j).left B) (fun j => (Pb j).right A),
    Fin.addCases (fun j => (Ra j).left B) (fun j => (Rb j).right A),?_⟩
  intro x hx
  by_cases lt : x < A.length
  · rcases ha x lt with ⟨j,h⟩ | ⟨j,h⟩
    · exact Or.inl ⟨Fin.castAdd p' j,by simpa [Fin.addCases_left,Slot.hits,Slot.left] using h⟩
    · exact Or.inr ⟨Fin.castAdd r' j,by simpa [Fin.addCases_left,Slot.hits,Slot.left] using h⟩
  · rcases hb (x-A.length) (by rw [List.length_append] at hx; omega) with ⟨j,h⟩ | ⟨j,h⟩
    · refine Or.inl ⟨Fin.natAdd p j,?_⟩
      simp only [Fin.addCases_right,Slot.hits,Slot.right]
      unfold Slot.hits at h; omega
    · refine Or.inr ⟨Fin.natAdd r j,?_⟩
      simp only [Fin.addCases_right,Slot.hits,Slot.right]
      unfold Slot.hits at h; omega

private def whole {F : Wd m → Prop} {W : Wd m} (h : F W) : Slot F W :=
  ⟨0,W.length,Nat.zero_le _,le_rfl,by simpa [seg] using h⟩

private def emptySlot {F : Wd m → Prop} {W : Wd m} (h : F []) : Slot F W :=
  ⟨0,0,le_rfl,Nat.zero_le _,by simpa [seg] using h⟩

private theorem runCover {W : Wd m} (h : P719a.Lr W) : Cover C W 0 1 :=
  ⟨Fin.elim0,fun _ => whole h,fun _ hx => Or.inr ⟨0,Nat.zero_le _,hx⟩⟩

private theorem poorCover {W : Wd m} (root : ∃ c, c ∈ C.Root) (h : P719a.Lr W ∨ PeriodSlot C W) :
    Cover C W 1 1 := by
  obtain ⟨c,hc⟩ := root
  rcases h with hr | hp
  · exact ⟨fun _ => emptySlot (show PeriodSlot C [] from ⟨c,hc,0,List.nil_infix⟩),
      fun _ => whole hr,fun _ hx => Or.inr ⟨0,Nat.zero_le _,hx⟩⟩
  · exact ⟨fun _ => whole hp,fun _ => emptySlot P719a.lr_nil,
      fun _ hx => Or.inl ⟨0,Nat.zero_le _,hx⟩⟩

theorem middle_cover {M D F E U : Wd m} (root : ∃ c, c ∈ C.Root) (eq : M = D++F++E)
    (hD : P719a.Lr D) (hF : P719a.Lr F ∨ PeriodSlot C F) (hE : P719a.Lr E) (hit : U <:+: M) :
    Cover C U 1 3 := by
  rw [eq] at hit
  obtain ⟨df,e,rfl,hdf,he⟩ := Sp12C.infix_append_split hit
  obtain ⟨d,f,rfl,hd,hf⟩ := Sp12C.infix_append_split hdf
  have fp : P719a.Lr f ∨ PeriodSlot C f := by
    rcases hF with lr | ⟨c,hc,fr⟩
    · exact Or.inl (P719a.lr_infix lr hf)
    · exact Or.inr ⟨c,hc,S47.frac_sub fr hf⟩
  exact ((runCover (P719a.lr_infix hD hd)).append (poorCover root fp)).append (runCover (P719a.lr_infix hE he))

theorem Cover.fiveNine {W : Wd m} (c : Cover C W 5 9) : FiveNine C W := by
  obtain ⟨P,R,h⟩ := c
  exact ⟨fun j => (P j).start,fun j => (P j).stop,fun j => (R j).start,
    fun j => (R j).stop,fun j => (P j).text,fun j => (R j).text,h⟩

end BurnsideOdd.Sp12X
