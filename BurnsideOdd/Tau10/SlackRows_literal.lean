import BurnsideOdd.Tau10.SlackRows_housed

namespace BurnsideOdd.TenRows.SlackRows

open RankR WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem literal_layout (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b) ∈ ledger .p8Slack)
    (h : PrepInput r.a.cuts r.a.ops) (fw : Forward r h) (lit : r.a.cuts.X=h.P++h.v++h.S) :
    ∃ b : Layout w, b.cuts=r.a.cuts ∧ b.ops=r.a.ops ∧ b.p=⟨h.P,[],h.v,[],[],h.S⟩ ∧
      HEq b.edits r.a.edits ∧ b.bd 0=r.a.bd 0 ∧ b.bd 5=r.a.bd 5 ∧ b.bd 6=r.a.bd 6 ∧
      r.a.bd 1≤b.bd 1 ∧ (b.arm false).live=1 ∧ (b.arm true).live=1 ∧
      (b.slot 1).live=0 ∧ (b.slot 3).live=0 ∧ (b.slot 4).live=0 := by
  obtain ⟨pre,d,e,ρ,d₂,d₃,v₀,Y,e₁,e₂,K,tail,sp,rs,mid,_,_,_,_,p,_⟩ := fw
  obtain ⟨_,_,_,_,_,ain,bin,word,_,lw,rwrd,_,_,_⟩ := h.seam
  let b : Layout w := { r.a with
    p := ⟨h.P,[],h.v,[],[],h.S⟩
    spell := by simpa [Spelling.words,List.append_assoc] using lit
    sharedL := (show h.P <+: w.left from ⟨h.x++h.t,by simp [lw,List.append_assoc]⟩).trans ain
    sharedR := (show h.S <:+ w.right from ⟨h.z++h.y,rwrd.symm⟩).trans bin }
  have words := lit.symm.trans word
  rw [rs,mid] at words
  have same := congrArg List.length (List.append_cancel_right words)
  simp only [List.length_append] at same
  have zero : b.bd 0=r.a.bd 0 := by simp [Layout.bd,b]
  have five : b.bd 5=r.a.bd 5 := by
    simp [Layout.bd,b,sp,Spelling.words,List.take,List.length_append,Nat.add_assoc,project] at same ⊢
    omega
  have six : b.bd 6=r.a.bd 6 := by
    simp [Layout.bd,b,sp,Spelling.words,List.take,List.length_append,Nat.add_assoc,project] at same ⊢
    omega
  have grow : r.a.bd 1≤b.bd 1 := by
    have le := congrArg List.length p.hL
    simp only [List.length_append] at le
    simp [Layout.bd,b,sp,Spelling.words,List.take,project]; omega
  have arms := both_arms r key
  change visible w (r.a.bd 0)<visible w (r.a.bd 1) ∧ visible w (r.a.bd 5)<visible w (r.a.bd 6) at arms
  have left : visible w (b.bd 0)<visible w (b.bd 1) := by
    rw [zero]; unfold visible at arms ⊢; omega
  have right : visible w (b.bd 5)<visible w (b.bd 6) := by rw [five,six]; exact arms.2
  refine ⟨b,rfl,rfl,rfl,HEq.rfl,zero,five,six,grow,?_,?_,?_,?_,?_⟩
  · unfold Layout.arm Layout.slot Layout.span Span.live bit; simpa using left
  · unfold Layout.arm Layout.slot Layout.span Span.live bit; simpa using right
  all_goals apply slot_zero_of_nil; simp [b,Spelling.words]

end BurnsideOdd.TenRows.SlackRows
