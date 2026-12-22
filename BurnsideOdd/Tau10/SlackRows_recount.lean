import BurnsideOdd.Tau10.SlackRows_literal
import BurnsideOdd.Tau10.RowConstruction_budget

namespace BurnsideOdd.TenRows.SlackRows

open Classical RankR WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem literal_recount (r : RealizedRow w true)
    (key : (r.kind,Budget.tuple r.b) ∈ ledger .p8Slack) (floor : 377 ≤ n)
    (h : PrepInput r.a.cuts r.a.ops) (fw : Forward r h) (lit : r.a.cuts.X=h.P++h.v++h.S) :
    ∃ b : Layout w, b.cuts=r.a.cuts ∧ b.ops=r.a.ops ∧ HEq b.edits r.a.edits ∧
      b.p=⟨h.P,[],h.v,[],[],h.S⟩ ∧ (∀ d, b.clipped d ↔ r.a.clipped d) ∧
      Nonempty (Trims b) ∧ ∀ t : Trims b, 2*r.b.clips < net t false + net t true := by
  obtain ⟨b,bc,bo,sp,ed,_,five,_,grow,left,right,one,three,four⟩ := literal_layout r key h fw lit
  have arms := both_arms r key
  change visible w (r.a.bd 0)<visible w (r.a.bd 1) ∧ _ at arms
  have near : w.q < r.a.bd 1 := by unfold visible at arms; omega
  have clip (d : Bool) : b.clipped d ↔ r.a.clipped d := by
    cases d <;> simp only [Layout.clipped,Bool.false_eq_true,ite_false,ite_true,bc,five] <;> omega
  refine ⟨b,bc,bo,ed,sp,clip,RowConstruction.trims_exist b,?_⟩
  intro t
  obtain ⟨_,_,_,_,_,_,_,_,turn,_⟩ := h.seam
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have nil : (ctxR s.val).IsFrac [] := ⟨_,turn.root,0,List.nil_infix⟩
  have frac : (ctxR s.val).IsFrac h.v := by
    rcases turn.compl with low | ⟨_,N,pref⟩
    · exact ⟨_,ax.root_inv _ turn.root,n,(show h.v <+: _ from ⟨_,low.append_winv⟩).isInfix⟩
    · exact ⟨_,turn.root,N,pref.isInfix⟩
  have parents : RowConstruction.Parents w b.p := sp ▸ ⟨Or.inl rfl,Or.inl rfl,frac,nil,Or.inr rfl⟩
  have count := RowConstruction.tally b floor parents t
  have price := RowConstruction.price b floor t
  have split := RowConstruction.split_bound b
  obtain ⟨_,house,period⟩ := RowConstruction.middle_counts b floor parents
  have ends := (RowConstruction.counts_basic b).1
  have ec := congrArg (fun u : Tuple => u.2.1) r.counts
  change r.b.clips = bit (r.a.clipped false)+bit (r.a.clipped true) at ec
  rw [←propext (clip false),←propext (clip true)] at ec
  dsimp only [RowConstruction.periodic,RowConstruction.flanks,RowConstruction.clips] at period house ends
  rw [left,right,one,three] at split
  omega

end BurnsideOdd.TenRows.SlackRows
