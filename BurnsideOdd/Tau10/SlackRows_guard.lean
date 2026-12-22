import BurnsideOdd.Tau10.SlackRows_cases

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind GapMid S71d WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem near_on_input (r : RealizedRow w true)
    (key : (r.kind,Budget.tuple r.b) ∈ ledger .p8Slack) : r.a.p.near <+: w.left := by
  obtain ⟨h,oh⟩ := spellings r key
  obtain ⟨_,_,_,_,_,_,_,_,_,left,_,gP,_⟩ := h.seam
  have pre : h.P <+: w.left := by rw [left,List.append_assoc]; exact List.prefix_append _ _
  rcases oh with o|f
  · obtain ⟨_,_,_,_,_,_,_,_,_,p,_,_,_,sp⟩ := o
    rw [sp]
    apply List.IsPrefix.trans _ pre
    rw [p.hL]
    exact (List.prefix_append_right_inj _).mpr (P719.lcp_prefix_right _ _)
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,sp,_⟩ := f
    rw [sp]; exact gP.trans pre

theorem left_guard (r : RealizedRow w true)
    (key : (r.kind,Budget.tuple r.b) ∈ ledger .p8Slack) :
    ∃ P u S E, Turned s.val (tieCR s.val) r.a.cuts.X P u S ∧
      (ctxR s.val).Side E ∧ S=E++r.a.cuts.X.drop r.a.cuts.pp ∧
      P.length+u.length+E.length=r.a.cuts.pp ∧ P++u <+: r.a.ops.A := by
  let g := r.a.cuts
  let a := r.a.p.near
  obtain ⟨pl,hi,lo,upper⟩ := interior_visible r key
  change g.pp<a.length at pl
  change a.length+(interior r.a.p).length<g.qq at hi
  change w.q<g.raw+(a.length-g.pp) at lo
  change g.raw+(a.length+(interior r.a.p).length-g.pp)<stop w at upper
  have st := r.a.cuts.win.1.2.2.2.1.2.1.1
  have pq : g.pp≤g.qq := st.2.2.1
  have qX : g.qq≤g.X.length := st.2.2.2.1
  have aX : a <+: g.X := by
    rw [show g.X=r.a.p.words.flatten from r.a.spell]
    exact ⟨_,rfl⟩
  rcases r.a.edits.leftLanding with ⟨P,u,S,E,on,side,tail⟩|⟨nil,_,same⟩
  · have word := on.1.1
    have lens := congrArg List.length word
    rw [tail] at lens
    simp only [List.length_append,List.length_drop] at lens
    change g.X.length=P.length+u.length+(E.length+(g.X.length-g.pp)) at lens
    have eq : P.length+u.length+E.length=g.pp := by omega
    exact ⟨P,u,S,E,on,side,tail,eq,(List.prefix_of_prefix_length_le (word ▸ List.prefix_append _ _) aX
      (by rw [List.length_append]; omega)).trans r.a.sharedL⟩
  · have ll : g.s₀≤g.s₃ := st.1
    have ss : g.s₃≤(output w).length := st.2.1
    have p0 : g.s₀=g.pp := by
      have sizes := congrArg List.length same
      rw [GapMid.length_seg _ (Nat.zero_le _) (ll.trans ss),GapMid.length_seg _ (Nat.zero_le _) (pq.trans qX)] at sizes
      simpa using sizes
    have rr : g.raw=g.pp := by change g.s₀+g.sL.length=g.pp; rw [nil]; simpa
    have qq : w.q<a.length := by omega
    have endo := (WindowStream.pre_window s.val w.pre).2
    change stop w ≤ (output w).length at endo
    have cert := MiddlePhase.transport st (a:=g.pp) (b:=a.length) le_rfl pl.le (by change a.length≤g.qq; omega)
    change seg (output w) (g.raw+(g.pp-g.pp)) (g.raw+(a.length-g.pp))=seg g.X g.pp a.length at cert
    rw [rr, Nat.sub_self,Nat.add_zero,Nat.add_sub_of_le pl.le] at cert
    change seg (output w) 0 g.s₀=seg g.X 0 g.pp at same
    rw [p0] at same
    have copy : seg (output w) 0 a.length=seg g.X 0 a.length := by
      rw [←GapMid.seg_append _ (Nat.zero_le g.pp) pl.le (by omega),same,cert,
        GapMid.seg_append _ (Nat.zero_le g.pp) pl.le (by omega)]
    change ((output w).drop 0).take (a.length-0)=(g.X.drop 0).take (a.length-0) at copy
    simp only [List.drop_zero,Nat.sub_zero] at copy
    obtain ⟨rest,wrd⟩ := aX
    rw [←wrd,List.take_left] at copy
    have ap : a <+: output w := copy ▸ List.take_prefix _ _
    have bound := (P719.prefix_lcp _ _ _ ap (near_on_input r key)).length_le
    change (P719.lcp (output w) w.left).length+w.L.length < a.length at qq
    omega

end BurnsideOdd.TenRows.SlackRows
