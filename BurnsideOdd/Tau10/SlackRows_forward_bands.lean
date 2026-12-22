import BurnsideOdd.Tau10.SlackRows_successor
import BurnsideOdd.Tau10.SlackRows_anchor

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind GapMid S47h S71c S71d WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem anchor_front_band (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (floor : 377≤n) (anch : ¬r.a.clipped false) {j : ℕ} (before : j≤r.a.cuts.pp)
    (side : S47.Short (ctxR s.val) 10 (seg r.a.cuts.X j r.a.cuts.pp))
    (bx : r.a.p.near++r.a.p.side₁ <+: r.a.cuts.X) :
    S47.Short (ctxR s.val) 22 (seg r.a.cuts.X j (r.a.p.near++r.a.p.side₁).length) := by
  let a := r.a
  let X := a.cuts.X
  let N := a.p.near
  let B := N++a.p.side₁
  have ⟨pp,qq,near,far⟩ := interior_visible r key
  have sB : B.length≤a.p.near.length+(interior a.p).length := by simp [B,N,interior,List.length_append]
  have nb : N.length≤B.length := (List.prefix_append N a.p.side₁).length_le
  change ¬(a.cuts.raw<w.q ∧ w.q<a.bd 1) at anch
  have alive := (both_arms r key).1
  change visible w (a.bd 0)<visible w (a.bd 1) at alive
  have raw : w.q≤a.cuts.raw := by unfold visible at alive;omega
  let e := a.cuts.raw+(B.length-a.cuts.pp)
  have re : a.cuts.rawEnd=a.cuts.raw+(a.cuts.qq-a.cuts.pp) := rfl
  change a.cuts.pp<N.length at pp
  change a.p.near.length+(interior a.p).length<a.cuts.qq at qq
  change a.cuts.raw+(a.p.near.length+(interior a.p).length-a.cuts.pp)<stop w at far
  have band := EqualityRows.clipped_stream r floor (b:=a.cuts.raw) (e:=e) le_rfl (Nat.le_add_right ..)
    (by change e≤a.cuts.rawEnd;dsimp [e];omega) raw (by dsimp [e];omega)
  change S47.Short _ 12 (seg X (a.cuts.pp+(a.cuts.raw-a.cuts.raw)) (a.cuts.pp+(e-a.cuts.raw))) at band
  simp only [Nat.sub_self,Nat.add_zero,show a.cuts.pp+(e-a.cuts.raw)=B.length by dsimp [e];omega] at band
  have ee : B.length≤X.length := bx.length_le
  have joined : S47.Short (ctxR s.val) 22 (seg X j B.length) := by
    rw [←seg_append X before (pp.le.trans nb) ee];exact side.append band
  exact joined

theorem forward_bands (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (h : PrepInput r.a.cuts r.a.ops) (fw : Forward r h)
    {j : ℕ} (before : j≤r.a.cuts.pp) (side : S47.Short (ctxR s.val) 10 (seg r.a.cuts.X j r.a.cuts.pp)) :
    ∃ U S v W g q, TurnG (ctxR s.val) r.a.ops.A W h.P U S h.a v ∧ (ctxR s.val).IsCompl h.a U v ∧
      (ctxR s.val).LongOcc 53 r.a.ops.A h.P U S ∧ OccAt (ctxR s.val) 53 W g q ∧
      r.a.p.near++r.a.p.side₁ <+: W ∧ j≤h.P.length ∧ j≤g ∧ S47.Short (ctxR s.val) 32 (seg r.a.ops.A j h.P.length) ∧
      S47.Short (ctxR s.val) 32 (seg W j g) := by
  let a := r.a
  let X := a.cuts.X
  let N := a.p.near
  let B := N++a.p.side₁
  obtain ⟨W,g,q,bw,bx,bg,ex,occ,_,_,U,S,v,tr,comp,long,np,dx⟩ := forward_pair r h odd floor fw
  have pp := (interior_visible r key).1
  have nb : N.length≤B.length := (List.prefix_append N a.p.side₁).length_le
  have joined := anchor_front_band r key floor (residual_forward r key odd floor h fw).2 before side bx
  have na := a.sharedL
  have nx : N <+: X := (List.prefix_append N a.p.side₁).trans bx
  have cutA := (Sp12U.common_seg (b:=j) nx na le_rfl).symm
  have cutW := (Sp12U.common_seg (b:=j) bx bw le_rfl).symm
  have preA : S47.Short (ctxR s.val) 22 (seg a.ops.A j N.length) := cutA ▸ joined.infix (seg_sub X le_rfl nb)
  have preW : S47.Short (ctxR s.val) 22 (seg W j B.length) := cutW ▸ joined
  have pa : h.P.length≤a.ops.A.length := by
    change h.P.length≤r.a.ops.A.length;rw [tr.hA];simp only [List.length_append];omega
  have gw := occ.end_le
  refine ⟨U,S,v,W,g,q,tr,comp,long,occ,bw,before.trans (pp.le.trans np),before.trans (pp.le.trans (nb.trans bg)),?_,?_⟩
  · rw [←seg_append a.ops.A (before.trans pp.le) np pa];exact preA.append dx
  · rw [←seg_append W (before.trans (pp.le.trans nb)) bg (by omega)];exact preW.append ex

end BurnsideOdd.TenRows.SlackRows
