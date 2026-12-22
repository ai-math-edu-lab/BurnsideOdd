import BurnsideOdd.Tau10.EqualityRows_reductions

namespace BurnsideOdd.TenRows.EqualityRows

open RankCtx RankR S71d GapMid WindowBranches RunCls

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def literal_layout (a : Layout w) (h : PrepInput a.cuts a.ops)
    (word : a.cuts.X=h.P++h.v++h.S) : Layout w := by
  refine { a with p := ⟨h.P,[],h.v,[],[],h.S⟩,spell := ?_,sharedL := ?_,sharedR := ?_ }
  · simpa [Spelling.words,List.append_assoc] using word
  · obtain ⟨_,_,_,_,_,la,_,_,_,lx,_⟩ := h.seam
    exact (lx ▸ (show h.P <+: h.P++h.x++h.t from ⟨h.x++h.t,by simp [List.append_assoc]⟩)).trans la
  · obtain ⟨_,_,_,_,_,_,rb,_,_,_,ry,_⟩ := h.seam
    exact (ry ▸ (List.suffix_append _ _)).trans rb

theorem literal_endpoints (r : RealizedRow w true) (kind : r.kind=.P)
    (h : PrepInput r.a.cuts r.a.ops) (word : r.a.cuts.X=h.P++h.v++h.S)
    (same : r.a.cuts.right=h.S) (hit : w.mark <:+: r.a.p.forward) :
    let b := literal_layout r.a h word
    r.a.bd 1≤b.bd 1 ∧ b.bd 5=r.a.bd 5 ∧ (∀ d, b.clipped d ↔ r.a.clipped d) ∧
      (b.arm false).live=1 ∧ (b.arm true).live=1 ∧ (b.slot 1).live=0 ∧ (b.slot 3).live=0 := by
  let b := literal_layout r.a h word
  have src := r.source
  rw [kind] at src
  obtain ⟨_,arms,_,h',sp⟩ := src
  have nonnil : r.a.p.forward≠[] := by
    intro nil;have len := hit.length_le;rw [nil,List.length_nil] at len;have := mark_positive (w:=w);omega
  have ends : r.a.p.near=r.a.cuts.left ∧ r.a.p.far=r.a.cuts.right := by
    rcases sp with lit|ord|forward
    · obtain ⟨_,_,_,_,eq,_⟩ := lit;exact False.elim (nonnil (by simp [eq]))
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,eq⟩ := ord
      split at eq <;> exact False.elim (nonnil (by simp [eq]))
    · obtain ⟨_,_,_,_,_,_,eq,_⟩ := forward;simp [eq]
  have pre := h.seam.2.2.2.2.2.2.2.2.2.2.2.1
  change r.a.cuts.left <+: h.P at pre
  have l := pre.length_le
  have bd1 : r.a.bd 1≤b.bd 1 := by
    simp [Layout.bd,Spelling.words,b,literal_layout,ends.1,project];omega
  have len := congrArg List.length r.a.spell
  have len' := congrArg List.length word
  simp [Spelling.words] at len
  simp only [List.length_append] at len'
  have five : (r.a.p.words.take 5).flatten.length=h.P.length+h.v.length := by
    simp [Spelling.words]
    rw [ends.2,same] at len;omega
  have bd5 : b.bd 5=r.a.bd 5 := by
    change project r.a.cuts (b.p.words.take 5).flatten.length=project r.a.cuts (r.a.p.words.take 5).flatten.length
    rw [five];simp [b,literal_layout,Spelling.words]
  have ct := r.counts
  simp only [Budget.tuple,Prod.mk.injEq] at ct
  have ar := ct.2.2.1
  change _=(if (r.a.arm false).lo<(r.a.arm false).hi then 1 else 0)+
    (if (r.a.arm true).lo<(r.a.arm true).hi then 1 else 0) at ar
  have ⟨ll,rr⟩ : (r.a.arm false).lo<(r.a.arm false).hi ∧ (r.a.arm true).lo<(r.a.arm true).hi := by
    split at ar <;> split at ar <;> first | exact ⟨by assumption,by assumption⟩ | omega
  change visible w (r.a.bd 0)<visible w (r.a.bd 1) at ll
  change visible w (r.a.bd 5)<visible w (r.a.bd 6) at rr
  have z : b.bd 0=r.a.bd 0 := by simp [Layout.bd,literal_layout,b]
  have six : b.bd 6=r.a.bd 6 := by
    change project r.a.cuts (b.p.words.take 6).flatten.length=project r.a.cuts (r.a.p.words.take 6).flatten.length
    have len6 (a : Layout w) : (a.p.words.take 6).flatten=a.cuts.X := by simpa [Spelling.words] using a.spell.symm
    rw [len6,len6];rfl
  have q : w.q<r.a.bd 1 := by unfold visible at ll;omega
  refine ⟨bd1,bd5,?_,?_,?_,slot_nil b (i:=1) (by simp [b,literal_layout,Spelling.words]),
    slot_nil b (i:=3) (by simp [b,literal_layout,Spelling.words])⟩
  · intro d;cases d
    · change (r.a.cuts.raw<w.q ∧ w.q<b.bd 1) ↔ (r.a.cuts.raw<w.q ∧ w.q<r.a.bd 1)
      constructor <;> intro x <;> exact ⟨x.1,by omega⟩
    · change (b.bd 5<stop w ∧ _) ↔ (r.a.bd 5<stop w ∧ _)
      rw [bd5];rfl
  · change (if visible w (b.bd 0)<visible w (b.bd 1) then 1 else 0)=1
    rw [z,if_pos];unfold visible at *;omega
  · change (if visible w (b.bd 5)<visible w (b.bd 6) then 1 else 0)=1
    rw [bd5,six,if_pos rr]

end

end BurnsideOdd.TenRows.EqualityRows
