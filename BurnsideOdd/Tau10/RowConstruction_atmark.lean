import BurnsideOdd.Tau10.RowConstruction_corners
import BurnsideOdd.Tau10.RowConstruction_reader

namespace BurnsideOdd.TenRows.RowConstruction

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12C Sp12D Sp12U Sp12AZ

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

theorem off_len_at (hn : 377 ≤ n) {A L u hq b : Wd m} {g q pp : ℕ}
    (og : OccAt (ctxR T) 53 A g u) (ov : OccAt (ctxR T) 53 A q hq) (lt : g < q)
    (hb : b ∈ (ctxR T).Root) (fb : FracPower b hq)
    (qL : q < L.length) (gpp : g+u.length ≤ pp) (ppL : pp < L.length) (LA : L.length ≤ A.length)
    (side : S47.Short (ctxR T) 10 (seg A (g+u.length) pp))
    (sh : S47.Short (ctxR T) 12 (seg A pp L.length))
    (ret : q+hq.length-max q pp < 53*b.length) : hq.length < 74*b.length := by
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨gr,hgr,fgr,-⟩ := og.root
  have ov1 := og.overlap ax ov lt hgr fgr hb fb
  rw [ctxR_τ] at ov1
  have mn := Nat.mul_le_mul_left 11 (Nat.min_le_right gr.length b.length)
  have ew := ov.end_le
  have fe : FracPower b (seg A q (q+hq.length)) := CLUnprep.occ_segment ov fb le_rfl le_rfl (by omega)
  have s1 : S47.Short (ctxR T) 10 (seg A (max q (g+u.length)) pp) :=
    side.infix (seg_sub A (le_max_right _ _) le_rfl)
  have p1 := piece ax hb fe (lo := max q (g+u.length)) (hi := pp) rfl s1
    (le_max_left _ _) (by omega)
  omega

theorem off_at (hn : 377 ≤ n) {A L u : Wd m} {g q pp : ℕ} (H : (ctxR T).WordHyp 53 A)
    (og : OccAt (ctxR T) 53 A g u) (lt : g < q)
    (qL : q < L.length) (gpp : g+u.length ≤ pp) (ppL : pp < L.length) (LA : L.length ≤ A.length)
    (side : S47.Short (ctxR T) 10 (seg A (g+u.length) pp))
    (sh : S47.Short (ctxR T) 12 (seg A pp L.length))
    (ret : ∀ v, OccAt (ctxR T) 53 A q v → ∀ b ∈ (ctxR T).Root, FracPower b v → q+v.length-max q pp < 53*b.length) : OffC10 T A q := by
  intro z B sd
  obtain ⟨P,x,k',y,S,b,o,hz,hB⟩ := (TState.side_of_not_mem (List.not_mem_nil)).mp sd
  have o' : (TState.ofWord (ctxR T) 53 A).Occ (ctxR T) q P x k' y S b := o
  obtain ⟨-,hb,fb,-⟩ := occAux_data _ _ _ o'
  obtain ⟨pl,lo⟩ := TState.ofWord_occ ((hyps T (by omega) (by decide) (by omega)).1) H o'
  rw [hz, hB]
  exact off_len_at T hn og ⟨P,S,lo,pl⟩ lt hb fb qL gpp ppL LA side sh (ret _ ⟨P,S,lo,pl⟩ b hb fb)

theorem succAlt_at (hn : 377 ≤ n) {A L Pre Y w G a P u S' : Wd m} {pp : ℕ}
    (D' : PatD (ctxR T) Y w G a) (H : (ctxR T).WordHyp 53 A)
    (og : (ctxR T).LongOcc 53 A P u S') (sp : GuardSpell10 T A P.length pp)
    (LA : L.length ≤ A.length) (frame : Pre ++ w <+: A) (bf : P.length + u.length ≤ Pre.length)
    (wL : Pre.length + w.length ≤ L.length) (gpp : P.length + u.length ≤ pp) (ppL : pp < L.length)
    (side : S47.Short (ctxR T) 10 (seg A (P.length+u.length) pp))
    (shUpper : S47.Short (ctxR T) 12 (seg A pp L.length))
    (miss : ∀ q, succOf P.length (TState.ofWord (ctxR T) 53 A).labels=some q → q < Pre.length+w.length →
      ∀ v, OccAt (ctxR T) 53 A q v → L.length < q+v.length →
        ∀ b ∈ (ctxR T).Root, FracPower b v → q+v.length-max q pp < 53*b.length) :
    SuccAlt10 (ctxR T) A P.length := by
  intro q succ
  have K := ctxR_std T (by decide) (by omega)
  by_cases after : Pre.length + w.length ≤ q
  · exact Or.inl (keep_after_core10 T hn D' H frame og bf succ after)
  right
  obtain ⟨v,ov⟩ := OccAt.of_label K.ax H (succOf_mem _ succ)
  have lt : P.length < q := ofWord_succOf_lt _ (TState.ofWord_sorted K.ax H) succ
  have og' : OccAt (ctxR T) 53 A P.length u := ⟨P,S',og,rfl⟩
  have sh24 : S47.Short (ctxR T) 22 (seg A (P.length+u.length) L.length) := by
    rw [← GapMid.seg_append A gpp ppL.le LA]; exact side.append shUpper
  by_cases inside : q + v.length ≤ L.length
  · exact (too_short10 T hn og ov lt sh24 inside LA).elim
  have ret (v' : Wd m) (ov' : OccAt (ctxR T) 53 A q v') := miss q succ (by omega) v' ov' (by rw [ov'.unique ov]; omega)
  have off := off_at T hn H og' lt (by omega) gpp ppL LA side shUpper ret
  refine ⟨off, onC_of_spell10 T hn H succ sp off ?_, ?_⟩
  · intro hq ohq b hb fb
    exact ret _ ohq _ hb fb
  · intro f hf u₁ u₂ B B' s₀ s₁
    have := Sp12AZ.far_corner K.ax K.S1 K.Sle K.τS (TState.ofWord_invG K.ax H)
      (TState.ofWord_nodup K.ax H) succ hf s₀ s₁
    rw [ctxR_S, ctxR_τ] at this
    exact this

end BurnsideOdd.TenRows.RowConstruction
