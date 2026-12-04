import BurnsideOdd.Sp12PEntries

namespace BurnsideOdd.Sp12P
open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Loc4 Sp12X Sp12E Sp12U
variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))

theorem read_cancel_prefix {A L P D loss F K w : Wd m} {f : ℕ} (ax : (ctxR T).Axioms)
    (spell : P=L++loss++F) (cut : loss <+: D++K)
    (sd : S47.Short (ctxR T) 12 D) (sf : S47.Short (ctxR T) f F)
    (pre : P <+: A) (entry : MarkedEntry (ctxR T) A L w)
    (stop : ∀ b v, OccAt (ctxR T) 63 A b v → b<L.length → ∀ c∈(ctxR T).Root,
      FracPower c v → b+v.length<P.length+13*c.length) :
    ∃ c∈(ctxR T).Root, ∃ j, j≤K.length ∧ 24*c.length<j+(if F=[] then 0 else f*c.length) ∧
      FracPower c w ∧ FracPower c (K.take j) := by
  obtain ⟨b,v,oc,bl,enter,mk,stream⟩ := entry
  obtain ⟨c,hc,fc,big⟩ := oc.root
  have ov := stop b v oc bl c hc fc
  obtain ⟨D₀,K₀,ld,dd,kk⟩ : ∃ D₀ K₀, loss=D₀++K₀ ∧ D₀ <+: D ∧ K₀ <+: K := by
    by_cases le : loss.length≤D.length
    · exact ⟨loss,[],(List.append_nil _).symm,List.prefix_of_prefix_length_le cut (List.prefix_append _ _) le,List.nil_prefix⟩
    · obtain ⟨K₀,eq⟩ := List.prefix_of_prefix_length_le (List.prefix_append D K) cut (by omega)
      exact ⟨D,K₀,eq.symm,List.prefix_refl _,(List.prefix_append_right_inj D).mp (eq.symm ▸ cut)⟩
  have pA := pre.length_le
  obtain ⟨tail,ap⟩ := pre
  have aw : A=L++D₀++K₀++F++tail := by rw [←ap,spell,ld];simp only [List.append_assoc]
  let i := L.length+D₀.length
  let h := i+K₀.length
  let z := b+v.length
  have lo : P.length=h+F.length := by simp [spell,ld,h,i,Nat.add_assoc]
  have endA := oc.end_le
  have pos := (ax.root_primitive c hc).length_pos
  have cutbound {l e t : ℕ} (start : b≤l) (last : e≤A.length) (short : S47.Short (ctxR T) t (seg A l e)) :
      min e z-l<t*c.length := by
    by_cases live : l≤min e z
    · have frac := occ_segment oc fc start (min_le_right e z) live
      have small := short c hc _ (seg_sub A le_rfl (min_le_left e z)) frac
      rwa [S71d.length_seg A ((min_le_left e z).trans last)] at small
    · have emptyPos := short c hc [] List.nil_infix (show FracPower c [] from ⟨0,by simp⟩)
      simp only [List.length_nil] at emptyPos
      omega
  have dseg : seg A L.length i=D₀ := by
    apply S71d.seg_eq (P:=L) (Q:=K₀++F++tail) _ rfl rfl
    simpa only [List.append_assoc] using aw
  have fseg : seg A h P.length=F := by
    apply S71d.seg_eq (P:=L++D₀++K₀) (Q:=tail) _ (by simp [h,i,Nat.add_assoc]) (by simp [lo,h,i,Nat.add_assoc])
    exact aw
  have l₀ := cutbound (l:=b) (e:=L.length) le_rfl (by dsimp [h,i] at lo;omega) stream
  have l₁ := cutbound bl.le (e:=i) (by dsimp [h,i] at lo ⊢;omega) (dseg ▸ sd.infix dd.isInfix)
  have l₃ := cutbound (l:=h) (by dsimp [h,i];omega) pA (fseg ▸ sf)
  let j := min h z-i
  have ij : j≤K₀.length := by dsimp [h,j];omega
  have kL := kk.length_le
  have bound : 24*c.length<j+(if F=[] then 0 else f*c.length) := by
    split_ifs with emp
    · have zero := congrArg List.length emp
      simp only [List.length_nil] at zero
      dsimp only [j,h,i,z] at *;omega
    · dsimp only [j,h,i,z] at *;omega
  have iseg : seg A i h=K₀ := by
    apply S71d.seg_eq (P:=L++D₀) (Q:=F++tail) _ (by simp [i]) (by simp [h,i,Nat.add_assoc])
    simpa only [List.append_assoc] using aw
  have word : A=(L++D₀)++K₀++(F++tail) := by simpa only [List.append_assoc] using aw
  have preK : win A i j <+: K := by simpa only [List.length_append,i] using (TurnProp.win_pre word ij).trans kk
  have eqK : win A i j=K.take j := by
    have hlen : (win A i j).length=j := win_length (by dsimp [h,i] at lo ⊢;omega)
    simpa only [hlen] using List.prefix_iff_eq_take.mp preK
  have mid : win A i j <:+: v := by
    by_cases e : i≤z
    · rw [←oc.win];apply win_sub _ (by dsimp [i];omega) _ endA
      dsimp [j,z] at *;omega
    · have ze : j=0 := by dsimp [j];omega
      simp [ze,win]
  exact ⟨c,hc,j,by omega,bound,S47.frac_sub fc mk,eqK ▸ S47.frac_sub fc mid⟩

theorem opposite_mark_reads (hn : 449≤n) {a c e K w : Wd m} {i j : ℕ}
    (ha : a∈(ctxR T).Root) (hc : c∈(ctxR T).Root) (he : e∈(ctxR T).Root)
    (mark : GapMid.pw a 12 <:+: w)
    (fm : FracPower c w) (rm : FracPower e (winv (ctxR T).inv w))
    (il : i≤K.length) (jl : j≤K.length) (bi : 12*c.length < i) (bj : 12*e.length<j)
    (fi : FracPower c (K.take i)) (fj : FracPower e (K.take j)) : False := by
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have ni := rootNotInv_ctxR T (by omega) ax
  let inv := (ctxR T).inv
  have mi := fracPower_winv inv rm
  rw [winv_winv ax.inv_inv] at mi
  have mc := S47.frac_sub fm mark
  have me := S47.frac_sub mi mark
  by_cases le : i ≤ j
  · have f₂ := S47.frac_sub fj (List.take_prefix_take_left le).isInfix
    have h := FinWide.four_roots_false ax ni (by decide : 5≤12) ha (ax.root_inv _ he) hc me mc fi
    rw [winv_winv ax.inv_inv] at h
    exact h f₂ (by rw [List.length_take,min_eq_left il];exact bi)
  · have f₁ := S47.frac_sub fi (List.take_prefix_take_left (by omega : j ≤ i)).isInfix
    have e' := fracPower_winv inv fj
    have c' := fracPower_winv inv f₁
    apply FinWide.four_roots_false ax ni (by decide : 5≤12) ha hc (ax.root_inv _ he) mc me e' c'
    rw [winv_length,winv_length,List.length_take,min_eq_left jl];exact bj
end BurnsideOdd.Sp12P
