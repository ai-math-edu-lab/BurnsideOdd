import BurnsideOdd.Sp12XAnchor
import BurnsideOdd.FactorShape
import BurnsideOdd.LayLargeF

namespace BurnsideOdd.Sp12X

open RankCtx RankR Ind S71 S71b S71c GapMid

variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))

theorem prefix_blocker {W P x t w S' a c v : Wd m} {b : ℕ}
    (hC : (ctxR T).Axioms) (hW : W=P++x++t) (hmax : (ctxR T).MaxOcc P w S')
    (ha : a ∈ (ctxR T).Root) (hfw : FracPower a w) (hxw : x <+: w)
    (hxl : 13*a.length ≤ x.length) (hv : OccAt (ctxR T) 63 W b v)
    (hc : c ∈ (ctxR T).Root) (hfc : FracPower c v) (hbefore : b<P.length) :
    b+v.length < P.length+13*c.length := by
  by_contra! hov
  have hcl := S47.root_pos hC hc
  have hal := S47.root_pos hC ha
  have hvW := hv.win
  have hvend := hv.end_le
  have hWl : W.length = P.length+x.length+t.length := by rw [hW]; simp only [List.length_append]
  obtain ⟨o, ho⟩ : ∃ o, o = min (b + v.length - P.length) x.length := ⟨_, rfl⟩
  have hol : o ≤ x.length := by omega
  have hO : win W P.length o <+: x := TurnProp.win_pre hW hol
  have hOl : (win W P.length o).length = o := win_length (by omega)
  have hOv : win W P.length o <:+: v := by
    have h0 := win_sub W (i := b) (l := v.length) (j := P.length) (m := o) (by omega)
      (by omega) hvend
    rwa [hvW] at h0
  have hOc : FracPower c (win W P.length o) := S71.fracPower_infix hfc hOv
  have hOa : FracPower a (win W P.length o) :=
    S71.fracPower_infix hfw (hO.trans hxw).isInfix
  have hca : c.length = a.length := by
    by_cases hcase : b + v.length - P.length ≤ x.length
    · exact (hC.root_length_eq hc ha hOc hOa (by rw [hOl, RankR.ctxR_τ]; omega)).symm
    · exact hC.root_length_eq ha hc hOa hOc (by rw [hOl, RankR.ctxR_τ]; omega)
  have hPne : P ≠ [] := by
    intro h0; rw [h0, List.length_nil] at hbefore; omega
  obtain ⟨P₀, z, hPz⟩ : ∃ P₀ z, P = P₀ ++ [z] :=
    ⟨P.dropLast, P.getLast hPne, (List.dropLast_append_getLast hPne).symm⟩
  have hP₀ : P₀.length + 1 = P.length := by
    rw [hPz, List.length_append, List.length_singleton]
  have hz : win W P₀.length 1 = [z] := by
    have h := win_of_eq (W := W) (P := P₀) (w := [z]) (S := x ++ t)
      (by rw [hW, hPz]; simp only [List.append_assoc])
    rwa [List.length_singleton] at h
  have hzO : [z] ++ win W P.length o = win W P₀.length (1 + o) := by
    rw [win_add, hz, hP₀]
  have hzv : [z] ++ win W P.length o <:+: v := by
    rw [hzO]
    have h0 := win_sub W (i := b) (l := v.length) (j := P₀.length) (m := 1 + o) (by omega)
      (by omega) hvend
    rwa [hvW] at h0
  have hzc : FracPower c ([z] ++ win W P.length o) := S71.fracPower_infix hfc hzv
  obtain ⟨z', hz'⟩ := FShape.frac_cons_left (List.ne_nil_of_length_pos hal) hfw
  have hz'O : FracPower a ([z'] ++ win W P.length o) := by
    refine S71.fracPower_infix hz' ?_
    exact (List.prefix_append_right_inj [z']).mpr (hO.trans hxw) |>.isInfix
  have hsuf := TurnProp.period_suffix hzc hz'O hca hcl (by rw [hOl]; omega) le_rfl
  have hzz : z = z' := by
    have := hsuf.eq_of_length (by simp)
    simpa using this
  subst hzz
  have h := (hmax.2 [z] [] P₀ S' hPz (by simp) ⟨a, ha, by simpa using hz'⟩).1
  exact List.cons_ne_nil _ _ h

private theorem factor_no_entry {A P w S a x t L D u : Wd m} {i b : ℕ}
    (ax : (ctxR T).Axioms) (hW : A=P++x++t) (hmax : (ctxR T).MaxOcc P w S)
    (ha : a ∈ (ctxR T).Root) (fw : FracPower a w) (xpre : x <+: w) (xl : 13*a.length ≤ x.length)
    (loss : P=L++D) (Dsh : S47.Short (ctxR T) 12 D) (arm : S47.Short (ctxR T) 26 (L.drop i))
    (hi : i≤b) (hb : b<L.length) (high : OccAt (ctxR T) 63 A b u) : False := by
  have plen : P.length = L.length+D.length := by rw [loss,List.length_append]
  obtain ⟨c,hc,fc,big⟩ := high.root
  have stop := prefix_blocker T ax hW hmax ha fw xpre xl high hc fc (by omega)
  let j := min (b+u.length) P.length
  have alen := high.end_le
  have pA : P.length ≤ A.length := by rw [hW];simp
  have sh := arm.append Dsh
  have eq : win A i (P.length-i) = L.drop i ++ D := by
    have e₁ : win A i (P.length-i) = win P i (P.length-i) :=
      FShape.win_pre_eq (show P <+: A from ⟨x++t,by rw [hW,List.append_assoc]⟩) (List.prefix_refl P) (by omega)
    rw [e₁,win,List.take_of_length_le (by rw [List.length_drop])]
    rw [loss,List.drop_append_of_le_length (by omega)]
  have sub := win_sub A (i:=i) (l:=P.length-i) (j:=b) (m:=j-b) hi (by dsimp [j];omega) (by omega)
  have vu := win_sub A (i:=b) (l:=u.length) (j:=b) (m:=j-b) le_rfl (by dsimp [j];omega) alen
  rw [eq] at sub
  rw [high.win] at vu
  have lt := sh c hc _ sub (S47.frac_sub fc vu)
  rw [win_length (by dsimp [j];omega)] at lt
  dsimp [j] at lt
  omega

theorem seam_no_entry {A B X P w S a v Y x Q y L M R D : Wd m} {i b : ℕ}
    (hn : 449 ≤ n) (d : SeamInput T A B X P w S a v Y x Q y) (cuts : Cuts (ctxR T) P w S a L M R)
    (mid : S47.Short (ctxR T) 26 M) (loss : P=L++D) (side : P719a.SideBitC (ctxR T) D)
    (arm : S47.Short (ctxR T) 26 (L.drop i)) (hi : i≤b) (hb : b<L.length)
    {u : Wd m} (high : OccAt (ctxR T) 63 A b u) : False := by
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨_,xl,_⟩ := seam_lengths T d cuts mid hn
  obtain ⟨t,ht⟩ := d.left
  exact factor_no_entry T ax ht.symm d.turn.max d.turn.root (S47h.compl_fracPower d.turn.compl)
    ⟨Q++y,by rw [d.split,List.append_assoc]⟩ (by omega) loss
    (FinWide.sideBit_short ax (by change 1≤12;decide) le_rfl side) arm hi hb high

theorem seam_no_entry_right {A B X P w S a v Y x Q y L M R D : Wd m} {i b : ℕ}
    (hn : 449 ≤ n) (d : SeamInput T A B X P w S a v Y x Q y) (cuts : Cuts (ctxR T) P w S a L M R)
    (mid : S47.Short (ctxR T) 26 M) (loss : S=D++R) (side : P719a.SideBitC (ctxR T) D)
    (arm : S47.Short (ctxR T) 26 ((winv (ctxR T).inv R).drop i)) (hi : i≤b) (hb : b<R.length)
    {u : Wd m} (high : OccAt (ctxR T) 63 (winv (ctxR T).inv B) b u) : False := by
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨_,_,yl⟩ := seam_lengths T d cuts mid hn
  obtain ⟨t,ht⟩ := d.right
  let inv := (ctxR T).inv
  have hW : winv inv B=winv inv S ++ winv inv y ++ winv inv t := by
    rw [← ht];simp only [winv_append]
  have yp : winv inv y <+: winv inv w := by
    rw [d.split,winv_append];exact List.prefix_append _ _
  have ls : winv inv S=winv inv R++winv inv D := by rw [loss,winv_append]
  have ds : S47.Short (ctxR T) 12 D := FinWide.sideBit_short ax (by change 1≤12;decide) le_rfl side
  apply factor_no_entry T ax hW (ax.maxOcc_winv d.turn.max) (ax.root_inv _ d.turn.root)
    (fracPower_winv inv (S47h.compl_fracPower d.turn.compl)) yp (by simp only [winv_length];omega) ls
    (LayLarge.short_winv T ax ds) arm hi (by rwa [winv_length]) high

theorem guard_entry_bound {W u v f : Wd m} {p b K t : ℕ} (ax : (ctxR T).Axioms)
    (guard : OccAt (ctxR T) 63 W p u) (occ : OccAt (ctxR T) 63 W b v)
    (hb : p<b) (hf : f ∈ (ctxR T).Root) (frac : FracPower f v)
    (short : S47.Short (ctxR T) t (win W (p+u.length) (K-(p+u.length))))
    (hend : b+v.length ≤ K) (hK : K ≤ W.length) : v.length < (13+t)*f.length := by
  obtain ⟨g,hg,fg,_⟩ := guard.root
  have overlap := guard.overlap ax occ hb hg fg hf frac
  rw [ctxR_τ] at overlap
  have minle := Nat.mul_le_mul_left 13 (Nat.min_le_right g.length f.length)
  have after := guard.lt_end ax (by change 13≤63;decide) occ hb
  let j := max b (p+u.length)
  let e := b+v.length
  have sub := win_sub W (i:=p+u.length) (l:=K-(p+u.length)) (j:=j) (m:=e-j)
    (by dsimp [j];omega) (by dsimp [j,e];omega) (by omega)
  have sv := win_sub W (i:=b) (l:=v.length) (j:=j) (m:=e-j)
    (by dsimp [j];omega) (by dsimp [j,e];omega) occ.end_le
  rw [occ.win] at sv
  have lt := short f hf _ sub (S47.frac_sub frac sv)
  rw [win_length (by dsimp [j,e];omega)] at lt
  rw [Nat.add_mul]
  dsimp [j,e] at lt
  omega

end BurnsideOdd.Sp12X
