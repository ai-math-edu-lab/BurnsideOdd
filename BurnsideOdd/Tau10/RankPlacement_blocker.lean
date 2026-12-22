import BurnsideOdd.Tau10.RankPlacement_bounds

namespace BurnsideOdd.RankPlacement

open RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C RunCls Sp12X

variable {m n : ℕ} {s : Final5.Stage3 m n 10 1}

section

variable {k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

theorem prefix_blocker {W P x t w S' a c v : Wd m} {b : ℕ}
    (hC : (ctxR T).Axioms) (hW : W=P++x++t) (hmax : (ctxR T).MaxOcc P w S')
    (ha : a ∈ (ctxR T).Root) (hfw : FracPower a w) (hxw : x <+: w)
    (hxl : 11*a.length ≤ x.length) (hv : OccAt (ctxR T) 53 W b v)
    (hc : c ∈ (ctxR T).Root) (hfc : FracPower c v) (hbefore : b<P.length) :
    b+v.length < P.length+11*c.length := by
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

end

theorem blocked_end (hn : 377≤n) {A P x t w S a L D : Wd m}
    (word : A=P++x++t) (maximal : (ctxR s.val).MaxOcc P w S)
    (ha : a∈(ctxR s.val).Root) (fw : FracPower a w) (xp : x<+:w)
    (xl : 11*a.length≤x.length) (cut : P=L++D) (run : P719a.Lr D)
    {i : ℕ} {v c : Wd m} (hi : i<L.length) (oc : OccAt (ctxR s.val) 53 A i v)
    (hc : c∈(ctxR s.val).Root) (fc : FracPower c v) :
    i+v.length < L.length+12*c.length := by
  have ax := (RankR.hyps s.val (by omega) (by decide) (by omega)).1
  have pl := congrArg List.length cut
  simp only [List.length_append] at pl
  have stop := prefix_blocker s.val ax word maximal ha fw xp xl oc hc fc (by omega)
  let j := min (i+v.length) P.length
  by_cases early : j<L.length
  · have := S47.root_pos ax hc
    dsimp [j] at early
    omega
  have eA : A=L++D++(x++t) := by rw [word,cut];simp only [List.append_assoc]
  have eq := win_of_eq eA
  have za : P.length≤A.length := by rw [word];simp
  have sub := win_sub A (i:=L.length) (l:=D.length) (j:=L.length) (m:=j-L.length) le_rfl
    (by dsimp [j];omega) (by omega)
  rw [eq] at sub
  have rh := win_sub A (i:=i) (l:=v.length) (j:=L.length) (m:=j-L.length) hi.le
    (by dsimp [j];omega) oc.end_le
  rw [oc.win] at rh
  have loss := run_one_short10 s.val hn run c hc _ sub (S47.frac_sub fc rh)
  rw [win_length (by dsimp [j];omega)] at loss
  simp only [Nat.one_mul] at loss
  dsimp [j] at loss
  omega

def BlockedFactor (s : Final5.Stage3 m n 10 1) (L : Wd m) : Prop :=
  ∃ A, A∈(rankData s.val (tieCR s.val) (s.val.dec 1)).Can ∧ L <+: A ∧
    ∀ i v c, i<L.length → OccAt (ctxR s.val) 53 A i v →
      c∈(ctxR s.val).Root → FracPower c v → i+v.length < L.length+12*c.length

end BurnsideOdd.RankPlacement
