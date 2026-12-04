import BurnsideOdd.Sp718B

namespace BurnsideOdd.Sp718

open RankCtx RankR Ind S71 S71b S71c L510 GapMid L718 RunCls

theorem far_overlap {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))
    (ax : (ctxR T).Axioms) {A Z L U W V a₀ a₁ G z b : Wd m} {kr f : ℕ}
    (nr : NonRoot T V) (data : R78Data T V a₀ a₁ G kr τ)
    (preA : L <+: A) (preZ : L <+: Z)
    (frame : Z = U ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 2 ++ W)
    (start : U.length < f) (entry : f < U.length + (w0 a₀ a₁ τ).length)
    (cut : U.length + 2*V.length < L.length)
    (stop : L.length ≤ U.length + 2*V.length + (w0 a₀ a₁ τ).length)
    (far : OccAt (ctxR T) (5*τ+3) A f z) (reach : L.length ≤ f+z.length)
    (root : b ∈ (ctxR T).Root) (frac : FracPower b z) :
    L.length - f < V.length + b.length - Nat.gcd V.length b.length ∧
    (G ≠ [] → (w0 a₀ a₁ τ).length <
      (a₀++a₁).length + b.length - Nat.gcd (a₀++a₁).length b.length) ∧
    ((∃ j, b = (a₀++a₁).rotate j) → G = []) := by
  let Y := V.rotate kr
  let w := w0 a₀ a₁ τ
  have D : Loc4.PatD (ctxR T) Y w G (a₀++a₁) := Loc4.patD_rotV T ax nr data
  have yl : Y.length = V.length := List.length_rotate _ _
  have yg := congrArg List.length D.eq
  simp only [List.length_append] at yg
  have eqPat : Pat Y w 2 = w ++ G ++ w ++ G ++ w := by
    rw [D.eq]; simp [Pat,GapMid.pw,List.replicate_succ,List.append_assoc]
  have form : Z = (U++w) ++ (G++w++G) ++ (w++W) := by
    rw [frame]; change U ++ Pat Y w 2 ++ W = _
    rw [eqPat]; simp only [List.append_assoc]
  obtain ⟨P,S,occ,hp⟩ := far
  have ez : S71d.seg A f (f+z.length) = z := S71d.seg_eq occ.1 hp.symm (by rw [hp])
  have part : FracPower b (S71d.seg A f L.length) :=
    S71.fracPower_infix frac (ez ▸ S71d.seg_sub A (le_refl f) reach)
  have yz : FracPower Y (S71d.seg A f L.length) := by
    rw [seg_pre_eq preA preZ (le_refl _)]
    exact S71.fracPower_infix (D.frac 2) (GapMid.seg_eq frame ▸
      S71d.seg_sub Z start.le (by rw [length_pat,List.length_rotate]; simpa only [Nat.add_assoc] using stop))
  have bound : (S71d.seg A f L.length).length < Y.length+b.length-Nat.gcd Y.length b.length := by
    by_contra! big
    obtain ⟨j,eq⟩ := common_frac_power D.prim (ax.root_primitive _ root) yz part big
    exact D.notRoot ((S71b.rotate_back D.ypos eq) ▸ ax.root_rotate _ root _)
  rw [S71d.length_seg _ preA.length_le,yl] at bound
  have middle : S71d.seg Z (U.length+w.length) (U.length+2*V.length) = G++w++G := by
    apply S71d.seg_eq form
    · simp only [List.length_append]
    · simp only [List.length_append]; omega
  have ext : FracPower b (G++w++G) := by
    rw [← middle, ← seg_pre_eq preA preZ cut.le]
    exact S71.fracPower_infix part (S71d.seg_sub A entry.le cut.le)
  have unequal (hne : G ≠ []) : ¬ ∃ j, b = (a₀++a₁).rotate j := by
    rintro ⟨j,rfl⟩
    exact hne (((data.2.2.2.2.resolve_left hne).2 G G (List.suffix_refl _) (List.prefix_refl _)
      (GapMid.frac_rotate j ext)).1)
  refine ⟨bound,?_,fun rot => by_contra fun h => unequal h rot⟩
  intro hne
  have maxw := data.2.2.2.2.resolve_left hne
  have fw := S71.fracPower_infix ext (show w <:+: G++w++G from ⟨_,_,rfl⟩)
  by_contra! big
  exact unequal hne (common_frac_power (ax.root_primitive _ D.root) (ax.root_primitive _ root) maxw.1 fw big)

end BurnsideOdd.Sp718
