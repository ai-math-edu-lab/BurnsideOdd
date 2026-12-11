import BurnsideOdd.Tau11.LayoutCuts_ordinary

namespace BurnsideOdd.LayoutCuts
open AssemblyGeometry RankR RankCtx Ind Final GapMid Sp12C S71 S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)} {w : AssemblyGeometry.Window s}
  {g : ProductCuts w} {A B : Wd m}

noncomputable abbrev inverseWord (s : Final5.Stage3 m n 11 (k+1)) := winv (ctxR s.val).inv

theorem factor_scan (odd : n%2=1) (floor : 413 ≤ n) {F : Wd m} (h : F ∈ (DF s.val).Can) :
    F ∈ S47.SCan (ctxR s.val) ((n:ℚ)/2+34) := by
  have scan := N37.S.P719.Can_sub_lam_H s.val (tieCR s.val) (s.val.dec (k+1))
    (N37.hyp_tieCRB s.val (by decide) (by omega) odd s.property.1) h
  convert scan using 2
  ring

theorem inverse_canonical (odd : n%2=1) (floor : 413 ≤ n) {F : Wd m} (h : F ∈ (DF s.val).Can) :
    inverseWord s F ∈ (DF s.val).Can := by
  obtain ⟨Z,rfl⟩ := h
  unfold inverseWord
  rw [ctxR_winv]
  exact ⟨FreeGroup.invRev Z,R557.Floor.N37.W.N37.S.Final.comp_ih7 s.val (s.val.dec (k+1))
    (by decide) (by omega) odd s.property.1 Z⟩

structure FactorTurn (s : Final5.Stage3 m n 11 (k+1)) (F P x b : Wd m) where
  t : Wd m
  S : Wd m
  v : Wd m
  W : Wd m
  L : Wd m
  D₁ : Wd m
  D₂ : Wd m
  D₃ : Wd m
  M : Wd m
  E₁ : Wd m
  E₂ : Wd m
  E₃ : Wd m
  R : Wd m
  above : F = P ++ (x ++ t) ++ S
  negative : (ctxR s.val).IsCompl b (x ++ t) v
  turn : TurnG (ctxR s.val) F W P (x ++ t) S b v
  two : (ctxR s.val).Type2 P S v L D₁ D₂ D₃ M E₁ E₂ E₃ R

theorem factor_turn_exists (odd : n%2=1) (floor : 413 ≤ n) {F P x y S b v : Wd m}
    (can : F ∈ (DF s.val).Can) (original : (ctxR s.val).MaxOcc P (x++y) S)
    (root : b ∈ (ctxR s.val).Root) (comp : (ctxR s.val).IsCompl b (x++y) v)
    (seed : 12*b.length ≤ x.length) (pre : P++x <+: F) : Nonempty (FactorTurn s F P x b) := by
  have scan := factor_scan odd floor can
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have bound (z : Wd m) (sub : z <:+: F) (fz : FracPower b z) :
      z.length + 2*(11*b.length) ≤ n*b.length := by
    have h := scan.2 b root z sub fz
    have f := Nat.mul_le_mul_right b.length floor
    have f' : (413:ℚ)*b.length ≤ (n:ℚ)*b.length := by exact_mod_cast f
    exact_mod_cast (show (z.length:ℚ) + 2*(11*b.length) ≤ (n:ℚ)*b.length by nlinarith)
  obtain ⟨tail,eq⟩ := pre
  obtain ⟨t,S',v',W,L,D₁,D₂,D₃,M,E₁,E₂,E₃,R,hF,neg,turn,two,_⟩ :=
    LayoutStageNs.turn_in_factor ax (show 1 ≤ n by omega) original root comp seed
      (by simpa only [List.append_assoc] using eq.symm : F = P ++ x ++ tail) scan.1 bound
  exact ⟨⟨t,S',v',W,L,D₁,D₂,D₃,M,E₁,E₂,E₃,R,hF,neg,turn,two⟩⟩

namespace Seam
variable (c : Seam g A B)

noncomputable abbrev reflectedRoot := inverseWord s (c.b.rotate c.u.length)

theorem both_factor_turns (odd : n%2=1) (floor : 413 ≤ n)
    (tight : Tight s.val w.V) (pos : c.Positioned) :
    Nonempty (FactorTurn s A c.P c.x c.b) ∧
    Nonempty (FactorTurn s (inverseWord s B) (inverseWord s c.S) (inverseWord s c.y) c.reflectedRoot) := by
  obtain ⟨_,_,leftSeed,rightSeed⟩ := c.seam_lengths floor tight pos
  obtain ⟨canA,canB,_,_,_,pre,suf,_,_,left,right,_,_,root,_,maximal,spell,_⟩ := c.selected
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have comp := c.below_complement
  have invComp : (ctxR s.val).IsCompl c.reflectedRoot (inverseWord s c.u) (inverseWord s c.v) := by
    obtain ⟨_,_,ray⟩ := comp.rotate_pow (ax.root_primitive _ root).length_pos
    exact ⟨c.v,ray,rfl⟩
  have rootR := ax.root_inv _ (ax.root_rotate _ root c.u.length)
  have maxR := ax.maxOcc_winv maximal
  have lpre : c.P++c.x <+: A := (left ▸ List.prefix_append _ _ : c.P++c.x <+: w.left).trans pre
  have rsuf : c.y++c.S <:+ B := (by rw [right,List.append_assoc]; exact List.suffix_append _ _ :
    c.y++c.S <:+ w.right) |>.trans suf
  obtain ⟨tail,eqR⟩ := rsuf
  have rpre : inverseWord s c.S ++ inverseWord s c.y <+: inverseWord s B := by
    exact ⟨inverseWord s tail,by simpa only [inverseWord,winv_append] using congrArg (inverseWord s) eqR⟩
  have ilen : c.reflectedRoot.length = c.b.length := by simp [reflectedRoot,inverseWord,winv_length]
  have rSpell : inverseWord s c.u = inverseWord s c.y ++ (inverseWord s c.Q ++ inverseWord s c.x) := by
    rw [spell]; simp only [inverseWord,winv_append,List.append_assoc]
  rw [rSpell] at invComp
  change (ctxR s.val).MaxOcc (inverseWord s c.S) (inverseWord s c.u) (inverseWord s c.P) at maxR
  rw [rSpell] at maxR
  have lSpell : c.u = c.x ++ (c.Q ++ c.y) := by simpa only [List.append_assoc] using spell
  rw [lSpell] at maximal comp
  exact ⟨factor_turn_exists odd floor canA maximal root comp leftSeed lpre,
    factor_turn_exists odd floor (inverse_canonical odd floor canB) maxR rootR invComp
      (by simpa only [ilen,inverseWord,winv_length] using rightSeed) rpre⟩

end Seam
end BurnsideOdd.LayoutCuts
