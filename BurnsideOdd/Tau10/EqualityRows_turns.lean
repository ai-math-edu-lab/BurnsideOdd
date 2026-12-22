import BurnsideOdd.Tau10.EqualityRows_prepared
import BurnsideOdd.Tau11.SeamStage

namespace BurnsideOdd.TenRows.EqualityRows

open WindowBranches RankR RankCtx Ind Final GapMid Sp12C S71 S71d S47h RunCls

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {A B : Wd m}

noncomputable abbrev inverseWord (s : Final5.Stage3 m n 10 (k+1)) := winv (ctxR s.val).inv

theorem ordinary_factor_scan (odd : n%2=1) (floor : 377 ≤ n) {F : Wd m} (h : F ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can) :
    F ∈ S47.SCan (ctxR s.val) ((n:ℚ)/2+31) := by
  have scan := N37.S.P719.Can_sub_lam_H s.val (tieCR s.val) (s.val.dec (k+1))
    (N37.hyp_tieCRB s.val (by decide) (by omega) odd s.property.1) h
  convert scan using 2
  ring

theorem ordinary_inverse_can (odd : n%2=1) (floor : 377 ≤ n) {F : Wd m} (h : F ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can) :
    inverseWord s F ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can := by
  obtain ⟨Z,rfl⟩ := h
  unfold inverseWord
  rw [ctxR_winv]
  exact ⟨FreeGroup.invRev Z,R557.Floor.N37.W.N37.S.Final.comp_ih7 s.val (s.val.dec (k+1))
    (by decide) (by omega) odd s.property.1 Z⟩

structure FactorTurn (s : Final5.Stage3 m n 10 (k+1)) (F P x b : Wd m) where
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

theorem factor_turn_exists (odd : n%2=1) (floor : 377 ≤ n) {F P x y S b v : Wd m}
    (can : F ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can) (original : (ctxR s.val).MaxOcc P (x++y) S)
    (root : b ∈ (ctxR s.val).Root) (comp : (ctxR s.val).IsCompl b (x++y) v)
    (seed : 11*b.length ≤ x.length) (pre : P++x <+: F) : Nonempty (FactorTurn s F P x b) := by
  have scan := ordinary_factor_scan odd floor can
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have bound (z : Wd m) (sub : z <:+: F) (fz : FracPower b z) :
      z.length + 2*(10*b.length) ≤ n*b.length := by
    have h := scan.2 b root z sub fz
    have f := Nat.mul_le_mul_right b.length floor
    have f' : (377:ℚ)*b.length ≤ (n:ℚ)*b.length := by exact_mod_cast f
    exact_mod_cast (show (z.length:ℚ) + 2*(10*b.length) ≤ (n:ℚ)*b.length by nlinarith)
  obtain ⟨tail,eq⟩ := pre
  obtain ⟨t,S',v',W,L,D₁,D₂,D₃,M,E₁,E₂,E₃,R,hF,neg,turn,two,_⟩ :=
    LayoutStageNs.turn_in_factor ax (show 1 ≤ n by omega) original root comp seed
      (by simpa only [List.append_assoc] using eq.symm : F = P ++ x ++ tail) scan.1 bound
  exact ⟨⟨t,S',v',W,L,D₁,D₂,D₃,M,E₁,E₂,E₃,R,hF,neg,turn,two⟩⟩

theorem negative_complement {a : Layout w} (h : PrepInput a.cuts a.ops)
    (below : h.u.length < n*h.a.length) : (ctxR s.val).IsCompl h.a h.u h.v := by
  have turn := h.seam.2.2.2.2.2.2.2.2.1
  rcases turn.compl with c | ⟨eq,_,_⟩
  · exact c
  · have l := congrArg List.length eq
    simp only [List.length_append,length_flatten_replicate] at l
    change h.u.length=n*h.a.length+h.v.length at l
    omega

abbrev reflected {a : Layout w} (h : PrepInput a.cuts a.ops) :=
  inverseWord s (h.a.rotate h.u.length)

theorem selected_factor_turns {a : Layout w} (h : PrepInput a.cuts a.ops)
    (odd : n%2=1) (floor : 377≤n) (below : h.u.length<n*h.a.length)
    (leftSeed : 11*h.a.length≤h.x.length) (rightSeed : 11*h.a.length≤h.y.length) :
    Nonempty (FactorTurn s a.ops.A h.P h.x h.a) ∧
    Nonempty (FactorTurn s (inverseWord s a.ops.B) (inverseWord s h.S) (inverseWord s h.y) (reflected h)) := by
  obtain ⟨canA,canB,_,_,_,pre,suf,_,_,left,right,_,_,root,_,maximal,spell,_⟩ := h.seam
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have comp := negative_complement h below
  have invComp : (ctxR s.val).IsCompl (reflected h) (inverseWord s h.u) (inverseWord s h.v) := by
    obtain ⟨_,_,ray⟩ := comp.rotate_pow (ax.root_primitive _ root).length_pos
    exact ⟨h.v,ray,rfl⟩
  have rootR := ax.root_inv _ (ax.root_rotate _ root h.u.length)
  have maxR := ax.maxOcc_winv maximal
  have lpre : h.P++h.x <+: a.ops.A := (left ▸ List.prefix_append _ _ : h.P++h.x <+: w.left).trans pre
  have rsuf : h.y++h.S <:+ a.ops.B := (by rw [right,List.append_assoc]; exact List.suffix_append _ _ :
    h.y++h.S <:+ w.right) |>.trans suf
  obtain ⟨tail,eqR⟩ := rsuf
  have rpre : inverseWord s h.S ++ inverseWord s h.y <+: inverseWord s a.ops.B := by
    exact ⟨inverseWord s tail,by simpa only [inverseWord,winv_append] using congrArg (inverseWord s) eqR⟩
  have ilen : (reflected h).length = h.a.length := by simp [reflected,inverseWord,winv_length]
  have rSpell : inverseWord s h.u = inverseWord s h.y ++ (inverseWord s h.core ++ inverseWord s h.x) := by
    rw [spell]; simp only [inverseWord,winv_append,List.append_assoc]
  rw [rSpell] at invComp
  change (ctxR s.val).MaxOcc (inverseWord s h.S) (inverseWord s h.u) (inverseWord s h.P) at maxR
  rw [rSpell] at maxR
  have lSpell : h.u = h.x ++ (h.core ++ h.y) := by simpa only [List.append_assoc] using spell
  rw [lSpell] at maximal comp
  exact ⟨factor_turn_exists odd floor canA maximal root comp leftSeed lpre,
    factor_turn_exists odd floor (ordinary_inverse_can odd floor canB) maxR rootR invComp
      (by simpa only [ilen,inverseWord,winv_length] using rightSeed) rpre⟩

end

end BurnsideOdd.TenRows.EqualityRows
