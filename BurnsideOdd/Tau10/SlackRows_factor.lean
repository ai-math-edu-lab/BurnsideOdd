import BurnsideOdd.Tau10.RowAssembly_row
import BurnsideOdd.Tau10.FirstTurnTypeTwo

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind Final GapMid S47h WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {o : Operands w}

private theorem extend_first {j : ℕ} {T : TowerFull m n 10 0 (j : ℕ∞)}
    {a P L d₁ d₂ d₃ v₀ Y : Wd m} (p : T.TurnP1 j a P L d₁ d₂ d₃ v₀ Y) :
    (setData T (D0 T)).TurnP1 j a P L d₁ d₂ d₃ v₀ Y := by
  refine ⟨?_,p.hL,p.hv₀,p.hD₂,?_,?_⟩
  · rw [(setData_extends T (D0 T)).tri_eq (i:=j) (by omega)]
    exact p.tri
  · rw [setData_Can_of_le T _ le_rfl]
    exact p.hZ
  · simpa only [setData_Can_of_le T _ le_rfl,setData_can_of_le T _ le_rfl] using p.hZ3

theorem factor_on_first (h : PrepInput g o) (odd : n%2=1) (floor : 377 ≤ n)
    {L d₁ d₂ d₃ v₀ Y : Wd m} (p : s.val.TurnP1 (k+1) h.a h.P L d₁ d₂ d₃ v₀ Y)
    (seed : 11*h.a.length ≤ h.x.length) :
    ∃ t S' v W rest M E₁ E₂ E₃ R,
      TurnG (ctxR s.val) o.A W h.P (h.x++t) S' h.a v ∧
      (ctxR s.val).Type2 h.P S' v L d₁ d₂ d₃ M E₁ E₂ E₃ R ∧
      (h.x++t) ++ rest = FreeGroup.invRev v₀ ∧
      FreeGroup.invRev rest = M ++ E₁ ∧ E₁.length < 10*h.a.length ∧
      ((h.x++t).length : ℚ) ≤ ((n:ℚ)/2+31)*h.a.length := by
  let T := s.val
  let C := ctxR T
  obtain ⟨canA,_,_,_,_,pre,_,_,_,left,_,_,_,root,fu,maxU,eqU,_⟩ := h.seam
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have H := N37.hyp_tieCRB T (by decide) (by omega) odd s.property.1
  have scan : o.A ∈ S47.SCan C ((n:ℚ)/2+31) := by
    have orig := N37.S.P719.Can_sub_lam_H T (tieCR T) (T.dec (k+1)) H canA
    convert orig using 2 <;> ring
  have pre' : h.P++h.x <+: o.A := (left ▸ List.prefix_append _ _ : h.P++h.x <+: w.left).trans pre
  obtain ⟨Q,eq⟩ := pre'
  have sub : h.x <+: h.u := ⟨h.core++h.y, by simpa [List.append_assoc] using eqU.symm⟩
  have fx := S47.frac_sub fu sub.isInfix
  obtain ⟨P₀,l,t,S',hP,hQ,maximal⟩ := C.exists_maxOcc ⟨h.a,root,fx⟩ h.P Q
  obtain ⟨b,hb,fb⟩ := maximal.1
  have fbx := S47.frac_sub fb (⟨l,t,rfl⟩ : h.x <:+: l ++ h.x ++ t)
  have same := ax.root_length_eq root hb fx fbx seed
  have one : h.a.length ≤ h.x.length := by omega
  have lnil : l=[] := by
    obtain ⟨tail,eqt⟩ := sub
    rw [←eqt] at fu maxU
    have glued := S47.frac_glue (x₁:=l) (x₂:=h.x) (ax.root_primitive b hb).length_pos same
      (S47.frac_sub fb (List.prefix_append (l++h.x) t).isInfix) fu (same.trans_le one)
    exact (maxU.2 l [] P₀ h.S hP (by simp) ⟨b,hb,by simpa [List.append_assoc] using glued⟩).1
  subst l
  simp only [List.nil_append] at maximal fb
  simp only [List.append_nil] at hP
  subst P₀
  have word : o.A = h.P ++ (h.x++t) ++ S' := by rw [←eq,hQ]; simp [List.append_assoc]
  have fa : FracPower h.a (h.x++t) := by
    simpa using S47.frac_glue (x₁:=[]) (x₂:=h.x) (ax.root_primitive _ root).length_pos
      same.symm (by simpa using fx) fb one
  have Z := scan.2 _ root _ (⟨h.P,S',word.symm⟩ : h.x++t <:+: o.A) fa
  have cap : (h.x++t).length + 2*(10*h.a.length) ≤ n*h.a.length := by
    have f := Nat.mul_le_mul_right h.a.length floor
    have fq : (377:ℚ)*h.a.length ≤ (n:ℚ)*h.a.length := by exact_mod_cast f
    exact_mod_cast (show ((h.x++t).length:ℚ) + 2*(10*h.a.length) ≤ (n:ℚ)*h.a.length by nlinarith)
  obtain ⟨a',root',len,v,neg⟩ := ax.exists_compl root fa (by change _ ≤ n*_; omega)
  have full : h.a <+: h.x := by
    obtain ⟨N,line⟩ := h.phase
    cases N with
    | zero =>
      simp at line
      have less := sub.length_le
      rw [line] at less
      have pos : 0 < h.a.length := (ax.root_primitive _ root).length_pos
      change h.x.length ≤ 0 at less
      omega
    | succ N =>
      exact List.prefix_of_prefix_length_le
        (by rw [List.replicate_succ,List.flatten_cons]; exact List.prefix_append _ _)
        (sub.trans line) one
  have first : a' <+: h.x := by
    obtain ⟨rem,ray,_⟩ := neg
    have npos : n = (n-1)+1 := by omega
    have starts : a' <+: (List.replicate n a').flatten := by
      conv_rhs => rw [npos,List.replicate_succ,List.flatten_cons]
      exact List.prefix_append _ _
    have xr : h.x <+: (List.replicate n a').flatten :=
      (List.prefix_append _ t).trans ⟨rem,ray⟩
    exact List.prefix_of_prefix_length_le starts xr (len.trans_le one)
  have ae := List.IsPrefix.eq_of_length (List.prefix_of_prefix_length_le first full len.le) len
  subst a'
  obtain ⟨rem,ray,hv⟩ := neg
  have hmR : ∀ R₀ c, S' = [c]++R₀ → ¬FracPower h.a ((h.x++t)++[c]) := by
    intro R₀ c er ff
    exact List.cons_ne_nil _ _ (maximal.2 [] [c] h.P R₀ (by simp) er ⟨_,root,by simpa using ff⟩).2
  let T' := setData T (D0 T)
  have h3 := ih3 T (by omega)
  have old : h.P ++ (h.x++t) ++ S' ∈ T'.Can (k+1) := word ▸ scan.1
  obtain ⟨rest,M,E₁,E₂,E₃,R,zRest,restEq,far,two⟩ :=
    (extend_first p).type2 le_rfl h3 (T'.toTower.sideFree_zero _ h3) (by omega)
      root old hmR ray (by simp only [List.length_append]; omega) cap
  have vv : v = FreeGroup.invRev rem := hv.trans (TowerGlue.winv_linv _)
  subst v
  exact ⟨t,S',_,C.can (h.P++FreeGroup.invRev rem++S'),rest,M,E₁,E₂,E₃,R,
    ⟨word,scan.1,maximal,root,Or.inl ⟨rem,ray,(TowerGlue.winv_linv _).symm⟩,rfl⟩,
    ⟨two.hL,two.hR,two.hv,two.hres,two.hne,two.triD,two.triE⟩,zRest,restEq,far,Z⟩

end BurnsideOdd.TenRows.SlackRows
