import BurnsideOdd.Tau10.SlackRows_cases
import BurnsideOdd.Tau10.SlackRows_return
import BurnsideOdd.Tau10.SiteScan

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind GapMid S47h WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem backward_cap {a v₀ d₂ L K tail x : Wd m}
    (N : ℕ) (old : FreeGroup.invRev v₀ ++ tail <+: GapMid.pw a N)
    (bare : d₂++v₀=GapMid.pw (FreeGroup.invRev a) n)
    (phase : x <:+ GapMid.pw (FreeGroup.invRev a) x.length ++ d₂)
    (inword : x <:+ L) (endK : K.length < tail.length)
    (same : P719.lcp (FreeGroup.invRev L) tail=FreeGroup.invRev K) : x.length ≤ K.length := by
  have eq := congrArg FreeGroup.invRev bare
  simp only [GapMid.pw,FreeGroup.invRev_append,invRev_flatten_replicate,FreeGroup.invRev_invRev] at eq
  have pred := prefix_invRev_of_suffix phase
  simp only [GapMid.pw,FreeGroup.invRev_append,invRev_flatten_replicate,FreeGroup.invRev_invRev] at pred
  let V := FreeGroup.invRev v₀
  have ext : V ++ FreeGroup.invRev x <+: GapMid.pw a (n+x.length) := by
    rw [GapMid.pw,flatten_replicate_add,←eq,List.append_assoc]
    exact (List.prefix_append_right_inj V).mpr pred
  have common := old.trans (S41.pow_prefix_pow a (Nat.le_max_left N (n+x.length)))
  have common' := ext.trans (S41.pow_prefix_pow a (Nat.le_max_right N (n+x.length)))
  have cmp : FreeGroup.invRev x <+: tail ∨ tail <+: FreeGroup.invRev x := by
    rcases le_total (V++FreeGroup.invRev x).length (V++tail).length with le|le
    · exact Or.inl ((List.prefix_append_right_inj V).mp (List.prefix_of_prefix_length_le common' common le))
    · exact Or.inr ((List.prefix_append_right_inj V).mp (List.prefix_of_prefix_length_le common common' le))
  have inside := prefix_invRev_of_suffix inword
  rcases cmp with le|le
  · have bound := P719.prefix_lcp _ _ _ inside le
    rw [same] at bound
    simpa using bound.length_le
  · have bound := P719.prefix_lcp _ _ _ (le.trans inside) (List.prefix_refl _)
    rw [same] at bound
    have := bound.length_le
    simp only [FreeGroup.invRev_length] at this
    omega

theorem forward_site {r : RealizedRow w true} (h : PrepInput r.a.cuts r.a.ops)
    (floor : 377≤n) {U S' v W L d₁ d₂ d₃ M E₁ E₂ E₃ R Y v₀ t K N₀ : Wd m}
    (p : s.val.TurnP1 (k+1) h.a h.P L d₁ d₂ d₃ v₀ Y)
    (turn : TurnG (ctxR s.val) r.a.ops.A W h.P U S' h.a v)
    (two : (ctxR s.val).Type2 h.P S' v L d₁ d₂ d₃ M E₁ E₂ E₃ R)
    (comp : (ctxR s.val).IsCompl h.a U v)
    (deep : 10*h.a.length ≤ U.length) (low : U.length < n*h.a.length)
    (long : 11*h.a.length ≤ M.length)
    (orig : h.u=FreeGroup.invRev v₀++t) (pre : L++d₃=N₀++K)
    (kt : FreeGroup.invRev K <+: t) (lt : K.length<t.length)
    (same : P719.lcp (FreeGroup.invRev (L++d₃)) t=FreeGroup.invRev K) :
    ∃ y Q, E₃++R=y++Q ∧ W=N₀++(K++M++y)++Q ∧
      (ctxR s.val).MaxOcc N₀ (K++M++y) Q ∧
      FracPower (FreeGroup.invRev h.a) (K++M++y) ∧ y.length<10*h.a.length := by
  let C := ctxR s.val
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨N,old⟩ := h.phase
  rw [orig] at old
  have vr : d₂++M <+: GapMid.pw (FreeGroup.invRev h.a) n := by
    have vpre : v <+: GapMid.pw (FreeGroup.invRev h.a) n :=
      ⟨_,by simpa only [GapMid.pw,ctxR_n,ctxR_inv,TowerGlue.winv_linv] using comp.append_winv⟩
    exact (show d₂++M <+: v from ⟨E₁,two.hv.symm⟩).trans vpre
  have mv : M <+: v₀ := (List.prefix_append_right_inj d₂).mp (p.hv₀ ▸ vr)
  have canRead : FreeGroup.invRev M++FreeGroup.invRev K <:+: h.u := by
    obtain ⟨b,em⟩ := mv
    obtain ⟨z,ez⟩ := kt
    refine ⟨FreeGroup.invRev b,z,?_⟩
    rw [orig,←em,←ez,FreeGroup.invRev_append]; simp only [List.append_assoc]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,fu,_⟩ := h.seam
  have f := fracPower_winv (ctxR s.val).inv (S47.frac_sub fu canRead)
  have fkm : FracPower (FreeGroup.invRev h.a) (K++M) := by
    simpa only [ctxR_inv,TowerGlue.winv_linv,FreeGroup.invRev_append,FreeGroup.invRev_invRev] using f
  have root := ax.root_inv _ turn.root
  rw [ctxR_inv,TowerGlue.winv_linv] at root
  obtain ⟨P,x,y,Q,near,far,site⟩ := C.exists_maxOcc ⟨_,root,fkm⟩ N₀ (E₃++R)
  have site' : C.MaxOcc P ((x++K)++M++y) Q := by simpa only [List.append_assoc] using site
  have pred := ax.prolong_left turn.root comp two long
    (isFrac_infix site'.1 (List.prefix_append ((x++K)++M) y).isInfix)
  rw [ctxR_inv,TowerGlue.winv_linv] at pred
  have back : x++K <:+ L++d₃ := ⟨P,by rw [pre,near,List.append_assoc]⟩
  have le := backward_cap N old p.hv₀ pred back lt same
  have nil : x=[] := List.length_eq_zero_iff.mp (by simp only [List.length_append] at le; omega)
  subst x
  simp only [List.nil_append,List.append_nil] at near site'
  subst P
  have fw : M++y <:+: K++M++y := ⟨K,[], by simp [List.append_assoc]⟩
  have bound := ax.no_swallow_right turn.root (turn.hA ▸ turn.can) turn.max comp deep low two long
    (show y <+: E₃++R from ⟨Q,far.symm⟩) (isFrac_infix site'.1 fw)
  obtain ⟨c,hc,fc⟩ := site'.1
  have km := (List.prefix_append (K++M) y).isInfix
  have len := ax.root_length_eq root hc fkm (S47.frac_sub fc km)
    (by simp [ctxR_τ,FreeGroup.invRev_length,List.length_append]; omega)
  have frac : FracPower (FreeGroup.invRev h.a) (K++M++y) := by
    simpa using S47.frac_glue (x₁:=[]) (x₂:=K++M) (y:=y) (ax.root_primitive _ root).length_pos
      len.symm (by simpa using fkm) fc (by simp [FreeGroup.invRev_length]; omega)
  refine ⟨y,Q,far,?_,site',frac,bound⟩
  rw [turn.hB,two.hres]
  simp only [←List.append_assoc] at pre ⊢
  rw [pre]; simp only [List.append_assoc]; rw [far]

end BurnsideOdd.TenRows.SlackRows
