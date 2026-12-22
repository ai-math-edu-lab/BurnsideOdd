import BurnsideOdd.Tau10.SlackRows_right_facing
import BurnsideOdd.Tau10.EqualityRows_left_rows

namespace BurnsideOdd.TenRows.EqualityRows

open RankR RankCtx Ind S71 S71d GapMid WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem next_reference (a : Layout w) (floor : 377≤n) (ix : a.edits.gap<(labels a.cuts).length)
    (raw : a.cuts.pp<a.cuts.qq) (located : a.cuts.qq≤(labels a.cuts).getD a.edits.gap 0) :
    let g := a.cuts
    let C := ctxR s.val
    let inv := inverseWord s
    ∃ P u S v d A L d₁ d₂ d₃ rem e₁ e₂ R,
      Turned s.val (tieCR s.val) (inv g.X) (inv S) (inv u) (inv P) ∧
      P.length=(labels g).getD a.edits.gap 0 ∧ g.qq≤P.length ∧
      d∈C.Root ∧ C.IsCompl d (inv u) v ∧
      C.Type2 (inv S) (inv (seg g.X g.pp P.length)++A) v L d₁ d₂ d₃ rem e₁ e₂
        (inv a.cuts.sR) R ∧ e₂=inv (seg g.X g.qq P.length) := by
  let g := a.cuts
  let inv := inverseWord s
  let i := a.edits.gap
  let j := (labels g).getD i 0
  let b := a.edits.block i
  obtain ⟨P₀,x₀,P,x,c,y,S,r₀,r₁,d,v,L,d₁,d₂,e₁,e₂,R,oc,oc',hd,comp,ty,suf,cut⟩ :=
    SlackRows.next_facing_data a ix
  obtain ⟨A,wa⟩ := suf
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have Hx := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) (scanX g)
  have mem : j∈labels g := by dsimp only [j,i];rw [CanAlt.getD_lt _ ix];exact List.getElem_mem ix
  obtain ⟨tr,lbl⟩ := GapMid.turned_of_occ s.val (tieCR s.val) ax Hx mem oc
  have eqj : P₀.length=j := by first | exact lbl | exact lbl.symm
  have le : g.qq≤P₀.length := eqj ▸ located
  have bef : g.pp<P₀.length := raw.trans_le le
  have orig := tr.1.1
  have now : A++g.X.drop g.pp=P++(x++c++y)++S := wa
  have clos := (CoreBroad.left_side_close ax orig tr.1.2.1 now (occAux_data _ _ _ oc').1 ty.hL bef).1
  have sizes := congrArg List.length orig
  simp only [List.length_append] at sizes
  have coord : P.length+g.pp=P₀.length+A.length := clos
  have lit : (A++g.X.drop g.pp).drop P.length=x++(c++y++S) := by
    rw [now];simp only [List.append_assoc,List.drop_left]
  have tail : (A++g.X.drop g.pp).drop P.length=g.X.drop P₀.length := by
    rw [List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append,List.drop_drop]
    congr 1;omega
  have old : g.X.drop P₀.length=x₀++(c++y++S) := by
    rw [orig];simp only [List.append_assoc,List.drop_left]
  have xx := List.append_cancel_right (lit.symm.trans (tail.trans old))
  subst x
  have Pspell : P=A++seg g.X g.pp P₀.length := by
    have h : (A++g.X.drop g.pp).take P.length=P := by rw [now];simp only [List.append_assoc,List.take_left]
    rw [←h,List.take_append,List.take_of_length_le (by omega),show P.length-A.length=P₀.length-g.pp by omega]
    unfold seg;rw [List.drop_take]
  let u := x₀++c++y
  have refl := RankCtx.Type2.winv' (ctxR_can_winv s.val) (ctxR_tri_winv s.val) ty
  have ip : inv P=inv (seg g.X g.pp P₀.length)++inv A := by rw [Pspell];exact winv_append ..
  obtain ⟨_,_,cycle⟩ := comp.rotate_pow (ax.root_primitive _ hd).length_pos
  have ri : Turned s.val (tieCR s.val) (inv g.X) (inv S) (inv u) (inv P₀) := by
    refine ⟨longOcc_winv ax tr.1,?_⟩
    dsimp only [inv,inverseWord];rw [winv_length]
    exact (GapMid.turned_winv s.val (by decide) (by omega) Hx tr.1).mp tr.2
  have sc := (a.edits.afterGap ix).2.1
  refine ⟨P₀,u,S,inv v,inv (d.rotate u.length),inv A,inv R,inv e₂,inv e₁,inv b.E,inv b.v,
    inv d₂,inv d₁,inv L,ri,eqj,le,ax.root_inv _ (ax.root_rotate _ hd _),⟨v,cycle,rfl⟩,?_,congrArg inv (cut bef)⟩
  rw [←ip,sc]
  exact refl

end BurnsideOdd.TenRows.EqualityRows
