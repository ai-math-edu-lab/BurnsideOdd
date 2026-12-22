import BurnsideOdd.Tau10.EqualityRows_next_edit
import BurnsideOdd.Tau10.RowAssembly_rowX

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind S71c S71d GapMid EqualityRows RunCls WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem next_at_retained (r : RealizedRowX w true) (floor : 377≤n)
    (pq : r.a.cuts.pp<r.a.cuts.qq) (ix : r.a.edits.gap<(labels r.a.cuts).length) :
    r.a.cuts.qq≤(labels r.a.cuts).getD r.a.edits.gap 0 := by
  obtain ⟨P,x,c,y,S,b,oc,_,side,dis,_⟩ := r.selectedNext ix
  have before : r.a.cuts.pp<P.length := by
    by_contra! le
    rcases dis with bound|⟨_,_,d,hd,fr⟩
    · omega
    · exact RowConstruction.copy_not_frac r.a floor ⟨d,hd,S47.frac_sub fr (seg_sub _ le le_rfl)⟩
  have mem : (labels r.a.cuts).getD r.a.edits.gap 0∈labels r.a.cuts := by
    rw [CanAlt.getD_lt _ ix];exact List.getElem_mem ix
  have hyp := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) (scanX r.a.cuts)
  exact (GapMid.turned_of_occ s.val (tieCR s.val) (hyps s.val (by omega) (by decide) (by omega)).1
    hyp mem oc).2 ▸ (side before).1

theorem reference_singleton (floor : 377≤n) {X P u E K d Z Z₀ c v₀ L₀ D₁ D₂ D₃ rem E₁ B R₀ : Wd m}
    (scan : X∈S47.SCan (ctxR s.val) ((n:ℚ)-115))
    (on : Turned s.val (tieCR s.val) X P u ((E++K)++GapMid.pw d 10++Z))
    (hd : d∈(ctxR s.val).Root) (hc : c∈(ctxR s.val).Root) (cp : (ctxR s.val).IsCompl c u v₀)
    (ref : (ctxR s.val).Type2 P ((E++K)++GapMid.pw d 10++Z₀) v₀ L₀ D₁ D₂ D₃ rem E₁ E B R₀)
    (rest : GapMid.pw d 10 <:+: B++K) :
    let S := (E++K)++GapMid.pw d 10++Z
    ∃ a v M F hat V, a∈(ctxR s.val).Root ∧ (ctxR s.val).IsCompl a u v ∧
      (ctxR s.val).can (P++v++S)=M++GapMid.pw d 10++Z ∧ (ctxR s.val).HatOcc P u S F hat V ∧
      M++GapMid.pw d 10++Z=F++hat++V ∧ F.length+hat.length<M.length := by
  let C := ctxR s.val
  let S := (E++K)++GapMid.pw d 10++Z
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨b,hb,fb,long⟩ := on.1.2.2
  change 53*b.length≤u.length at long
  have sc := scan.2 b hb u ⟨P,S,on.1.1.symm⟩ fb
  have room : u.length+31*b.length≤n*b.length := by
    exact_mod_cast (by nlinarith [Nat.cast_nonneg (α:=ℚ) b.length] : (u.length:ℚ)+31*b.length≤(n:ℚ)*b.length)
  have old : P++u++S∈C.Can := on.1.1 ▸ scan.1
  obtain ⟨_,_,_,a,v,L,d₁,d₂,d₃,_,_,_,_,_,_,_,ha,hv,ty,_⟩ :=
    ax.hatOcc_exists old on.1.2.1 hb fb (by change 11*b.length≤u.length;omega)
      (by change u.length+2*(10*b.length)≤n*b.length;omega)
  have len := ax.root_length_eq hb ha fb hv.fracPower (by change 11*b.length≤u.length;omega)
  obtain ⟨K',vm,eq,mix,deep⟩ := Sp12AZ.mixed_spell (x₀:=[]) ax rfl hd old hb fb
    (by change 11*b.length≤u.length;omega) room (show u=[]++u from rfl)
    (by change 11*b.length≤u.length;omega) hc (by simpa only [List.nil_append] using cp) room ref
    (by simp) ha hv ty
  have eqK : K=K' := List.append_cancel_left eq
  subst K'
  change C.Type2 P S v L d₁ d₂ d₃ vm E₁ E B (K++GapMid.pw d 10++Z) at mix
  let M := L++d₃++vm++B++K
  have single : C.can (P++v++S)=M++GapMid.pw d 10++Z := by rw [mix.hres];simp only [M,List.append_assoc]
  have fvm : C.IsFrac vm := ⟨_,ax.root_inv _ ha,S47.frac_sub
    (show FracPower (winv C.inv a) v from ⟨n,(show v <+: _ from ⟨_,hv.append_winv⟩).isInfix⟩)
    ⟨d₂,E₁,mix.hv.symm⟩⟩
  obtain ⟨F,bx,fy,V,be,fe,mx⟩ := C.exists_maxOcc fvm (L++d₃) (B++(K++GapMid.pw d 10++Z))
  let hat := bx++vm++fy
  have pre : fy <+: B++(K++GapMid.pw d 10++Z) := ⟨V,fe.symm⟩
  have bp := (ax.root_primitive _ hb).length_pos
  have stop : fy.length<(B++K).length := by
    by_contra! reach
    have cut := List.prefix_of_prefix_length_le (show B++K <+: B++(K++GapMid.pw d 10++Z) from
      ⟨GapMid.pw d 10++Z,by simp only [List.append_assoc]⟩) pre reach
    obtain ⟨side,hs,sub⟩ := Blk.prolong_right_side ax ha old on.1.2.1 hv
      (by change 10*a.length≤u.length;omega) (by change u.length<n*a.length;rw [len];omega)
      mix deep pre (isFrac_infix mx.1 (show vm++fy <:+: hat from ⟨bx,[],by simp [hat,List.append_assoc]⟩))
    exact ax.side_runs _ hs _ hd ((rest.trans cut.isInfix).trans sub)
  refine ⟨a,v,M,F,hat,V,ha,hv,single,⟨a,v,L,d₁,d₂,d₃,vm,E₁,E,B,_,bx,fy,ha,hv,mix,be,fe,rfl,mx⟩,?_,?_⟩
  · dsimp only [M,hat];rw [be];simp only [List.append_assoc] at fe ⊢;rw [fe]
  · have hb := congrArg List.length be
    simp only [M,hat,List.length_append] at hb stop ⊢;omega

end BurnsideOdd.TenRows.SlackRows
