import BurnsideOdd.Tau10.SlackRows_kept

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind Sp12AZ

variable {α : Type*} {C : RankCtx α}

private theorem near_corner (K : TC.Std C) {s : TState ℕ α} (hs : s.InvG C) (nd : s.labels.Nodup)
    {g h : ℕ} (hg : succOf g s.labels=some h) {u v : List α} {B D : ℕ}
    (no : s.Side C [] h u B) (on : s.Side C [g] h v D) : v.length<u.length+(C.S+C.τ+1)*B := by
  have hl := succOf_mem _ hg
  have ne := (succOf_ne _ nd hg).symm
  obtain ⟨P,x,k,y,S,b,ho⟩ := TState.occ_exists hs hl
  obtain ⟨P₁,x₁,y₁,S₁,b₁,o₁,e₁,eB₁⟩ :=
    TState.side_occ_data K.ax K.S1 K.Sle K.τS hs List.nodup_nil List.not_mem_nil ho no
  obtain ⟨P₂,x₂,y₂,S₂,b₂,o₂,e₂,_⟩ :=
    TState.side_occ_data K.ax K.S1 K.Sle K.τS hs (List.nodup_singleton g) (by simpa using ne) ho on
  obtain ⟨_,xa,ya,_,_,oa,_,⟨_,nx⟩,_,_,hy⟩ := TState.occ_step K.ax K.S1 K.Sle K.τS ne s hs ho
  have yl := hy (succOf_asymm _ nd hg)
  change (s.step C g).Occ C h P₂ x₂ k y₂ S₂ b₂ at o₂
  obtain ⟨_,ex,_,ey,_,_⟩ := TState.occ_unique K.ax oa o₂
  have o₁' : s.Occ C h P₁ x₁ k y₁ S₁ b₁ := o₁
  obtain ⟨_,ex₁,_,ey₁,_,_⟩ := TState.occ_unique K.ax ho o₁'
  subst u;subst v;subst B
  rw [←ex,←ey,←ex₁,←ey₁]
  simp only [List.length_append]
  have e : (C.S+C.τ+1)*b.length=C.S*b.length+(C.τ+1)*b.length := by ring
  omega

theorem kept_under75 {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} (floor : 377≤n) {A : Wd m}
    (H : (ctxR s.val).WordHyp 53 A) {g i f : ℕ}
    (gi : succOf g (TState.ofWord (ctxR s.val) 53 A).labels=some i)
    (if' : succOf i (TState.ofWord (ctxR s.val) 53 A).labels=some f)
    (no : ∀ u B, (TState.ofWord (ctxR s.val) 53 A).Side (ctxR s.val) [] i u B → u.length<54*B)
    (on : ∀ u B, (TState.ofWord (ctxR s.val) 53 A).Side (ctxR s.val) [f] i u B → u.length<54*B) :
    let Y := (TState.ofWord (ctxR s.val) 53 A).sys (ctxR s.val)
    ∀ σ, Y.Cfg σ → i∉σ → ∀ u B, Y.Side σ i u B → u.length<75*B := by
  let K := ctxR_std s.val (by decide) (by omega)
  let Y := (TState.ofWord (ctxR s.val) 53 A).sys (ctxR s.val)
  have ax := H.sysAx K.ax
  have cor : Corners Y.rev f i 54 21 := by
    refine ⟨no,on,?_⟩
    intro g' succ u v B D su sv
    have back : succOf i Y.rev.labels=some g := (succOf_reverse ax.nodup).mpr gi
    obtain rfl := Option.some.inj (back.symm.trans succ)
    exact near_corner K (TState.ofWord_invG K.ax H) ax.nodup gi su sv
  dsimp only
  intro σ cfg off u B rd
  exact off_of_corners ax.rev ((succOf_reverse ax.nodup).mpr if') cor σ
    ⟨cfg.1,fun j mem => SideSys.mem_rev_of_mem (cfg.2 j mem)⟩ off u B rd

end BurnsideOdd.TenRows.SlackRows
