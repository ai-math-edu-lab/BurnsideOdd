import BurnsideOdd.Tau10.SlackRows_supported

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind GapMid WindowBranches L510 S71 S71c Thin Sp12X

variable {α : Type*} {C : RankCtx α}

private theorem singleton_side {A P u S B hat V : List α} {θ : ℕ} (K : TC.Std C)
    (H : C.WordHyp θ A) (occ : C.LongOcc θ A P u S) (one : C.HatOcc P u S B hat V) :
    ∃ D,(TState.ofWord C θ A).Side C [P.length] P.length hat D := by
  obtain ⟨_,x,k,y,b,rfl,o⟩ := TState.ofWord_occ_of_long K.ax H occ
  apply Exists.intro b.length
  apply (TState.side_of_mem (by simp : P.length∈[P.length])).mpr
  exact ⟨P,x,k,y,S,b,B,V,by simpa [TState.run] using o,one,rfl⟩

theorem shared_guard_hat (K : TC.Std C) (hS : C.S≤C.τ) {θ : ℕ} {L R R' P u S T B hat V V' : List α}
    (H : C.WordHyp θ (L++R)) (H' : C.WordHyp θ (L++R'))
    (o : C.LongOcc θ (L++R) P u S) (o' : C.LongOcc θ (L++R') P u T) (lt : P.length+u.length<L.length)
    (h₁ : C.HatOcc P u S B hat V) (h₂ : C.HatOcc P u T B hat V') :
    ∃ W J J', Sp12U.SharedEnd ((TState.ofWord C θ (L++R)).sys C) ((TState.ofWord C θ (L++R')).sys C)
      W J J' P.length := by
  classical
  let i := P.length
  have hi : EndIn C θ (L++R) L i := by
    refine ⟨u,S,?_,lt⟩
    have eq : (L++R).take i=P := by rw [o.1,List.append_assoc];exact List.take_left
    rwa [eq]
  obtain ⟨D,one⟩ := singleton_side K H o h₁
  obtain ⟨D',two⟩ := singleton_side K H' o' h₂
  obtain ⟨V,A,B,l₁,l₂,inV⟩ := longStarts_split (R':=R') hi
  let W := V++[i]
  have e₁ : (TState.ofWord C θ (L++R)).labels=W++A := by
    rw [TState.ofWord_labels K.ax H,l₁];simp [W]
  have e₂ : (TState.ofWord C θ (L++R')).labels=W++B := by
    rw [TState.ofWord_labels K.ax H',l₂];simp [W]
  have iw : i∈W := by simp [W]
  have bound (j) (m : j∈W) : j ≤ i := by
    rcases List.mem_append.mp m with h|h
    · exact (inV _ h).1.le
    · exact (List.mem_singleton.mp h).le
  have s₁ := H.sysAx K.ax
  have s₂ := H'.sysAx K.ax
  refine ⟨W,A,B,s₁,s₂,e₁,e₂,?_,iw,?_⟩
  · intro ρ nr sub j mem z b
    have labs (a) (ha : a∈ρ) := And.intro (e₁ ▸ List.mem_append_left A (sub a ha)) (bound a (sub a ha))
    have jl := e₁ ▸ List.mem_append_left A mem
    by_cases eq : j=i
    · subst j
      by_cases on : i∈ρ
      · constructor
        · intro side
          obtain ⟨z',b',dst⟩ := s₂.exists_side (e₂ ▸ List.mem_append_left B iw) nr
          obtain ⟨rfl,rfl⟩ := supported_word K H H' hi nr labs on one two rfl side dst
          exact dst
        · intro dst
          obtain ⟨z',b',src⟩ := s₁.exists_side jl nr
          obtain ⟨rfl,rfl⟩ := supported_word K H H' hi nr labs on one two rfl src dst
          exact src
      · exact Seam5.side_agree_noturn K H H' hi nr labs on jl le_rfl z b
    · exact SideQ.side_before K hS H H' hi nr labs jl (lt_of_le_of_ne (bound _ mem) eq) z b
  · cases h : succOf i W with
    | none => rfl
    | some q =>
      have ord := TState.ofWord_sorted K.ax H
      rw [e₁] at ord
      exact False.elim ((bound q (succOf_mem _ h)).not_gt (ofWord_succOf_lt _ (List.pairwise_append.mp ord).1 h))

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem vacant_shared_guard (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (vac : r.a.middleHousing=0) (anch : ¬r.a.clipped false) (site : VacantSite r) :
    ∃ P u S W J J', Turned s.val (tieCR s.val) r.a.cuts.X P u S ∧
      Sp12U.SharedEnd ((TState.ofWord (ctxR s.val) 53 r.a.cuts.X).sys (ctxR s.val))
        ((TState.ofWord (ctxR s.val) 53 r.a.ops.A).sys (ctxR s.val)) W J J' P.length ∧
      (∃ T, (ctxR s.val).LongOcc 53 r.a.ops.A P u T) ∧
      P.length+u.length≤r.a.cuts.pp ∧ S47.Short (ctxR s.val) 10 (S71d.seg r.a.cuts.X (P.length+u.length) r.a.cuts.pp) := by
  obtain ⟨P,u,S,T,K,B,hat,V,V₁,V₂,G,q,R,d,back,tr,a,_,mx,_,_,_,_,_,h₁,_,h₂,bf,side,Z,⟨R₁,e₁⟩,⟨R₂,e₂⟩,cut⟩ :=
    vacant_guard_hats r key odd floor vac anch site
  have X := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) (EqualityRows.scanX r.a.cuts)
  have can := EqualityRows.ordinary_factor_scan odd floor r.a.ops.fixedA
  have fl : (377:ℚ)≤n := by exact_mod_cast floor
  have A := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)/2+31+74≤n;linarith) can
  have long : (ctxR s.val).LongOcc 53 r.a.ops.A P u T := ⟨a,mx,tr.1.2.2⟩
  obtain ⟨W,J,J',sh⟩ := shared_guard_hat (ctxR_std s.val (by decide) (by omega)) le_rfl
    (e₁.symm ▸ X) (e₂.symm ▸ A) (e₁.symm ▸ tr.1) (e₂.symm ▸ long) cut h₁ h₂
  exact ⟨P,u,S,W,J,J',tr,e₁ ▸ e₂ ▸ sh,⟨T,long⟩,bf,side⟩

end BurnsideOdd.TenRows.SlackRows
