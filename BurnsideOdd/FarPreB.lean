import BurnsideOdd.FarPre

namespace BurnsideOdd.FarPre

open RankCtx L510 S71b Blk TwoPowY TC

variable {α ι : Type*} [DecidableEq ι] {C : RankCtx α}

private theorem inverse_side (K : Std C) {P u S B g R G : List α}
    (hA : P ++ u ++ S ∈ C.Can) (hm : C.MaxOcc P u S) {a : List α}
    (ha : a ∈ C.Root) (hf : FracPower a u)
    (lo : (2 * C.S + C.τ + 1) * a.length ≤ u.length)
    (hi : u.length + (2 * C.S + C.τ + 2) * a.length ≤ C.n * a.length)
    (hg : g.length + (3 * C.S + C.τ + 2) * a.length ≤ C.n * a.length)
    (hat : C.HatOcc P u S B g R) (hS : S = G ++ R) : ¬ C.Sep G := by
  have h₁ : (C.τ + 1) * a.length ≤ u.length :=
    (Nat.mul_le_mul_right _ (by omega : C.τ + 1 ≤ 2*C.S+C.τ+1)).trans lo
  have h₂ : u.length + (2*C.S+C.τ+1)*a.length ≤ C.n*a.length :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) hi
  obtain ⟨X,V,Y,d,eqg,hd,hfd,hl,hmg⟩ := hatOcc_core K.ax ha hf h₁ h₂ hat
  obtain ⟨b,hb,hfb⟩ := hmg.1
  have ba := hatOcc_root_len K.ax ha hf h₁ h₂ hat hb hfb
  have bd := K.ax.root_length_eq hd hb hfd (S71.fracPower_infix hfb
    (show V <:+: g from ⟨X,Y,eqg.symm⟩)) hl
  have g₁ : (C.τ+1)*b.length ≤ g.length := by
    rw [bd, eqg, List.length_append, List.length_append]; omega
  have g₂ : g.length + 2*(C.τ*b.length) ≤ C.n*b.length := by
    have lim := K.τS
    rw [← Nat.mul_assoc, ba]
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) hg
  obtain ⟨a',v,_,_,e⟩ := hat.word
  obtain ⟨P₂,z,S₂,invhat⟩ := K.ax.hatOcc_exists (e ▸ K.ax.can_mem _) hmg hb hfb g₁ g₂
  have eq := double_hat K hA hm ha hf lo hi hg hat invhat
  obtain ⟨_,_,_,_,_,_,_,F₁,F₂,F₃,R₂,_,p,_,_,tr,_,right,_,_⟩ := invhat
  rw [eq.2.2,hS,tr.hR] at right
  have side : F₃ = p ++ G ++ F₂ := by
    apply List.append_cancel_right (bs := R₂)
    simpa only [List.append_assoc] using right
  rintro ⟨w,c,hc,hf',hw,hl'⟩
  exact (Nat.not_lt_of_ge hl') (K.ax.runs tr.side_E₃ hc hf' (hw.trans ⟨p,F₂,side.symm⟩))

theorem hatSep_of_two_seps (K : Std C) {s : TState ι α} (hs : s.InvG C)
    (hn : s.labels.Nodup) (hBd : s.Bounded C) {i q : ι}
    (hiq : succOf i s.labels = some q)
    {P x k y S b Q xq kq yq Sq bq G H : List α}
    (hi : s.Occ C i P x k y S b) (hq : s.Occ C q Q xq kq yq Sq bq)
    (hG : C.Sep G) (hH : C.Sep H) (gap : S = (G ++ H) ++ ((xq ++ kq ++ yq) ++ Sq))
    (hlo : (5*C.S+2*C.τ+3)*b.length ≤ (x ++ k ++ y).length)
    {γ : List ι} (hnγ : γ.Nodup) (hiγ : i ∉ γ) (hqγ : q ∉ γ) :
    HatSep C (s.run C γ) i q := by
  by_contra bad
  have long := long_of_not_hatSep (B := []) K hs hn hBd hiq hi hq hG hH
    (by simpa using gap) hnγ hiγ hqγ bad
  obtain ⟨P₀,x₀,k₀,y₀,S₀,b₀,a,v,L,D₁,D₂,D₃,v',E₁,E₂,E₃,R',w,t,R'',ho,ha,hv,tr,_,cut,
    ⟨P',l,S',eL,eR,hm⟩,_,ew,er,_,_,_⟩ := long
  simp only [List.append_nil] at cut
  let u := x₀ ++ k₀ ++ y₀
  let g := l ++ v' ++ (E₃ ++ w)
  have hat : C.HatOcc P₀ u S₀ P' g S' :=
    ⟨a,v,L,D₁,D₂,D₃,v',E₁,E₂,E₃,R',l,E₃ ++ w,ha,hv,tr,eL,eR,rfl,hm⟩
  have ht := TState.invG_run K.ax K.S1 K.Sle K.τS γ s hs
  have hA : P₀ ++ u ++ S₀ ∈ C.Can := TState.occ_word ho ▸ ht.1
  obtain ⟨hm₀,hb,hf,hkb⟩ := occAux_data _ _ _ ho
  obtain ⟨_,x₁,y₁,_,b₁,ho₁,eb₁,⟨nx,_⟩,_,_,ey₁⟩ :=
    TState.occ_run K.ax K.S1 K.Sle K.τS hnγ hiγ s hs hi
  have eY := ey₁ fun j hj e => hqγ ((Option.some.inj (hiq.symm.trans e)).symm ▸ hj)
  obtain ⟨_,ex,ek,ey,_,eb⟩ := TState.occ_unique K.ax ho ho₁
  have ulen : u.length = x₁.length + k.length + y.length := by simp [u, ex, ek, ey, eY, Nat.add_assoc]
  have hub : (C.τ + 1) * b₀.length ≤ u.length := by simp [u]; omega
  have ab := K.ax.root_length_eq hb ha hf hv.fracPower hub
  have al : a.length = b.length := ab.trans (eb.symm.trans eb₁)
  have bd := hBd i (succOf_mem_self _ hiq) _ _ _ _ _ _ hi
  have hin := TState.occ_run_len K.ax K.S1 K.Sle K.τS hs hn hnγ hiγ hi ho
  have up := hin.2.2.1 fun j hj e => hqγ ((Option.some.inj (hiq.symm.trans e)).symm ▸ hj)
  change u.length < _ at up
  simp only [List.length_append] at hlo
  have lb : (4*C.S+C.τ+2)*a.length ≤ u.length := by
    rw [al]
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at nx hlo ⊢
    omega
  have ub : u.length + (2*C.S+C.τ+2)*a.length ≤ C.n*a.length := by
    rw [al]
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at up bd ⊢
    omega
  have alo : (2*C.S+C.τ+1)*a.length ≤ u.length :=
    (Nat.mul_le_mul_right _ (by omega)).trans lb
  have τlo : C.τ*a.length ≤ u.length := (Nat.mul_le_mul_right _ (by omega)).trans lb
  have bp := (K.ax.root_primitive _ ha).length_pos
  have cost := K.ax.cost_remainder ha hv tr
  have vl := hv.length
  change u.length + v.length = _ at vl
  have rem : (C.τ+1)*a.length ≤ v'.length := by
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at ub ⊢
    omega
  have un : u.length < C.n*a.length := by
    simp only [Nat.add_mul, Nat.mul_assoc] at ub
    omega
  have lf : C.IsFrac (l ++ v') := isFrac_infix hm.1 ⟨[],E₃ ++ w,by simp⟩
  have left := K.ax.no_swallow ha hA hm₀ hv τlo un tr rem ⟨P',eL.symm⟩ lf
  have gv : g.length ≤ l.length + v.length := by
    have len := tr.length_v
    rw [ew] at len
    simp only [g, List.length_append] at len ⊢
    omega
  have gb : g.length + (3*C.S+C.τ+2)*a.length ≤ C.n*a.length := by
    simp only [Nat.add_mul, Nat.mul_assoc] at lb ⊢
    omega
  have eS : S₀ = (E₂ ++ w) ++ S' := by
    have eq : R' = w ++ S' := List.append_cancel_left (by simpa only [List.append_assoc] using eR)
    simp [tr.hR,eq,List.append_assoc]
  have no := inverse_side K hA hm₀ ha hv.fracPower alo ub gb hat eS
  have hqr := TState.succOf_run C γ s hiγ hqγ hiq
  obtain ⟨_,_,_,_,_,_,hoq⟩ := TState.occ_exists ht (succOf_mem _ hqr)
  have ctx := occ_gap_run K.ax K.S1 K.Sle K.τS hs hn hiq hi hq
    (sep_mono hG (List.prefix_append G H).isInfix) gap hnγ hiγ hqγ ho hoq
  have pG : G <+: S₀ := ⟨_, by simpa only [List.append_assoc] using ctx.symm⟩
  have pE : E₂ ++ w <+: S₀ := ⟨_,eS.symm⟩
  exact no (sep_mono hG (List.prefix_of_prefix_length_le pG pE (by simpa using cut)).isInfix)

end BurnsideOdd.FarPre
