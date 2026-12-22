import BurnsideOdd.Tau10.SlackRows_forward_hats

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx L510 S71c SideQ

variable {α : Type*} {C : RankCtx α}

open private Parts Parts.root Parts.compl Parts.a Parts.x Parts.w Parts.D₂ Parts.rem Parts.maximal Parts.wordEq Parts.left Parts.blocks left_fixed parts_of_hat from BurnsideOdd.SideQB in
theorem hat_word_of_length (ax : C.Axioms) {P u S T z z' b B B' V V' : List α}
    (a : C.HatOcc P u S B z V) (a' : C.HatOcc P u T B' z' V')
    (hb : b∈C.Root) (fu : FracPower b u) (long : (C.τ+1)*b.length≤u.length)
    (room : u.length+(2*C.S+C.τ+1)*b.length≤C.n*b.length) (sz : z.length=z'.length) : z=z' := by
  obtain ⟨F⟩ := parts_of_hat a
  obtain ⟨G⟩ := parts_of_hat a'
  have fl := ax.root_length_eq hb (Parts.root F) fu (Parts.compl F).fracPower long
  have gl := ax.root_length_eq hb (Parts.root G) fu (Parts.compl G).fracPower long
  have bl := Nat.le_mul_of_pos_left b.length (show 0<C.τ+1 by omega)
  obtain ⟨rt,_⟩ := isCompl_unique ax (Parts.root F) (Parts.compl F) (Parts.compl G) (fl.trans gl.symm) (by omega)
  obtain ⟨d,t,fr,fd⟩ := (Parts.blocks ax F (by rwa [fl])).1
  obtain ⟨d',t',gr,gd⟩ := (Parts.blocks ax G (by rwa [gl])).1
  rw [←rt] at gr gd
  have lf := (left_fixed ax F G hb fu long room).1
  unfold Parts.left at lf
  have fp := congrArg List.length fd
  have gp := congrArg List.length gd
  let pow := (List.replicate (C.τ+1) (winv C.inv (Parts.a F))).flatten
  have eqF : z=((Parts.x F)++d)++pow++(t++(Parts.w F)) := (Parts.wordEq F).trans (by rw [fr];simp only [pow,List.append_assoc])
  have eqG : z'=((Parts.x G)++d')++pow++(t'++(Parts.w G)) := (Parts.wordEq G).trans (by rw [gr];simp only [pow,List.append_assoc])
  have hz := (Parts.wordEq F).symm ▸ (Parts.maximal F).1
  have hg := (Parts.wordEq G).symm ▸ (Parts.maximal G).1
  rw [eqF] at hz sz ⊢
  rw [eqG] at hg sz ⊢
  apply ax.frac_anchor_eq (ax.root_inv _ (Parts.root F)) hz hg _ sz
  simp only [List.length_append] at fp gp ⊢;omega

theorem supported_word (K : TC.Std C) {θ i : ℕ} {L R R' : List α}
    (H : C.WordHyp θ (L++R)) (H' : C.WordHyp θ (L++R')) (hi : EndIn C θ (L++R) L i)
    {ρ : List ℕ} (nr : ρ.Nodup) (labs : ∀ a ∈ ρ, a ∈ (TState.ofWord C θ (L++R)).labels ∧ a ≤ i) (mem : i∈ρ)
    {z z' s₁ s₂ : List α} {B B' D D' : ℕ}
    (one : (TState.ofWord C θ (L++R)).Side C [i] i s₁ D)
    (two : (TState.ofWord C θ (L++R')).Side C [i] i s₂ D') (eq : s₁.length=s₂.length)
    (side : (TState.ofWord C θ (L++R)).Side C ρ i z B)
    (side' : (TState.ofWord C θ (L++R')).Side C ρ i z' B') : z=z' ∧ B=B' := by
  have hs := TState.ofWord_invG K.ax H
  have ht := TState.ofWord_invG K.ax H'
  have ns := TState.ofWord_nodup K.ax H
  have nt := TState.ofWord_nodup K.ax H'
  have ss := TState.ofWord_sorted K.ax H
  have inside := inX_of_endIn K.ax H hi
  have ne := not_mem_erase_self nr i
  have inR : ∀ a ∈ ρ.erase i, InX C θ (L++R) L a := fun a ha =>
    inX_of_le K.ax H (labs a (List.mem_of_mem_erase ha)).1 inside (labs a (List.mem_of_mem_erase ha)).2
  obtain ⟨_,sm⟩ := psim_run K (ρ.erase i) hs ns ht nt (psim_ofWord K.ax H H') (nr.erase i) inR
    (fun a ha => ⟨i,inside,ne,TC.before_of_lt _ ss (labs a (List.mem_of_mem_erase ha)).1 inside.1
      (lt_of_le_of_ne (labs a (List.mem_of_mem_erase ha)).2 (fun e => ne (e ▸ ha)))⟩)
  obtain ⟨P,x,k,y,S,b,p,v,o,hat,root⟩ := (TState.side_of_mem mem).mp side
  obtain ⟨P',x',k',y',S',b',p',v',o',hat',root'⟩ := (TState.side_of_mem mem).mp side'
  obtain ⟨_,xx,kk,yy,SS,bb,oc,e⟩ := sm.occ i ⟨inside,ne⟩ P x k y S b o
  obtain ⟨ep,ex,ek,ey,es,eb⟩ := TState.occ_unique K.ax oc o'
  subst P' xx kk yy
  obtain ⟨_,hb,fr,long⟩ := occAux_data _ _ _ o
  obtain ⟨δ,all⟩ := last_length_difference K H H' hi
  have init := all [i] (by simp) (by simpa using labs i mem) (by simp) one two
  have last := all ρ nr labs mem side side'
  have sz : z.length=z'.length := by omega
  obtain ⟨P₀,x₀,k₀,y₀,S₀,b₀,o₀⟩ := TState.occ_exists hs inside.1
  have budget := Blk.mu_run K.ax K.S1 K.Sle K.τS hs ns (TState.ofWord_bounded K.ax H) o₀ (nr.erase i) ne o
  constructor
  · rw [←e] at hat'
    exact hat_word_of_length K.ax hat hat' hb fr (by simp only [List.length_append];omega) budget sz
  · obtain ⟨_,hb',fr',_⟩ := occAux_data _ _ _ o'
    rw [←e] at fr'
    have := K.ax.root_length_eq hb hb' fr fr' (by simp only [List.length_append];omega)
    omega

end BurnsideOdd.TenRows.SlackRows
