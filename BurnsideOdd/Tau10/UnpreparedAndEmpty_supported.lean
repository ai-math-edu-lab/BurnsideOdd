import BurnsideOdd.Tau10.UnpreparedAndEmpty_cliprows

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open RankCtx RankR S71 S71c L510 SideQ

variable {α : Type*} {C : RankCtx α}

open private Parts parts_of_hat Parts.blocks Parts.left Parts.root Parts.compl Parts.a Parts.x Parts.w Parts.D₂ Parts.maximal Parts.wordEq Parts.rem left_fixed from BurnsideOdd.SideQB in
private theorem equal_hat_of_length (ax : C.Axioms) {P u S T A z U B z' V b : List α}
    (ha : C.HatOcc P u S A z U) (hb : C.HatOcc P u T B z' V)
    (br : b∈C.Root) (fr : FracPower b u) (sz : (C.τ+1)*b.length≤u.length)
    (space : u.length+(2*C.S+C.τ+1)*b.length≤C.n*b.length)
    (len : z.length=z'.length) : z=z' := by
  obtain ⟨F⟩ := parts_of_hat ha
  obtain ⟨G⟩ := parts_of_hat hb
  have lf := ax.root_length_eq br (Parts.root F) fr (Parts.compl F).fracPower sz
  have lg := ax.root_length_eq br (Parts.root G) fr (Parts.compl G).fracPower sz
  have ⟨eq,_⟩ := isCompl_unique ax (Parts.root F) (Parts.compl F) (Parts.compl G) (lf.trans lg.symm)
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0<C.τ+1)) (lf.symm ▸ sz))
  have ⟨lh,_⟩ := left_fixed ax F G br fr sz space
  obtain ⟨δ,t,fmt,ph⟩ := (Parts.blocks ax F (by rwa [lf])).1
  obtain ⟨δ',t',fmt',ph'⟩ := (Parts.blocks ax G (by rwa [lg])).1
  rw [←eq] at fmt' ph'
  let M := (List.replicate (C.τ+1) (winv C.inv (Parts.a F))).flatten
  have one : z=((Parts.x F)++δ)++M++(t++(Parts.w F)) := by simp only [(Parts.wordEq F),fmt,M,List.append_assoc]
  have two : z'=((Parts.x G)++δ')++M++(t'++(Parts.w G)) := by simp only [(Parts.wordEq G),fmt',M,List.append_assoc]
  have d := congrArg List.length (ph.trans ph'.symm)
  simp only [List.length_append] at d
  unfold Parts.left at lh
  have first := (Parts.maximal F).1
  have second := (Parts.maximal G).1
  rw [←(Parts.wordEq F),one] at first
  rw [←(Parts.wordEq G),two] at second
  rw [one,two] at len ⊢
  exact ax.frac_anchor_eq (ax.root_inv _ (Parts.root F)) first second (by simp only [List.length_append];omega) len

private theorem singleton_side (K : TC.Std C) {θ : ℕ} {Z P u S A g T : List α}
    (H : C.WordHyp θ Z) (oc : C.LongOcc θ Z P u S) (hat : C.HatOcc P u S A g T) :
    ∃ B, (TState.ofWord C θ Z).Side C [P.length] P.length g B := by
  obtain ⟨_,x,k,y,b,word,o⟩ := TState.ofWord_occ_of_long K.ax H oc
  apply Exists.intro b.length
  apply (TState.side_of_mem (by simp)).mpr
  refine ⟨P,x,k,y,S,b,A,T,?_,word ▸ hat,rfl⟩
  simpa [TState.run] using o

theorem supported_guard (K : TC.Std C) {θ : ℕ} {L R R' P u S T A A' g V V' : List α}
    (H : C.WordHyp θ (L++R)) (H' : C.WordHyp θ (L++R'))
    (inside : EndIn C θ (L++R) L P.length)
    (old : C.LongOcc θ (L++R) P u S) (fixed : C.LongOcc θ (L++R') P u T)
    (hat : C.HatOcc P u S A g V) (hat' : C.HatOcc P u T A' g V')
    {ρ : List ℕ} (nr : ρ.Nodup) (labs : ∀ a∈ρ,a∈(TState.ofWord C θ (L++R)).labels ∧ a≤P.length)
    (on : P.length∈ρ) {z z' : List α} {B B' : ℕ}
    (side : (TState.ofWord C θ (L++R)).Side C ρ P.length z B)
    (side' : (TState.ofWord C θ (L++R')).Side C ρ P.length z' B') : z=z' ∧ B=B' := by
  obtain ⟨_,own⟩ := singleton_side K H old hat
  obtain ⟨_,other⟩ := singleton_side K H' fixed hat'
  have len := supported_lengths K H H' inside own other rfl nr labs on side side'
  let i := P.length
  have base := inX_of_endIn K.ax H inside
  have hs := TState.ofWord_invG K.ax H
  have ns := TState.ofWord_nodup K.ax H
  have ss := TState.ofWord_sorted K.ax H
  obtain ⟨P₀,x₀,k₀,y₀,S₀,b₀,occ₀⟩ := TState.occ_exists hs base.1
  have ne := not_mem_erase_self nr i
  have all : ∀ a∈ρ.erase i, InX C θ (L++R) L a := fun a h =>
    inX_of_le K.ax H (labs a (List.mem_of_mem_erase h)).1 base (labs a (List.mem_of_mem_erase h)).2
  obtain ⟨_,sm⟩ := psim_run K (ρ.erase i) hs ns (TState.ofWord_invG K.ax H') (TState.ofWord_nodup K.ax H')
    (psim_ofWord K.ax H H') (nr.erase i) all (fun a h =>
      ⟨i,base,ne,TC.before_of_lt _ ss (labs a (List.mem_of_mem_erase h)).1 base.1
        (lt_of_le_of_ne (labs a (List.mem_of_mem_erase h)).2 (fun eq => ne (eq ▸ h)))⟩)
  obtain ⟨Q,x,k,y,W,b,_,_,oc,first,meas⟩ := (TState.side_of_mem on).mp side
  obtain ⟨Q',x',k',y',W',c,_,_,oc',second,meas'⟩ := (TState.side_of_mem on).mp side'
  obtain ⟨_,xx,kk,yy,ww,cc,transferred,bare⟩ := sm.occ i ⟨base,ne⟩ Q x k y W b oc
  obtain ⟨qp,ex,ek,ey,_,_⟩ := TState.occ_unique K.ax transferred oc'
  subst Q' xx kk yy
  rw [←bare] at second
  obtain ⟨_,br,fr,size⟩ := occAux_data _ _ _ oc
  obtain ⟨_,cr,fc,_⟩ := occAux_data _ _ _ oc'
  rw [←bare] at fc
  have long : (C.τ+1)*b.length≤(x++k++y).length := by simp only [List.length_append];omega
  have sp := Blk.mu_run K.ax K.S1 K.Sle K.τS hs ns (TState.ofWord_bounded K.ax H) occ₀ (nr.erase i) ne oc
  exact ⟨equal_hat_of_length K.ax first second br fr long sp len,by rw [meas,meas',K.ax.root_length_eq br cr fr fc long]⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
