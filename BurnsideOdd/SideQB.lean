import BurnsideOdd.SideQ

namespace BurnsideOdd.SideQ

open RankCtx L510 S71c

variable {α : Type*} {C : RankCtx α}

private structure Parts (C : RankCtx α) (P u S z : List α) where
  a : List α
  v : List α
  L' : List α
  D₁ : List α
  D₂ : List α
  D₃ : List α
  rem : List α
  E₁ : List α
  E₂ : List α
  E₃ : List α
  R' : List α
  x : List α
  w : List α
  pre : List α
  post : List α
  root : a ∈ C.Root
  compl : C.IsCompl a u v
  turn : C.Type2 P S v L' D₁ D₂ D₃ rem E₁ E₂ E₃ R'
  leftEq : L' ++ D₃ = pre ++ x
  rightEq : E₃ ++ R' = w ++ post
  wordEq : z = x ++ rem ++ w
  maximal : C.MaxOcc pre (x ++ rem ++ w) post

private theorem parts_of_hat {P u S pre z post : List α} (hh : C.HatOcc P u S pre z post) :
    Nonempty (Parts C P u S z) := by
  obtain ⟨a,v,L,d₁,d₂,d₃,r,e₁,e₂,e₃,R,x,w,ha,hv,t,hl,hr,hz,hm⟩ := hh
  exact ⟨⟨a,v,L,d₁,d₂,d₃,r,e₁,e₂,e₃,R,x,w,pre,post,ha,hv,t,hl,hr,hz,hz ▸ hm⟩⟩

private abbrev Parts.left {P u S z : List α} (F : Parts C P u S z) : ℤ :=
  (F.x.length : ℤ) - F.D₂.length

private abbrev Parts.right {P u S z : List α} (F : Parts C P u S z) : ℤ :=
  (F.w.length : ℤ) - F.E₁.length

private theorem Parts.total {P u S z : List α} (F : Parts C P u S z) :
    (z.length : ℤ) = F.left + F.v.length + F.right := by
  have h := F.turn.length_v
  have hz := congrArg List.length F.wordEq
  simp only [List.length_append] at hz
  unfold Parts.left Parts.right
  omega

private theorem Parts.blocks (ax : C.Axioms) {P u S z : List α} (F : Parts C P u S z)
    (budget : u.length + (2*C.S+C.τ+1)*F.a.length ≤ C.n*F.a.length) :
    (∃ δ r, F.rem = δ ++ (List.replicate (C.τ+1) (winv C.inv F.a)).flatten ++ r ∧
      F.D₂ ++ δ = (List.replicate C.S (winv C.inv F.a)).flatten) ∧
    (∃ r δ, F.rem = r ++ (List.replicate (C.τ+1) (winv C.inv (F.a.rotate u.length))).flatten ++ δ ∧
      δ ++ F.E₁ = (List.replicate C.S (winv C.inv (F.a.rotate u.length))).flatten) := by
  have pos := (ax.root_primitive _ F.root).length_pos
  obtain ⟨hd, he, hv⟩ := ax.cost_sides F.root F.compl F.turn
  have len := F.compl.length
  have ar := (by ring : (2*C.S+C.τ+1)*F.a.length =
      2*(C.S*F.a.length)+C.τ*F.a.length+F.a.length)
  have ar' := (by ring : (C.S+(C.τ+1))*F.a.length = C.S*F.a.length+C.τ*F.a.length+F.a.length)
  obtain ⟨_, _, hr⟩ := F.compl.rotate_pow pos
  constructor
  · apply pow_split (m₁ := C.S) (m₂ := C.τ+1) (by simpa only [winv_length, List.length_rotate] using pos)
      (r := F.E₁ ++ winv C.inv u) (n := C.n)
    · rw [← F.compl.append_winv, F.turn.hv]
      simp [List.append_assoc]
    · simpa only [winv_length] using hd.le
    · rw [winv_length, ar']; omega
  · apply pow_split_right (m₁ := C.S) (m₂ := C.τ+1) (by simpa only [winv_length, List.length_rotate] using pos)
      (r := winv C.inv u ++ F.D₂) (n := C.n)
    · rw [← hr, F.turn.hv]
      simp [List.append_assoc]
    · simpa only [winv_length, List.length_rotate] using he.le
    · rw [winv_length, List.length_rotate, ar']; omega

private theorem left_fixed (ax : C.Axioms) {P u S U z z' b : List α}
    (F : Parts C P u S z) (G : Parts C P u U z') (hb : b ∈ C.Root)
    (hf : FracPower b u) (long : (C.τ+1)*b.length ≤ u.length)
    (budget : u.length + (2*C.S+C.τ+1)*b.length ≤ C.n*b.length) :
    F.left = G.left ∧ F.v = G.v := by
  have lf := ax.root_length_eq hb F.root hf F.compl.fracPower long
  have lg := ax.root_length_eq hb G.root hf G.compl.fracPower long
  have le : b.length ≤ (C.τ+1)*b.length := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨ea, ev⟩ := isCompl_unique ax F.root F.compl G.compl (lf.trans lg.symm) (by omega)
  obtain ⟨δ,r,hr,hδ⟩ := (F.blocks ax (by rwa [lf])).1
  obtain ⟨δ',r',hr',hδ'⟩ := (G.blocks ax (by rwa [lg])).1
  rw [← ea] at hr' hδ'
  have eq := (ax.hat_anchor_left (ax.root_inv _ F.root) F.turn G.turn F.leftEq hr hδ F.maximal
    G.leftEq hr' hδ' G.maximal).2
  exact ⟨by unfold Parts.left; omega, ev⟩

private theorem right_fixed (ax : C.Axioms) {P Q x x' k y S z z' b : List α}
    (F : Parts C P (x ++ k ++ y) S z) (G : Parts C Q (x' ++ k ++ y) S z') (hb : b ∈ C.Root)
    (hf : FracPower b (x ++ k ++ y)) (long : (C.τ+1)*b.length ≤ k.length)
    (bf : (x ++ k ++ y).length + (2*C.S+C.τ+1)*b.length ≤ C.n*b.length)
    (bg : (x' ++ k ++ y).length + (2*C.S+C.τ+1)*b.length ≤ C.n*b.length) :
    F.right = G.right := by
  have lf := ax.root_length_eq hb F.root (fracPower_core hf) (fracPower_core F.compl.fracPower) long
  have lg := ax.root_length_eq hb G.root (fracPower_core hf) (fracPower_core G.compl.fracPower) long
  obtain ⟨v, hv, -⟩ := F.compl.rotate_pow (ax.root_primitive _ F.root).length_pos
  obtain ⟨v', hv', -⟩ := G.compl.rotate_pow (ax.root_primitive _ G.root).length_pos
  have le : b.length ≤ (C.τ+1)*b.length := Nat.le_mul_of_pos_left _ (by omega)
  have e : G.a.rotate (x' ++ k ++ y).length = F.a.rotate (x ++ k ++ y).length :=
    suffix_root_eq (p := k ++ y) (r := v ++ x) (r' := v' ++ x')
      (by rw [hv]; simp [List.append_assoc]) (by rw [hv']; simp [List.append_assoc])
      (by simp [lf, lg]) (by simp only [List.length_rotate, lf, List.length_append]; omega)
  obtain ⟨r,δ,hr,hδ⟩ := (F.blocks ax (by rwa [lf])).2
  obtain ⟨r',δ',hr',hδ'⟩ := (G.blocks ax (by rwa [lg])).2
  rw [e] at hr' hδ'
  have eq := (ax.hat_anchor_right (ax.root_inv _ (ax.root_rotate _ F.root _)) F.turn G.turn
    F.rightEq hr hδ F.maximal G.rightEq hr' hδ' G.maximal).2
  unfold Parts.right
  omega

private theorem parts_after_left (K : TC.Std C) {s : TState ℕ α} (hs : s.InvG C)
    (nd : s.labels.Nodup) (sort : s.labels.Pairwise (· < ·)) (bd : s.Bounded C)
    {i : ℕ} {P x k y S b : List α} (occ : s.Occ C i P x k y S b)
    {ρ : List ℕ} (nr : ρ.Nodup) (mem : i ∈ ρ) (le : ∀ a ∈ ρ, a ≤ i)
    {z : List α} {B : ℕ} (side : s.Side C ρ i z B) :
    ∃ Q x' b', (s.run C (ρ.erase i)).Occ C i Q x' k y S b' ∧
      b'.length = b.length ∧
      (x' ++ k ++ y).length + (2*C.S+C.τ+1)*b.length ≤ C.n*b.length ∧
      Nonempty (Parts C Q (x' ++ k ++ y) S z) := by
  have ne := not_mem_erase_self nr i
  obtain ⟨Q,x',b',oc,l⟩ := run_keep_right_occ K (ρ.erase i) s hs nd sort
    (fun a ha => lt_of_le_of_ne (le a (List.mem_of_mem_erase ha)) (fun eq => ne (eq ▸ ha))) occ
  have budget := Blk.mu_run K.ax K.S1 K.Sle K.τS hs nd bd occ (nr.erase i) ne oc
  rw [l] at budget
  obtain ⟨P₁,x₁,k₁,y₁,S₁,b₁,pre,post,oc₁,hat,-⟩ := (TState.side_of_mem mem).mp side
  obtain ⟨e₁,e₂,e₃,e₄,e₅,-⟩ := TState.occ_unique K.ax oc₁ oc
  subst P₁ x₁ k₁ y₁ S₁
  exact ⟨Q,x',b',oc,l,budget,parts_of_hat hat⟩

theorem last_length_difference (K : TC.Std C) {θ : ℕ} {L R R' : List α}
    (H : C.WordHyp θ (L ++ R)) (H' : C.WordHyp θ (L ++ R'))
    {i : ℕ} (hi : EndIn C θ (L ++ R) L i) :
    ∃ d : ℤ, ∀ (ρ : List ℕ), ρ.Nodup →
      (∀ a ∈ ρ, a ∈ (TState.ofWord C θ (L ++ R)).labels ∧ a ≤ i) → i ∈ ρ →
      ∀ {z z' : List α} {B B' : ℕ},
      (TState.ofWord C θ (L ++ R)).Side C ρ i z B →
      (TState.ofWord C θ (L ++ R')).Side C ρ i z' B' →
      (z.length : ℤ) - z'.length = d := by
  have hs := TState.ofWord_invG K.ax H
  have ht := TState.ofWord_invG K.ax H'
  have ns := TState.ofWord_nodup K.ax H
  have nt := TState.ofWord_nodup K.ax H'
  have bs := TState.ofWord_bounded K.ax H
  have bt := TState.ofWord_bounded K.ax H'
  have ss := TState.ofWord_sorted K.ax H
  have st := TState.ofWord_sorted K.ax H'
  have sim := psim_ofWord K.ax H H'
  have inside := inX_of_endIn K.ax H hi
  obtain ⟨P,x,k,y,S,b,oc⟩ := TState.occ_exists hs inside.1
  obtain ⟨-,x₂,k₂,y₂,S₂,b₂,oc₂,eu⟩ := sim.occ i inside P x k y S b oc
  obtain ⟨-,hb,hf,kl⟩ := occAux_data _ _ _ oc
  obtain ⟨-,hb₂,hf₂,kl₂⟩ := occAux_data _ _ _ oc₂
  have init {s₀ : TState ℕ α} (h₀ : s₀.InvG C) (bd : s₀.Bounded C)
      {P x k y S b : List α} (o : s₀.Occ C i P x k y S b) :
      ∃ z, Nonempty (Parts C P (x ++ k ++ y) S z) ∧
        (x ++ k ++ y).length + (2*C.S+C.τ+1)*b.length ≤ C.n*b.length := by
    have mem := occAux_mem _ _ _ o
    obtain ⟨hm,br,fr,l⟩ := occAux_data _ _ _ o
    have upper := bd i mem _ _ _ _ _ _ o
    have ub := Nat.mul_le_mul_right b.length (show 2*C.S+C.τ+1 ≤ 4*C.S+3*C.τ+3 by omega)
    have ub' := Nat.mul_le_mul_right b.length (show 2*C.τ ≤ 4*C.S+3*C.τ+3 by omega)
    obtain ⟨pre,z,post,hh⟩ := K.ax.hatOcc_exists (TState.occ_word o ▸ h₀.1) hm br fr
      (by simp only [List.length_append]; omega) (by rw [← Nat.mul_assoc]; omega)
    exact ⟨z,parts_of_hat hh,by omega⟩
  obtain ⟨_,⟨F₀⟩,bf⟩ := init hs bs oc
  obtain ⟨_,⟨G₀⟩,bg⟩ := init ht bt oc₂
  refine ⟨F₀.right-G₀.right, ?_⟩
  intro ρ nr labs mem z z' B B' side side'
  have le := fun a ha => (labs a ha).2
  obtain ⟨Q,x',b',o,l,bf',⟨F⟩⟩ := parts_after_left K hs ns ss bs oc nr mem le side
  obtain ⟨Q₂,x₂',b₂',o₂,l₂,bg',⟨G⟩⟩ := parts_after_left K ht nt st bt oc₂ nr mem le side'
  have rf := right_fixed K.ax F₀ F hb hf kl bf bf'
  have rg := right_fixed K.ax G₀ G hb₂ hf₂ kl₂ bg bg'
  have ne := not_mem_erase_self nr i
  have insideρ : ∀ a ∈ ρ.erase i, InX C θ (L ++ R) L a := fun a ha => inX_of_le K.ax H (labs a (List.mem_of_mem_erase ha)).1 inside
    (labs a (List.mem_of_mem_erase ha)).2
  obtain ⟨_,sm⟩ := psim_run K (ρ.erase i) hs ns ht nt sim (nr.erase i) insideρ
    (fun a ha => ⟨i,inside,ne,TC.before_of_lt _ ss (labs a (List.mem_of_mem_erase ha)).1 inside.1
      (lt_of_le_of_ne (labs a (List.mem_of_mem_erase ha)).2 (fun eq => ne (eq ▸ ha)))⟩)
  obtain ⟨-,xx,kk,yy,SS,bb,occ',eq⟩ := sm.occ i ⟨inside,ne⟩ Q x' k y S b' o
  obtain ⟨ep,ex,ek,ey,-,-⟩ := TState.occ_unique K.ax occ' o₂
  subst Q₂ xx kk yy
  obtain ⟨-,br,fr,sz⟩ := occAux_data _ _ _ o
  have byEq {P u u' S U z z' b : List α} (eq : u = u') (F : Parts C P u S z)
      (G : Parts C P u' U z') (br : b ∈ C.Root) (fr : FracPower b u)
      (long : (C.τ+1)*b.length ≤ u.length)
      (bud : u.length+(2*C.S+C.τ+1)*b.length ≤ C.n*b.length) :
      F.left = G.left ∧ F.v = G.v := by
    subst u'
    exact left_fixed K.ax F G br fr long bud
  obtain ⟨lf,vv⟩ := byEq eq F G br fr (by simp only [List.length_append]; omega) (by rwa [l])
  have vlen := congrArg List.length vv
  have tf := F.total
  have tg := G.total
  rw [lf] at tf
  omega

end BurnsideOdd.SideQ
