import BurnsideOdd.LemF12X

namespace BurnsideOdd.LemF12X

open RankCtx S71 S71b S71c

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {A Pre X Post : List α} {N : ℕ}

def LeftMark (C : RankCtx α) (L₁ L₂ : List α) : Prop :=
  ∃ d N Z₁ Z₂, d ∈ C.Root ∧ C.Sep N ∧
    L₁ = Z₁ ++ (List.replicate C.τ d).flatten ++ (d ++ [] ++ N) ∧
    L₂ = Z₂ ++ (List.replicate C.τ d).flatten ++ (d ++ [] ++ N)

def RightMark (C : RankCtx α) (R₁ R₂ : List α) : Prop :=
  ∃ d N Z₁ Z₂, d ∈ C.Root ∧ C.Sep N ∧
    R₁ = (N ++ [] ++ d) ++ (List.replicate C.τ d).flatten ++ Z₁ ∧
    R₂ = (N ++ [] ++ d) ++ (List.replicate C.τ d).flatten ++ Z₂

theorem visible_mark (hC : C.Axioms) (hS : C.S ≤ C.τ)
    (hA : A = Pre ++ (List.replicate N X).flatten ++ Post)
    {p : ℕ} {u b : List α} (op : OccAt C θ A p u) (hb : b ∈ C.Root) (hf : FracPower b u)
    (hp : p ≤ Pre.length + X.length) (hend : p+X.length+u.length ≤ Pre.length+N*X.length)
    (hv : Pre.length + (X.length-u.length) + (4*C.τ+1)*b.length ≤ p) :
    LeftMark C (A.take p) (A.take (p+X.length)) := by
  let j := Pre.length + (C.τ+1)*b.length
  let l := j + C.S*b.length
  have hmul := Nat.mul_le_mul_right b.length hS
  have e : (4*C.τ+1)*b.length = (C.τ+1)*b.length + 3*(C.τ*b.length) := by ring
  have hj : Pre.length ≤ j := Nat.le_add_right _ _
  have hjl : j ≤ l := Nat.le_add_right _ _
  have hl : l + (X.length-u.length) ≤ p := by dsimp [l,j]; omega
  have hsub {s t : ℕ} (hs : Pre.length ≤ s) (hst : s ≤ t) (ht : t ≤ l) : seg A s t <:+: u := by
    rw [shift hA hs hst (by omega), ← op.win]
    apply win_sub A (by omega) (by omega) op.end_le
  obtain ⟨d, hd, -, hdw⟩ := h71_block_head hC hb (S71.fracPower_infix hf (hsub le_rfl hj hjl))
    (show (C.τ+1)*b.length ≤ (seg A Pre.length j).length by
      rw [seg, win_length (by have := op.end_le; omega)]; dsimp [j]; omega)
  have hjlen : (seg A Pre.length j).length = (C.τ+1)*b.length := by
    rw [seg, win_length (by have := op.end_le; omega)]; dsimp [j]; omega
  rw [← hjlen, List.take_length] at hdw
  refine ⟨d, seg A j p, A.take Pre.length, A.take (Pre.length+X.length), hd, ?_, ?_, ?_⟩
  · refine ⟨seg A j l, b, hb, S71.fracPower_infix hf (hsub hj hjl le_rfl), ?_, ?_⟩
    · apply win_sub A le_rfl (by omega) (by have := op.end_le; omega)
    · rw [seg, win_length (by have := op.end_le; omega)]; dsimp [l]; omega
  · have e := take_win A Pre.length (p-Pre.length)
    rw [show Pre.length+(p-Pre.length) = p by omega] at e
    rw [← e, ← show seg A Pre.length j ++ seg A j p = win A Pre.length (p-Pre.length)
      from join A hj (by omega), hdw]; simp [List.append_assoc]
  · have e := take_win A (Pre.length+X.length) (p-Pre.length)
    rw [show Pre.length+X.length+(p-Pre.length) = p+X.length by omega] at e
    have eq := h71_per_win hA (i := Pre.length) (l := p-Pre.length) le_rfl (by omega)
    rw [← e, ← eq, ← show seg A Pre.length j ++ seg A j p = win A Pre.length (p-Pre.length)
      from join A hj (by omega), hdw]; simp [List.append_assoc]

theorem marked_hats (hC : C.Axioms) (hS : C.S ≤ C.τ+1)
    {L₁ L₂ R₁ R₂ u b P₁ P₂ z₁ z₂ S₁ S₂ : List α}
    (hL : LeftMark C L₁ L₂) (hR : RightMark C R₁ R₂)
    (c₁ : L₁ ++ u ++ R₁ ∈ C.Can) (c₂ : L₂ ++ u ++ R₂ ∈ C.Can)
    (m₁ : C.MaxOcc L₁ u R₁) (m₂ : C.MaxOcc L₂ u R₂) (hb : b ∈ C.Root)
    (hf : FracPower b u) (lo : (C.τ+1)*b.length ≤ u.length)
    (hi : u.length + (2*C.S+C.τ+1)*b.length ≤ C.n*b.length)
    (hi' : u.length + 2*(C.τ*b.length) ≤ C.n*b.length)
    (hh₁ : C.HatOcc L₁ u R₁ P₁ z₁ S₁) (hh₂ : C.HatOcc L₂ u R₂ P₂ z₂ S₂) : z₁ = z₂ := by
  obtain ⟨d, Nl, X₁, X₂, hd, hNl, e₁, e₂⟩ := hL
  obtain ⟨e, Nr, Y₁, Y₂, he, hNr, f₁, f₂⟩ := hR
  have mixed : L₂ ++ u ++ R₁ ∈ C.Can := by
    have g := hC.ih_11 d hd X₂ ((d ++ [] ++ Nl) ++ u ++ R₂)
      X₁ ((d ++ [] ++ Nl) ++ u ++ R₁) C.τ le_rfl
      (by rw [e₂] at c₂; simpa [List.append_assoc] using c₂)
      (by rw [e₁] at c₁; simpa [List.append_assoc] using c₁)
    rw [e₂]; simpa [List.append_assoc] using g
  have ene : e ≠ [] := by intro h; have := (hC.root_primitive e he).length_pos; simp_all
  have mm : C.MaxOcc L₂ u R₁ := by
    rw [f₁]
    rw [f₂] at m₂
    have h : C.MaxOcc L₂ u ((Nr ++ [] ++ e) ++ ((List.replicate C.τ e).flatten ++ Y₂)) := by
      simpa [List.append_assoc] using m₂
    simpa [List.append_assoc] using h.change_right (Q := (List.replicate C.τ e).flatten ++ Y₁)
      (by simp [ene])
  obtain ⟨Pm, zm, Sm, hm⟩ := hC.hatOcc_exists mixed mm hb hf lo hi'
  have h1 := hC.hat_local_left hS hd hNl (Z₁ := X₁) (Z₂ := X₂) (M₀ := []) (u := u)
    (R := R₁) (by rw [← e₁]; assumption) (by rw [← e₁]; assumption) hb hf lo hi (by rw [← e₁]; exact hh₁)
    (by rw [← e₂]; exact hm)
  have h2 := hC.hat_local_right hS he hNr (Z₁ := Y₁) (Z₂ := Y₂) (M₀ := []) (u := u)
    (L := L₂) (by rw [← f₁]; assumption) (by rw [← f₁]; assumption) hb hf lo hi (by rw [← f₁]; exact hm)
    (by rw [← f₂]; exact hh₂)
  exact h1.symm.trans h2.symm

theorem self_shift (hC : C.Axioms) (H : C.WordHyp θ A) {p q : ℕ} {u : List α}
    (o : OccAt C θ A p u) (o' : OccAt C θ A q u)
    (l : LeftMark C (A.take p) (A.take q))
    (r : RightMark C (A.drop (p+u.length)) (A.drop (q+u.length)))
    {z z' : List α} {B B' : ℕ}
    (s : (TState.ofWord C θ A).Side C [p] p z B) (s' : (TState.ofWord C θ A).Side C [q] q z' B') :
    z = z' := by
  obtain ⟨-, -, b, hb, hf, hθ, hi⟩ := h71_occ_norm H o
  obtain ⟨e, hm, -⟩ := h71_occ_norm H o
  obtain ⟨e', hm', -⟩ := h71_occ_norm H o'
  obtain ⟨_, _, hs⟩ := h71_side_self hC H o s
  obtain ⟨_, _, hs'⟩ := h71_side_self hC H o' s'
  exact marked_hats hC H.S_le l r (by rw [← e]; exact H.can) (by rw [← e']; exact H.can)
    hm hm' hb hf (le_trans (Nat.mul_le_mul_right _ (by have := H.θ_low; omega)) hθ)
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) hi)
    (by rw [← Nat.mul_assoc]; exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) hi)
    hs hs'

theorem right_shift {θ : ℕ} {A : List α} (hC : C.Axioms) (H : C.WordHyp θ A)
    (hSτ : C.S ≤ C.τ) {Pre X Post : List α} {N : ℕ}
    (hA : A = Pre ++ (List.replicate N X).flatten ++ Post) {a q : ℕ} {ua uq : List α}
    (h2 : succOf a (TState.ofWord C θ A).labels = some q)
    (h4 : succOf (a + X.length) (TState.ofWord C θ A).labels = some (q + X.length))
    (o2 : OccAt C θ A a ua) (o3 : OccAt C θ A q uq)
    (o2' : OccAt C θ A (a + X.length) ua)
    (o3' : OccAt C θ A (q + X.length) uq)
    (hlo : Pre.length ≤ a) (hhi : q + X.length + uq.length ≤ Pre.length + N * X.length)
    (hL : LeftMark C (A.take a) (A.take (a+X.length)))
    {z z' : List α} {B B' : ℕ} (hz : (TState.ofWord C θ A).Side C [a, q] a z B)
    (hz' : (TState.ofWord C θ A).Side C [a + X.length, q + X.length] (a + X.length) z' B') :
    z = z' := by
  have hs := TState.ofWord_invG hC H
  obtain ⟨-, -, b, hb, hfb, hθb, hμb⟩ := h71_occ_norm H o2
  have hθ := H.θ_low
  have hBb := (hC.root_primitive b hb).length_pos
  have laq := h71_lt_of_succ hC H h2
  have hend2 := o2.lt_end hC (by have := θ_ge H; omega) o3 laq
  have tb : (2 * C.S + 3 * C.τ + 3) * b.length ≤ ua.length :=
    le_trans (Nat.mul_le_mul_right _ hθ) hθb
  have e2 : (2 * C.S + 3 * C.τ + 3) * b.length = 2 * (C.S * b.length) + 3 * (C.τ * b.length)
      + 3 * b.length := by ring
  have e1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  have e3 : (2 * C.S + C.τ + 1) * b.length = 2 * (C.S * b.length) + C.τ * b.length +
      b.length := by ring
  have e4 : (4 * C.S + 3 * C.τ + 4) * b.length = 4 * (C.S * b.length) + 3 * (C.τ * b.length)
      + 4 * b.length := by ring
  rw [e4] at hμb
  obtain ⟨-, -, bq, hbq, hfq, -, -⟩ := h71_occ_norm H o3
  have ov2 := o2.overlap hC o3 laq hb hfb hbq hfq
  have m2 : (C.τ + 1) * min b.length bq.length ≤ (C.τ + 1) * b.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  obtain ⟨d₁, hv₁, hcan₁, hx₁, hy₁, hP₁, hS₁, hd₁⟩ := h71_right_one hC H hSτ o2 o3 laq hb hfb hθb
  obtain ⟨d₂, hv₂, hcan₂, hx₂, hy₂, hP₂, hS₂, hd₂⟩ :=
    h71_right_one hC H hSτ o2' o3' (by omega) hb hfb hθb
  have hG : win A (a + X.length + (C.τ + 1) * b.length)
      (q + X.length - (a + X.length + (C.τ + 1) * b.length)) =
      win A (a + (C.τ + 1) * b.length) (q - (a + (C.τ + 1) * b.length)) := by
    rw [show a + X.length + (C.τ + 1) * b.length = (a + (C.τ + 1) * b.length) + X.length by omega,
      show q + X.length - (a + (C.τ + 1) * b.length + X.length) =
        q - (a + (C.τ + 1) * b.length) by omega]
    exact (h71_per_win hA (by omega) (by omega)).symm
  have hqa : a ≠ q := by omega
  have er : [a, q].erase a = [q] := by simp
  have er' : [a + X.length, q + X.length].erase (a + X.length) = [q + X.length] := by simp
  rw [TState.side_of_mem (by simp), er] at hz
  rw [TState.side_of_mem (by simp), er'] at hz'
  obtain ⟨P₁, xa, ka, ya, Sa, ba', Pz, Sz, ho₁, hh₁, -⟩ := hz
  obtain ⟨P₂, xb, kb, yb, Sb, bb', Pz', Sz', ho₂, hh₂, -⟩ := hz'
  have hrun : ∀ c, (TState.ofWord C θ A).run C [c] = (TState.ofWord C θ A).step C c :=
    fun c => rfl
  rw [hrun] at ho₁ ho₂
  obtain ⟨y₁, hPa, hM₁, hyS₁, hov₁, hxk₁⟩ :=
    h71_occ_q_form hC H h2 o2 o3 hb hfb hθb d₁ hx₁ hy₁ hP₁ hS₁ hd₁ ho₁
  obtain ⟨y₂, hPb, hM₂, hyS₂, hov₂, hxk₂⟩ :=
    h71_occ_q_form hC H h4 o2' o3' hb hfb hθb d₂ hx₂ hy₂ hP₂ hS₂ hd₂ ho₂
  have hfkw : FracPower b (ua.take ((C.τ + 1) * b.length)) :=
    S71.fracPower_infix hfb (List.take_prefix _ _).isInfix
  have hkwl : (C.τ + 1) * b.length ≤ (ua.take ((C.τ + 1) * b.length)).length := by
    rw [List.length_take]; omega
  obtain ⟨eyy, Nn, dd, Z₁, Z₂, hdd, hsepN, hS₁e, hS₂e⟩ :=
    h71_right_win hC d₁ d₂ (PW₁ := A.take a) (PW₂ := A.take (a + X.length))
      (Gw := win A (a + (C.τ + 1) * b.length) (q - (a + (C.τ + 1) * b.length))) rfl rfl rfl hG
      (by rw [hx₁, hx₂]) hv₁ hv₂ hcan₁ hcan₂ hb hfkw hkwl hM₁ hM₂ (by simp) (by simp) hyS₁ hyS₂
      (by simpa [List.append_assoc] using hov₁) (by simpa [List.append_assoc] using hov₂)
  subst eyy
  obtain ⟨y', S', hM', hyS', hyl', -⟩ := hd₁
  have eyy' := hC.maxOcc_right_unique hM₁ hM' (hyS₁.trans hyS'.symm) hb hfkw hkwl
  rw [List.nil_append] at hM₁ hM₂
  obtain ⟨b'', hb'', hfb''⟩ := hM₁.1
  have hbl : b''.length = b.length :=
    hC.root_length_eq hb hb'' hfkw (S71.fracPower_infix hfb'' ⟨[], y₁, by simp⟩) hkwl
  have hul : (ua.take ((C.τ + 1) * b.length) ++ y₁).length = (C.τ + 1) * b.length + y₁.length := by
    rw [List.length_append, List.length_take]; omega
  have hu1 : (C.τ + 1) * b''.length ≤ (ua.take ((C.τ + 1) * b.length) ++ y₁).length := by
    rw [hbl, hul]; omega
  have hu2 : (ua.take ((C.τ + 1) * b.length) ++ y₁).length + (2 * C.S + C.τ + 1) * b''.length ≤
      C.n * b''.length := by
    rw [hbl, hul, e3, eyy']; omega
  have hu3 : (ua.take ((C.τ + 1) * b.length) ++ y₁).length + 2 * (C.τ * b''.length) ≤
      C.n * b''.length := by
    rw [hbl, hul, eyy']; omega
  have hW₁ : A.take a ++ (ua.take ((C.τ + 1) * b.length) ++ y₁) ++ Sa ∈ C.Can := by
    rw [← hxk₁, ← hPa, ← TState.occ_word ho₁]
    exact (TState.invG_step hC H.S_pos H.S_le H.τ_le q _ hs).1
  have hW₂ : A.take (a + X.length) ++ (ua.take ((C.τ + 1) * b.length) ++ y₁) ++ Sb ∈ C.Can := by
    rw [← hxk₂, ← hPb, ← TState.occ_word ho₂]
    exact (TState.invG_step hC H.S_pos H.S_le H.τ_le (q + X.length) _ hs).1
  rw [hxk₁, hPa] at hh₁
  rw [hxk₂, hPb] at hh₂
  exact marked_hats hC H.S_le hL ⟨dd, Nn, Z₁, Z₂, hdd, hsepN, hS₁e, hS₂e⟩ hW₁ hW₂
    hM₁ hM₂ hb'' hfb'' hu1 hu2 hu3 hh₁ hh₂

end BurnsideOdd.LemF12X
