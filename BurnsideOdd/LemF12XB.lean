import BurnsideOdd.LemF12XA

namespace BurnsideOdd.LemF12X

open RankCtx S71 S71b S71c

variable {α : Type*} {C : RankCtx α}

def suffixData {pre g whole G rest x K : List α} (d : Stb.TurnData C pre g whole G rest)
    (hs : whole = x ++ K) (hl : (C.τ+1)*d.c.length ≤ K.length) :
    Stb.TurnData C pre (g ++ x) K G rest where
  P₁ := d.P₁
  x := d.x ++ x
  y := d.y
  S₁ := d.S₁
  c := d.c
  v := d.v
  L' := d.L'
  D₁ := d.D₁
  D₂ := d.D₂
  D₃ := d.D₃
  v' := d.v'
  E₁ := d.E₁
  E₂ := d.E₂
  E₃ := d.E₃
  R' := d.R'
  H₁ := d.H₁
  H₂ := d.H₂
  hP := by rw [← List.append_assoc, d.hP, List.append_assoc]
  hS := d.hS
  hM := by simpa [hs, List.append_assoc] using d.hM
  hc := d.hc
  hv := by simpa [hs, List.append_assoc] using d.hv
  hk := hl
  T := d.T
  hL' := d.hL'
  hR' := d.hR'

theorem suffix_long {pre g whole G rest x K t : List α} (hC : C.Axioms)
    (d : Stb.TurnData C pre g whole G rest) (hs : whole = x ++ K)
    (ht : t ∈ C.Root) (hf : FracPower t K) (hl : (C.τ+1)*t.length ≤ K.length) :
    (C.τ+1)*d.c.length ≤ K.length := by
  have hsub : K <:+: d.x ++ whole ++ d.y :=
    ⟨d.x ++ x, d.y, by simp [hs, List.append_assoc]⟩
  rw [hC.root_length_eq ht d.hc hf (S71.fracPower_infix d.hv.fracPower hsub) hl]
  exact hl

theorem left_shift {θ : ℕ} {A : List α} (hC : C.Axioms) (H : C.WordHyp θ A)
    (hSτ : C.S ≤ C.τ) {Pre X Post : List α} {N : ℕ}
    (hA : A = Pre ++ (List.replicate N X).flatten ++ Post) {p p' a : ℕ} {up up' ua : List α}
    (h1 : succOf p (TState.ofWord C θ A).labels = some a)
    (h3 : succOf p' (TState.ofWord C θ A).labels = some (a+X.length))
    (o1 : OccAt C θ A p up) (o2 : OccAt C θ A a ua)
    (o1' : OccAt C θ A p' up') (o2' : OccAt C θ A (a+X.length) ua)
    (hlo : Pre.length ≤ p+up.length) (hhi : a+X.length+ua.length ≤ Pre.length+N*X.length)
    (he : p+up.length+X.length = p'+up'.length)
    {x x' K t : List α} (hcut : up = x ++ K) (hcut' : up' = x' ++ K)
    (ht : t ∈ C.Root) (hf : FracPower t K) (hl : (C.τ+1)*t.length ≤ K.length)
    (hR : RightMark C (A.drop (a+ua.length)) (A.drop (a+X.length+ua.length)))
    {z z' : List α} {B B' : ℕ} (hz : (TState.ofWord C θ A).Side C [p, a] a z B)
    (hz' : (TState.ofWord C θ A).Side C [p', a+X.length] (a+X.length) z' B') :
    z = z' := by
  have hs := TState.ofWord_invG hC H
  obtain ⟨-, -, b, hb, hfb, hθb, hμb⟩ := h71_occ_norm H o2
  have hθ := H.θ_low
  have hBb := (hC.root_primitive b hb).length_pos
  have hlt := h71_lt_of_succ hC H h1
  have hlt' := h71_lt_of_succ hC H h3
  have hend := o1.lt_end hC (by have := θ_ge H; omega) o2 hlt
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
  obtain ⟨d₁, hv₁, hcan₁, hx₁, hy₁, hP₁, hS₁, hd₁⟩ :=
    h71_left_one hC H hSτ o1 o2 hlt hb hfb hθb rfl
  have hG : win A (p + up.length) (a + (ua.length - (C.τ + 1) * b.length) - (p + up.length)) =
      win A (p' + up'.length)
        (a + X.length + (ua.length - (C.τ + 1) * b.length) - (p' + up'.length)) := by
    rw [← he, show a + X.length + (ua.length - (C.τ + 1) * b.length) - (p + up.length + X.length) =
      a + (ua.length - (C.τ + 1) * b.length) - (p + up.length) by omega]
    exact h71_per_win hA hlo (by omega)
  obtain ⟨d₂, hv₂, hcan₂, hx₂, hy₂, hP₂, hS₂, hd₂⟩ :=
    h71_left_one hC H hSτ o1' o2' (by omega) hb hfb hθb hG
  have hap : a ≠ p := by omega
  have hap' : a + X.length ≠ p' := by omega
  have er : [p, a].erase a = [p] := by
    have : (p == a) = false := by simp; omega
    simp [this]
  have er' : [p', a + X.length].erase (a + X.length) = [p'] := by
    have : (p' == a + X.length) = false := by simp; omega
    simp [this]
  rw [TState.side_of_mem (by simp), er] at hz
  rw [TState.side_of_mem (by simp), er'] at hz'
  obtain ⟨P₁, xa, ka, ya, Sa, ba', Pz, Sz, ho₁, hh₁, -⟩ := hz
  obtain ⟨P₂, xb, kb, yb, Sb, bb', Pz', Sz', ho₂, hh₂, -⟩ := hz'
  have hrun : ∀ c, (TState.ofWord C θ A).run C [c] = (TState.ofWord C θ A).step C c :=
    fun c => rfl
  rw [hrun] at ho₁ ho₂
  obtain ⟨x₁, hM₁, hPx₁, hov₁, hxk₁, hSa⟩ :=
    h71_occ_p_form hC H h1 o1 o2 hb hfb hθb d₁ hx₁ hy₁ hP₁ hS₁ hd₁ ho₁
  obtain ⟨x₂, hM₂, hPx₂, hov₂, hxk₂, hSb⟩ :=
    h71_occ_p_form hC H h3 o1' o2' hb hfb hθb d₂ hx₂ hy₂ hP₂ hS₂ hd₂ ho₂
  have hfkw : FracPower b (ua.drop (ua.length - (C.τ + 1) * b.length)) := S71.fracPower_infix hfb (List.drop_suffix _ _).isInfix
  have hkwl : (C.τ + 1) * b.length ≤ (ua.drop (ua.length - (C.τ + 1) * b.length)).length := by rw [List.length_drop]; omega
  let t₁ := suffixData d₁ hcut (suffix_long hC d₁ hcut ht hf hl)
  let t₂ := suffixData d₂ hcut' (suffix_long hC d₂ hcut' ht hf hl)
  obtain ⟨exx, Y₁, Y₂, dd, Nn, hdd, hsepN, hPe₁, hPe₂⟩ :=
    h71_left_win hC t₁ t₂ (R₁ := A.drop (a + ua.length)) (R₂ := A.drop (a + X.length + ua.length))
      rfl rfl (hy₁.trans hy₂.symm) hv₁ hv₂ hcan₁ hcan₂ hb hfkw hkwl hM₁ hM₂ hPx₁ hPx₂ hov₁ hov₂
  subst exx
  obtain ⟨P', x', hM', hPx', hxl', -⟩ := hd₁
  have exx' := hC.maxOcc_left_unique hM₁ hM' (hPx₁.trans hPx'.symm) hb hfkw hkwl
  rw [List.append_nil] at hM₁ hM₂
  obtain ⟨b'', hb'', hfb''⟩ := hM₁.1
  have hbl : b''.length = b.length :=
    hC.root_length_eq hb hb'' hfkw (S71.fracPower_infix hfb'' ⟨x₁, [], by simp⟩) hkwl
  have hul : (x₁ ++ (ua.drop (ua.length - (C.τ + 1) * b.length))).length = x₁.length + (C.τ + 1) * b.length := by
    rw [List.length_append, List.length_drop]; omega
  have hu1 : (C.τ + 1) * b''.length ≤ (x₁ ++ (ua.drop (ua.length - (C.τ + 1) * b.length))).length := by rw [hbl, hul]; omega
  have hu2 : (x₁ ++ (ua.drop (ua.length - (C.τ + 1) * b.length))).length + (2 * C.S + C.τ + 1) * b''.length ≤ C.n * b''.length := by
    rw [hbl, hul, e3]; rw [exx'] at ⊢; omega
  have hu3 : (x₁ ++ (ua.drop (ua.length - (C.τ + 1) * b.length))).length +
      2 * (C.τ * b''.length) ≤ C.n * b''.length := by
    rw [hbl, hul, exx']; omega
  have hW₁ : P₁ ++ (x₁ ++ (ua.drop (ua.length - (C.τ + 1) * b.length))) ++ A.drop (a + ua.length) ∈ C.Can := by
    rw [← hxk₁, ← hSa, ← TState.occ_word ho₁]
    exact (TState.invG_step hC H.S_pos H.S_le H.τ_le p _ hs).1
  have hW₂ : P₂ ++ (x₁ ++ (ua.drop (ua.length - (C.τ + 1) * b.length))) ++ A.drop (a + X.length + ua.length) ∈ C.Can := by
    rw [← hxk₂, ← hSb, ← TState.occ_word ho₂]
    exact (TState.invG_step hC H.S_pos H.S_le H.τ_le (p') _ hs).1
  rw [hxk₁, hSa] at hh₁
  rw [hxk₂, hSb] at hh₂
  exact marked_hats hC H.S_le ⟨dd, Nn, Y₁, Y₂, hdd, hsepN, hPe₁, hPe₂⟩ hR
    hW₁ hW₂ hM₁ hM₂ hb'' hfb'' hu1 hu2 hu3 hh₁ hh₂

end BurnsideOdd.LemF12X
