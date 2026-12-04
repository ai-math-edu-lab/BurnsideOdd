import BurnsideOdd.FinWideB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.FinWide

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert

section Comb

variable {α : Type*} {C : RankCtx α}

theorem frac_of_rot {p q W : List α} (h : p ~r q) (hf : FracPower p W) : FracPower q W := by
  obtain ⟨j, hj⟩ := h.symm
  rw [← hj] at hf
  exact S44b.frac_of_rotate j hf

theorem take_rot {p W : List α} (hp : 0 < p.length) (hf : FracPower p W) (hl : p.length ≤ W.length) :
    p ~r W.take p.length := by
  obtain ⟨j, N, hN⟩ := S44b.frac_prefix_rot hp hf
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      have := hN.length_le
      simp only [List.replicate_zero, List.flatten_nil, List.length_nil] at this
      omega
    · exact h0
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have hF : (List.replicate (N' + 1) (p.rotate j)).flatten =
      p.rotate j ++ (List.replicate N' (p.rotate j)).flatten := by
    rw [List.replicate_succ, List.flatten_cons]
  rw [hF] at hN
  have h1 : W.take p.length <+: p.rotate j ++ (List.replicate N' (p.rotate j)).flatten :=
    (List.take_prefix _ _).trans hN
  have h2 : p.rotate j <+: p.rotate j ++ (List.replicate N' (p.rotate j)).flatten :=
    List.prefix_append _ _
  have hlt : (W.take p.length).length = (p.rotate j).length := by
    rw [List.length_take, List.length_rotate]; omega
  have e := (List.prefix_of_prefix_length_le h1 h2 hlt.le).eq_of_length hlt
  exact ⟨j, e.symm⟩

theorem rot_of_same {p q W : List α} (hp : 0 < p.length) (hpq : p.length = q.length)
    (hfp : FracPower p W) (hfq : FracPower q W) (hl : p.length ≤ W.length) : p ~r q := by
  have h1 := take_rot hp hfp hl
  have h2 := take_rot (by omega) hfq (by omega)
  rw [← hpq] at h2
  exact h1.trans h2.symm

theorem winv_rot (inv : α → α) {p q : List α} (h : p ~r q) : winv inv p ~r winv inv q :=
  (h.reverse).map inv

theorem not_rot_inv (hni : RootNotInv C) {a : List α} (ha : a ∈ C.Root)
    (h : a ~r winv C.inv a) : False := by
  obtain ⟨k, hk⟩ := h
  exact hni a ha 0 k (by rw [List.rotate_zero, hk])

theorem rot_of_common (hC : C.Axioms) {p q W : List α} (hp : p ∈ C.Root) (hq : q ∈ C.Root)
    (hfp : FracPower p W) (hfq : FracPower q W) (hl : p.length + q.length ≤ W.length) : p ~r q := by
  obtain ⟨k, hk⟩ := common_frac_power (hC.root_primitive p hp) (hC.root_primitive q hq) hfp hfq
    (by omega)
  exact ⟨k, hk.symm⟩

theorem rot_split {R₁ R₂ p q : List α} (h : R₁ ~r R₂) (h1 : FracPower p R₁) (h2 : FracPower q R₂)
    (hl : 2 * (p.length + q.length) ≤ R₁.length) :
    ∃ w, FracPower p w ∧ FracPower q w ∧ p.length + q.length ≤ w.length := by
  obtain ⟨k, hk⟩ := h
  rw [List.rotate_eq_drop_append_take_mod] at hk
  set i := k % R₁.length
  have hR : R₁ = R₁.take i ++ R₁.drop i := (List.take_append_drop i R₁).symm
  have hlen : (R₁.take i).length + (R₁.drop i).length = R₁.length := by
    rw [← List.length_append, ← hR]
  by_cases hq : p.length + q.length ≤ (R₁.drop i).length
  · refine ⟨R₁.drop i, S47.frac_sub h1 ⟨R₁.take i, [], by rw [List.append_nil, ← hR]⟩,
      S47.frac_sub h2 ⟨[], R₁.take i, by rw [← hk, List.nil_append]⟩, hq⟩
  · refine ⟨R₁.take i, S47.frac_sub h1 ⟨[], R₁.drop i, by rw [List.nil_append, ← hR]⟩,
      S47.frac_sub h2 ⟨R₁.drop i, [], by rw [← hk, List.append_nil]⟩, by omega⟩

theorem four_roots_false (hC : C.Axioms) (hni : RootNotInv C) (hτ : 5 ≤ C.τ)
    {a b c y : List α} (ha : a ∈ C.Root) (hb : b ∈ C.Root) (hc : c ∈ C.Root)
    (hρ : FracPower b (List.replicate C.τ a).flatten)
    (hz : FracPower c (List.replicate C.τ a).flatten)
    (hy1 : FracPower c y) (hy2 : FracPower (winv C.inv b) y)
    (hyl : C.τ * c.length < y.length) : False := by
  set W := (List.replicate C.τ a).flatten with hW
  have lW : W.length = C.τ * a.length := length_flatten_replicate _ _
  have fW : FracPower a W := ⟨C.τ, List.infix_refl _⟩
  have apos := (hC.root_primitive a ha).length_pos
  have bpos := (hC.root_primitive b hb).length_pos
  have cpos := (hC.root_primitive c hc).length_pos
  have lb : b.length < C.τ * a.length :=
    length_lt_of_cor_4_6 (fun j => hC.cor_4_6 a ha _ (hC.root_rotate b hb j)) hρ
  have lc : c.length < C.τ * a.length :=
    length_lt_of_cor_4_6 (fun j => hC.cor_4_6 a ha _ (hC.root_rotate c hc j)) hz
  have hβ : winv C.inv b ∈ C.Root := hC.root_inv b hb
  have lβ : (winv C.inv b).length = b.length := winv_length _ _
  have hww : winv C.inv (winv C.inv b) = b := BurnsideOdd.winv_winv hC.inv_inv b
  set t := C.τ with ht
  by_cases hca : a.length + c.length ≤ t * a.length
  · have rac := rot_of_common hC ha hc fW hz (by omega)
    have lca : c.length = a.length := rac.perm.length_eq.symm
    by_cases hba : a.length + b.length ≤ t * a.length
    · have rab := rot_of_common hC ha hb fW hρ (by omega)
      have lba : b.length = a.length := rab.perm.length_eq.symm
      have t2 : 2 * c.length ≤ t * c.length := Nat.mul_le_mul_right _ (by omega)
      have rcβ := rot_of_common hC hc hβ hy1 hy2 (by omega)
      exact not_rot_inv hni hb ((rab.symm.trans rac).trans rcβ)
    ·
      have t4 : 4 * a.length ≤ (t - 1) * a.length := Nat.mul_le_mul_right _ (by omega)
      have et : (t - 1) * a.length + a.length = t * a.length := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      have hR₁ : b ~r W.take b.length := take_rot bpos hρ (by omega)
      have fR₁ : FracPower a (W.take b.length) := S47.frac_sub fW (List.take_prefix _ _).isInfix
      have fya : FracPower a y := frac_of_rot rac.symm hy1
      have tc : t * c.length = t * a.length := by rw [lca]
      have hR₂' : winv C.inv b ~r y.take (winv C.inv b).length := take_rot (by omega) hy2 (by omega)
      have fR₂' : FracPower a (y.take (winv C.inv b).length) :=
        S47.frac_sub fya (List.take_prefix _ _).isInfix
      have hR₂ : b ~r winv C.inv (y.take (winv C.inv b).length) := by
        have := winv_rot C.inv hR₂'
        rwa [hww] at this
      have fR₂ := BurnsideOdd.fracPower_winv C.inv fR₂'
      have hR := hR₁.symm.trans hR₂
      have lR₁ : (W.take b.length).length = b.length := by rw [List.length_take]; omega
      obtain ⟨w, f1, f2, lw⟩ := rot_split hR fR₁ fR₂
        (by rw [lR₁, winv_length]; omega)
      have r := rot_of_common hC ha (hC.root_inv a ha) f1 f2 lw
      exact not_rot_inv hni ha r
  ·
    have hcb : b.length + c.length ≤ t * c.length := by
      have h1 : t * a.length < a.length + c.length := by omega
      have h2 : (t - 1) * a.length < c.length := by
        have : (t - 1) * a.length + a.length = t * a.length := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        omega
      have h3 : t * a.length ≤ (t - 1) * c.length := by
        have h4 : (t - 1) * ((t - 1) * a.length) ≤ (t - 1) * c.length :=
          Nat.mul_le_mul_left _ h2.le
        have h5 : t * a.length ≤ (t - 1) * ((t - 1) * a.length) := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (by
            obtain ⟨s, hs⟩ : ∃ s, t - 1 = s + 4 := ⟨t - 5, by omega⟩
            have e : t = s + 5 := by omega
            rw [hs, e]
            nlinarith)
        omega
      have : (t - 1) * c.length + c.length = t * c.length := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      omega
    have rcβ := rot_of_common hC hc hβ hy1 hy2 (by omega)
    have fWβ : FracPower (winv C.inv b) W := frac_of_rot rcβ hz
    have r := rot_of_same bpos lβ.symm hρ fWβ (by omega)
    exact not_rot_inv hni hb r

end Comb

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem maxOcc_at (hC : (ctxR T).Axioms) {A A'' Ps x t w S Qy a : Wd m}
    (hAA : A'' <+: A) (hA'' : A'' = Ps ++ x ++ t) (hmax : (ctxR T).MaxOcc Ps w S)
    (hw : w = x ++ Qy) (ha : a ∈ (ctxR T).Root) (hfw : FracPower a w)
    (hx : (τ+1) * a.length ≤ x.length) :
    ∃ w₁ S₂, A = Ps ++ w₁ ++ S₂ ∧ (ctxR T).MaxOcc Ps w₁ S₂ := by
  obtain ⟨tA, htA⟩ := hAA
  have hA : A = Ps ++ x ++ (t ++ tA) := by rw [← htA, hA'']; simp only [List.append_assoc]
  have fx : FracPower a x := S47.frac_sub hfw ⟨[], Qy, by rw [hw]; simp⟩
  obtain ⟨P₀, x', w', S₀, hP, hS, hmax1⟩ :=
    RankCtx.exists_maxOcc (ctxR T) ⟨a, ha, fx⟩ Ps (t ++ tA)
  obtain ⟨a₁, ha₁, fa₁⟩ := hmax1.1
  have apos := (hC.root_primitive a ha).length_pos
  have a1pos := (hC.root_primitive a₁ ha₁).length_pos
  have fa₁x : FracPower a₁ x := S47.frac_sub fa₁ ⟨x', w', rfl⟩
  obtain ⟨c', hc', lc', hpre⟩ := TwoWide.pow_prefix_len hC ha fx (N := (ctxR T).τ)
    (by rw [ctxR_τ]; nlinarith)
  have fpow : FracPower a₁ (List.replicate (ctxR T).τ c').flatten :=
    S47.frac_sub fa₁x hpre.isInfix
  have la1 : a₁.length < (ctxR T).τ * c'.length :=
    length_lt_of_cor_4_6 (fun j => hC.cor_4_6 c' hc' _ (hC.root_rotate a₁ ha₁ j)) fpow
  rw [ctxR_τ, lc'] at la1
  have hsum : a.length + a₁.length ≤ x.length := by nlinarith
  obtain ⟨j, hj⟩ := common_frac_power (hC.root_primitive a ha) (hC.root_primitive a₁ ha₁) fx fa₁x
    (by omega)
  have la : a₁.length = a.length := by rw [hj, List.length_rotate]
  have x'nil : x' = [] := by
    by_contra hne
    have g := S47.frac_glue (x₁ := x') (x₂ := x) a1pos la
      (S47.frac_sub fa₁ (⟨[], w', by simp⟩ : x' ++ x <:+: x' ++ x ++ w'))
      (show FracPower a (x ++ Qy) by rw [← hw]; exact hfw) (by rw [la]; nlinarith)
    have hfr : (ctxR T).IsFrac (x' ++ w ++ []) := by
      rw [hw, List.append_nil, ← List.append_assoc]; exact ⟨a₁, ha₁, g⟩
    exact hne (hmax.2 x' [] P₀ S hP (by simp) hfr).1
  subst x'nil
  have hP₀ : P₀ = Ps := by rw [hP, List.append_nil]
  subst hP₀
  exact ⟨[] ++ x ++ w', S₀, by rw [hA, hS]; simp only [List.nil_append, List.append_assoc], hmax1⟩

theorem count_mid (hC : (ctxR T).Axioms) {A z c : Wd m} {f l s₁ s₂ s₃ : ℕ}
    (occ : OccAt (ctxR T) (5*τ+3) A f z) (hc : c ∈ (ctxR T).Root) (fc : FracPower c z)
    (big : (5*τ+3)*c.length ≤ z.length) (before : l < f + (τ+2)*c.length) (fl : f < l)
    (h1 : l ≤ s₁) (h2 : s₁ ≤ s₂) (h3 : s₂ ≤ s₃) (h4 : s₃ ≤ A.length)
    (sh1 : S47.Short (ctxR T) τ (S71d.seg A l s₁)) (sh3 : S47.Short (ctxR T) τ (S71d.seg A s₂ s₃))
    (fin : ∃ P₂ w₁ S₂, A = P₂ ++ w₁ ++ S₂ ∧ P₂.length = s₃ ∧ (ctxR T).MaxOcc P₂ w₁ S₂) :
    ∃ yy, yy <:+: z ∧ yy <:+: S71d.seg A s₁ s₂ ∧ τ * c.length < yy.length := by
  obtain ⟨Pz,Sz,ofr,ef⟩ := occ
  have zseg : S71d.seg A f (f+z.length) = z :=
    S71d.seg_eq ofr.1 ef.symm (by rw [ef] : f+z.length=Pz.length+z.length)
  have hA : f + z.length ≤ A.length := by
    have := congrArg List.length ofr.1; simp only [List.length_append] at this; omega
  have cpos : 0 < c.length := S47.root_pos hC hc
  have piece {i j : ℕ} (fi : f ≤ i) (hj : j ≤ A.length) (sh : S47.Short (ctxR T) τ (S71d.seg A i j)) :
      min j (f+z.length) - i < τ * c.length := by
    have sub1 : S71d.seg A i (min j (f+z.length)) <:+: z := by
      have h0 := S71d.seg_sub A fi (Nat.min_le_right j (f+z.length))
      rwa [zseg] at h0
    have sub2 : S71d.seg A i (min j (f+z.length)) <:+: S71d.seg A i j :=
      S71d.seg_sub A le_rfl (Nat.min_le_left _ _)
    have h := sh c hc _ sub2 (S71.fracPower_infix fc sub1)
    rw [S71d.length_seg A ((Nat.min_le_left _ _).trans hj)] at h
    exact h
  have b1 := piece (i := l) (j := s₁) fl.le (by omega) sh1
  have b3 := piece (i := s₂) (j := s₃) (by omega) h4 sh3
  have b4 : f + z.length ≤ s₃ ∨ f + z.length < s₃ + (τ+1)*c.length := by
    by_cases hle : f + z.length ≤ s₃
    · exact Or.inl hle
    · right
      obtain ⟨P₂,w₁,S₂,hA₂,hP₂,hmax⟩ := fin
      obtain ⟨a₂,ha₂,fa₂⟩ := hmax.1
      have ov := hC.occ_overlap (ofr.1.symm.trans hA₂) ofr.2.1 hc fc hmax ha₂ fa₂ (by omega)
      rw [ctxR_τ] at ov
      have mn : (τ+1) * min c.length a₂.length ≤ (τ+1) * c.length :=
        Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
      omega
  refine ⟨S71d.seg A s₁ (min s₂ (f+z.length)), ?_, S71d.seg_sub A le_rfl (Nat.min_le_left _ _), ?_⟩
  · have h0 := S71d.seg_sub A (show f ≤ s₁ by omega) (Nat.min_le_right s₂ (f+z.length))
    rwa [zseg] at h0
  · rw [S71d.length_seg A ((Nat.min_le_left _ _).trans (by omega))]
    have e5 : (5*τ+3)*c.length = 5*(τ*c.length) + 3*c.length := by ring
    have e2 : (τ+2)*c.length = τ*c.length + 2*c.length := by ring
    have e1 : (τ+1)*c.length = τ*c.length + c.length := by ring
    rw [e5] at big
    rw [e2] at before
    rw [e1] at b4
    generalize τ * c.length = u at *
    omega

end BurnsideOdd.FinWide
