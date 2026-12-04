import BurnsideOdd.Rank2F
import BurnsideOdd.Sp12YSigned

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12R

open Low RankR Ind RankCtx S71 S71b S71c Rank2 Sp12X Sp12Y

variable {m n : ℕ}

theorem per_agree {α : Type*} {F G : ℕ → Option α} {p : ℕ} (hF : ∀ i, F (i + p) = F i)
    (hG : ∀ i, G (i + p) = G i) (hp : 0 < p) (h : ∀ t, t < p → F t = G t) (t : ℕ) :
    F t = G t := by
  rw [periodic_mod hF t, periodic_mod hG t]
  exact h _ (Nat.mod_lt _ hp)

theorem flat_letter {α : Type*} {c : List α} {N i : ℕ}
    (hi : i < (List.replicate N c).flatten.length) :
    (List.replicate N c).flatten[i]? = pw c i := by
  have e := List.getElem?_eq_getElem hi
  rw [e]
  exact (getElem?_flatten_replicate N i e).symm

theorem get_right {α : Type*} (X Y : List α) (i : ℕ) : (X ++ Y)[X.length + i]? = Y[i]? := by
  rw [List.getElem?_append_right (by omega)]
  simp

theorem reduced_junction {A u B : Wd m} {x : Fin m × Bool}
    (h : FreeGroup.IsReduced (A ++ u ++ (x :: B))) (hune : u ≠ []) :
    x ≠ TowerGlue.linv (u.getLast hune) := by
  intro e
  have hd := List.dropLast_append_getLast hune
  have hinf : [u.getLast hune, x] <:+: A ++ u ++ (x :: B) :=
    ⟨A ++ u.dropLast, B, by conv_rhs => rw [← hd]
                            simp [List.append_assoc]⟩
  have h' := FreeGroup.IsReduced.infix h hinf
  rw [e] at h'
  simp [FreeGroup.IsReduced, TowerGlue.linv] at h'

section Hat

variable (T : TowerFull m n 12 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = can1 n X)

include hT hcan1 in
theorem signedJoin_eqT (odd : n%2=1) (hn : 449≤n)
    {c d : Fin m × Bool} {j g : ℕ} (hj : 2*j<n) (hg : 2*g<n)
    (reduced : 0<j → 0<g → c ≠ li d) :
    can1 n (List.replicate j c ++ List.replicate g d) = signedJoin n c j d g := by
  classical
  by_cases eq : c=d
  · subst d
    rw [signedJoin,if_pos rfl,← List.replicate_add]
    split
    next lt => exact Rank2.can1_nf odd (nf_rep _ lt)
    next large =>
      apply Rank2.can1_eq_of T hT hcan1 odd (by omega) (nf_rep _ (by omega))
      have h := flip_mem (N:=Rank2.N1 T) (Rank2.n1_letter T hT) [] [] c
        (a:=j+g) (b:=n-(j+g)) (by omega)
      simp only [List.nil_append,List.append_nil] at h
      exact pi_eq_iff.mpr h
  · rw [signedJoin,if_neg eq]
    apply Rank2.can1_nf odd
    by_cases l : j=0
    · simpa [l] using nf_rep d hg
    by_cases r : g=0
    · simpa [r] using nf_rep c hj
    apply Rank2.nf_two_runs_ne hj hg
    have noninv := reduced (by omega) (by omega)
    rintro gen
    obtain ⟨a,p⟩ := c
    obtain ⟨b,q⟩ := d
    change a=b at gen
    subst b
    cases p <;> cases q <;> simp_all [li]

include hT hcan1 in
set_option maxHeartbeats 4000000 in
theorem hat_local_right_syll (odd : n % 2 = 1) (hn : 449 ≤ n)
    {Z₁ Z₂ u L b : Wd m} {x y : Fin m × Bool} {g : ℕ} (hg : 1 ≤ g) (hxy : y.1 ≠ x.1)
    (hA : L ++ u ++ (List.replicate g x ++ y :: Z₁) ∈ (ctxR T).Can)
    (hA₂ : L ++ u ++ (List.replicate g x ++ y :: Z₂) ∈ (ctxR T).Can)
    (hmax : (ctxR T).MaxOcc L u (List.replicate g x ++ y :: Z₁))
    (hb : b ∈ (ctxR T).Root) (hfb : FracPower b u) (h1 : ((ctxR T).τ + 1) * b.length ≤ u.length)
    (h2 : u.length + (2 * (ctxR T).S + (ctxR T).τ + 1) * b.length ≤ (ctxR T).n * b.length)
    {P₁ w₁ S₁ P₂ w₂ S₂ : Wd m}
    (H₁ : (ctxR T).HatOcc L u (List.replicate g x ++ y :: Z₁) P₁ w₁ S₁)
    (H₂ : (ctxR T).HatOcc L u (List.replicate g x ++ y :: Z₂) P₂ w₂ S₂) :
    w₂ = w₁ := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hn3 : 3 ≤ n := by omega
  have hCτ : (ctxR T).τ = 12 := ctxR_τ T
  have hCS : (ctxR T).S = 12 := ctxR_S T
  have hCn : (ctxR T).n = n := ctxR_n T
  rw [hCτ, hCS, hCn] at h2
  rw [hCτ] at h1
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, y₁, ha, hv, Tt, hLh, hRh, hweq, hMw⟩ :=
    H₁
  obtain ⟨aq, vq, Lq, G₁, G₂, G₃, vq', K₁, K₂, K₃, Rq', xq, yq, haq, hvq, Tq, hLq, hRq, hwqeq,
    hMq⟩ := H₂
  have hbl := (hC.root_primitive b hb).length_pos
  have hal : a.length = b.length := hC.root_length_eq hb ha hfb (IsCompl.fracPower hv)
    (by rw [hCτ]; exact h1)
  have haql : aq.length = b.length := hC.root_length_eq hb haq hfb (IsCompl.fracPower hvq)
    (by rw [hCτ]; exact h1)
  have haq_eq : aq = a := by
    obtain ⟨w₀, hw₀, -⟩ := hv
    obtain ⟨wq₀, hwq₀, -⟩ := hvq
    exact prefix_root_eq (p := u) (r := w₀) (r' := wq₀) hw₀ hwq₀ (by rw [haql, hal])
      (by rw [hal]; nlinarith)
  rw [haq_eq] at hvq
  have hvv : vq = v := by
    obtain ⟨w₀, hw₀, hv₀⟩ := hv
    obtain ⟨wq₀, hwq₀, hvq₀⟩ := hvq
    have e' : wq₀ = w₀ := List.append_cancel_left (hwq₀.trans hw₀.symm)
    rw [hvq₀, hv₀, e']
  rw [hvv] at Tq
  have hlen := hv.length
  have hcost := hC.cost_remainder ha hv Tt
  obtain ⟨hcsD, hcsE, hcsL⟩ := hC.cost_sides ha hv Tt
  have hcostq := hC.cost_remainder ha hv Tq
  obtain ⟨hcsDq, hcsEq, hcsLq⟩ := hC.cost_sides ha hv Tq
  rw [hal, hCS] at hcost hcostq hcsD hcsE hcsDq hcsEq
  rw [hal, hCn] at hlen
  have hv'len : ((ctxR T).τ + 1) * a.length ≤ v'.length := by
    rw [hal, hCτ]
    nlinarith
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv (ctxR T).inv a).length = a.length := winv_length _ _
  have hc₀pos : 0 < (winv (ctxR T).inv a).length := by
    rw [hc₀l, hal]
    exact hbl
  have hvb : v <+: (List.replicate (ctxR T).n (winv (ctxR T).inv a)).flatten := ⟨_, hv.append_winv⟩
  have iD₂ : D₂ <:+: v := ⟨[], v' ++ E₁, by simp [Tt.hv]⟩
  have hD₂ : D₂.length < (ctxR T).S * (winv (ctxR T).inv a).length :=
    hC.runs Tt.side_D₂ hc₀ ⟨(ctxR T).n, iD₂.trans hvb.isInfix⟩ ⟨[], [], by simp⟩
  obtain ⟨δ, ρ, hkhs, hδ⟩ := pow_split (m₁ := (ctxR T).S) (m₂ := (ctxR T).τ + 1) hc₀pos
    (show D₂ ++ v' ++ (E₁ ++ winv (ctxR T).inv u) = (List.replicate (ctxR T).n (winv (ctxR T).inv a)).flatten by
      rw [← hv.append_winv, Tt.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hD₂) (by rw [hc₀l, hal, hCS, hCτ]; nlinarith)
  have iG₂ : G₂ <:+: v := ⟨[], vq' ++ K₁, by simp [Tq.hv]⟩
  have hG₂ : G₂.length < (ctxR T).S * (winv (ctxR T).inv a).length :=
    hC.runs Tq.side_D₂ hc₀ ⟨(ctxR T).n, iG₂.trans hvb.isInfix⟩ ⟨[], [], by simp⟩
  obtain ⟨δq, ρq, hvqs, hδq⟩ := pow_split (m₁ := (ctxR T).S) (m₂ := (ctxR T).τ + 1) hc₀pos
    (show G₂ ++ vq' ++ (K₁ ++ winv (ctxR T).inv u) = (List.replicate (ctxR T).n (winv (ctxR T).inv a)).flatten by
      rw [← hv.append_winv, Tq.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hG₂) (by rw [hc₀l, hal, hCS, hCτ]; nlinarith)
  rw [hCS] at hD₂
  rw [hc₀l, hal] at hD₂
  have nA : NF n (L ++ u ++ (List.replicate g x ++ y :: Z₁)) :=
    (mem_Can_ctxR1 T hcan1 odd hn3).mp hA
  have nA₂ : NF n (L ++ u ++ (List.replicate g x ++ y :: Z₂)) :=
    (mem_Can_ctxR1 T hcan1 odd hn3).mp hA₂
  have hun : u.length < n * a.length := by rw [hal]; nlinarith
  have hvl : 12 ≤ v.length := by nlinarith
  obtain ⟨L₀, V, S₀, c, c₁, d₁, d, eL, f, h, g', hL, hvf, hS, hP₀, hS₀, hLe, hSg, hf, hh, hf', hh',
    he', hg', hlenW, -, hres⟩ := turn_shape T hT hcan1 odd hn3 (by omega) (by omega) ha nA hmax hv hun hvl
  have hSx : ∀ i, i < g → (List.replicate g x ++ y :: Z₁)[i]? = some x := by
    intro i hi
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
    simp [hi]
  have hSd : ∀ i, i < g' → (List.replicate g x ++ y :: Z₁)[i]? = some d := by
    intro i hi
    rw [hS, List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
    simp [hi]
  have hg1 : 1 ≤ g' := hSg (by simp)
  have hdx : d = x := by
    have := (hSd 0 (by omega)).symm.trans (hSx 0 (by omega))
    simpa using this
  subst hdx
  have hgg : g' = g := by
    rcases Nat.lt_trichotomy g' g with hlt | heq | hgt
    · exfalso
      rcases hS₀ with h0 | ⟨-, hh0⟩
      · have := congrArg List.length hS
        simp [h0] at this
        omega
      · have hS0x : S₀[0]? = some d := by
          have e1 := hSx g' hlt
          rw [hS] at e1
          have e2 := get_right (List.replicate g' d) S₀ 0
          simp only [List.length_replicate, Nat.add_zero] at e2
          rw [← e2]
          exact e1
        apply hh0 d (by rw [List.head?_eq_getElem?]; exact hS0x)
        rfl
    · exact heq
    · exfalso
      have e1 := hSd g hgt
      have e2 := get_right (List.replicate g d) (y :: Z₁) 0
      simp only [List.length_replicate, Nat.add_zero] at e2
      rw [e2] at e1
      simp at e1
      exact hxy (by rw [e1])
  subst hgg
  have hS₀e : S₀ = y :: Z₁ := (List.append_cancel_left hS).symm
  have cond : ∀ Z : Wd m, (y :: Z = [] ∨ (1 ≤ g' ∧ ∀ z ∈ (y :: Z).head?, z.1 ≠ d.1)) := by
    intro Z
    right
    refine ⟨hg, fun z hz => ?_⟩
    simp at hz
    subst hz
    exact hxy
  have nL0 : NF n (L₀ ++ List.replicate eL c) := by
    rw [← hL]
    exact nA.infix (by rw [List.append_assoc]; exact List.infix_append_left)
  have nS₁ : NF n (List.replicate g' d ++ y :: Z₁) := nA.infix List.infix_append_right
  have nS₂ : NF n (List.replicate g' d ++ y :: Z₂) := nA₂.infix List.infix_append_right
  obtain ⟨E3, hE3⟩ : ∃ E3, E3 = can1 n (List.replicate h d₁ ++ List.replicate g' d) := ⟨_, rfl⟩
  obtain ⟨cL, hcl⟩ : ∃ cL, cL = can1 n (List.replicate eL c ++ List.replicate f c₁) := ⟨_, rfl⟩
  obtain ⟨Pref, hPref⟩ : ∃ Pref, Pref = L₀ ++ cL ++ V ++ E3 := ⟨_, rfl⟩
  have hres₁ : (ctxR T).can (L ++ v ++ (List.replicate g' d ++ y :: Z₁)) = Pref ++ y :: Z₁ := by
    have := hres L₀ (y :: Z₁) nL0 hP₀ nS₁ (cond Z₁)
    rw [← hL] at this
    rw [this, hPref, hE3, hcl]
  have hres₂ : (ctxR T).can (L ++ v ++ (List.replicate g' d ++ y :: Z₂)) = Pref ++ y :: Z₂ := by
    have := hres L₀ (y :: Z₂) nL0 hP₀ nS₂ (cond Z₂)
    rw [← hL] at this
    rw [this, hPref, hE3, hcl]
  have hword₁ : (ctxR T).can (L ++ v ++ (List.replicate g' d ++ y :: Z₁)) =
      (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
    rw [Tt.hres]; simp [List.append_assoc]
  have nres : NF n ((ctxR T).can (L ++ v ++ (List.replicate g' d ++ y :: Z₁))) :=
    (mem_Can_ctxR1 T hcan1 odd hn3).mp (hC.can_mem _)
  have nLD : NF n (L' ++ D₃) := nres.infix (by
    rw [hword₁, List.append_assoc]; exact List.infix_append_left)
  have hclLD : cl T (L' ++ D₃) = cl T (L ++ D₂) := by
    apply cls_to_cl T
    have ht := hC.tri_cls _ _ _ Tt.triD
    rw [hC.cls_append, hC.cls_append, ← ht, Tt.hL, hC.cls_append]
    simp only [mul_assoc]
  have hLDeq : can1 n (L ++ D₂) = L' ++ D₃ :=
    can1_eq_of T hT hcan1 odd hn3 nLD hclLD.symm
  have hLDlen : (L' ++ D₃).length ≤ L.length + D₂.length := by
    rw [← hLDeq]
    have := can1_length_le n (L ++ D₂)
    simp only [List.length_append] at this ⊢
    exact this
  have hvlen : v.length = f + V.length + h := by
    rw [hvf]; simp only [List.length_append, List.length_replicate]
  have hLlen : L.length = L₀.length + eL := by
    rw [hL]; simp only [List.length_append, List.length_replicate]
  have hb2 : 2 ≤ b.length := by
    rw [← hal]
    exact (root2_data T (by omega) ha).2
  have hres₁' : (P₁ ++ w₁) ++ S₁ = Pref ++ y :: Z₁ := by
    rw [← hres₁, hword₁, hLh, hRh, hweq]
    simp [List.append_assoc]
  have hP₁ : P₁.length ≤ (L' ++ D₃).length := by
    rw [hLh, List.length_append]; omega
  obtain ⟨cw, hcw, hcwf⟩ := hMw.1
  have hend : P₁.length + w₁.length ≤ Pref.length := by
    by_contra hcon
    push_neg at hcon
    have hv'v : v' <:+: v := ⟨D₂, E₁, Tt.hv.symm⟩
    have hfv' : FracPower (winv (ctxR T).inv a) v' := ⟨(ctxR T).n, hv'v.trans hvb.isInfix⟩
    have hcv' : FracPower cw v' := S47.frac_sub hcwf ⟨x₁, y₁, by rw [hweq]⟩
    have hlenc : cw.length = (winv (ctxR T).inv a).length :=
      hC.root_length_eq hc₀ hcw hfv' hcv' (by rw [hc₀l]; exact hv'len)
    obtain ⟨r, hr⟩ := hcwf.letters
    have hRESw : ∀ i, i < w₁.length → (Pref ++ y :: Z₁)[P₁.length + i]? = w₁[i]? := by
      intro i hi
      rw [← hres₁', List.append_assoc, get_right, List.getElem?_append_left hi]
    have hRES : Pref ++ y :: Z₁ = (L₀ ++ cL) ++ V ++ (E3 ++ y :: Z₁) := by
      rw [hPref]; simp [List.append_assoc]
    have hRV : ∀ t, t < V.length → (Pref ++ y :: Z₁)[(L₀ ++ cL).length + t]? = V[t]? := by
      intro t ht
      rw [hRES, List.append_assoc, get_right, List.getElem?_append_left ht]
    have hRE : ∀ j, j < E3.length →
        (Pref ++ y :: Z₁)[(L₀ ++ cL).length + V.length + j]? = E3[j]? := by
      intro j hj
      rw [hRES]
      have := get_right ((L₀ ++ cL) ++ V) (E3 ++ y :: Z₁) j
      simp only [List.length_append] at this
      rw [show (L₀ ++ cL).length = L₀.length + cL.length by simp, this,
        List.getElem?_append_left hj]
    have hline := hv.append_winv
    have hLl : (v ++ winv (ctxR T).inv u).length = n * a.length := by
      simp only [List.length_append, winv_length]; rw [hal]; omega
    have hLP : ∀ i, i < n * a.length →
        (v ++ winv (ctxR T).inv u)[i]? = pw (winv (ctxR T).inv a) i := by
      intro i hi
      rw [hline]
      apply flat_letter
      rw [← hline]; omega
    have hLV : ∀ t, t < V.length → (v ++ winv (ctxR T).inv u)[f + t]? = V[t]? := by
      intro t ht
      rw [hvf, List.append_assoc, List.append_assoc]
      have := get_right (List.replicate f c₁) (V ++ (List.replicate h d₁ ++ winv (ctxR T).inv u)) t
      simp only [List.length_replicate] at this
      rw [this, List.getElem?_append_left ht]
    have hLd : ∀ j, j < h → (v ++ winv (ctxR T).inv u)[f + V.length + j]? = some d₁ := by
      intro j hj
      rw [hvf]
      have := get_right (List.replicate f c₁ ++ V) (List.replicate h d₁ ++ winv (ctxR T).inv u) j
      simp only [List.length_append, List.length_replicate] at this
      rw [show List.replicate f c₁ ++ V ++ List.replicate h d₁ ++ winv (ctxR T).inv u =
        (List.replicate f c₁ ++ V) ++ (List.replicate h d₁ ++ winv (ctxR T).inv u) by
          simp [List.append_assoc], this, List.getElem?_append_left (by simp; omega),
        List.getElem?_replicate]
      simp [hj]
    have hu0 : 0 < u.length := by nlinarith
    have hune : u ≠ [] := List.ne_nil_of_length_pos hu0
    have hva : f + V.length + h < n * a.length := by rw [hal, ← hvlen]; omega
    have hPl : Pref.length = (L₀ ++ cL).length + V.length + E3.length := by
      rw [hPref]; simp only [List.length_append]
    have hLu : (v ++ winv (ctxR T).inv u)[f + V.length + h]? =
        some ((ctxR T).inv (u.getLast hune)) := by
      rw [show f + V.length + h = v.length + 0 by omega, get_right]
      conv_lhs => rw [← List.dropLast_append_getLast hune]
      simp [winv]
    have hp := hc₀pos
    rw [hc₀l] at hp
    have hVp : f + 13 * b.length ≤ V.length := by
      norm_num at h2
      omega
    obtain ⟨A, hAdef⟩ : ∃ A, A + a.length = V.length := ⟨V.length - a.length, by rw [hal]; omega⟩
    have hPA : P₁.length + 1 ≤ (L₀ ++ cL).length + A := by
      have hcl' : eL ≤ cL.length + f := by rw [hcl]; exact hlenW
      simp only [List.length_append]
      rw [hal] at hAdef
      omega
    obtain ⟨K, hK⟩ : ∃ K, P₁.length + K = (L₀ ++ cL).length + A := ⟨(L₀ ++ cL).length + A - P₁.length, by omega⟩
    let F : ℕ → Option (Fin m × Bool) := fun t => pw cw (r + K + t)
    let G : ℕ → Option (Fin m × Bool) := fun t => pw (winv (ctxR T).inv a) (f + A + t)
    have hF : ∀ i, F (i + a.length) = F i := by
      intro i
      show pw cw (r + K + (i + a.length)) = pw cw (r + K + i)
      rw [← hc₀l, ← hlenc, ← Nat.add_assoc, pw_add_length]
    have hG : ∀ i, G (i + a.length) = G i := by
      intro i
      show pw (winv (ctxR T).inv a) (f + A + (i + a.length)) = pw (winv (ctxR T).inv a) (f + A + i)
      rw [← hc₀l, ← Nat.add_assoc, pw_add_length]
    have hFR : ∀ t, (L₀ ++ cL).length + A + t < P₁.length + w₁.length →
        F t = (Pref ++ y :: Z₁)[(L₀ ++ cL).length + A + t]? := by
      intro t ht
      have e := hRESw (K + t) (by omega)
      rw [show P₁.length + (K + t) = (L₀ ++ cL).length + A + t by omega] at e
      rw [e, hr _ (by omega)]
      show pw cw (r + K + t) = pw cw (r + (K + t))
      rw [Nat.add_assoc]
    have hGL : ∀ t, f + A + t < n * a.length →
        G t = (v ++ winv (ctxR T).inv u)[f + A + t]? := by
      intro t ht
      exact (hLP _ ht).symm
    have agree : ∀ t, t < a.length → F t = G t := by
      intro t ht
      rw [hFR t (by omega), hGL t (by omega),
        show (L₀ ++ cL).length + A + t = (L₀ ++ cL).length + (A + t) by omega,
        show f + A + t = f + (A + t) by omega, hRV _ (by omega),
        hLV _ (by omega)]
    have all := per_agree hF hG hp agree
    have hh2 : 2 * h < n := by omega
    have hg2 : 2 * g' < n := nS₁.2 d g' ⟨[], y :: Z₁, by simp⟩
    have red : 0 < h → 0 < g' → d₁ ≠ li d := by
      intro _ _
      apply compl_last T ha hmax hv hun
      · rw [hvf]
        obtain ⟨h0, rfl⟩ : ∃ h0, h = h0 + 1 := ⟨h - 1, by omega⟩
        rw [List.replicate_succ', ← List.append_assoc, List.getLast?_append]
        simp
      · obtain ⟨g0, rfl⟩ : ∃ g0, g' = g0 + 1 := ⟨g' - 1, by omega⟩
        simp [List.replicate_succ]
    have hsj := signedJoin_eqT T hT hcan1 odd hn hh2 hg2 red
    rw [← hE3] at hsj
    unfold signedJoin at hsj
    by_cases hdd : d₁ = d
    · rw [if_pos hdd] at hsj
      by_cases hsmall : 2 * (h + g') < n
      ·
        rw [if_pos hsmall] at hsj
        have e1 := all (a.length + h)
        rw [hFR _ (by rw [hPl, hsj] at hcon; simp only [List.length_replicate] at hcon; omega),
          hGL _ (by omega),
          show (L₀ ++ cL).length + A + (a.length + h) = (L₀ ++ cL).length + V.length + h by omega,
          show f + A + (a.length + h) = f + V.length + h by omega,
          hRE _ (by rw [hsj]; simp; omega), hLu, hsj, List.getElem?_replicate] at e1
        simp only [show h < h + g' by omega, if_true, Option.some.injEq] at e1
        have hred : FreeGroup.IsReduced (L ++ u ++ (d₁ :: (List.replicate (g' - 1) d ++ y :: Z₁))) := by
          have := nA.1
          obtain ⟨g0, rfl⟩ : ∃ g0, g' = g0 + 1 := ⟨g' - 1, by omega⟩
          simpa [List.replicate_succ, hdd] using this
        exact reduced_junction hred hune (by rw [e1, ctxR_inv])
      ·
        rw [if_neg hsmall] at hsj
        have e1 := all a.length
        rw [hFR _ (by rw [hPl, hsj] at hcon; simp only [List.length_replicate] at hcon; omega),
          hGL _ (by omega),
          show (L₀ ++ cL).length + A + a.length = (L₀ ++ cL).length + V.length + 0 by omega,
          show f + A + a.length = f + V.length + 0 by omega,
          hRE _ (by rw [hsj]; simp; omega), hLd 0 (by omega), hsj, List.getElem?_replicate] at e1
        simp only [show 0 < n - (h + g') by omega, if_true, Option.some.injEq] at e1
        rw [hdd] at e1
        exact li_ne d e1
    ·
      rw [if_neg hdd] at hsj
      have e1 := all (a.length + h)
      rw [hFR _ (by rw [hPl, hsj] at hcon; simp only [List.length_replicate, List.length_append] at hcon ⊢; omega),
        hGL _ (by omega),
        show (L₀ ++ cL).length + A + (a.length + h) = (L₀ ++ cL).length + V.length + h by omega,
        show f + A + (a.length + h) = f + V.length + h by omega,
        hRE _ (by rw [hsj]; simp; omega), hLu, hsj] at e1
      have e2 := get_right (List.replicate h d₁) (List.replicate g' d) 0
      simp only [List.length_replicate, Nat.add_zero] at e2
      rw [e2, List.getElem?_replicate] at e1
      simp only [show 0 < g' by omega, if_true, Option.some.injEq] at e1
      have hred : FreeGroup.IsReduced (L ++ u ++ (d :: (List.replicate (g' - 1) d ++ y :: Z₁))) := by
        have := nA.1
        obtain ⟨g0, rfl⟩ : ∃ g0, g' = g0 + 1 := ⟨g' - 1, by omega⟩
        simpa [List.replicate_succ] using this
      exact reduced_junction hred hune (by rw [e1, ctxR_inv])
  obtain ⟨Bf, hBf, hS₁⟩ : ∃ Bf, Bf ≠ [] ∧ S₁ = Bf ++ Z₁ := by
    rcases List.append_eq_append_iff.mp (show (P₁ ++ w₁) ++ S₁ = (Pref ++ [y]) ++ Z₁ by
        rw [hres₁']; simp) with ⟨as, hQ, hS⟩ | ⟨cs, hQ, hS⟩
    · refine ⟨as, ?_, hS⟩
      rintro rfl
      have := congrArg List.length hQ
      simp only [List.length_append, List.length_nil, List.length_singleton] at this
      omega
    · exfalso
      have := congrArg List.length hQ
      simp only [List.length_append, List.length_singleton] at this
      omega
  have hPB : (P₁ ++ w₁) ++ Bf = Pref ++ [y] := by
    rw [hS₁] at hres₁'
    have : ((P₁ ++ w₁) ++ Bf) ++ Z₁ = (Pref ++ [y]) ++ Z₁ := by
      simpa [List.append_assoc] using hres₁'
    exact List.append_cancel_right this
  rw [hweq, hS₁] at hMw
  have hMA : (ctxR T).MaxOcc P₁ (x₁ ++ v' ++ y₁) (Bf ++ Z₂) := hMw.change_right hBf
  have hcomm : P₁ ++ (x₁ ++ v' ++ y₁) ++ (Bf ++ Z₂) =
      (ctxR T).can (L ++ v ++ (List.replicate g' d ++ y :: Z₂)) := by
    rw [hres₂, show Pref ++ y :: Z₂ = (Pref ++ [y]) ++ Z₂ by simp, ← hPB, hweq]
    simp [List.append_assoc]
  have hMB : (ctxR T).MaxOcc P₂ (xq ++ vq' ++ yq) S₂ := by
    rw [← hwqeq]
    exact hMq
  have hid := hC.hat_ident hc₀ Tt Tq hLh hkhs hδ hMA hLq hRq hvqs hδq hMB hcomm
  rw [hwqeq, hweq, hid]

end Hat

end BurnsideOdd.Sp12R
