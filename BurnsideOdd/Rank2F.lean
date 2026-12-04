import BurnsideOdd.Rank2E

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Rank2

open Low RankR Ind RankCtx S71 S71b S71c

variable {m n τ : ℕ}

section Hat

variable (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = can1 n X)

include hT hcan1 in
set_option maxHeartbeats 2000000 in
theorem hat_local_right_letter (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n)
    {Z₁ Z₂ N₁ u L b : Wd m} {x : Fin m × Bool} {e : ℕ}
    (he : τ ≤ e) (hN₁ : N₁ ≠ []) (hN₁l : ∀ z ∈ N₁.getLast?, z.1 ≠ x.1)
    (hA : L ++ u ++ (N₁ ++ List.replicate e x ++ Z₁) ∈ (ctxR T).Can)
    (hA₂ : L ++ u ++ (N₁ ++ List.replicate e x ++ Z₂) ∈ (ctxR T).Can)
    (hmax : (ctxR T).MaxOcc L u (N₁ ++ List.replicate e x ++ Z₁))
    (hb : b ∈ (ctxR T).Root) (hfb : FracPower b u) (h1 : ((ctxR T).τ + 1) * b.length ≤ u.length)
    (h2 : u.length + (2 * (ctxR T).S + (ctxR T).τ + 1) * b.length ≤ (ctxR T).n * b.length)
    {P₁ w₁ S₁ P₂ w₂ S₂ : Wd m}
    (H₁ : (ctxR T).HatOcc L u (N₁ ++ List.replicate e x ++ Z₁) P₁ w₁ S₁)
    (H₂ : (ctxR T).HatOcc L u (N₁ ++ List.replicate e x ++ Z₂) P₂ w₂ S₂) :
    w₂ = w₁ := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hn3 : 3 ≤ n := by omega
  have hCτ : (ctxR T).τ = τ := ctxR_τ T
  have hCS : (ctxR T).S = τ := ctxR_S T
  have hCn : (ctxR T).n = n := ctxR_n T
  rw [hCτ, hCS, hCn] at h2
  rw [hCτ] at h1
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, y₁, ha, hv, Tt, hLh, hRh, hweq, hMw⟩ :=
    H₁
  obtain ⟨aq, vq, Lq, G₁, G₂, G₃, vq', K₁, K₂, K₃, Rq', xq, yq, haq, hvq, Tq, hLq, hRq, hwqeq,
    hMq⟩ := H₂
  have hbl := (hC.root_primitive b hb).length_pos
  have hτ1 := hC.tau_pos hb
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
  have nA : NF n (L ++ u ++ (N₁ ++ List.replicate e x ++ Z₁)) :=
    (mem_Can_ctxR1 T hcan1 hodd hn3).mp hA
  have nA₂ : NF n (L ++ u ++ (N₁ ++ List.replicate e x ++ Z₂)) :=
    (mem_Can_ctxR1 T hcan1 hodd hn3).mp hA₂
  have hun : u.length < n * a.length := by rw [hal]; nlinarith
  have hvl : τ ≤ v.length := by nlinarith
  obtain ⟨L₀, V, S₀, c, c₁, d₁, d, eL, f, h, g, hL, hvf, hS, hP₀, hS₀, hLe, hSg, hf, hh, hf', hh',
    he', hg', hlenW, -, hres⟩ := turn_shape T hT hcan1 hodd hn3 (by omega) (by omega) ha nA hmax hv hun hvl
  have hg1 : 1 ≤ g := hSg (by simp [hN₁])
  obtain ⟨N₁', hN₁'⟩ : ∃ N₁', N₁ = List.replicate g d ++ N₁' := by
    have hS' : N₁ ++ (List.replicate e x ++ Z₁) = List.replicate g d ++ S₀ := by
      rw [← List.append_assoc]; exact hS
    rcases List.append_eq_append_iff.mp hS' with ⟨as, hrep, hS₀'⟩ | ⟨cs, hN, -⟩
    · by_cases has : as = []
      · exact ⟨[], by rw [hrep, has]; simp⟩
      · exfalso
        have hx : x = d := by
          have h0 : x ∈ as := by
            obtain ⟨b₀, bs', rfl⟩ : ∃ b₀ bs', as = b₀ :: bs' := by
              cases as with
              | nil => exact absurd rfl has
              | cons b₀ bs' => exact ⟨b₀, bs', rfl⟩
            have hx0 : (List.replicate e x ++ Z₁).head? = some x := by
              obtain ⟨e₀, rfl⟩ : ∃ e₀, e = e₀ + 1 := ⟨e - 1, by omega⟩
              simp [List.replicate_succ]
            rw [hS₀'] at hx0
            simp at hx0
            rw [hx0]; simp
          have : x ∈ List.replicate g d := by rw [hrep]; exact List.mem_append_right _ h0
          exact eq_of_mem_rep this
        obtain ⟨z, hz⟩ : ∃ z, N₁.getLast? = some z := by
          cases hh0 : N₁.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.mp hh0) hN₁
          | some z => exact ⟨z, rfl⟩
        have hzd : z = d := by
          have : z ∈ List.replicate g d := by
            rw [hrep]
            exact List.mem_append_left _ (List.mem_of_getLast? hz)
          exact eq_of_mem_rep this
        exact hN₁l z hz (by rw [hzd, hx])
    · exact ⟨cs, hN⟩
  have hS₀e : S₀ = N₁' ++ List.replicate e x ++ Z₁ := by
    have : List.replicate g d ++ S₀ = List.replicate g d ++ (N₁' ++ List.replicate e x ++ Z₁) := by
      rw [← hS, hN₁']; simp [List.append_assoc]
    exact List.append_cancel_left this
  have hcond : ∀ Z : Wd m, (N₁' ++ List.replicate e x ++ Z = [] ∨
      (1 ≤ g ∧ ∀ z ∈ (N₁' ++ List.replicate e x ++ Z).head?, z.1 ≠ d.1)) := by
    intro Z
    right
    refine ⟨hg1, fun z hz => ?_⟩
    rcases hS₀ with h0 | ⟨-, hh0⟩
    · rw [hS₀e] at h0
      obtain ⟨e₀, rfl⟩ : ∃ e₀, e = e₀ + 1 := ⟨e - 1, by omega⟩
      simp [List.replicate_succ] at h0
    · apply hh0 z
      rw [hS₀e]
      cases N₁' with
      | nil =>
        obtain ⟨e₀, rfl⟩ : ∃ e₀, e = e₀ + 1 := ⟨e - 1, by omega⟩
        simpa [List.replicate_succ] using hz
      | cons y N' => simpa using hz
  have nL0 : NF n (L₀ ++ List.replicate eL c) := by
    rw [← hL]
    exact nA.infix (by rw [List.append_assoc]; exact List.infix_append_left)
  obtain ⟨Pref, hPref⟩ : ∃ Pref, Pref = L₀ ++ can1 n (List.replicate eL c ++ List.replicate f c₁) ++ V ++
      can1 n (List.replicate h d₁ ++ List.replicate g d) ++ N₁' := ⟨_, rfl⟩
  have hres₁ : (ctxR T).can (L ++ v ++ (N₁ ++ List.replicate e x ++ Z₁)) =
      (Pref ++ List.replicate e x) ++ Z₁ := by
    have := hres L₀ (N₁' ++ List.replicate e x ++ Z₁) nL0 hP₀
      (by rw [← hS₀e, ← hS]; exact nA.infix List.infix_append_right) (hcond Z₁)
    rw [← hL] at this
    rw [hN₁']
    rw [show List.replicate g d ++ N₁' ++ List.replicate e x ++ Z₁ =
      List.replicate g d ++ (N₁' ++ List.replicate e x ++ Z₁) by simp [List.append_assoc]]
    rw [this, hPref]
    simp [List.append_assoc]
  have hres₂ : (ctxR T).can (L ++ v ++ (N₁ ++ List.replicate e x ++ Z₂)) =
      (Pref ++ List.replicate e x) ++ Z₂ := by
    have nS₂ : NF n (List.replicate g d ++ (N₁' ++ List.replicate e x ++ Z₂)) := by
      have := nA₂.infix (List.infix_append_right (l₁ := L ++ u))
      rw [hN₁'] at this
      simpa [List.append_assoc] using this
    have := hres L₀ (N₁' ++ List.replicate e x ++ Z₂) nL0 hP₀ nS₂ (hcond Z₂)
    rw [← hL] at this
    rw [hN₁']
    rw [show List.replicate g d ++ N₁' ++ List.replicate e x ++ Z₂ =
      List.replicate g d ++ (N₁' ++ List.replicate e x ++ Z₂) by simp [List.append_assoc]]
    rw [this, hPref]
    simp [List.append_assoc]
  have hword₁ : (ctxR T).can (L ++ v ++ (N₁ ++ List.replicate e x ++ Z₁)) =
      (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
    rw [Tt.hres]; simp [List.append_assoc]
  have nres : NF n ((ctxR T).can (L ++ v ++ (N₁ ++ List.replicate e x ++ Z₁))) :=
    (mem_Can_ctxR1 T hcan1 hodd hn3).mp (hC.can_mem _)
  have nLD : NF n (L' ++ D₃) := nres.infix (by
    rw [hword₁, List.append_assoc]; exact List.infix_append_left)
  have hclLD : cl T (L' ++ D₃) = cl T (L ++ D₂) := by
    apply cls_to_cl T
    have ht := hC.tri_cls _ _ _ Tt.triD
    rw [hC.cls_append, hC.cls_append, ← ht, Tt.hL, hC.cls_append]
    simp only [mul_assoc]
  have hLDeq : can1 n (L ++ D₂) = L' ++ D₃ :=
    can1_eq_of T hT hcan1 hodd hn3 nLD hclLD.symm
  have hLDlen : (L' ++ D₃).length ≤ L.length + D₂.length := by
    rw [← hLDeq]
    have := can1_length_le n (L ++ D₂)
    simp only [List.length_append] at this ⊢
    exact this
  have hvlen : v.length = f + V.length + h := by
    rw [hvf]; simp only [List.length_append, List.length_replicate]
  have hLlen : L.length = L₀.length + eL := by
    rw [hL]; simp only [List.length_append, List.length_replicate]
  have hPrefl : L₀.length + (can1 n (List.replicate eL c ++ List.replicate f c₁)).length +
      V.length ≤ Pref.length := by
    rw [hPref]; simp only [List.length_append]; omega
  have hb2 : 2 ≤ b.length := by
    rw [← hal]
    exact (root2_data T (by omega) ha).2
  have hstart : (L' ++ D₃).length < Pref.length := by
    have k1 : (2 * τ + τ + 1) * b.length = 3 * (τ * b.length) + b.length := by ring
    have k2 : 2 * τ ≤ τ * b.length := by nlinarith
    have hlen' := hlen
    omega
  have hres₁' : (P₁ ++ w₁) ++ S₁ = (Pref ++ List.replicate e x) ++ Z₁ := by
    rw [← hres₁, hword₁, hLh, hRh, hweq]
    simp [List.append_assoc]
  have hP₁ : P₁.length ≤ (L' ++ D₃).length := by
    rw [hLh, List.length_append]; omega
  obtain ⟨cw, hcw, hcwf⟩ := hMw.1
  have hend : P₁.length + w₁.length < Pref.length + τ := by
    by_contra hcon
    apply root_no_letter T (by omega) hcw hcwf x
    have eW : (Pref ++ List.replicate e x) ++ Z₁ =
        Pref ++ List.replicate τ x ++ (List.replicate (e - τ) x ++ Z₁) := by
      rw [show List.replicate e x = List.replicate τ x ++ List.replicate (e - τ) x by
        rw [← List.replicate_add, Nat.add_sub_cancel' he]]
      simp only [List.append_assoc]
    have i1 := win_of_eq eW
    rw [List.length_replicate] at i1
    have i2 := win_of_eq hres₁'.symm
    rw [← i1, ← i2]
    have hl := congrArg List.length hres₁'
    simp only [List.length_append, List.length_replicate] at hl
    exact win_sub _ (by omega) (by omega) (by simp only [List.length_append, List.length_replicate]; omega)
  obtain ⟨Bf, hBf, hS₁⟩ : ∃ Bf, Bf ≠ [] ∧ S₁ = Bf ++ Z₁ := by
    rcases List.append_eq_append_iff.mp hres₁' with ⟨as, hQ, hS⟩ | ⟨cs, hQ, hS⟩
    · refine ⟨as, ?_, hS⟩
      rintro rfl
      have := congrArg List.length hQ
      simp only [List.length_append, List.length_replicate, List.length_nil] at this
      omega
    · exfalso
      have := congrArg List.length hQ
      simp only [List.length_append, List.length_replicate] at this
      omega
  have hPB : (P₁ ++ w₁) ++ Bf = Pref ++ List.replicate e x := by
    rw [hS₁] at hres₁'
    have : ((P₁ ++ w₁) ++ Bf) ++ Z₁ = (Pref ++ List.replicate e x) ++ Z₁ := by
      simpa [List.append_assoc] using hres₁'
    exact List.append_cancel_right this
  rw [hweq, hS₁] at hMw
  have hMA : (ctxR T).MaxOcc P₁ (x₁ ++ v' ++ y₁) (Bf ++ Z₂) := hMw.change_right hBf
  have hcomm : P₁ ++ (x₁ ++ v' ++ y₁) ++ (Bf ++ Z₂) =
      (ctxR T).can (L ++ v ++ (N₁ ++ List.replicate e x ++ Z₂)) := by
    rw [hres₂, ← hPB, hweq]
    simp [List.append_assoc]
  have hMB : (ctxR T).MaxOcc P₂ (xq ++ vq' ++ yq) S₂ := by
    rw [← hwqeq]
    exact hMq
  have hid := hC.hat_ident hc₀ Tt Tq hLh hkhs hδ hMA hLq hRq hvqs hδq hMB hcomm
  rw [hwqeq, hweq, hid]

end Hat

end Rank2

end BurnsideOdd
