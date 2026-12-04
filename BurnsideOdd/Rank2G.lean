import BurnsideOdd.Rank2F

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Rank2

open Low RankR Ind RankCtx S71 S71b S71c

variable {m n τ : ℕ}

section HatL

variable (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = can1 n X)

include hT hcan1 in
set_option maxHeartbeats 2000000 in
theorem hat_local_left_letter (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n)
    {Z₁ Z₂ N₂ u R b : Wd m} {x : Fin m × Bool} {e : ℕ}
    (he : τ ≤ e) (hN₂ : N₂ ≠ []) (hN₂h : ∀ z ∈ N₂.head?, z.1 ≠ x.1)
    (hA : (Z₁ ++ List.replicate e x ++ N₂) ++ u ++ R ∈ (ctxR T).Can)
    (hA₂ : (Z₂ ++ List.replicate e x ++ N₂) ++ u ++ R ∈ (ctxR T).Can)
    (hmax : (ctxR T).MaxOcc (Z₁ ++ List.replicate e x ++ N₂) u R)
    (hb : b ∈ (ctxR T).Root) (hfb : FracPower b u) (h1 : ((ctxR T).τ + 1) * b.length ≤ u.length)
    (h2 : u.length + (2 * (ctxR T).S + (ctxR T).τ + 1) * b.length ≤ (ctxR T).n * b.length)
    {P₁ w₁ S₁ P₂ w₂ S₂ : Wd m}
    (H₁ : (ctxR T).HatOcc (Z₁ ++ List.replicate e x ++ N₂) u R P₁ w₁ S₁)
    (H₂ : (ctxR T).HatOcc (Z₂ ++ List.replicate e x ++ N₂) u R P₂ w₂ S₂) :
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
  have hal : a.length = b.length := hC.root_length_eq hb ha hfb (IsCompl.fracPower hv)
    (by rw [hCτ]; exact h1)
  have haql : aq.length = b.length := hC.root_length_eq hb haq hfb (IsCompl.fracPower hvq)
    (by rw [hCτ]; exact h1)
  have halpos : 0 < a.length := by rw [hal]; exact hbl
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
  obtain ⟨hcsDq, hcsEq, hcsLq⟩ := hC.cost_sides ha hv Tq
  rw [hal, hCS] at hcost hcsD hcsE hcsDq hcsEq
  rw [hal, hCn] at hlen
  obtain ⟨w₀, hw₀, hrp⟩ := hv.rotate_pow halpos
  obtain ⟨c, hcdef⟩ : ∃ c, c = winv (ctxR T).inv (a.rotate u.length) := ⟨_, rfl⟩
  rw [← hcdef] at hrp
  have hc : c ∈ (ctxR T).Root := by
    rw [hcdef]
    exact hC.root_inv _ (hC.root_rotate a ha _)
  have hcl : c.length = b.length := by
    rw [hcdef, winv_length, List.length_rotate, hal]
  have hcpos : 0 < c.length := by rw [hcl]; exact hbl
  have iE₁ : E₁ <:+: (List.replicate (ctxR T).n c).flatten := by
    rw [← hrp]
    exact ⟨winv (ctxR T).inv u ++ D₂ ++ v', [], by simp [Tt.hv, List.append_assoc]⟩
  have hE₁ : E₁.length < (ctxR T).S * c.length :=
    hC.runs Tt.side_E₁ hc ⟨(ctxR T).n, iE₁⟩ ⟨[], [], by simp⟩
  obtain ⟨ρ, δ, hkhs, hδ⟩ := pow_split_right (m₁ := (ctxR T).S) (m₂ := (ctxR T).τ + 1) hcpos
    (show (winv (ctxR T).inv u ++ D₂) ++ v' ++ E₁ = (List.replicate (ctxR T).n c).flatten by
      rw [← hrp, Tt.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hE₁) (by
      rw [hcl, hCS, hCτ]
      have k1 : (τ + (τ + 1)) * b.length + τ * b.length = (2 * τ + τ + 1) * b.length := by ring
      omega)
  have iK₁ : K₁ <:+: (List.replicate (ctxR T).n c).flatten := by
    rw [← hrp]
    exact ⟨winv (ctxR T).inv u ++ G₂ ++ vq', [], by simp [Tq.hv, List.append_assoc]⟩
  have hK₁ : K₁.length < (ctxR T).S * c.length :=
    hC.runs Tq.side_E₁ hc ⟨(ctxR T).n, iK₁⟩ ⟨[], [], by simp⟩
  obtain ⟨ρq, δq, hvqs, hδq⟩ := pow_split_right (m₁ := (ctxR T).S) (m₂ := (ctxR T).τ + 1) hcpos
    (show (winv (ctxR T).inv u ++ G₂) ++ vq' ++ K₁ = (List.replicate (ctxR T).n c).flatten by
      rw [← hrp, Tq.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hK₁) (by
      rw [hcl, hCS, hCτ]
      have k1 : (τ + (τ + 1)) * b.length + τ * b.length = (2 * τ + τ + 1) * b.length := by ring
      omega)
  rw [hCS, hcl] at hE₁
  have nA : NF n ((Z₁ ++ List.replicate e x ++ N₂) ++ u ++ R) :=
    (mem_Can_ctxR1 T hcan1 hodd hn3).mp hA
  have nA₂ : NF n ((Z₂ ++ List.replicate e x ++ N₂) ++ u ++ R) :=
    (mem_Can_ctxR1 T hcan1 hodd hn3).mp hA₂
  have hun : u.length < n * a.length := by rw [hal]; nlinarith
  have hvl : τ ≤ v.length := by nlinarith
  obtain ⟨L₀, V, S₀, c', c₁, d₁, d, eL, f, h, g, hL, hvf, hS, hP₀, hS₀, hLe, hSg, hf, hh, hf', hh',
    he', hg', -, hlenW2, hres⟩ := turn_shape T hT hcan1 hodd hn3 (by omega) (by omega) ha nA hmax
      hv hun hvl
  have heL1 : 1 ≤ eL := hLe (by
    intro h0
    rw [List.append_eq_nil_iff] at h0
    exact hN₂ h0.2)
  obtain ⟨N₂', hN₂'⟩ : ∃ N₂', N₂ = N₂' ++ List.replicate eL c' := by
    have hL' : (Z₁ ++ List.replicate e x) ++ N₂ = L₀ ++ List.replicate eL c' := hL
    rcases List.append_eq_append_iff.mp hL' with ⟨as, -, hN⟩ | ⟨cs, hZ, hrep⟩
    · exact ⟨as, hN⟩
    · by_cases hcs : cs = []
      · exact ⟨[], by rw [hrep, hcs]; simp⟩
      · exfalso
        have hx : x = c' := by
          have h0 : x ∈ cs := by
            have hcs' : cs = cs.dropLast ++ [cs.getLast hcs] := (List.dropLast_append_getLast hcs).symm
            have hx0 : (Z₁ ++ List.replicate e x).getLast? = some x := by
              obtain ⟨e₀, rfl⟩ : ∃ e₀, e = e₀ + 1 := ⟨e - 1, by omega⟩
              rw [List.replicate_succ', ← List.append_assoc, List.getLast?_append]
              simp
            rw [hZ, hcs', ← List.append_assoc, List.getLast?_append] at hx0
            simp at hx0
            rw [hcs', hx0]; simp
          have : x ∈ List.replicate eL c' := by rw [hrep]; exact List.mem_append_left _ h0
          exact eq_of_mem_rep this
        obtain ⟨z, N₂t, rfl⟩ : ∃ z N₂t, N₂ = z :: N₂t := by
          cases N₂ with
          | nil => exact absurd rfl hN₂
          | cons z N₂t => exact ⟨z, N₂t, rfl⟩
        have hzc : z = c' := by
          have : z ∈ List.replicate eL c' := by rw [hrep]; simp
          exact eq_of_mem_rep this
        exact hN₂h z (by simp) (by rw [hzc, hx])
  have hL₀e : L₀ = Z₁ ++ List.replicate e x ++ N₂' := by
    have : L₀ ++ List.replicate eL c' = (Z₁ ++ List.replicate e x ++ N₂') ++ List.replicate eL c' := by
      rw [← hL, hN₂']; simp [List.append_assoc]
    exact List.append_cancel_right this
  have hcond : ∀ Z : Wd m, (Z ++ List.replicate e x ++ N₂' = [] ∨
      (1 ≤ eL ∧ ∀ z ∈ (Z ++ List.replicate e x ++ N₂').getLast?, z.1 ≠ c'.1)) := by
    intro Z
    right
    refine ⟨heL1, fun z hz => ?_⟩
    rcases hP₀ with h0 | ⟨-, hh0⟩
    · rw [hL₀e] at h0
      obtain ⟨e₀, rfl⟩ : ∃ e₀, e = e₀ + 1 := ⟨e - 1, by omega⟩
      simp [List.replicate_succ] at h0
    · apply hh0 z
      rw [hL₀e]
      by_cases hN : N₂' = []
      · subst hN
        obtain ⟨e₀, rfl⟩ : ∃ e₀, e = e₀ + 1 := ⟨e - 1, by omega⟩
        simp only [List.append_nil] at hz ⊢
        rw [List.replicate_succ', ← List.append_assoc, List.getLast?_append] at hz ⊢
        simpa using hz
      · rw [List.getLast?_append_of_ne_nil _ hN] at hz ⊢
        exact hz
  obtain ⟨Suf, hSuf⟩ : ∃ Suf, Suf = N₂' ++ can1 n (List.replicate eL c' ++ List.replicate f c₁) ++ V ++
      can1 n (List.replicate h d₁ ++ List.replicate g d) ++ S₀ := ⟨_, rfl⟩
  have nS0 : NF n (List.replicate g d ++ S₀) := by
    rw [← hS]; exact nA.infix List.infix_append_right
  have hres₁ : (ctxR T).can ((Z₁ ++ List.replicate e x ++ N₂) ++ v ++ R) =
      Z₁ ++ (List.replicate e x ++ Suf) := by
    have nL1 : NF n ((Z₁ ++ List.replicate e x ++ N₂') ++ List.replicate eL c') := by
      have ee : (Z₁ ++ List.replicate e x ++ N₂') ++ List.replicate eL c' =
          Z₁ ++ List.replicate e x ++ N₂ := by rw [hN₂']; simp [List.append_assoc]
      rw [ee]
      exact nA.infix ⟨[], u ++ R, by simp [List.append_assoc]⟩
    have := hres (Z₁ ++ List.replicate e x ++ N₂') S₀ nL1 (hcond Z₁) nS0 hS₀
    rw [← hS] at this
    rw [hN₂', show Z₁ ++ List.replicate e x ++ (N₂' ++ List.replicate eL c') =
      Z₁ ++ List.replicate e x ++ N₂' ++ List.replicate eL c' by simp [List.append_assoc]]
    rw [this, hSuf]
    simp [List.append_assoc]
  have hres₂ : (ctxR T).can ((Z₂ ++ List.replicate e x ++ N₂) ++ v ++ R) =
      Z₂ ++ (List.replicate e x ++ Suf) := by
    have nL2 : NF n ((Z₂ ++ List.replicate e x ++ N₂') ++ List.replicate eL c') := by
      have ee : (Z₂ ++ List.replicate e x ++ N₂') ++ List.replicate eL c' =
          Z₂ ++ List.replicate e x ++ N₂ := by rw [hN₂']; simp [List.append_assoc]
      rw [ee]
      exact nA₂.infix ⟨[], u ++ R, by simp [List.append_assoc]⟩
    have := hres (Z₂ ++ List.replicate e x ++ N₂') S₀ nL2 (hcond Z₂) nS0 hS₀
    rw [← hS] at this
    rw [hN₂', show Z₂ ++ List.replicate e x ++ (N₂' ++ List.replicate eL c') =
      Z₂ ++ List.replicate e x ++ N₂' ++ List.replicate eL c' by simp [List.append_assoc]]
    rw [this, hSuf]
    simp [List.append_assoc]
  have hword₁ : (ctxR T).can ((Z₁ ++ List.replicate e x ++ N₂) ++ v ++ R) =
      (L' ++ D₃ ++ v') ++ (E₃ ++ R') := by
    rw [Tt.hres]; simp [List.append_assoc]
  have nres : NF n ((ctxR T).can ((Z₁ ++ List.replicate e x ++ N₂) ++ v ++ R)) :=
    (mem_Can_ctxR1 T hcan1 hodd hn3).mp (hC.can_mem _)
  have nER : NF n (E₃ ++ R') := nres.infix (by rw [hword₁]; exact List.infix_append_right)
  have hclER : cl T (E₃ ++ R') = cl T (E₁ ++ R) := by
    apply cls_to_cl T
    have ht := hC.tri_cls _ _ _ Tt.triE
    rw [hC.cls_append, hC.cls_append, ← ht, Tt.hR, hC.cls_append]
    simp only [mul_assoc]
  have hEReq : can1 n (E₁ ++ R) = E₃ ++ R' :=
    can1_eq_of T hT hcan1 hodd hn3 nER hclER.symm
  have hERlen : (E₃ ++ R').length ≤ E₁.length + R.length := by
    rw [← hEReq]
    have := can1_length_le n (E₁ ++ R)
    simp only [List.length_append] at this ⊢
    exact this
  have hvlen : v.length = f + V.length + h := by
    rw [hvf]; simp only [List.length_append, List.length_replicate]
  have hRlen : R.length = g + S₀.length := by
    rw [hS]; simp only [List.length_append, List.length_replicate]
  have hSufl : V.length + (can1 n (List.replicate h d₁ ++ List.replicate g d)).length +
      S₀.length ≤ Suf.length := by
    rw [hSuf]; simp only [List.length_append]; omega
  have hb2 : 2 ≤ b.length := by
    rw [← hal]
    exact (root2_data T (by omega) ha).2
  have hendS : (E₃ ++ R').length < Suf.length := by
    have k1 : (2 * τ + τ + 1) * b.length = 3 * (τ * b.length) + b.length := by ring
    have k2 : 2 * τ ≤ τ * b.length := by nlinarith
    have hlen' := hlen
    omega
  have hres₁' : P₁ ++ w₁ ++ S₁ = Z₁ ++ (List.replicate e x ++ Suf) := by
    rw [← hres₁, hword₁, hRh, hweq, show L' ++ D₃ = P₁ ++ x₁ from hLh]
    simp [List.append_assoc]
  have hS₁ : S₁.length ≤ (E₃ ++ R').length := by
    rw [hRh, List.length_append]; omega
  obtain ⟨cw, hcw, hcwf⟩ := hMw.1
  have hstart : Z₁.length + e - τ < P₁.length := by
    by_contra hcon
    apply root_no_letter T (by omega) hcw hcwf x
    have eW : Z₁ ++ (List.replicate e x ++ Suf) =
        (Z₁ ++ List.replicate (e - τ) x) ++ List.replicate τ x ++ Suf := by
      rw [show List.replicate e x = List.replicate (e - τ) x ++ List.replicate τ x by
        rw [← List.replicate_add, Nat.sub_add_cancel he]]
      simp only [List.append_assoc]
    have i1 := win_of_eq eW
    simp only [List.length_append, List.length_replicate] at i1
    have i2 := win_of_eq hres₁'.symm
    rw [← i1, ← i2]
    have hl := congrArg List.length hres₁'
    simp only [List.length_append, List.length_replicate] at hl
    exact win_sub _ (by omega) (by omega) (by simp only [List.length_append, List.length_replicate]; omega)
  obtain ⟨Bf, hBf, hP₁⟩ : ∃ Bf, Bf ≠ [] ∧ P₁ = Z₁ ++ Bf := by
    have h' : P₁ ++ (w₁ ++ S₁) = Z₁ ++ (List.replicate e x ++ Suf) := by
      rw [← hres₁']; simp [List.append_assoc]
    rcases List.append_eq_append_iff.mp h' with ⟨as, hZ, -⟩ | ⟨cs, hP, -⟩
    · exfalso
      have := congrArg List.length hZ
      simp only [List.length_append] at this
      omega
    · refine ⟨cs, ?_, hP⟩
      rintro rfl
      simp at hP
      rw [hP] at hstart
      omega
  have hBS : Bf ++ w₁ ++ S₁ = List.replicate e x ++ Suf := by
    rw [hP₁] at hres₁'
    have : Z₁ ++ (Bf ++ w₁ ++ S₁) = Z₁ ++ (List.replicate e x ++ Suf) := by
      simpa [List.append_assoc] using hres₁'
    exact List.append_cancel_left this
  rw [hweq, hP₁] at hMw
  have hMA : (ctxR T).MaxOcc (Z₂ ++ Bf) (x₁ ++ v' ++ y₁) S₁ := hMw.change_left hBf
  have hcomm : (Z₂ ++ Bf) ++ (x₁ ++ v' ++ y₁) ++ S₁ =
      (ctxR T).can ((Z₂ ++ List.replicate e x ++ N₂) ++ v ++ R) := by
    rw [hres₂, ← hBS, hweq]
    simp [List.append_assoc]
  have hMB : (ctxR T).MaxOcc P₂ (xq ++ vq' ++ yq) S₂ := by
    rw [← hwqeq]
    exact hMq
  have hid := hC.hat_ident_right hc Tt Tq hRh hkhs hδ hMA hLq hRq hvqs hδq hMB hcomm
  rw [hwqeq, hweq, hid]

end HatL

end Rank2

end BurnsideOdd
