import BurnsideOdd.Seam69B

namespace BurnsideOdd

namespace Seam69

open Classical S47 S47h S47i

variable {α : Type*} {C : RankCtx α}

theorem cut_anchor {L w S A' F₁ x₀ b : List α} (hb : b ∈ C.Root) (hfw : FracPower b w)
    (hX : L ++ w ++ S = A' ++ (F₁ ++ x₀)) (hF : Short C C.S F₁) (hx₀ : x₀.length ≤ 1)
    (hw : C.S * b.length + 1 < w.length) :
    ∃ w₂ w₃ T, w = w₂ ++ w₃ ∧ A' = L ++ w₂ ++ T ∧ w₃.length ≤ C.S * b.length + 1 := by
  have bound : ∀ y, y <:+: F₁ ++ x₀ → y <:+: w → y.length ≤ C.S * b.length + 1 := by
    intro y hy hyw
    rcases infix2_cases hy with h | h | ⟨y₁, y₂, rfl, h1, h2⟩
    · have := hF b hb y h (frac_sub hfw hyw); omega
    · have := h.length_le; omega
    · have := hF b hb y₁ h1.isInfix (frac_sub hfw
        (List.IsInfix.trans (⟨[], y₂, by simp⟩ : y₁ <:+: y₁ ++ y₂) hyw))
      have := h2.length_le
      simp only [List.length_append]
      omega
  rcases List.append_eq_append_iff.mp hX with ⟨a', hA', -⟩ | ⟨c', hLw, hQ⟩
  · exact ⟨w, [], a', by simp, hA', by simp⟩
  · have hc' : c' <+: F₁ ++ x₀ := ⟨S, hQ.symm⟩
    rcases List.append_eq_append_iff.mp hLw with ⟨a'', hA', hw'⟩ | ⟨c'', -, hc⟩
    · exact ⟨a'', c', [], hw', by rw [hA', List.append_nil],
        bound c' hc'.isInfix ⟨a'', [], by rw [hw', List.append_nil]⟩⟩
    · exfalso
      have := bound w (List.IsInfix.trans (⟨c'', [], by rw [List.append_nil, hc]⟩ : w <:+: c')
        hc'.isInfix)
        (List.infix_refl _)
      omega

theorem transport (hC : C.Axioms) (hn : 1 ≤ C.n) (hMid : IH10I C) {X X' L w S b v : List α}
    {x : α} (t : TurnG C X X' L w S b v) (hx : [x] ∈ C.Can)
    (hw : (C.τ + C.S + 2) * b.length ≤ w.length) :
    ∃ P' w' S' b' v', TurnG C (C.can (X ++ [x])) (C.can (X' ++ [x])) P' w' S' b' v' ∧
      b'.length = b.length ∧ w.length ≤ w'.length + (C.S + 1) * b.length := by
  have hbl := root_pos hC t.root
  obtain ⟨x₀, A', F₁, F₂, F₃, D', tri, hXd, hxd, hcan⟩ := hMid X [x] t.can hx
  have hx₀ : x₀.length ≤ 1 := by
    have := congrArg List.length hxd
    simp only [List.length_append, List.length_singleton, winv_length] at this
    omega
  have hF : Short C C.S F₁ := side_short hC ⟨F₁, F₂, F₃, tri, Or.inl rfl⟩
  have hfw := compl_fracPower t.compl
  have hX : L ++ w ++ S = A' ++ (F₁ ++ x₀) := by rw [← t.hA, hXd, List.append_assoc]
  have e1 : (C.τ + C.S + 2) * b.length = C.τ * b.length + C.S * b.length + 2 * b.length := by
    ring
  obtain ⟨w₂, w₃, T, hw23, hA', hw₃⟩ := cut_anchor t.root hfw hX hF hx₀ (by omega)
  have hl23 := congrArg List.length hw23
  simp only [List.length_append] at hl23
  have hw₂ : (C.τ + 1) * b.length ≤ w₂.length := by
    have e2 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
    omega
  have hY : C.can (X ++ [x]) = L ++ w₂ ++ (T ++ F₃ ++ D') := by
    rw [hcan, hA']; simp only [List.append_assoc]
  obtain ⟨P₀, x', z, S₀, b', v', hP₀, -, t', hb'⟩ :=
    corr_occ hC hY (hC.can_mem _) t.root (frac_sub hfw ⟨[], w₃, by rw [hw23]; simp⟩) hw₂
  have hres : C.can (P₀ ++ v' ++ S₀) = C.can (X' ++ [x]) := by
    apply hC.can_eq_of_cls
    have ebl : b.length ≤ (C.τ + 1) * b.length := Nat.le_mul_of_pos_left _ (by omega)
    have c1 := cls_turn_anchor hC hn t' rfl (show b'.length ≤ w₂.length by rw [hb']; omega)
    have c2 := cls_turn_anchor hC hn t (u₁ := []) (u₂ := w₂) (u₃ := w₃)
      (by rw [hw23]; simp) (by omega)
    rw [hC.can_cls] at c1
    rw [c1, hb', hP₀.symm, hC.can_cls,
      show C.cls (X ++ [x]) = C.cls X * C.cls [x] from hC.cls_append _ _,
      show C.cls (X' ++ [x]) = C.cls X' * C.cls [x] from hC.cls_append _ _, c2]
    simp only [List.append_nil]
    group
  refine ⟨P₀, x' ++ w₂ ++ z, S₀, b', v', by rw [← hres]; exact t', hb', ?_⟩
  simp only [List.length_append]
  have e3 : (C.S + 1) * b.length = C.S * b.length + b.length := by ring
  omega

theorem transport_path (hC : C.Axioms) (hn : 1 ≤ C.n) (hMid : IH10I C) {x : α}
    (hx : [x] ∈ C.Can) {θ : ℚ} (_hθ1 : (C.τ : ℚ) + C.S + 2 ≤ θ)
    (hθ2 : 9 * (C.τ : ℚ) + 5 + C.S + 1 ≤ θ) {X Xf : List α}
    (h : Relation.ReflTransGen (fun A B => ∃ q, θ < q ∧ TurnGR C A B q) X Xf) :
    PBase C (C.can (X ++ [x])) (C.can (Xf ++ [x])) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨q, hq, L, w, S, b, v, t, -, rfl⟩ := hst
    have hbp : (0 : ℚ) < b.length := by exact_mod_cast root_pos hC t.root
    have hwb : θ * b.length < w.length := (lt_div_iff₀ hbp).mp hq
    obtain ⟨P', w', S', b', v', t', hb', hl⟩ := transport hC hn hMid t hx
      (nat_le_of_coef (c := θ) (by push_cast; linarith) hwb)
    refine ih.trans (pBase_step hC t' ?_)
    have : ((w.length : ℕ) : ℚ) ≤ ((w'.length + (C.S + 1) * b.length : ℕ) : ℚ) := by
      exact_mod_cast hl
    push_cast at this
    rw [hb']
    have := cast_mul_le (show 9 * (C.τ : ℚ) + 5 ≤ θ - C.S - 1 by linarith) b.length
    linarith

def Struct (C : RankCtx α) (K θ : ℚ) (L' Qa Qb R' : List α) : Prop :=
  Bounded C K L' ∧ Bounded C K R' ∧ Short C C.τ Qa ∧
    ∃ m' : ℕ, Short C m' (Qa ++ Qb) ∧ K + m' ≤ θ ∧ m' ≤ 4 * C.τ

def Last612 (C : RankCtx α) (K : ℚ) : Prop :=
  ∀ (b : Bool) (L' Qa Qb R' X' P w S a v Y'' Ps s Ss bs vs EY : List α) (kY : ℕ) (x : α),
    Struct C K (thr C K (4 * C.τ) b) L' Qa Qb R' →
    SeamAt C (thr C K (4 * C.τ) b) (L' ++ (Qa ++ Qb) ++ R') P w S →
    TurnG C (L' ++ (Qa ++ Qb) ++ R') X' P w S a v → X' ∈ SCan C (K + eps C) →
    ¬ (((C.n : ℚ) - (3 * C.τ + 1)) * a.length < w.length) →
    SeamAt C (thr C K (4 * C.τ) b) (C.can (L' ++ (Qa ++ Qb) ++ R' ++ [x])) Ps s Ss →
    TurnG C (C.can (L' ++ (Qa ++ Qb) ++ R' ++ [x])) Y'' Ps s Ss bs vs →
    (Y'' ∈ SCan C (K + eps C) ∨ ((C.n : ℚ) - (3 * C.τ + 1)) * bs.length < s.length) →
    SRun C K (4 * C.τ) false Y'' EY kY →
    ∃ W ∈ SCan C ((C.n : ℚ) - (8 * C.τ + 5)), PBase C W (C.can (X' ++ [x])) ∧ PBase C W EY

theorem main612 (hC : C.Axioms) (hS : C.S ≤ C.τ) (hτ1 : 1 ≤ C.τ) {K : ℚ}
    (hK : K = (C.n : ℚ) / 2 + 6 * C.τ + 2) (hN : 38 * (C.τ : ℚ) + 14 ≤ C.n) (hMid : IH10I C)
    (hlet : ∀ x : α, [x] ∈ C.Can)
    (hrem : ∀ (θ : ℚ) (E : List α) (x : α), (C.n : ℚ) / 2 ≤ θ → E ∈ SCan C θ →
      C.can (E ++ [x]) ∈ SCan C (θ + C.τ))
    (G : Last612 C K) (x : α) (Xf : List α) {b : Bool} {L' Qa Qb R' EX : List α}
    (hR : RunS C K (4 * C.τ) b L' Qa Qb R' EX) :
    Struct C K (thr C K (4 * C.τ) b) L' Qa Qb R' → ∀ {EY : List α} {kY : ℕ},
      SRun C K (4 * C.τ) b (C.can (L' ++ (Qa ++ Qb) ++ R' ++ [x])) EY kY →
      Relation.ReflTransGen (fun A B => ∃ q, (C.n : ℚ) / 2 + 2 * C.τ < q ∧ TurnGR C A B q)
        EX Xf →
      ∃ W ∈ SCan C ((C.n : ℚ) - (8 * C.τ + 5)), PBase C W (C.can (Xf ++ [x])) ∧ PBase C W EY := by
  have ht1 : (1 : ℚ) ≤ C.τ := by exact_mod_cast hτ1
  have hS' : (C.S : ℚ) ≤ C.τ := by exact_mod_cast hS
  have hS0 : (0 : ℚ) ≤ C.S := Nat.cast_nonneg _
  have hn1 : 1 ≤ C.n := by
    have : (1 : ℚ) ≤ C.n := by linarith
    exact_mod_cast this
  have hm : 2 * C.τ + 1 ≤ 4 * C.τ := by omega
  have hκ : (C.n : ℚ) / 2 + C.τ ≤ K := by rw [hK]; linarith
  have heps : eps C = 2 * (C.τ : ℚ) + 1 := rfl
  have tlo : ∀ b, K + eps C ≤ thr C K (4 * C.τ) b := thr_ge hm K
  have thi : ∀ b, thr C K (4 * C.τ) b ≤ K + 4 * C.τ := fun b => by
    have := thr_le hm K b; push_cast at this; exact this
  have hBase : 9 * (C.τ : ℚ) + 5 ≤ K + eps C := by rw [hK, heps]; linarith
  have hpath : ∀ {b : Bool} {Z E : List α} {k : ℕ}, SRun C K (4 * C.τ) b Z E k → PBase C Z E :=
    fun h => pBase_of_path hBase (h.path hC hκ hm)
  have htr : ∀ {Z : List α}, Relation.ReflTransGen
      (fun A B => ∃ q, (C.n : ℚ) / 2 + 2 * C.τ < q ∧ TurnGR C A B q) Z Xf →
      PBase C (C.can (Z ++ [x])) (C.can (Xf ++ [x])) := fun h =>
    transport_path hC hn1 hMid (hlet x) (by linarith) (by linarith) h
  have hstep : ∀ {b : Bool} {Z Z' P w S a v : List α}, SeamAt C (thr C K (4 * C.τ) b) Z P w S →
      TurnG C Z Z' P w S a v → ∃ P' w' S' b' v',
        TurnG C (C.can (Z ++ [x])) (C.can (Z' ++ [x])) P' w' S' b' v' ∧ b'.length = a.length ∧
        (thr C K (4 * C.τ) b - C.τ - 1) * a.length < w'.length ∧
        (((C.n : ℚ) - (3 * C.τ + 1)) * a.length < w.length →
          ((C.n : ℚ) - 4 * C.τ - 2) * a.length < w'.length) := by
    intro b Z Z' P w S a v hs ht
    obtain ⟨-, hθ⟩ := SRun.seam_meas hC hκ hm hs ht
    obtain ⟨P', w', S', b', v', t', hb', hl⟩ := transport hC hn1 hMid ht (hlet x)
      (nat_le_of_coef (c := thr C K (4 * C.τ) b)
        (by push_cast; have := tlo b; rw [heps] at this; linarith) hθ)
    have hl' : ((w.length : ℕ) : ℚ) ≤ ((w'.length + (C.S + 1) * a.length : ℕ) : ℚ) := by
      exact_mod_cast hl
    push_cast at hl'
    have hSa := cast_mul_le hS' a.length
    refine ⟨P', w', S', b', v', t', hb', by linarith, fun h => by linarith⟩
  induction hR with
  | @stop b L' Qa Qb R' hZ =>
    intro _ EY kY hrY hp
    refine ⟨C.can (L' ++ (Qa ++ Qb) ++ R' ++ [x]), ?_, htr hp, hpath hrY⟩
    refine scan_mono ?_ (hrem _ _ x (by have := tlo b; rw [heps] at this; linarith) hZ)
    have := thi b
    linarith
  | @last b L' Qa Qb R' P w S a v x₁ y₁ hs ht _ _ _ _ _ _ hB =>
    intro hst EY kY hrY hp
    obtain ⟨P', w', S', b', v', t', hb', hw', hnext⟩ := hstep hs ht
    have hrem' : C.can (C.can (P ++ v ++ S) ++ [x]) ∈ SCan C ((C.n : ℚ) - (8 * C.τ + 5)) :=
      scan_mono (by rw [hK, heps]; linarith)
        (hrem _ _ x (by rw [hK, heps]; linarith) hB)
    cases hrY with
    | stop hY =>
      have hpBase : PBase C (C.can (L' ++ (Qa ++ Qb) ++ R' ++ [x])) (C.can (C.can (P ++ v ++ S) ++ [x])) :=
        pBase_step hC t' (by
          rw [hb']
          have := cast_mul_le (show 9 * (C.τ : ℚ) + 5 ≤ thr C K (4 * C.τ) b - C.τ - 1 by
            have := tlo b; rw [heps] at this; linarith) a.length
          linarith)
      exact ⟨_, scan_mono (by have := thi b; linarith) hY, hpBase.trans (htr hp),
        Relation.ReflTransGen.refl⟩
    | @step _ _ Y'' _ Ps s Ss bs vs kY' hsY tsY horY hrY' =>
      by_cases hn : ((C.n : ℚ) - (3 * C.τ + 1)) * a.length < w.length
      swap
      · obtain ⟨W, hW, h1, h2⟩ := G b L' Qa Qb R' _ P w S a v Y'' Ps s Ss bs vs EY kY' x hst hs ht
          hB hn hsY tsY horY hrY'
        exact ⟨W, hW, h1.trans (htr hp), h2⟩
      have hY'' : Y'' = C.can (C.can (P ++ v ++ S) ++ [x]) := by
        · have hbig : thr C K (4 * C.τ) b * b'.length < w'.length := by
            rw [hb']
            have := cast_mul_le (show thr C K (4 * C.τ) b ≤ (C.n : ℚ) - 4 * C.τ - 2 by
              have := thi b; linarith) a.length
            linarith [hnext hn]
          have hpos := hsY.2.2.2 P' w' S' t'.hA t'.max
            ⟨b', t'.root, compl_fracPower t'.compl, hbig⟩
          have hl1 := (big_root hC (thr_tau hκ hm b) ⟨b', t'.root, compl_fracPower t'.compl, hbig⟩
            t'.root (compl_fracPower t'.compl)).1
          exact (same_occ hC t' tsY hpos hl1).symm
      subst hY''
      exact ⟨_, hrem', htr hp, hpath hrY'⟩
  | @next b L' Qa Qb R' P w S a v x₁ y₁ L'' Qa' Qb' R'' E hs ht _ _ _ _ _ _ hbnd hres _ _ bL bR
      s1 s2 _ ih =>
    intro _ EY kY hrY hp
    obtain ⟨P', w', S', b', v', t', hb', -, hnext⟩ := hstep hs ht
    have hbig : thr C K (4 * C.τ) b * b'.length < w'.length := by
      rw [hb']
      have := cast_mul_le (show thr C K (4 * C.τ) b ≤ (C.n : ℚ) - 4 * C.τ - 2 by
        have := thi b; linarith) a.length
      linarith [hnext hbnd]
    obtain ⟨kY', -, hrW⟩ := srun_corr hC hκ hm hrY t' hbig
    rw [hres] at hrW
    exact ih ⟨bL, bR, s1, 4 * C.τ, s2, by simp [thr], le_rfl⟩ hrW hp

open RankR Ind

variable {m n τ k : ℕ}

theorem rem610_tower (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool) (hτ : 2 ≤ τ)
    (hn : 34 * τ + 14 ≤ n) (θ : ℚ) (E : Wd m) (x : Fin m × Bool) (hθ : (n : ℚ) / 2 ≤ θ)
    (hE : E ∈ S47.SCan (ctxR T) θ) :
    (ctxR T).can (E ++ [x]) ∈ S47.SCan (ctxR T) (θ + τ) := by
  have hE' : E ∈ (ctx6 T tieW).CanPrev := by
    have := hE.1; rw [ctxR_Can] at this; exact this
  obtain ⟨A', D, z, hpre, hfree, hz, heq⟩ := f_ihMid T tieW hτ hn E x hE'
  have hmem : A' ++ D ++ z ∈ (ctx6 T tieW).CanPrev := by
    rw [← heq]; exact f_canPrev_mem T tieW _
  have h := open_bk1 T tieW hτ (by omega) θ E A' D z hθ hE hpre hfree hz hmem
  rw [ctxR_can]
  show (ctx6 T tieW).canPrev (E ++ [x]) ∈ _
  rw [heq]
  exact h

theorem open2_x612_last (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool) (hτ : 2 ≤ τ)
    (hn : 38 * τ + 14 ≤ n) (G : Last612 (ctxR T) (kapEQ n τ)) :
    ∀ A B X x, A ∈ (ctx6 T tieW).SCan (ctx6 T tieW).kap →
    B ∈ (ctx6 T tieW).SCan (ctx6 T tieW).lam → X ∈ (ctx6 T tieW).SCan (ctx6 T tieW).kap →
    (ctx6 T tieW).Path (fun q => ((ctx6 T tieW).n : ℚ) / 2 + 2 * (ctx6 T tieW).τ < q) Set.univ
      ((ctx6 T tieW).prod A B) X →
    ∃ W ∈ (ctx6 T tieW).SCan (ctx6 T tieW).mu,
      (ctx6 T tieW).PathBase W ((ctx6 T tieW).canPrev (X ++ [x])) ∧
      (ctx6 T tieW).PathBase W ((ctx6 T tieW).prod A ((ctx6 T tieW).canPrev (B ++ [x]))) := by
  intro A B X x hA hB hX hp
  clear hX
  have H := hyps T (by omega) hτ (by omega)
  have hC := H.1
  have hn' : (38 * (τ : ℚ) + 14) ≤ n := by exact_mod_cast hn
  have t0 : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
  have hA' : A ∈ S47.SCan (ctxR T) (kapEQ n τ) := by
    refine S47.scan_mono ?_ hA
    show (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 + τ ≤ kapEQ n τ
    unfold kapEQ; linarith
  have hB' : B ∈ S47.SCan (ctxR T) (kapEQ n τ) := by
    refine S47.scan_mono ?_ hB
    show (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 ≤ kapEQ n τ
    unfold kapEQ; linarith
  have hBz : T.can k (B ++ [x]) ∈ S47.SCan (ctxR T) (kapEQ n τ) := by
    have h := rem610_tower T tieW hτ (by omega) _ B x (by
      show (n : ℚ) / 2 ≤ (n : ℚ) / 2 + 3 * (τ : ℚ) + 1; linarith) hB
    rw [ctxR_can] at h
    refine S47.scan_mono ?_ h
    show (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 + τ ≤ kapEQ n τ
    unfold kapEQ; linarith
  obtain ⟨A₁, D₃, C₁, h1, h2, h3, h4, hRS, -, -⟩ := (setData T (D0 T)).lemma_4_70_tower (k + 1)
    (by omega) (sub_cast k) hτ (by omega) (relSpec0 T) (κ := kapEQ n τ)
    (by unfold kapEQ; linarith) (by unfold kapEQ; push_cast; linarith) hA' hB'
  have hst : Struct (ctxR T) (kapEQ n τ) (S47h.thr (ctxR T) (kapEQ n τ) (4 * τ) true)
      A₁ [] D₃ C₁ :=
    ⟨hA'.2.infix h2.isInfix, hB'.2.infix h3.isInfix, short_nil hC (show 1 ≤ τ by omega), τ,
      by rw [List.nil_append]; exact side_short hC h4,
      by simp only [S47h.thr, ite_true]
         show kapEQ n τ + (τ : ℚ) ≤ kapEQ n τ + (2 * (τ : ℚ) + 1)
         linarith,
      show τ ≤ 4 * τ by omega⟩
  obtain ⟨kY, hrY⟩ := srun_prod T hτ (by omega) hA' hBz
  have e0 : (setData T (D0 T)).can (k + 1 - 1) = T.can k := by
    rw [Nat.add_sub_cancel, setData_can_of_le T (D0 T) le_rfl]
  rw [e0] at h1
  have eY : T.can k (A ++ T.can k (B ++ [x])) =
      (ctxR T).can (A₁ ++ ([] ++ D₃) ++ C₁ ++ [x]) := by
    rw [List.nil_append, ← h1, ← ctxR_can]
    apply hC.can_eq_of_cls
    simp only [hC.cls_append, hC.can_cls]
    group
  rw [eY] at hrY
  have hp' : Relation.ReflTransGen (fun P Q => ∃ q, ((ctxR T).n : ℚ) / 2 + 2 * (ctxR T).τ < q ∧
      TurnGR (ctxR T) P Q q) (prodR T A B) X := by
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst' ih =>
      obtain ⟨-, -, q, hq, ht⟩ := hst'
      exact Relation.ReflTransGen.tail ih ⟨q, hq, ht⟩
  have hMid : IH10I (ctxR T) := (setData T (D0 T)).ih10I (k + 1) τ (by omega) (sub_cast k)
  obtain ⟨W, hW, hW1, hW2⟩ := main612 (C := ctxR T) hC H.2.2 (show 1 ≤ τ by omega)
    (kapEQ_eq n τ) hn' hMid (fun x => by rw [ctxR_Can]; exact letter_can T (by omega) x)
    (fun θ E x hθ hE => rem610_tower T tieW hτ (by omega) θ E x hθ hE)
    G x X hRS hst hrY hp'
  rw [ctxR_can] at hW1
  exact ⟨W, hW, pathBase_of_pBase T tieW hW1, pathBase_of_pBase T tieW hW2⟩

end Seam69

end BurnsideOdd
