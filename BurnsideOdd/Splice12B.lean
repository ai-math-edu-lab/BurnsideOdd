import BurnsideOdd.Splice12
import BurnsideOdd.CovWider
import BurnsideOdd.IH11Final
import BurnsideOdd.Rank2Q
import BurnsideOdd.R557E

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

namespace BurnsideOdd

namespace Splice12

open RankCtx RankR Ind L510 S71 S71b S71c

variable {m n τ k : ℕ}

theorem rot_notRoot {α : Type*} {C : RankCtx α} (hC : C.Axioms) {X : List α} (hXR : X ∉ C.Root)
    (d : ℕ) : X.rotate d ∉ C.Root := by
  intro h
  apply hXR
  rcases Nat.eq_zero_or_pos X.length with h0 | h0
  · rw [List.eq_nil_of_length_eq_zero h0] at h ⊢
    simpa using h
  have hd : d % X.length ≤ X.length := (Nat.mod_lt _ h0).le
  rw [← List.rotate_mod] at h
  have := hC.root_rotate _ h (X.length - d % X.length)
  rwa [List.rotate_rotate, show d % X.length + (X.length - d % X.length) = X.length by omega,
    List.rotate_length] at this

theorem noReach4_ctxR (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 2 ≤ τ) (hn : 36 * τ + 16 ≤ n)
    {X : Wd m} (hp : Primitive X) (hXR : X ∉ (ctxR T).Root) :
    NoReach4 (ctxR T) (5 * τ + 3) (thr n τ) mSeq X := by
  intro W Pre Post u N p kind seq σ hW H ho hpre h5 hc h0 ut hlast
  by_contra hlt
  have hge : p + 4 * X.length ≤ ut := by omega
  obtain ⟨hC, -, hSτ⟩ := RankR.hyps T (by omega) hτ (by omega)
  have hXl := hp.length_pos
  obtain ⟨q, hq⟩ : ∃ q, q = (u.length + 1) / X.length := ⟨_, rfl⟩
  have hq1 : q * X.length ≤ u.length + 1 := by rw [hq]; exact Nat.div_mul_le_self _ _
  have hq2 : u.length + 1 < q * X.length + X.length := by rw [hq]; exact Nat.lt_div_mul_add hXl
  have eK : (q + 5) * X.length = q * X.length + 5 * X.length := by ring
  have hWl := pow_len hW
  have hfr : FracPower X (win W (p - 1) ((q + 5) * X.length)) := by
    have := win_frac (W := W) (X := X) (s := Pre.length) (N := N) (i := p - 1 - Pre.length)
      (L := (q + 5) * X.length) hXl (powAt_of_eq hW.symm) (by omega)
    rwa [show Pre.length + (p - 1 - Pre.length) = p - 1 by omega] at this
  obtain ⟨c, hc'⟩ := Sec72.eq_rotate_pow_of_frac hfr (win_length (by omega))
  have hsplit := take_win_drop (W := W) (s := p - 1) (e := p - 1 + (q + 5) * X.length)
    (by omega) (by omega)
  rw [Nat.add_sub_cancel_left, hc'] at hsplit
  have hlast' : pt seq (seq.length - 1) = ut := by
    apply pt_of_get
    rw [← List.getLast?_eq_getElem?]
    exact hlast
  have hcov : GapMid.Cover T W (X.rotate c) u p 4 := by
    refine ⟨W.take (p - 1), W.drop (p - 1 + (q + 5) * X.length), q + 5, kind, seq, σ, hsplit,
      S71.primitive_rotate hp c, rot_notRoot hC hXR c, ?_, ?_, ?_, H, hc, ?_, ?_, ?_⟩
    · rw [List.length_take]; omega
    · rw [List.length_take, List.length_rotate]; omega
    · intro s hs
      rw [List.length_rotate]
      have hs4 : s * X.length ≤ 4 * X.length := Nat.mul_le_mul_right _ hs
      exact ho.shift hW hpre (by omega) (by omega) (by omega) (Nat.add_mul_mod_self_right _ _ _)
    · rw [pt_of_get h0]
    · rw [List.length_rotate, hlast']; exact hge
    · intro _ a ha hinf
      have hal := (hC.root_primitive _ ha).length_pos
      have hl := hinf.length_le
      rw [length_flatten_replicate, List.length_take, List.length_drop, List.length_take,
        pt_of_get h0] at hl
      have h2 : 2 * 1 ≤ (ctxR T).τ * a.length := Nat.mul_le_mul (by rw [ctxR_τ]; exact hτ) hal
      omega
  have := CovWider.cover_le3_large T (by omega) hτ (by omega) hn hcov
  omega

theorem notRoot_inv (T : TowerFull m n τ 0 (k : ℕ∞)) (hC : (ctxR T).Axioms) {A : Wd m}
    (htop : (List.replicate n A).flatten ∉ relDef T) :
    winv (ctxR T).inv A ∉ (ctxR T).Root := by
  intro hr
  rw [ctxR_winv] at hr
  exact IH11F.htop_inv T hC htop ((mem_root T).1 hr)

theorem ih11_of_parts12 (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)
    (H : Sec6.Hyp (N37.ctx6B T (tieCR T))) (hT : T.toTower.RelSpecUpTo k)
    (hτ : 12 ≤ τ) (hn : 36 * τ + 16 ≤ n) {A : Wd m} (hp : Primitive A)
    (htop : (List.replicate n A).flatten ∉ relDef T)
    (hthinR : ThinR (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) A (tieCR T))
    (hthinL : ThinL (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) A (tieCR T))
    (hR7 : Blk.Right712AtL (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) A)
    (hL7 : Blk.Left712AtL (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) A)
    (hcom : Rank2.CommonLt2 (ctxR T) (5 * τ + 3) A)
    (h717 : ∀ (L₁ R₁ L₂ R₂ : Wd m) (S : ℕ), τ ≤ S →
      L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈
        S47.SCan (ctxR T) ((n : ℚ) - (8 * (τ : ℚ) + 5) - (2 * (τ : ℚ) + 1)) →
      L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈
        S47.SCan (ctxR T) ((n : ℚ) - (8 * (τ : ℚ) + 5) - (2 * (τ : ℚ) + 1)) →
      L₁ ++ (List.replicate S A).flatten ++ R₂ ∈
        S47.SCan (ctxR T) ((n : ℚ) - (8 * (τ : ℚ) + 5) - (2 * (τ : ℚ) + 1))) :
    ∀ (L₁ R₁ L₂ R₂ : Wd m),
      L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ (rankData T (tieCR T) dec).Can →
      L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ (rankData T (tieCR T) dec).Can →
      ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ (rankData T (tieCR T) dec).Can := by
  intro L₁ R₁ L₂ R₂ h1 h2 N hN
  obtain ⟨hC, -, hSτ⟩ := RankR.hyps T (by omega) (by omega : 2 ≤ τ) (by omega)
  rw [N37.S.S71c.memCan_iff_H T (tieCR T) dec H (by omega) (by omega) hT] at h1 h2 ⊢
  obtain ⟨hs1, hf1⟩ := h1
  obtain ⟨hs2, hf2⟩ := h2
  have K₀ := ctxR_std T (by omega) (by omega)
  letI := fbOrd m
  have NB : Blk.NamedBL (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) A
      ((ctxR T).tieC (5 * τ + 3) (thr n τ) mSeq) :=
    ⟨K₀, ctxR_can_winv T, ctxR_tri_winv T, hR7, hL7,
      L510.tieAgree_tieCR T (by omega) (by omega) 0 _, hthinR, hthinL⟩
  have hκ : ((n : ℚ) - (8 * (τ : ℚ) + 5) - (2 * (τ : ℚ) + 1)) +
      ((7 * (ctxR T).τ + 4 : ℕ) : ℚ) ≤ ((ctxR T).n : ℚ) := by
    rw [ctxR_τ, ctxR_n]
    push_cast
    have : (0 : ℚ) ≤ τ := by positivity
    linarith
  have hY := h717 L₁ R₁ L₂ R₂ N hN hs1 hs2
  have hτ1 : 1 ≤ (ctxR T).τ := by rw [ctxR_τ]; omega
  have H₁ := wordHyp_of_scan rfl hτ1 hκ hs1
  have H₂ := wordHyp_of_scan rfl hτ1 hκ hs2
  have HY := wordHyp_of_scan rfl hτ1 hκ hY
  have hfix := L510.noTurnOfFixed (θ := 5 * (ctxR T).τ + 3) (lam := thr n τ) (m := mSeq)
    (tieW := tieCR T) hC (rootNotInv_ctxR T (by omega) hC)
  have hXR : A ∉ (ctxR T).Root := fun h => htop ((mem_root T).1 h)
  have hpi : Primitive (winv (ctxR T).inv A) := by
    rw [ctxR_winv]; exact S41.primitive_invRev hp
  have h4 := noReach4_ctxR T (by omega) hn hp hXR
  have h4i := noReach4_ctxR T (by omega) hn hpi (notRoot_inv T hC htop)
  have hR4 : Right4At (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) A :=
    right4_of_noReach hC hSτ h4
  have hL4 : Left4At (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) A :=
    left4_of_right K₀ (ctxR_can_winv T) (ctxR_tri_winv T) (right4_of_noReach hC hSτ h4i)
  obtain ⟨hl1, -, -⟩ := thr_ok (by omega : 4 ≤ τ) (by omega : 32 * τ + 14 ≤ n)
  have r := cor_7_16_word12 (C := ctxR T) (θ := 5 * τ + 3) (lam := thr n τ) (m := mSeq) (X := A)
    hC hp.length_pos hcom NB (by rw [ctxR_n]; omega)
    (by rw [ctxR_n, ctxR_S, ctxR_τ]; exact hl1) hR4 hL4 (S := N) (by rw [ctxR_τ]; exact hτ)
    (by rw [ctxR_τ]; exact hN) H₁ H₂ HY (hfix _ H₁ hf1) (hfix _ H₂ hf2)
  exact ⟨hY, r.2⟩

theorem ih11_std12 (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)
    (H : Sec6.Hyp (N37.ctx6B T (tieCR T))) (hT : T.toTower.RelSpecUpTo k)
    (hτ : 12 ≤ τ) (hn : 36 * τ + 16 ≤ n) {A : Wd m} (hp : Primitive A) (hc : CycRed A)
    (hrel : ∀ j, j ≤ k → (List.replicate n A).flatten ∉ T.Rel j)
    (htop : (List.replicate n A).flatten ∉ relDef T)
    (K : Std (ctxR T) (5 * τ + 3) (thr n τ) mSeq A)
    (Ki : Std (ctxR T) (5 * τ + 3) (thr n τ) mSeq (winv (ctxR T).inv A)) :
    ∀ (L₁ R₁ L₂ R₂ : Wd m),
      L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ (rankData T (tieCR T) dec).Can →
      L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ (rankData T (tieCR T) dec).Can →
      ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈
        (rankData T (tieCR T) dec).Can := by
  obtain ⟨hC, -, hSτ⟩ := RankR.hyps T (by omega) (by omega : 2 ≤ τ) (by omega)
  have K₀ := ctxR_std T (by omega) (by omega)
  refine ih11_of_parts12 T dec H hT hτ hn hp htop
    (Thin.thinR_tower T (by omega) (by omega) K 0 _)
    (Thin.thinL_tower T (by omega) (by omega) Ki 0 _)
    (Blk.right712L_done hC hSτ K)
    (Blk.left712AtL_of_right K₀ (ctxR_can_winv T) (ctxR_tri_winv T)
      (Blk.right712L_done hC hSτ Ki))
    (Rank2.commonLt2_of_std hC K) ?_
  intro L₁ R₁ L₂ R₂ S hS hs1 hs2
  obtain ⟨a₀, a₁, X₁, kr, mm, ha, -, hmm, hrot, -⟩ := K.r78
  have hak : (List.replicate (ctxR T).τ (a₀ ++ a₁)).flatten <:+: A.rotate kr := by
    rw [hrot]
    exact (pow_infix_block a₀ hmm).trans (List.prefix_append _ _).isInfix
  exact lemma_7_17 hC (by rw [ctxR_τ]; omega) K.prim K.notRoot ha hak (ih11Prev_of T hp hc hrel)
    hs1 hs2 le_rfl le_rfl (by rw [ctxR_τ]; exact hS)

theorem ih11_ge3_12 (T : TowerFull m n τ 0 (k : ℕ∞)) (hk : 2 ≤ k) (hT : T.toTower.RelSpecUpTo k)
    (hodd : n % 2 = 1) (hτ : 12 ≤ τ) (hn : 36 * τ + 17 ≤ n) :
    ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
      (∀ j, j ≤ k + 1 → (List.replicate n A).flatten ∉ (setData T (Final.DF T)).Rel j) →
      L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ (Final.DF T).Can →
      L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ (Final.DF T).Can →
      ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ (Final.DF T).Can := by
  intro A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN
  have H := R557.Floor.N37.W.N37.S.N37.hyp_tieCRBWider T (by omega) hn hodd hT
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hr78 : k < 2 → ∀ X : Wd m, Primitive X → CycRed X →
      (∀ j, 1 ≤ j → j ≤ k → (List.replicate n X).flatten ∉ T.Rel j) →
      (List.replicate n X).flatten ∉ relDef T → R78 (ctxR T) X :=
    fun hk2 => absurd hk2 (by omega)
  have hrelk : ∀ j, j ≤ k → (List.replicate n A).flatten ∉ T.Rel j := by
    intro j hj
    have := hrel j (by omega)
    rwa [setData_rel_of_le T _ hj] at this
  have htop : (List.replicate n A).flatten ∉ relDef T := by
    have := hrel (k + 1) le_rfl
    rwa [setData_rel_succ] at this
  have h1' := h1
  rw [N37.S.S71c.memCan_iff_H T (tieCR T) (T.dec k) H (by omega) (by omega) hT] at h1'
  have hW : L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ T.Can k := by
    have := h1'.1.1; rwa [ctxR_Can] at this
  have hXW : (List.replicate τ A).flatten <:+: L₁ ++ (List.replicate τ A).flatten ++ R₁ :=
    ⟨L₁, R₁, rfl⟩
  have hlow : ∀ j, 1 ≤ j → j ≤ k → (List.replicate n A).flatten ∉ T.Rel j :=
    fun j _ hj => hrelk j hj
  have h78 : R78 (ctxR T) A := r78_of' T hr78 hC (by omega) (by omega) hp hc hW hXW hlow htop
  have K := std_of T (by omega) (by omega) hp htop h78
  have Ki := std_inv T hr78 hC (by omega) (by omega) hp hc hW hXW hlow htop
  exact ih11_std12 T (T.dec k) H hT hτ (by omega) hp hc hrelk htop K Ki L₁ R₁ L₂ R₂ h1 h2 N hN

theorem right712L_of_7 {α : Type*} {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {lo hi : ℕ}
    {X : List α} (h : Right712At C θ lam m lo hi X 7) : Blk.Right712AtL C θ lam m lo hi X := by
  intro P u M R Pre₀ H hlong hmeas hreg hpre
  have hreg' : (Pre₀ ++ X) ++ (List.replicate 7 X).flatten = P ++ u ++ M := by
    have e8 : (List.replicate 8 X).flatten = X ++ (List.replicate 7 X).flatten := by
      rw [show (8 : ℕ) = 7 + 1 from rfl, List.replicate_succ, List.flatten_cons]
    rw [← hreg, e8, List.append_assoc]
  exact h P u M R (Pre₀ ++ X) H hlong hmeas hreg' (by rw [List.length_append]; exact hpre)

theorem left712L_of_7 {α : Type*} {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {lo hi : ℕ}
    {X : List α} (h : Left712At C θ lam m lo hi X 7) : Blk.Left712AtL C θ lam m lo hi X :=
  fun L M u R Suf H hlong hmeas hreg _ => h L M u R Suf H hlong hmeas hreg

theorem ih11_rank2_12 (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
    (hcan1 : ∀ X, T.can 1 X = Low.can1 n X) (hodd : n % 2 = 1) (hτ : 12 ≤ τ)
    (hn : 36 * τ + 17 ≤ n) :
    ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
      (∀ j, j ≤ 1 + 1 → (List.replicate n A).flatten ∉ (setData T (Final.DF T)).Rel j) →
      L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ (Final.DF T).Can →
      L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ (Final.DF T).Can →
      ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ (Final.DF T).Can := by
  intro A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN
  have hL := Rank2.letterCase_holds T hT hcan1 hodd (by omega) (by omega)
  have H := R557.Floor.N37.W.N37.S.N37.hyp_tieCRBWider T (by omega) hn hodd hT
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have K₀ := ctxR_std T (by omega) (by omega)
  have hrelk : ∀ j, j ≤ 1 → (List.replicate n A).flatten ∉ T.Rel j := fun j hj => by
    have := hrel j (by omega)
    rwa [setData_rel_of_le T _ hj] at this
  have htop : (List.replicate n A).flatten ∉ relDef T := by
    have := hrel (1 + 1) le_rfl
    rwa [setData_rel_succ] at this
  by_cases hroot : ∃ c ∈ (ctxR T).Root, CycContains A (List.replicate τ c).flatten
  · obtain ⟨c, hcR, hcc⟩ := hroot
    have h78 := Rank2.r78_of_cyc T hC hcR (by omega) hcc
    have hci : CycContains (FreeGroup.invRev A)
        (List.replicate τ (FreeGroup.invRev c)).flatten := by
      have := cycContains_invRev hcc
      rwa [S41.invRev_pow] at this
    have hcR' : FreeGroup.invRev c ∈ (ctxR T).Root := by
      have := hC.root_inv _ hcR
      rwa [ctxR_winv] at this
    have h78i := Rank2.r78_of_cyc T hC hcR' (by omega) hci
    have K := std_of T (by omega) (by omega) hp htop h78
    have Ki : Std (ctxR T) (5 * τ + 3) (thr n τ) mSeq (winv (ctxR T).inv A) := by
      rw [ctxR_winv]
      exact std_of T (by omega) (by omega) (S41.primitive_invRev hp) (IH11F.htop_inv T hC htop)
        h78i
    exact ih11_std12 T (T.dec 1) H hT hτ (by omega) hp hc hrelk htop K Ki L₁ R₁ L₂ R₂ h1 h2 N hN
  · simp only [not_exists, not_and] at hroot
    have hs1 := ((N37.S.S71c.memCan_iff_H T (tieCR T) (T.dec 1) H (by omega) (by omega) hT).1
      h1).1
    have hW : L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ T.Can 1 := by
      have := hs1.1
      rwa [ctxR_Can] at this
    have hX := cycl_of T le_rfl (by omega) hp hc hW ⟨L₁, R₁, rfl⟩ (fun j _ hj => hrelk j hj)
    rcases Low.r78_or_letter_two T hT hC (by omega) (by omega) hX hp (fun j _ hj => hrelk j hj)
        htop with h78 | ⟨d, hd⟩
    · obtain ⟨c, hcR, hcc⟩ := Rank2.cyc_of_r78 T h78
      exact absurd hcc (hroot c hcR)
    have hLW : Rank2.LetterWord T A :=
      ⟨hp, hc, fun h => htop ((mem_root T).1 h), ⟨d, hd⟩, hroot⟩
    obtain ⟨hR7, hTR, hTL⟩ := hL A hLW
    have hR7i := (hL _ (Rank2.letterWord_inv T hC hLW)).1
    have hL7 := L510.left712At_of_right K₀ (ctxR_can_winv T) (ctxR_tri_winv T)
      (by rw [ctxR_winv]; exact hR7i)
    obtain ⟨kd, hkd⟩ := hd
    have hfree : ∀ c ∈ (ctxR T).Root, ∀ w, FracPower c w →
        ¬ List.replicate (ctxR T).τ d <:+: w :=
      fun c hc w hw => Rank2.root_no_letter T (by omega) hc hw d
    refine ih11_of_parts12 T (T.dec 1) H hT hτ (by omega) hp htop hTR hTL
      (right712L_of_7 hR7) (left712L_of_7 hL7)
      (Rank2.commonLt2_letter (C := ctxR T) hkd hfree) ?_ L₁ R₁ L₂ R₂ h1 h2 N hN
    intro L₁ R₁ L₂ R₂ S hS hs1 hs2
    exact Rank2.lemma_7_17_letter (C := ctxR T) (by rw [ctxR_τ]; omega) hkd hfree
      (ih11Prev_of T hp hc hrelk) hs1 hs2 le_rfl le_rfl hS

theorem splice_of {m n τ : ℕ} (hτ : 12 ≤ τ) (hodd : n % 2 = 1) (hn : 36 * τ + 17 ≤ n) :
    ∀ k (s : Final5.Stage3 m n τ (k + 1)), BurnsideOdd.Final.IH11C s.val := by
  intro k s
  obtain ⟨T, hT, hI⟩ := s
  cases k with
  | zero => exact ih11_rank2_12 T hT (hI.2 rfl) hodd hτ hn
  | succ k => exact ih11_ge3_12 T (by omega) hT hodd hτ hn

theorem splice12 {m n : ℕ} (_hm : 2 ≤ m) (odd : n % 2 = 1) (hn : 449 ≤ n) :
    ∀ k (s : Final5.Stage3 m n 12 (k + 1)), BurnsideOdd.Final.IH11C s.val :=
  splice_of (by decide) odd (by omega)

end Splice12

end BurnsideOdd
