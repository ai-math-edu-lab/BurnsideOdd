import BurnsideOdd.Sh719
import BurnsideOdd.Cnt3
import BurnsideOdd.CovWider
import BurnsideOdd.CanRwInv

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace BurnsideOdd.Shifts12

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls

theorem shifts719_of_noLong {m n τ : ℕ} (hτ : 3 ≤ τ)
    (H : ∀ (k : ℕ) (s : Final5.Stage3 m n τ (k + 1)) (A B A'' E B'' V L R : Wd m),
      GapMid.Inst s.val (RankR.tieCR s.val) (s.val.dec (k + 1)) A B A'' E B'' →
      GapMid.NonRoot s.val V → S71c.R78 (RankR.ctxR s.val) V →
      P719.mid (Final.DF s.val) A'' E B'' = L ++ GapMid.pw V τ ++ R →
      ¬ GapMid.LongIn s.val (RunCls.Cw s.val (s.val.dec (k + 1)) A'' E B'')
          (RunCls.q0 s.val (s.val.dec (k + 1)) A'' E B'' L)
          (RunCls.q0 s.val (s.val.dec (k + 1)) A'' E B'' L + τ * V.length)) :
    R557.Shifts719 m n τ := by
  intro k s A B A'' E B'' V L R
  dsimp only
  intro hI hNR h78 hw p M u hF
  rcases Nat.eq_zero_or_pos M with h0 | hM
  · omega
  · exact absurd (Sh719.longIn_of_fam s.val hM hF) (H k s A B A'' E B'' V L R hI hNR h78 hw)

section Gen

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

def AllSh (W : Wd m) (q N v p M : ℕ) : Prop :=
  ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) W c w → q < c → c + w.length < q + N * v →
    ∃ j, j < M ∧ c = p + j * v

def Adj (W : Wd m) (c c' : ℕ) : Prop :=
  c < c' ∧ (∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) W c w) ∧
    (∃ w', OccAt (RankR.ctxR T) (5 * τ + 3) W c' w') ∧
    ∀ x w, OccAt (RankR.ctxR T) (5 * τ + 3) W x w → ¬ (c < x ∧ x < c')

theorem Adj.left_unique {W : Wd m} {c₁ c₂ c : ℕ} (h₁ : Adj T W c₁ c) (h₂ : Adj T W c₂ c) :
    c₁ = c₂ := by
  obtain ⟨l1, ⟨w1, o1⟩, -, n1⟩ := h₁
  obtain ⟨l2, ⟨w2, o2⟩, -, n2⟩ := h₂
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact n1 _ _ o2 ⟨h, l2⟩
  · exact n2 _ _ o1 ⟨h, l1⟩

theorem Adj.right_unique {W : Wd m} {c₁ c₂ c : ℕ} (h₁ : Adj T W c c₁) (h₂ : Adj T W c c₂) :
    c₁ = c₂ := by
  obtain ⟨l1, -, ⟨w1, o1⟩, n1⟩ := h₁
  obtain ⟨l2, -, ⟨w2, o2⟩, n2⟩ := h₂
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact n2 _ _ o1 ⟨l1, h⟩
  · exact n1 _ _ o2 ⟨l2, h⟩

theorem family_exact {W Pre Y Post : Wd m} {N c : ℕ} {w : Wd m}
    (hW : W = Pre ++ GapMid.pw Y N ++ Post) (hY : 0 < Y.length)
    (ho : OccAt (RankR.ctxR T) (5 * τ + 3) W c w) (h1 : Pre.length < c)
    (h2 : c + w.length < Pre.length + N * Y.length) :
    ∃ p M, Pre.length < p ∧ p ≤ Pre.length + Y.length ∧ p ≤ c ∧
      p % Y.length = c % Y.length ∧ 1 ≤ M ∧
      p + (M - 1) * Y.length + w.length < Pre.length + N * Y.length ∧
      Pre.length + N * Y.length ≤ p + M * Y.length + w.length ∧
      ∀ j, j < M → OccAt (RankR.ctxR T) (5 * τ + 3) W (p + j * Y.length) w := by
  obtain ⟨d, hd⟩ : ∃ d, d = (c - (Pre.length + 1)) % Y.length := ⟨_, rfl⟩
  have hdlt : d < Y.length := by rw [hd]; exact Nat.mod_lt _ hY
  obtain ⟨t, ht⟩ : ∃ t, c = Pre.length + 1 + d + Y.length * t := by
    refine ⟨(c - (Pre.length + 1)) / Y.length, ?_⟩
    have := Nat.mod_add_div (c - (Pre.length + 1)) Y.length
    rw [← hd] at this
    omega
  obtain ⟨p, hp⟩ : ∃ p, p = Pre.length + 1 + d := ⟨_, rfl⟩
  have hpc : p ≤ c := by
    have := Nat.zero_le (Y.length * t)
    omega
  have hmod : p % Y.length = c % Y.length := by
    rw [ht, ← hp, Nat.add_mul_mod_self_left]
  obtain ⟨R, hR⟩ : ∃ R, R = Pre.length + N * Y.length - 1 - p - w.length := ⟨_, rfl⟩
  have h3 := Nat.div_mul_le_self R Y.length
  have h4 := Nat.lt_div_mul_add (a := R) hY
  refine ⟨p, R / Y.length + 1, by omega, by omega, hpc, hmod, Nat.le_add_left 1 _, ?_, ?_, ?_⟩
  · rw [Nat.add_sub_cancel]; omega
  · rw [Nat.add_mul, Nat.one_mul]; omega
  · intro j hj
    have hj' : j * Y.length ≤ R / Y.length * Y.length := Nat.mul_le_mul_right _ (by omega)
    refine OccAt.shift hW ho h1 h2 (by omega) (by omega) ?_
    rw [Nat.add_mul_mod_self_right, hmod]

theorem strict_count {q N v p M l : ℕ} (hv : 0 < v) (hM : 1 ≤ M) (hp : p ≤ q + v)
    (hl : l < 2 * v) (hex : q + N * v ≤ p + M * v + l) : N ≤ M + 2 := by
  by_contra hc
  have h1 : (M + 3) * v ≤ N * v := Nat.mul_le_mul_right _ (by omega)
  have e : (M + 3) * v = M * v + 3 * v := by ring
  omega

theorem strict_count_short {q N v p M l : ℕ} (hv : 0 < v) (hM : 1 ≤ M) (hp : p ≤ q + v)
    (hl : l < v) (hex : q + N * v ≤ p + M * v + l) : N ≤ M + 1 := by
  by_contra hc
  have h1 : (M + 2) * v ≤ N * v := Nat.mul_le_mul_right _ (by omega)
  have e : (M + 2) * v = M * v + 2 * v := by ring
  omega

theorem strict_count_le {q N v p M l : ℕ} (hv : 0 < v) (hM : 1 ≤ M) (hp : q < p)
    (hend : p + (M - 1) * v + l < q + N * v) : M ≤ N := by
  by_contra hc
  have h1 : (N + 1) * v ≤ M * v := Nat.mul_le_mul_right _ (by omega)
  have e : (N + 1) * v = N * v + v := by ring
  have e2 : M * v = (M - 1) * v + v := by
    conv_lhs => rw [show M = (M - 1) + 1 by omega]
    ring
  omega

theorem split_N {N M j v : ℕ} (hM : 1 ≤ M) (h : M + j = N) :
    N * v = (M - 1) * v + (j + 1) * v := by
  rw [← Nat.add_mul]; congr 1; omega

theorem allSh_of_mod (hC : (RankR.ctxR T).Axioms) {W Pre Y Post u : Wd m} {N p M : ℕ}
    (hW : W = Pre ++ GapMid.pw Y N ++ Post) (hY : 0 < Y.length)
    (hp : Pre.length < p) (hpv : p ≤ Pre.length + Y.length)
    (hex : Pre.length + N * Y.length ≤ p + M * Y.length + u.length)
    (ho : OccAt (RankR.ctxR T) (5 * τ + 3) W p u)
    (hall : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) W c w → Pre.length < c →
      c + w.length < Pre.length + N * Y.length → c % Y.length = p % Y.length) :
    AllSh T W Pre.length N Y.length p M ∧
      ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) W c w → Pre.length < c →
        c + w.length < Pre.length + N * Y.length → w = u := by
  have key : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) W c w → Pre.length < c →
      c + w.length < Pre.length + N * Y.length → (∃ j, c = p + j * Y.length) ∧ w = u := by
    intro c w hc h1 h2
    have hm := hall c w hc h1 h2
    have hpc : p ≤ c := by
      by_contra hlt
      push Not at hlt
      have h3 : Nat.ModEq Y.length c p := hm
      have hd := (Nat.modEq_iff_dvd' hlt.le).mp h3
      have := Nat.le_of_dvd (by omega) hd
      omega
    have h3 : Nat.ModEq Y.length p c := hm.symm
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hpc).mp h3
    have hop : OccAt (RankR.ctxR T) (5 * τ + 3) W p w :=
      OccAt.shift hW hc h1 h2 hp (by omega) hm.symm
    exact ⟨⟨j, by rw [Nat.mul_comm]; omega⟩, OccAt.unique hop ho⟩
  refine ⟨fun c w hc h1 h2 => ?_, fun c w hc h1 h2 => (key c w hc h1 h2).2⟩
  obtain ⟨⟨j, hj⟩, hwu⟩ := key c w hc h1 h2
  refine ⟨j, ?_, hj⟩
  by_contra hjM
  have h5 : M * Y.length ≤ j * Y.length := Nat.mul_le_mul_right _ (by omega)
  rw [hwu] at h2
  omega

theorem between_of_nonshift {W Pre Y Post : Wd m} {N c t : ℕ} {w : Wd m}
    (hW : W = Pre ++ GapMid.pw Y N ++ Post) (hY : 0 < Y.length)
    (ho : OccAt (RankR.ctxR T) (5 * τ + 3) W c w) (h1 : Pre.length < c)
    (h2 : c + w.length < Pre.length + N * Y.length) (hw2 : w.length < 2 * Y.length)
    (ht : Pre.length < t) (ht3 : t + 3 * Y.length ≤ Pre.length + N * Y.length)
    (hne : c % Y.length ≠ t % Y.length) :
    ∃ c', OccAt (RankR.ctxR T) (5 * τ + 3) W c' w ∧ t < c' ∧ c' < t + Y.length := by
  obtain ⟨r, hr⟩ : ∃ r, r = (c + t * (Y.length - 1)) % Y.length := ⟨_, rfl⟩
  have hrl : r < Y.length := by rw [hr]; exact Nat.mod_lt _ hY
  have hmod : (t + r) % Y.length = c % Y.length := by
    have e1 : t + (c + t * (Y.length - 1)) = c + t * Y.length := by
      have : t * Y.length = t * (Y.length - 1) + t := by
        conv_lhs => rw [show Y.length = (Y.length - 1) + 1 by omega]
        ring
      omega
    rw [hr, Nat.add_mod_mod, e1, Nat.add_mul_mod_self_right]
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, Nat.add_zero] at hmod
    exact hne hmod.symm
  refine ⟨t + r, OccAt.shift hW ho h1 h2 (by omega) (by omega) hmod, by omega, by omega⟩

theorem adj_shift (hC : (RankR.ctxR T).Axioms) (hθ : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3)
    {W Pre Y Post : Wd m} {N c c' j : ℕ} {w w' : Wd m}
    (hW : W = Pre ++ GapMid.pw Y N ++ Post)
    (ho : OccAt (RankR.ctxR T) (5 * τ + 3) W c w)
    (ho' : OccAt (RankR.ctxR T) (5 * τ + 3) W c' w') (hcc : c < c')
    (hno : ∀ x wx, OccAt (RankR.ctxR T) (5 * τ + 3) W x wx → ¬ (c < x ∧ x < c'))
    (h1 : Pre.length < c)
    (ho'j : OccAt (RankR.ctxR T) (5 * τ + 3) W (c' + j * Y.length) w')
    (h2 : c' + j * Y.length + w'.length < Pre.length + N * Y.length) :
    ∀ x wx, OccAt (RankR.ctxR T) (5 * τ + 3) W x wx →
      ¬ (c + j * Y.length < x ∧ x < c' + j * Y.length) := by
  rintro x wx hx ⟨hx1, hx2⟩
  have hend := OccAt.lt_end hC hθ hx ho'j hx2
  have hxb : OccAt (RankR.ctxR T) (5 * τ + 3) W (x - j * Y.length) wx :=
    OccAt.shift hW hx (by omega) (by omega) (by omega) (by omega)
      (by
        conv_rhs => rw [show x = (x - j * Y.length) + j * Y.length by omega]
        rw [Nat.add_mul_mod_self_right])
  exact hno _ _ hxb ⟨by omega, by omega⟩

theorem span_all (hC : (RankR.ctxR T).Axioms) (hτ2 : 2 ≤ τ)
    {W Pre Y Post u : Wd m} {N p : ℕ}
    (hW : W = Pre ++ GapMid.pw Y N ++ Post) (hY : 0 < Y.length)
    (hp : Pre.length < p) (hN : p + 3 * Y.length ≤ Pre.length + N * Y.length)
    (ho0 : OccAt (RankR.ctxR T) (5 * τ + 3) W p u)
    (ho1 : OccAt (RankR.ctxR T) (5 * τ + 3) W (p + Y.length) u)
    (hspan : Y.length ≤ u.length)
    (h2v : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) W c w → Pre.length < c →
      c + w.length < Pre.length + N * Y.length → w.length < 2 * Y.length) :
    ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) W c w → Pre.length < c →
      c + w.length < Pre.length + N * Y.length → c % Y.length = p % Y.length := by
  intro c w hc h1 h2
  by_contra hne
  obtain ⟨c', hc', hlo, hhi⟩ := between_of_nonshift T hW hY hc h1 h2 (h2v c w hc h1 h2) hp hN hne
  obtain ⟨a, ha, hfa, -⟩ := ho0.root
  obtain ⟨b, hb, hfb, hθb⟩ := hc'.root
  have ov1 := OccAt.overlap hC ho0 hc' hlo ha hfa hb hfb
  have ov2 := OccAt.overlap hC hc' ho1 hhi hb hfb ha hfa
  rw [RankR.ctxR_τ] at ov1 ov2
  have m1 : (τ + 1) * min a.length b.length ≤ (τ + 1) * b.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  have m2 : (τ + 1) * min b.length a.length ≤ (τ + 1) * b.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  have e1 : (5 * τ + 3) * b.length = 2 * ((τ + 1) * b.length) + (3 * τ + 1) * b.length := by ring
  have := Nat.zero_le ((3 * τ + 1) * b.length)
  omega

theorem span_overhang (hC : (RankR.ctxR T).Axioms) {W u a : Wd m} {p v : ℕ} (hv : 0 < v)
    (ho0 : OccAt (RankR.ctxR T) (5 * τ + 3) W p u)
    (ho1 : OccAt (RankR.ctxR T) (5 * τ + 3) W (p + v) u)
    (ha : a ∈ (RankR.ctxR T).Root) (hfa : FracPower a u) : u.length < v + a.length := by
  have := S71c.OccAt.overlap_sameRoot hC ho0 ho1 (by omega) ha hfa hfa rfl
  omega

theorem zone_side (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) (hn : 36 * τ + 16 ≤ n)
    {W Pre Y Post u : Wd m} {N p M e : ℕ}
    (hW : W = Pre ++ GapMid.pw Y N ++ Post) (hY : Primitive Y) (hYR : Y ∉ (RankR.ctxR T).Root)
    (hM : 1 ≤ M) (hp : Pre.length < p)
    (hend : p + (M - 1) * Y.length + u.length < Pre.length + N * Y.length)
    (hocc : ∀ s, s < M → OccAt (RankR.ctxR T) (5 * τ + 3) W (p + s * Y.length) u)
    (hZ : p + 2 * Y.length ≤ e → 3 ≤ M → ZoneSide T W Pre.length e) :
    ∃ z, z ≤ 4 ∧ (∀ s, s < M → p + s * Y.length ≤ e → s < z) ∧
      (z = 4 → 4 ≤ M ∧ (RankR.ctxR T).WordHyp (5 * τ + 3) W ∧
        (∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) W c w → ¬ (p < c ∧ c < p + Y.length)) ∧
        ∃ (kind : Bool) (seq σ : List ℕ) (r : ℕ),
          (TState.ofWord (RankR.ctxR T) (5 * τ + 3) W).Cand (RankR.ctxR T) (RankR.thr n τ)
            RankR.mSeq kind seq σ ∧
          r + 4 < seq.length ∧ pt seq (r + 1) = p ∧ pt seq (r + 2) = p + Y.length ∧
          pt seq (r + 3) = p + 2 * Y.length ∧ pt seq (r + 4) = p + 3 * Y.length ∧
          RankR.mSeq (r + 2) = RankR.mSeq (r + 3) ∧ r % 2 = 1) := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T hn1 hτ hτn).1
  have hYl := hY.length_pos
  by_cases h : p + 2 * Y.length ≤ e ∧ 3 ≤ M
  swap
  · refine ⟨2, by omega, fun s hs hse => ?_, fun h4 => absurd h4 (by omega)⟩
    by_contra hs1
    have h5 : 2 * Y.length ≤ s * Y.length := Nat.mul_le_mul_right _ (by omega)
    exact h ⟨by omega, by omega⟩
  obtain ⟨K, hKM, hK1, hKc⟩ := coverA_core T hC hW hY hYR hM hp hend hocc (e := e)
    (fun _ => hZ h.1 h.2)
  have hKpos : 1 ≤ K := by
    by_contra hK0
    have hK0' : K = 0 := by omega
    have := hK1 (by omega)
    rw [hK0', Nat.zero_add, Nat.one_mul] at this
    omega
  have hcov := hKc hKpos
  have hK3 := CovWider.cover_le3_large T hn1 hτ hτn hn hcov
  refine ⟨K + 1, by omega, fun s hs hse => ?_, fun h4 => ?_⟩
  · by_contra hsK
    have h5 : (K + 1) * Y.length ≤ s * Y.length := Nat.mul_le_mul_right _ (by omega)
    have := hK1 (by omega)
    omega
  · have hK : 3 ≤ K := by omega
    obtain ⟨Pre', Post', Nw', kind, seq, σ, -, -, -, -, -, -, H, hc, -, -, -, r, hr, e1, e2, e3,
      e4, -, -, hm, hodd⟩ := Cnt3.late_a T hn1 hτ hτn hn (Cnt4.cover3_late T hn1 hτ hτn hn hcov hK)
    have hlab := TState.ofWord_sorted hC H
    have hsub := hc.common.consecutive
    have hs : seq.Pairwise (· < ·) := hlab.sublist hsub.sublist
    refine ⟨by omega, H, ?_, kind, seq, σ, r, hc, hr, e1, e2, e3, e4, hm, hodd⟩
    rintro c w hcw ⟨hc1, hc2⟩
    have hcl := OccAt.mem_labels hC H hcw
    have h0 : pt seq 0 ≤ c := by
      have := pt_le hs (show 0 ≤ r + 1 by omega) (show r + 1 < seq.length by omega)
      omega
    have h1 : c ≤ pt seq (seq.length - 1) := by
      have := pt_le hs (show r + 2 ≤ seq.length - 1 by omega) (by omega)
      omega
    obtain ⟨j, hj, hpj⟩ := exists_pt_of_between hsub hlab (by omega) hcl h0 h1
    have g1 : r + 1 < j := lt_of_pt_lt hs (by omega) (by rw [hpj, e1]; exact hc1)
    have g2 : j < r + 2 := lt_of_pt_lt hs hj (by rw [hpj, e2]; exact hc2)
    omega

theorem mirror_occ (hC : (RankR.ctxR T).Axioms) {W w' : Wd m} {c' : ℕ}
    (h : OccAt (RankR.ctxR T) (5 * τ + 3) (winv (RankR.ctxR T).inv W) c' w') :
    OccAt (RankR.ctxR T) (5 * τ + 3) W (W.length - c' - w'.length)
      (winv (RankR.ctxR T).inv w') := by
  have := occAt_winv T hC h
  rwa [winv_winv hC.inv_inv, winv_length] at this

theorem mirror_window {W Pre Y Post : Wd m} {N : ℕ} (hW : W = Pre ++ GapMid.pw Y N ++ Post) :
    winv (RankR.ctxR T).inv W = winv (RankR.ctxR T).inv Post ++
      GapMid.pw (winv (RankR.ctxR T).inv Y) N ++ winv (RankR.ctxR T).inv Pre := by
  rw [hW, winv_append, winv_append, winv_pw]; simp only [List.append_assoc]

end Gen

end BurnsideOdd.Shifts12
