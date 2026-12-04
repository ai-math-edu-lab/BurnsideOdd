import BurnsideOdd.Sp12C
import BurnsideOdd.ThickWide
import BurnsideOdd.L718

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12C

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls

theorem infix_append_split {α : Type*} {x A E : List α} (h : x <:+: A ++ E) :
    ∃ x₁ x₂, x = x₁ ++ x₂ ∧ x₁ <:+: A ∧ x₂ <:+: E := by
  obtain ⟨s, t, hst⟩ := h
  rcases List.append_eq_append_iff.mp hst with ⟨a', hA, ht⟩ | ⟨c', hsx, hE⟩
  · exact ⟨x, [], by simp, ⟨s, a', hA.symm⟩, List.nil_infix⟩
  · rcases List.append_eq_append_iff.mp hsx with ⟨a'', hA, hx⟩ | ⟨c'', hs, hc⟩
    · exact ⟨a'', c', hx, ⟨s, [], by rw [List.append_nil]; exact hA.symm⟩,
        ⟨[], t, by rw [hE, List.nil_append]⟩⟩
    · exact ⟨[], x, by simp, List.nil_infix, ⟨c'', t, by rw [hE, hc]⟩⟩

theorem pw_comm_shift {α : Type*} (a₀ a₁ : List α) (mm : ℕ) :
    GapMid.pw (a₀ ++ a₁) mm ++ a₀ = a₀ ++ GapMid.pw (a₁ ++ a₀) mm := by
  induction mm with
  | zero => simp [GapMid.pw]
  | succ mm ih =>
    rw [GapMid.pw_succ, List.append_assoc, ih, GapMid.pw_succ]
    simp only [List.append_assoc]

theorem z_le {z : ℕ → ℕ} {v : ℕ} (hz : ∀ j, z (j+1) = z j + v) {i j : ℕ} (h : i ≤ j) :
    z i ≤ z j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [hz]; omega

theorem count_left {z : ℕ → ℕ} {v ℓ q s₀ c N : ℕ} (hz : ∀ j, z (j+1) = z j + v) (hℓv : ℓ ≤ v)
    (hq : q ≤ z 0) (hN : 2 ≤ N)
    (nS0 : ∀ j, j ≤ N → s₀ ≤ z j → z j + ℓ ≤ c → False)
    (fL : q < s₀ → ∀ i, i + 1 ≤ N → q ≤ z i → z (i+1) + ℓ ≤ s₀ → False) :
    ∃ j₁, c ≤ z j₁ ∧ j₁ ≤ 3 ∧ (c < q → j₁ = 0) ∧ (s₀ ≤ z 1 → j₁ ≤ 2) ∧
      (j₁ = 3 → q < s₀ ∧ z 0 + ℓ ≤ s₀) := by
  have e1 : z 1 = z 0 + v := hz 0
  have e2 : z 2 = z 1 + v := hz 1
  have e3 : z 3 = z 2 + v := hz 2
  by_cases h0 : c ≤ z 0
  · exact ⟨0, h0, by omega, fun _ => rfl, fun _ => by omega, fun h => absurd h (by omega)⟩
  by_cases h1 : c ≤ z 1
  · exact ⟨1, h1, by omega, fun h => by omega, fun _ => by omega, fun h => absurd h (by omega)⟩
  have a0 : z 0 < s₀ := by
    by_contra hh
    exact nS0 0 (by omega) (by omega) (by omega)
  by_cases h2 : c ≤ z 2
  · exact ⟨2, h2, by omega, fun h => by omega, fun _ => by omega, fun h => absurd h (by omega)⟩
  have a1 : z 1 < s₀ := by
    by_contra hh
    exact nS0 1 (by omega) (by omega) (by omega)
  by_cases h3 : c ≤ z 3
  · exact ⟨3, h3, le_rfl, fun h => by omega, fun h => by omega, fun _ => ⟨by omega, by omega⟩⟩
  have a2 : z 2 < s₀ := by
    by_contra hh
    exact nS0 2 (by omega) (by omega) (by omega)
  exact (fL (by omega) 0 (by omega) hq (by simp only [Nat.zero_add]; omega)).elim

theorem count_right {z : ℕ → ℕ} {v ℓ s₁ b s₃ e N : ℕ} (hz : ∀ j, z (j+1) = z j + v)
    (hℓv : ℓ ≤ v) (hend : z N + ℓ ≤ e)
    (nE : ∀ j, j ≤ N → s₁ ≤ z j → z j + ℓ ≤ b → False)
    (nS1 : ∀ j, j ≤ N → b ≤ z j → z j + ℓ ≤ s₃ → False)
    (fR : s₃ < e → ∀ i, i + 1 ≤ N → s₃ ≤ z i → z (i+1) + ℓ ≤ e → False)
    {i : ℕ} (hi : i ≤ N) (hs : s₁ < z i + ℓ) :
    N < i + 4 ∧ (e ≤ s₃ → N < i + 2) ∧ (i + 3 = N → s₃ < e ∧ s₃ ≤ z N) := by
  have e1 : z (i+1) = z i + v := hz i
  have e2 : z (i+2) = z (i+1) + v := hz (i+1)
  have e3 : z (i+3) = z (i+2) + v := hz (i+2)
  have r1 : i + 1 ≤ N → b < z (i+1) + ℓ := by
    intro h
    by_contra hh
    exact nE (i+1) h (by omega) (by omega)
  have r2 : i + 2 ≤ N → s₃ < z (i+2) + ℓ := by
    intro h
    have h1 := r1 (by omega)
    by_contra hh
    exact nS1 (i+2) h (by omega) (by omega)
  have mono : ∀ j, j ≤ N → z j + ℓ ≤ e := fun j hj => by
    have := z_le hz hj; omega
  have p2 : e ≤ s₃ → N < i + 2 := by
    intro he
    by_contra hh
    have h2 := r2 (by omega)
    have h3 := mono (i+2) (by omega)
    omega
  refine ⟨?_, p2, ?_⟩
  · by_contra hh
    have h2 := r2 (by omega)
    by_cases he : e ≤ s₃
    · have := p2 he; omega
    · exact fR (by omega) (i+3) (by omega) (by omega) (mono (i+4) (by omega))
  · intro h
    have h2 := r2 (by omega)
    by_cases he : e ≤ s₃
    · have := p2 he; omega
    · have e4 : z N = z (i+3) := by rw [← h]
      exact ⟨by omega, by omega⟩

theorem prefix_scan {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)
    (hτ : 5 ≤ τ) (hodd : n % 2 = 1) (hn : 36*τ+17 ≤ n) (hk : 1 ≤ k)
    (hT : T.toTower.RelSpecUpTo k)
    {A B A'' E : Wd m} (inst : Inst T (tieCR T) dec A B A'' E []) :
    A'' ++ E ++ [] ∈ S47.SCan (ctxR T) ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ)) := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨⟨hA, -, hpA, -, hE, hZ⟩, -, -⟩ := inst
  refine ⟨by rw [ctxR_Can]; exact hZ, ?_⟩
  have hlam := N37.S.P719.Can_sub_lam_H T (tieCR T) dec
    (N37.hyp_tieCRB T (by omega) (by omega) hodd hT) hA
  intro c hc x hx hf
  rw [List.append_nil] at hx
  obtain ⟨x₁, x₂, rfl, h1, h2⟩ := infix_append_split hx
  have b1 : (x₁.length : ℚ) ≤ ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1) * c.length :=
    hlam.2 c hc x₁ (h1.trans hpA.isInfix)
      (S71.fracPower_infix hf (List.prefix_append x₁ x₂).isInfix)
  have b2 : x₂.length < τ * c.length := by
    by_contra hh
    push Not at hh
    obtain ⟨c', hc', -, hpre⟩ := TwoWide.pow_prefix_len hC hc
      (S71.fracPower_infix hf (List.suffix_append x₁ x₂).isInfix) (N := τ) hh
    exact E_noPow T hk (by omega) hC hE hc' (hpre.isInfix.trans h2)
  have b2' : (x₂.length : ℚ) ≤ (τ : ℚ) * c.length := by exact_mod_cast b2.le
  have hn' : ((36*τ+17 : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have ed : (((11*τ+5 : ℕ)) : ℚ) = 11*(τ : ℚ)+5 := by push_cast; ring
  push_cast at hn'
  rw [ed, List.length_append, Nat.cast_add]
  have key : ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1) * c.length + (τ : ℚ) * c.length ≤
      ((n : ℚ) - (11 * (τ : ℚ) + 5)) * c.length := by
    have e : ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1) * c.length + (τ : ℚ) * c.length =
        ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1 + τ) * c.length := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  linarith

section Window

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem frac_short (hC : (ctxR T).Axioms) {V a₀ a₁ G : Wd m} {kr mm : ℕ} (nr : NonRoot T V)
    (data : R78Data T V a₀ a₁ G kr mm) {C : Wd m} {q t t' N : ℕ}
    (win : S71d.seg C q (q + N * V.length) = GapMid.pw V N)
    (hqt : q ≤ t) (htt : t ≤ t') (ht' : t' ≤ q + N * V.length) (hlen : q + N * V.length ≤ C.length)
    (frac : ∃ b ∈ (ctxR T).Root, FracPower b (S71d.seg C t t')) :
    t' - t < V.length + τ * (a₀ ++ a₁).length := by
  obtain ⟨b, hb, hf⟩ := frac
  have hpX : FracPower V (S71d.seg C t t') := by
    apply S71.fracPower_infix (show FracPower V (GapMid.pw V N) from ⟨N, List.infix_refl _⟩)
    rw [← win]
    exact S71d.seg_sub C hqt ht'
  have hVR : V ∉ (ctxR T).Root := fun h => nr.2.2.2 ((RankR.mem_root T).1 h)
  have hak : (List.replicate (ctxR T).τ (a₀ ++ a₁)).flatten <:+: V.rotate kr := by
    rw [ctxR_τ, data.2.2.2.1]
    exact (pw_infix_of_le (a₀ ++ a₁) data.2.2.1 a₀).trans (List.prefix_append _ _).isInfix
  have h := S71b.frac_window_lt hC nr.1 hVR data.1 hak hb hpX hf
  rw [ctxR_τ, GapMid.length_seg C htt (by omega)] at h
  exact h

theorem nogap_contra (hC : (ctxR T).Axioms) (hτ : 4 ≤ τ) {V a₀ a₁ : Wd m} {kr mm : ℕ}
    (nr : NonRoot T V) (data : R78Data T V a₀ a₁ [] kr mm) {C : Wd m} {q s₀ s₃ N : ℕ}
    (hN : 2 ≤ N)
    (win : S71d.seg C q (q + N * V.length) = GapMid.pw V N) (hlen : q + N * V.length ≤ C.length)
    (hl : q + kr % V.length + V.length ≤ s₀) (hs₀ : s₀ ≤ q + N * V.length)
    (fl : ∃ b ∈ (ctxR T).Root, FracPower b (S71d.seg C q s₀))
    (hs₃ : s₃ ≤ q + kr % V.length + (N-2) * V.length)
    (fr : ∃ b ∈ (ctxR T).Root, FracPower b (S71d.seg C s₃ (q + N * V.length))) : False := by
  have D := Loc4.patD_rotV T hC nr data
  obtain ⟨ha, ha₁, hmm, hrot, -⟩ := data
  have hVl : 0 < V.length := nr.1.length_pos
  have hd : kr % V.length < V.length := Nat.mod_lt _ hVl
  have hYw : V.rotate kr = GapMid.pw (a₀ ++ a₁) mm ++ a₀ := by rw [hrot, List.append_nil]
  have hYdt : V.rotate kr = V.drop (kr % V.length) ++ V.take (kr % V.length) :=
    List.rotate_eq_drop_append_take_mod
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have hap : 0 < (a₀ ++ a₁).length := (hC.root_primitive _ ha).length_pos
  have hYlen : (V.rotate kr).length = mm * (a₀ ++ a₁).length + a₀.length := by
    rw [hYw, List.length_append, GapMid.length_pw]
  have hτp : 4 * (a₀ ++ a₁).length ≤ mm * (a₀ ++ a₁).length :=
    Nat.mul_le_mul_right _ (by omega)
  have htl : (V.take (kr % V.length)).length = kr % V.length := by rw [List.length_take]; omega
  have hw : GapMid.pw V N = V.take (kr % V.length) ++ GapMid.pw (V.rotate kr) (N-1) ++
      V.drop (kr % V.length) := by
    have := GapMid.pw_rotate V kr (N-1)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hqN : q ≤ q + N * V.length := Nat.le_add_right _ _
  have haMid : a₁ ++ a₀ ∈ (ctxR T).Root := by
    have := hC.root_rotate (a₀ ++ a₁) ha a₀.length
    rwa [List.rotate_append_length_eq] at this
  have hwin1 : S71d.seg C q (q + N * V.length) =
      (V.take (kr % V.length) ++ V.rotate kr) ++
        (GapMid.pw (V.rotate kr) (N-2) ++ V.drop (kr % V.length)) := by
    rw [win, hw, show N - 1 = (N-2) + 1 by omega, GapMid.pw_succ]
    simp only [List.append_assoc]
  obtain ⟨left1, -⟩ := GapMid.seg_split C (V.take (kr % V.length) ++ V.rotate kr) _ hqN hlen hwin1
  rw [List.length_append, htl, yl] at left1
  obtain ⟨b, hb, hfb⟩ := fl
  have fb1 : FracPower b (V.take (kr % V.length) ++ V.rotate kr) := by
    rw [← left1]
    exact S71.fracPower_infix hfb (S71d.seg_sub C le_rfl (by omega))
  have hdl : kr % V.length < 2 * (a₀ ++ a₁).length := by
    by_contra hh
    push Not at hh
    have suf2 : (a₁ ++ a₀) ++ (a₁ ++ a₀) <:+ V.rotate kr := by
      rw [hYw, pw_comm_shift, show mm = (mm - 2) + 1 + 1 by omega, GapMid.pw_succ',
        GapMid.pw_succ']
      exact ⟨a₀ ++ GapMid.pw (a₁ ++ a₀) (mm-2), by simp only [List.append_assoc]⟩
    have sufT : V.take (kr % V.length) <:+ V.rotate kr := ⟨V.drop (kr % V.length), hYdt.symm⟩
    have s2T : (a₁ ++ a₀) ++ (a₁ ++ a₀) <:+ V.take (kr % V.length) :=
      List.suffix_of_suffix_length_le suf2 sufT (by simp only [List.length_append] at hh ⊢; omega)
    obtain ⟨t, ht⟩ := s2T
    have h46 : ∀ k', ¬ (List.replicate τ (a₁ ++ a₀)).flatten <:+: b.rotate k' := fun k' h =>
      hC.cor_4_6 (a₁ ++ a₀) haMid (b.rotate k') (hC.root_rotate b hb k') (by rw [ctxR_τ]; exact h)
    apply S71b.tail_left (a₀ := a₀) (a₁ := a₁) (B := b) (τ := τ) (m := mm)
      (hC.root_primitive _ ha) ha₁ (by have := D.prim; rwa [hYw] at this) hτ hmm
      (hC.root_primitive b hb) h46 fb1
    refine ⟨t, [], ?_⟩
    rw [← ht, hYw]
    simp only [GapMid.pw, List.append_assoc, List.append_nil]
  have hwin2 : S71d.seg C q (q + N * V.length) =
      (V.take (kr % V.length) ++ GapMid.pw (V.rotate kr) (N-2)) ++
        (V.rotate kr ++ V.drop (kr % V.length)) := by
    rw [win, hw, show N - 1 = (N-2) + 1 by omega, GapMid.pw_succ']
    simp only [List.append_assoc]
  obtain ⟨-, right1⟩ := GapMid.seg_split C _ (V.rotate kr ++ V.drop (kr % V.length)) hqN hlen hwin2
  rw [List.length_append, htl, GapMid.length_pw, yl] at right1
  obtain ⟨b', hb', hfb'⟩ := fr
  have fb2 : FracPower b' (V.rotate kr ++ V.drop (kr % V.length)) := by
    rw [← right1]
    exact S71.fracPower_infix hfb' (S71d.seg_sub C (by omega) le_rfl)
  have hdr : V.length - kr % V.length < 2 * (a₀ ++ a₁).length := by
    by_contra hh
    push Not at hh
    have pre2 : (a₀ ++ a₁) ++ (a₀ ++ a₁) <+: V.rotate kr := by
      rw [hYw, show mm = (mm - 2) + 1 + 1 by omega, GapMid.pw_succ, GapMid.pw_succ]
      exact ⟨GapMid.pw (a₀ ++ a₁) (mm-2) ++ a₀, by simp only [List.append_assoc]⟩
    have preD : V.drop (kr % V.length) <+: V.rotate kr := ⟨V.take (kr % V.length), hYdt.symm⟩
    have p2D : (a₀ ++ a₁) ++ (a₀ ++ a₁) <+: V.drop (kr % V.length) :=
      List.prefix_of_prefix_length_le pre2 preD (by
        simp only [List.length_append, List.length_drop] at hh ⊢; omega)
    obtain ⟨t, ht⟩ := p2D
    have h46 : ∀ k', ¬ (List.replicate τ (a₀ ++ a₁)).flatten <:+: b'.rotate k' := fun k' h =>
      hC.cor_4_6 (a₀ ++ a₁) ha (b'.rotate k') (hC.root_rotate b' hb' k') (by rw [ctxR_τ]; exact h)
    apply S71b.tail_right (a := a₀ ++ a₁) (a₀ := a₀) (B := b') (τ := τ) (m := mm)
      (hC.root_primitive _ ha) (List.prefix_append a₀ a₁)
      (by rcases a₁ with _ | ⟨x, xs⟩
          · exact absurd rfl ha₁
          · simp only [List.length_append, List.length_cons]; omega)
      (by have := D.prim; rwa [hYw] at this) hτ hmm (hC.root_primitive b' hb') h46 fb2
    refine ⟨[], t, ?_⟩
    rw [← ht, hYw]
    simp only [GapMid.pw, List.append_assoc, List.nil_append]
  omega

end Window

section Prefix

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem prefix_excluded (hτ : 12 ≤ τ) (hodd : n % 2 = 1) (hn : 36*τ+17 ≤ n) (hk : 1 ≤ k)
    (hT : T.toTower.RelSpecUpTo k)
    {A B A'' E V a₀ a₁ G L R : Wd m} {kr mm : ℕ}
    (pre : Pre T (tieCR T) dec A B A'' E [] V a₀ a₁ G kr mm τ L R)
    (choice : τ + 1 ≤ mm ∨ Tight T V) : False := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have scan := prefix_scan T dec (by omega) hodd hn hk hT pre.1
  obtain ⟨X,L₀,M,R₀,s₀,s₃,pp,qq,S₀,S₁,win,-⟩ := win_data T dec (by omega) hodd hn hT pre
  obtain ⟨fw,stE,-,leftFl,rightBound,rightFrac,leftFrac,-⟩ := win
  obtain ⟨eX, -, -, anc'⟩ := fw.2.2.2.2.2.1
  have hLMR : L₀ = A'' ∧ M = E ∧ R₀ = [] := by
    rcases anc' with ⟨-,h1,h2,h3⟩ | ⟨bad,-⟩
    · exact ⟨h1,h2,h3⟩
    · exact absurd scan bad
  obtain ⟨h1,h2,h3⟩ := hLMR
  subst L₀
  subst M
  subst R₀
  subst X
  obtain ⟨inst,nr,data,word,-,-,can,noLong⟩ := id fw
  have hκ : ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ)) + ((7*τ+4 : ℕ) : ℚ) ≤ n := by
    have : ((7*τ+4 : ℕ) : ℚ) ≤ ((11*τ+5 : ℕ) : ℚ) := by exact_mod_cast (by omega)
    linarith
  have hVl : 0 < V.length := nr.1.length_pos
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have eqY : V.rotate kr = w0 a₀ a₁ mm ++ G := data.2.2.2.1
  have hap : 0 < (a₀ ++ a₁).length := (hC.root_primitive _ data.1).length_pos
  have wlen : (w0 a₀ a₁ mm).length = mm * (a₀ ++ a₁).length + a₀.length := by
    simp only [w0, List.length_append, GapMid.length_pw]
  have wle : (w0 a₀ a₁ mm).length ≤ V.length := by
    have h : (V.rotate kr).length = (w0 a₀ a₁ mm).length + G.length := by
      rw [eqY]; exact List.length_append
    omega
  have hτmm : τ * (a₀ ++ a₁).length ≤ mm * (a₀ ++ a₁).length :=
    Nat.mul_le_mul_right _ data.2.2.1
  have wpos : 0 < (w0 a₀ a₁ mm).length := by
    have := Nat.mul_le_mul_right (a₀ ++ a₁).length (show 1 ≤ τ by omega); omega
  have pin : GapMid.pw (a₀ ++ a₁) τ <:+: w0 a₀ a₁ mm := pw_infix_of_le (a₀ ++ a₁) data.2.2.1 a₀
  have Zlen : (A'' ++ E ++ []).length = A''.length + E.length := by simp
  obtain ⟨hs03,hs3C,hpq,hqZ,stretch,side0,side1,-,-⟩ := stE.1
  have parts : S71d.seg (Cw T dec A'' E []) s₀ s₃ =
      S₀ ++ (S71d.seg (A'' ++ E ++ []) pp qq ++ S₁) := by
    simpa only [List.append_assoc] using stretch
  obtain ⟨first,rest⟩ := GapMid.seg_split _ S₀ _ hs03 hs3C parts
  have oldLen := GapMid.length_seg (A'' ++ E ++ []) hpq hqZ
  have stretchLen := GapMid.length_seg _ hs03 hs3C
  rw [parts, List.length_append, List.length_append, oldLen] at stretchLen
  obtain ⟨c, hc⟩ : ∃ c, c = s₀ + S₀.length := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = c + (qq - pp) := ⟨_, rfl⟩
  rw [← hc] at first rest
  have cs : c ≤ s₃ := by omega
  obtain ⟨old,last⟩ := GapMid.seg_split _ (S71d.seg (A'' ++ E ++ []) pp qq) S₁ cs hs3C rest
  rw [oldLen, ← hb] at old last
  have bC : b ≤ (Cw T dec A'' E []).length := by omega
  have cb : c ≤ b := by omega
  have eqEnd : pp + (b - c) = qq := by omega
  have align : ∀ i l, c ≤ i → i + l ≤ b →
      S71d.seg (Cw T dec A'' E []) i (i + l) =
        S71d.seg (A'' ++ E ++ []) (pp + (i - c)) (pp + (i - c) + l) := fun i l lo hi =>
    L718.seg_aligned bC cb (by rw [eqEnd]; exact hqZ) (by rw [eqEnd]; exact old) lo hi
  obtain ⟨s₁, cut₁⟩ : ∃ s₁, s₁ = s₀ + (S₀.length + (WinLow.cut1 A'' pp qq - pp)) := ⟨_, rfl⟩
  have hcut : WinLow.cut1 A'' pp qq = max pp (min A''.length qq) := rfl
  have s1b : c ≤ s₁ ∧ s₁ ≤ b := by rw [hcut] at cut₁; omega
  have decomp := P719.decomp (Cw T dec A'' E []) A'' []
  change P719.dM (Cw T dec A'' E []) A'' [] = _ at word
  rw [word] at decomp
  have whole : Cw T dec A'' E [] = (P719.lcp (Cw T dec A'' E []) A'' ++ L) ++ GapMid.pw V τ ++
      (R ++ P719.dQ (Cw T dec A'' E []) A'' []) := by
    simpa only [List.append_assoc] using decomp
  have winSpell : S71d.seg (Cw T dec A'' E []) (q0 T dec A'' E [] L)
      (q0 T dec A'' E [] L + τ * V.length) = GapMid.pw V τ := by
    apply S71d.seg_eq whole <;> simp [q0, off, Cw, GapMid.length_pw]
  have hCq : q0 T dec A'' E [] L + τ * V.length ≤ (Cw T dec A'' E []).length := by
    have hl := congrArg List.length whole
    simp only [List.length_append, GapMid.length_pw] at hl
    have hq0 : q0 T dec A'' E [] L = (P719.lcp (Cw T dec A'' E []) A'').length + L.length := rfl
    omega
  have word' : P719.mid (rankData T (tieCR T) dec) A'' E [] = L ++ GapMid.pw V (τ-1+1) ++ R := by
    rw [Nat.sub_add_cancel (by omega)]; exact word
  obtain ⟨U,W₀,frame,offset⟩ := CoreWide.block_of_midWide T dec kr hVl word'
  have op : U.length = q0 T dec A'' E [] L + kr % V.length := offset
  have rm := Nat.mod_lt kr hVl
  have spellAt : ∀ j K, j + K + 1 ≤ τ - 1 →
      S71d.seg (Cw T dec A'' E []) (U.length + j * V.length)
        (U.length + j * V.length + (Pat (V.rotate kr) (w0 a₀ a₁ mm) K).length) =
          Pat (V.rotate kr) (w0 a₀ a₁ mm) K := by
    intro j K h
    obtain ⟨S, hS, hl⟩ := CoreWide.core_word frame eqY h
    have e := GapMid.seg_eq hS
    rwa [hl, yl] at e
  have wAt : ∀ j, j + 1 ≤ τ - 1 →
      S71d.seg (Cw T dec A'' E []) (U.length + j * V.length)
        (U.length + j * V.length + (w0 a₀ a₁ mm).length) = w0 a₀ a₁ mm := by
    intro j h
    have e := spellAt j 0 (by omega)
    rwa [GapMid.pat_zero] at e
  have lenPat : ∀ K, (Pat (V.rotate kr) (w0 a₀ a₁ mm) K).length =
      K * V.length + (w0 a₀ a₁ mm).length := fun K => by rw [length_pat, yl]
  have zz : ∀ i j, (i + j) * V.length = i * V.length + j * V.length := fun i j => Nat.add_mul i j _
  have hsplit : (τ - 2) * V.length + 2 * V.length = τ * V.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have h2v : 2 * V.length ≤ τ * V.length := Nat.mul_le_mul_right _ (by omega)
  have noW : ∀ S' : Wd m, SideBit T S' → ¬ w0 a₀ a₁ mm <:+: S' := by
    intro S' hS' hsub
    rcases hS' with rfl | ⟨D', hD', hSD⟩
    · have := hsub.length_le; simp only [List.length_nil] at this; omega
    · exact side_noPow T hC hD' hSD data.1 (pin.trans hsub)
  have nS0 : ∀ j, j ≤ τ - 2 → s₀ ≤ U.length + j * V.length →
      U.length + j * V.length + (w0 a₀ a₁ mm).length ≤ c → False := by
    intro j hj h1 h2
    apply noW S₀ side0
    rw [← wAt j (by omega), ← first]
    exact S71d.seg_sub _ h1 h2
  have nS1 : ∀ j, j ≤ τ - 2 → b ≤ U.length + j * V.length →
      U.length + j * V.length + (w0 a₀ a₁ mm).length ≤ s₃ → False := by
    intro j hj h1 h2
    apply noW S₁ side1
    rw [← wAt j (by omega), ← last]
    exact S71d.seg_sub _ h1 h2
  have hE_seg : S71d.seg (A'' ++ E ++ []) A''.length (A''.length + E.length) = E :=
    GapMid.seg_eq rfl
  have nE : ∀ j, j ≤ τ - 2 → s₁ ≤ U.length + j * V.length →
      U.length + j * V.length + (w0 a₀ a₁ mm).length ≤ b → False := by
    intro j hj h1 h2
    have al := align (U.length + j * V.length) (w0 a₀ a₁ mm).length (by omega) h2
    rw [wAt j (by omega)] at al
    have sub : S71d.seg (A'' ++ E ++ []) (pp + (U.length + j * V.length - c))
        (pp + (U.length + j * V.length - c) + (w0 a₀ a₁ mm).length) <:+: E := by
      have h := S71d.seg_sub (A'' ++ E ++ []) (i := A''.length) (j := A''.length + E.length)
        (i' := pp + (U.length + j * V.length - c))
        (j' := pp + (U.length + j * V.length - c) + (w0 a₀ a₁ mm).length)
        (by rw [hcut] at cut₁; omega) (by omega)
      rwa [hE_seg] at h
    have hw' : w0 a₀ a₁ mm <:+: E := by rw [al]; exact sub
    exact E_noPow T hk (by omega) hC inst.1.2.2.2.2.1 data.1 (pin.trans hw')
  have fshort : ∀ t t', q0 T dec A'' E [] L ≤ t → t ≤ t' →
      t' ≤ q0 T dec A'' E [] L + τ * V.length →
      (∃ b' ∈ (ctxR T).Root, FracPower b' (S71d.seg (Cw T dec A'' E []) t t')) →
      t' - t < V.length + τ * (a₀ ++ a₁).length := fun t t' h1 h2 h3 hf =>
    frac_short T hC nr data winSpell h1 h2 h3 hCq hf
  have fL : q0 T dec A'' E [] L < s₀ → ∀ i, i + 1 ≤ τ - 2 →
      q0 T dec A'' E [] L ≤ U.length + i * V.length →
      U.length + (i+1) * V.length + (w0 a₀ a₁ mm).length ≤ s₀ → False := by
    intro late i hi h1 h2
    obtain ⟨b', hb', hf⟩ := leftFrac late
    have e1 := zz i 1
    have h := fshort (U.length + i * V.length) (U.length + (i+1) * V.length + (w0 a₀ a₁ mm).length)
      h1 (by omega) (by omega)
      ⟨b', hb', S71.fracPower_infix hf (S71d.seg_sub _ h1 h2)⟩
    omega
  have fR : s₃ < q0 T dec A'' E [] L + τ * V.length → ∀ i, i + 1 ≤ τ - 2 →
      s₃ ≤ U.length + i * V.length →
      U.length + (i+1) * V.length + (w0 a₀ a₁ mm).length ≤ q0 T dec A'' E [] L + τ * V.length →
      False := by
    intro inside i hi h1 h2
    obtain ⟨b', hb', hf⟩ := rightFrac inside.le
    have e1 := zz i 1
    have h := fshort (U.length + i * V.length) (U.length + (i+1) * V.length + (w0 a₀ a₁ mm).length)
      (by omega) (by omega) h2
      ⟨b', hb', S71.fracPower_infix hf (S71d.seg_sub _ h1 h2)⟩
    omega
  have hz : ∀ j, (fun j => U.length + j * V.length) (j+1) =
      (fun j => U.length + j * V.length) j + V.length := fun j => by
    simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  have hend : (fun j => U.length + j * V.length) (τ - 2) + (w0 a₀ a₁ mm).length ≤
      q0 T dec A'' E [] L + τ * V.length := by
    simp only; omega
  obtain ⟨j₁, hj₁c, hj₁3, hj₁clip, hj₁z1, hj₁bad⟩ :=
    count_left (z := fun j => U.length + j * V.length) (q := q0 T dec A'' E [] L) (N := τ - 2)
      hz wle (by simp only [Nat.zero_mul, Nat.add_zero]; omega) (by omega) nS0 fL
  try simp only at hj₁c hj₁z1 hj₁bad
  have right : ∀ i, i ≤ τ - 2 → s₁ < U.length + i * V.length + (w0 a₀ a₁ mm).length →
      τ - 2 < i + 4 ∧ (q0 T dec A'' E [] L + τ * V.length ≤ s₃ → τ - 2 < i + 2) ∧
        (i + 3 = τ - 2 → s₃ < q0 T dec A'' E [] L + τ * V.length ∧
          s₃ ≤ U.length + (τ - 2) * V.length) := fun i hi hs =>
    count_right (z := fun j => U.length + j * V.length) hz wle hend nE nS1 fR hi hs
  have guard : c < s₁ → ∃ P u S, Turned T (tieCR T) (A'' ++ E ++ []) P u S ∧
      P.length + u.length ≤ pp := by
    intro h
    have ppL : pp < A''.length := by rw [hcut] at cut₁; omega
    have ppq : pp < qq := by rw [hcut] at cut₁; omega
    obtain ⟨P,u,S,E₂,tr,-,sideWord⟩ := stE.2 ppL ppq
    have su := congrArg List.length tr.1.1
    rw [sideWord] at su
    simp only [List.length_append, List.length_drop, List.length_nil] at su
    exact ⟨P,u,S,tr,by omega⟩
  have toZ : ∀ j l, 0 < l → c ≤ j → j + l ≤ s₁ →
      S71d.seg (Cw T dec A'' E []) j (j + l) =
        S71d.seg (A'' ++ E ++ []) (pp + (j - c)) (pp + (j - c) + l) ∧
      pp + (j - c) + l ≤ A''.length := by
    intro j l hl h1 h2
    refine ⟨align j l h1 (by omega), ?_⟩
    rw [hcut] at cut₁; omega
  have cap5 : τ + 1 ≤ mm → ∀ j, c ≤ U.length + j * V.length →
      U.length + (j+4) * V.length + (w0 a₀ a₁ mm).length ≤ s₁ → j + 4 ≤ τ - 2 → False := by
    intro thick j h1 h2 h3
    have e4 := zz j 4
    have lp := lenPat 4
    have D1 := Loc4H.patD1_rotV T hC nr data thick
    obtain ⟨al, hxe⟩ := toZ (U.length + j * V.length) (Pat (V.rotate kr) (w0 a₀ a₁ mm) 4).length
      (by omega) h1 (by omega)
    obtain ⟨P,u,S,tr,hPu⟩ := guard (by omega)
    have text := al.symm.trans (spellAt j 4 (by omega))
    have hxZ : pp + (U.length + j * V.length - c) + (Pat (V.rotate kr) (w0 a₀ a₁ mm) 4).length ≤
        (A'' ++ E ++ []).length := by omega
    have hPx : P.length + u.length ≤ pp + (U.length + j * V.length - c) := by omega
    have hno := L718.noLong_transfer T al (by omega) (by omega) (by omega)
      (show U.length + j * V.length + (Pat (V.rotate kr) (w0 a₀ a₁ mm) 4).length ≤
        q0 T dec A'' E [] L + τ * V.length by
          have := Nat.mul_le_mul_right V.length h3; rw [zz] at this; omega) noLong
    exact ThickWide.oldL4D T dec hT hodd (by omega) hn hκ (Z := A'' ++ E ++ []) (L₀ := A'') (M := E)
      (R₀ := []) rfl inst.1.1 inst.1.2.2.1 scan D1 tr hPx hxe
      (L718.eq_of_seg text hxZ) hno
  have cap7 : ∀ j, c ≤ U.length + j * V.length →
      U.length + (j+6) * V.length + (w0 a₀ a₁ mm).length ≤ s₁ → j + 6 ≤ τ - 2 → False := by
    intro j h1 h2 h3
    have e6 := zz j 6
    have lp := lenPat 6
    obtain ⟨al, hxe⟩ := toZ (U.length + j * V.length) (Pat (V.rotate kr) (w0 a₀ a₁ mm) 6).length
      (by omega) h1 (by omega)
    obtain ⟨P,u,S,tr,hPu⟩ := guard (by omega)
    have text := al.symm.trans (spellAt j 6 (by omega))
    have hxZ : pp + (U.length + j * V.length - c) + (Pat (V.rotate kr) (w0 a₀ a₁ mm) 6).length ≤
        (A'' ++ E ++ []).length := by omega
    have hPx : P.length + u.length ≤ pp + (U.length + j * V.length - c) := by omega
    have hno := L718.noLong_transfer T al (by omega) (by omega) (by omega)
      (show U.length + j * V.length + (Pat (V.rotate kr) (w0 a₀ a₁ mm) 6).length ≤
        q0 T dec A'' E [] L + τ * V.length by
          have := Nat.mul_le_mul_right V.length h3; rw [zz] at this; omega) noLong
    exact Sp718.Floor.N37.W.N37.S.L718.oldWindowL6 T dec hT hodd (by omega) hn hκ
      (L₀ := A'') (M := E) (R₀ := []) inst.1.1 inst.1.2.2.1 scan nr data tr hPx hxe
      (L718.eq_of_seg text hxZ) hno
  rcases choice with thick | tight
  ·
    by_cases fits : U.length + (j₁+4) * V.length + (w0 a₀ a₁ mm).length ≤ s₁
    · exact cap5 thick j₁ hj₁c fits (by omega)
    · have r := right (j₁+4) (by omega) (by omega)
      have j3 : j₁ = 3 := by omega
      obtain ⟨late, core0⟩ := hj₁bad j3
      obtain ⟨ins, s3le⟩ := r.2.2 (by omega)
      by_cases hG : G = []
      · subst hG
        have vl : (w0 a₀ a₁ mm).length = V.length := by
          rw [← yl, eqY, List.append_nil]
        exact nogap_contra T hC (by omega) nr data (N := τ) (by omega) winSpell hCq
          (by simp only [Nat.zero_mul, Nat.add_zero] at core0; omega) (by omega) (leftFrac late)
          (by omega) (rightFrac ins.le)
      · obtain ⟨S1, w1⟩ := CoreWide.pat_of_frame frame eqY (K := 1) (by omega)
        have g := CoreWide.gap_left T dec (by omega) hn fw thick hG (K := 1) le_rfl w1
          (t := q0 T dec A'' E [] L) (s := s₀) (by omega) (leftFrac late)
        have := hj₁z1 (by omega)
        omega
  ·
    have same := tight_mm T tight data
    subst mm
    by_cases anch : q0 T dec A'' E [] L ≤ c
    ·
      by_cases fits : U.length + (j₁+3) * V.length + (w0 a₀ a₁ τ).length ≤ s₁
      · have e3 := zz j₁ 3
        have lp := lenPat 3
        have hmono := Nat.mul_le_mul_right V.length (show j₁ + 3 ≤ τ - 2 by omega)
        rw [zz] at hmono
        exact CoreWide.left_at T dec hT hodd (by omega) hn (d := 11*τ+5) (by omega) tight fw stE
          cut₁ (spellAt j₁ 3 (by omega)) (by omega) (by omega) (by omega) (by omega)
      · have r := right (j₁+3) (by omega) (by omega)
        omega
    ·
      have j0 : j₁ = 0 := hj₁clip (by omega)
      subst j0
      by_cases fits : U.length + (0+6) * V.length + (w0 a₀ a₁ τ).length ≤ s₁
      · exact cap7 0 hj₁c fits (by omega)
      · have r := right 6 (by omega) (by simp only [Nat.zero_add] at fits; omega)
        omega

theorem prefixCase {m n τ : ℕ} (hτ : 12 ≤ τ) (hodd : n % 2 = 1) (hn : 36*τ+17 ≤ n) :
    PrefixCase m n τ := by
  intro k s A B A'' E B'' V a₀ a₁ G L R kr mm pre choice hpre
  obtain ⟨hB, -⟩ := hpre
  subst hB
  exact prefix_excluded s.val (s.val.dec (k+1)) hτ hodd hn (by omega) s.property.1 pre choice

theorem prefixCase12 {m n : ℕ} (hodd : n % 2 = 1) (hn : 449 ≤ n) : PrefixCase m n 12 :=
  prefixCase le_rfl hodd (by omega)

end Prefix

end BurnsideOdd.Sp12C
