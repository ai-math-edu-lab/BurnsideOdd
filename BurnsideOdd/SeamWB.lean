import BurnsideOdd.SeamW
import BurnsideOdd.Letter6C

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace P719a

open S47 S47h Ind RankR S71d Final

variable {m n τ k : ℕ}

theorem seam_dataW (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 5 ≤ τ) (d : ℕ) (hd : 9 * τ + 5 ≤ d)
    (hn : 2 * d + 20 * τ + 8 ≤ n) (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo k)
    {A B : Wd m} (hA : A ∈ (DF T).Can) (hB : B ∈ (DF T).Can) (hx : Through T A B ((n : ℚ) - d)) :
    ∃ X L₀ Mf R₀ r r' x y a : Wd m,
      X ∈ S47.SCan (ctxR T) ((n : ℚ) - d) ∧ X = L₀ ++ Mf ++ R₀ ∧
      (T.dec k A B).A' = L₀ ++ r ∧ (T.dec k A B).B' = r' ++ R₀ ∧ x <:+: r ∧ y <:+: r' ∧
      a ∈ (ctxR T).Root ∧ FracPower a x ∧ FracPower a y ∧
      ((n : ℚ) - d - 4 * τ) * a.length < (x.length : ℚ) + y.length ∧
      S47.Short (ctxR T) (2 * τ + d) Mf ∧
      WinB (ctxR T) ((ctxR T).S + (ctxR T).τ + 1) (5 * τ + d - 1) L₀ Mf R₀ ∧
      (DF T).can (A ++ B) = canRw T (tieCR T) X := by
  unfold Through at hx
  have H := hyp_tieCR T hτ (by omega) hodd hT
  have hnq : (2 * (d : ℚ) + 20 * τ + 8) ≤ n := by exact_mod_cast hn
  have hdq : (9 * (τ : ℚ) + 5) ≤ d := by exact_mod_cast hd
  have t0 : (5 : ℚ) ≤ τ := by exact_mod_cast hτ
  have hlam := P719.Can_sub_lam_H T (tieCR T) (T.dec k) H
  have hκ : (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 ≤ kapEQ n τ := by unfold kapEQ; linarith
  have hA' := S47.scan_mono hκ (hlam hA)
  have hB' := S47.scan_mono hκ (hlam hB)
  obtain ⟨hC0, hcl0, hS0⟩ := TowerFull.s47_hyps (setData T (D0 T)) (k + 1) (by omega)
    (sub_cast k) (by omega) (by omega) (by omega) (relSpec0 T)
  have hch0 := TowerFull.classifHigh_zero (setData T (D0 T)) (k + 1) τ (by omega) (sub_cast k)
    ((setData T (D0 T)).ih3At_of_relSpec (relSpec0 T) (sub_cast k) (by omega) (by omega))
    (by omega)
  have hC : (ctxR T).Axioms := hC0
  have hcl : S47.Classif (ctxR T) := hcl0
  have hS : (ctxR T).S ≤ (ctxR T).τ := hS0
  have hch : S47h.ClassifHigh (ctxR T) := hch0
  have i2 := comp_ih2 T (T.dec k) hτ (by omega)
  have hA0 : A ∈ (setData T (D0 T)).Can k := by rw [setData_Can_of_le T _ le_rfl]; exact i2 hA
  have hB0 : B ∈ (setData T (D0 T)).Can k := by rw [setData_Can_of_le T _ le_rfl]; exact i2 hB
  have hMid := (setData T (D0 T)).ih10 k (sub_cast k) A B hA0 hB0
  rw [setData_dec_of_le T _ le_rfl] at hMid
  obtain ⟨htri, eA, eB, -, ec⟩ := hMid
  have ec' : T.can k (A ++ B) = (T.dec k A B).A' ++ (T.dec k A B).D₃ ++ (T.dec k A B).B' := by
    rw [← ec, setData_can_of_le T _ le_rfl]
  have hZ : (ctxR T).can (A ++ B) = (T.dec k A B).A' ++ (T.dec k A B).D₃ ++ (T.dec k A B).B' := by
    rw [ctxR_can, ec']
  have hA₁ : (T.dec k A B).A' <+: A :=
    ⟨(T.dec k A B).D₁ ++ (T.dec k A B).X, by rw [← List.append_assoc]; exact eA.symm⟩
  have hC₁ : (T.dec k A B).B' <:+ B :=
    ⟨FreeGroup.invRev (T.dec k A B).X ++ (T.dec k A B).D₂, eB.symm⟩
  have hD : (ctxR T).Side (T.dec k A B).D₃ := ⟨_, _, _, htri, Or.inr (Or.inr rfl)⟩
  obtain ⟨hRS, -, -⟩ := S47h.lemma_4_70 hC hS (show 1 ≤ τ by omega) hcl hch (κ := kapEQ n τ)
    (m := 4 * τ) (by unfold kapEQ; show (n : ℚ) / 2 + τ ≤ _; linarith)
    (by unfold kapEQ; show _ + ((4 * τ : ℕ) : ℚ) ≤ (n : ℚ); push_cast; linarith)
    (show 3 * τ + 1 ≤ 4 * τ by omega) (show 2 * τ + 2 * τ ≤ 4 * τ by omega) hA' hB' hZ hA₁ hC₁ hD
  generalize hdec : T.dec k A B = dd at *
  set κ₀ : ℚ := (n : ℚ) - d with hκ₀
  have hZnot : dd.A' ++ ([] ++ dd.D₃) ++ dd.B' ∉ S47.SCan (ctxR T) κ₀ := by
    intro hst
    obtain ⟨c, hc', xa, xb, hxa, hxb, hf, hlt⟩ := hx
    obtain ⟨sa, hsa⟩ := hxa
    obtain ⟨tb, htb⟩ := hxb
    have hin : xa ++ dd.D₃ ++ xb <:+: dd.A' ++ ([] ++ dd.D₃) ++ dd.B' :=
      ⟨sa, tb, by rw [← hsa, ← htb]; simp⟩
    have hb := hst.2 c hc' _ hin hf
    linarith
  have hθ : ∀ b, S47h.thr (ctxR T) (kapEQ n τ) (4 * τ) b ≤ κ₀ := by
    intro b
    cases b <;> simp only [S47h.thr, S47.eps, ctxR_τ, Bool.false_eq_true, ↓reduceIte] <;>
      (unfold kapEQ; push_cast; linarith)
  have hθ2 : kapEQ n τ + S47.eps (ctxR T) ≤ κ₀ := by
    simp only [S47.eps, ctxR_τ]; unfold kapEQ; linarith
  have hκ1 : ((ctxR T).τ : ℚ) + 1 ≤ κ₀ := by rw [ctxR_τ]; linarith
  have hQ0 : S47.Short (ctxR T) (4 * τ) ([] ++ dd.D₃) := by
    rw [List.nil_append]
    exact (S47.side_short hC hD).mono (by rw [ctxR_S]; omega)
  obtain ⟨Y, X, P, w, S, a, v, x, y, Q, L, R, t, -, hw, hL, hR, hLA, hRB, hQs, hbig, hX, hchain⟩ :=
    nav hC hθ hθ2 hκ1 hRS hQ0 hZnot
  have ha := t.root
  have hap : (0 : ℚ) < a.length := by exact_mod_cast S47.root_pos hC ha
  have hfw : FracPower a w := S47h.compl_fracPower t.compl
  obtain ⟨hτa, hκa⟩ := S47h.big_root hC hκ1 hbig ha hfw
  have bA := (hlam hA).2.infix hA₁.isInfix
  have bB := (hlam hB).2.infix hC₁.isInfix
  have hxL : x <:+: L := ⟨P, [], by rw [hL]; simp⟩
  have hyR : y <:+: R := ⟨[], S, by rw [hR]; simp⟩
  have hxA : x <:+: dd.A' := hxL.trans hLA.isInfix
  have hyB : y <:+: dd.B' := hyR.trans hRB.isInfix
  have fx : FracPower a x := S47.frac_sub hfw ⟨[], Q ++ y, by rw [hw]; simp [List.append_assoc]⟩
  have fQ : FracPower a Q := S47.frac_sub hfw ⟨x, y, by rw [hw]⟩
  have fy : FracPower a y := S47.frac_sub hfw ⟨x ++ Q, [], by rw [hw]; simp⟩
  have lx := bA a ha x hxA fx
  have ly := bB a ha y hyB fy
  have lQ : (Q.length : ℚ) < 4 * τ * a.length := by
    have := hQs a ha Q (List.infix_refl _) fQ
    exact_mod_cast this
  have hwl : (w.length : ℚ) = x.length + Q.length + y.length := by
    rw [hw]; simp only [List.length_append]; push_cast; ring
  have hlo : (ctxR T).n * a.length < w.length + d * a.length := by
    have h1 : (n : ℚ) * a.length < w.length + d * a.length := by nlinarith
    rw [ctxR_n]
    exact_mod_cast h1
  have hhi : w.length < ((ctxR T).n + (10 * τ + 2)) * a.length := by
    have h1 : (w.length : ℚ) < (n + (10 * τ + 2)) * a.length := by nlinarith
    rw [ctxR_n]
    exact_mod_cast h1
  have hτw : (ctxR T).τ * a.length ≤ w.length := by
    rw [ctxR_τ] at hτa ⊢
    have := Nat.add_mul τ 1 a.length
    omega
  obtain ⟨L₀, Mf, R₀, hXe, hL₀, hR₀, hMf, hForm⟩ := turn_winB hC hcl hch
    (by rw [ctxR_S]; omega) t (q := d) (h := 10 * τ + 2) (K := 5 * τ + d - 1)
    (by rw [ctxR_τ]; omega) (by rw [ctxR_τ]; omega) (by rw [ctxR_S]; omega)
    (by rw [ctxR_τ]; omega) (by rw [ctxR_S, ctxR_τ]; omega) (by rw [ctxR_S]; omega)
    (by rw [ctxR_S, ctxR_τ]; omega) (by rw [ctxR_S, ctxR_τ]; omega) hlo hhi hτw
  have hMf' : S47.Short (ctxR T) (2 * τ + d) Mf := by rw [ctxR_S] at hMf; exact hMf
  have hw0 : w ≠ [] := by
    intro h0
    rw [h0, List.length_nil] at hτa
    have := S47.root_pos hC ha
    rw [ctxR_τ] at hτa
    have : 1 * 1 ≤ (τ + 1) * a.length := Nat.mul_le_mul (by omega) this
    omega
  have hZX := steps_eqv T (hchain.tail ⟨P, w, S, a, v, t, hw0⟩)
  have e0 : (FreeGroup.mk (A ++ B))⁻¹ * FreeGroup.mk (T.can k (A ++ B)) ∈ NR T :=
    relN_le_NR T (T.toTower.can_equiv le_rfl _)
  have e2 : (FreeGroup.mk (A ++ B))⁻¹ * FreeGroup.mk X ∈ relN (setData T (DF T)).Rel (k + 1) := by
    rw [relN_rankData T (tieCR T) (T.dec k)]
    show _ ∈ NR T
    have e1 : Sec6.Eqv (NR T) (T.can k (A ++ B)) X := by
      rw [ec', show dd.A' ++ dd.D₃ ++ dd.B' = dd.A' ++ ([] ++ dd.D₃) ++ dd.B' by simp]
      exact hZX
    have e : (FreeGroup.mk (A ++ B))⁻¹ * FreeGroup.mk X =
        ((FreeGroup.mk (A ++ B))⁻¹ * FreeGroup.mk (T.can k (A ++ B))) *
          ((FreeGroup.mk (T.can k (A ++ B)))⁻¹ * FreeGroup.mk X) := by group
    rw [e]
    exact Subgroup.mul_mem _ e0 e1
  have hκle : κ₀ ≤ (n : ℚ) - (9 * (τ : ℚ) + 5) := by linarith
  have hcan : (DF T).can (A ++ B) = canRw T (tieCR T) X := by
    rw [(comp_ih8 T (T.dec k) hτ (by omega) hodd hT _ _).mp e2]
    exact canEqAt_ext T (T.dec k) hτ (by omega) hodd hT X (S47.scan_mono hκle hX)
  obtain ⟨p, hp⟩ := hL₀
  obtain ⟨t', ht'⟩ := hLA
  obtain ⟨q', hq'⟩ := hR₀
  obtain ⟨u', hu'⟩ := hRB
  refine ⟨X, L₀, Mf, R₀, p ++ x ++ t', u' ++ y ++ q', x, y, a, hX, hXe, ?_, ?_,
    ⟨p, t', rfl⟩, ⟨u', q', rfl⟩, ha, fx, fy, ?_, hMf', hForm, hcan⟩
  · rw [← ht', hL, ← hp]; simp [List.append_assoc]
  · rw [← hu', hR, ← hq']; simp [List.append_assoc]
  · nlinarith

theorem seamProd_holdsW_at (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 5 ≤ τ) (d : ℕ)
    (hd : 9 * τ + 5 ≤ d) (hn : 2 * d + 20 * τ + 8 ≤ n) (hn' : 3 * d + 8 * τ ≤ n)
    (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo k) :
    SeamProd T ((n : ℚ) - d) := by
  intro A B M hA hB hx hc
  have hnq : (3 * (d : ℚ) + 8 * τ) ≤ n := by exact_mod_cast hn'
  have t0 : (5 : ℚ) ≤ τ := by exact_mod_cast hτ
  have hdq : (9 * (τ : ℚ) + 5) ≤ d := by exact_mod_cast hd
  obtain ⟨X, L₀, Mf, R₀, r, r', x, y, a, hX, hXe, hr, hr', hxr, hyr, ha, fx, fy, hxy, hMf, hW,
    hcan⟩ := seam_dataW T hτ d hd hn hodd hT hA hB hx
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  rw [hcan] at hc
  have hc3 : (ctxR T).canR (5 * τ + 3) (thr n τ) mSeq (tieCR T X) X =
      L₀ ++ (r ++ M ++ r') ++ R₀ := by
    have := hc
    unfold canRw at this
    rw [this, hr, hr']
    simp [List.append_assoc]
  have hWH : (ctxR T).WordHyp (5 * τ + 3) X :=
    wordHyp_of_bounded T (by omega) (by linarith) hX
  have hroot := S71c.rootNotInv_ctxR T (by omega) hC
  have hself := canR_self_winB hC hroot hWH hXe hW (θ' := 5 * τ + d - 1) le_rfl
    (by rw [ctxR_S, ctxR_τ]; omega) (by rw [ctxR_S, ctxR_τ, ctxR_n]; omega) (tieCR T X) hc3
  have hXM : Mf = r ++ M ++ r' := by
    have h1 := hself.symm.trans hc3
    rw [hXe] at h1
    exact List.append_cancel_left (List.append_cancel_right h1)
  have hxM : x <:+: Mf := hxr.trans (by rw [hXM]; exact ⟨[], M ++ r', by simp [List.append_assoc]⟩)
  have hyM : y <:+: Mf := hyr.trans (by rw [hXM]; exact ⟨r ++ M, [], by simp [List.append_assoc]⟩)
  have h1 : (x.length : ℚ) < (2 * τ + d) * a.length := by exact_mod_cast hMf a ha x hxM fx
  have h2 : (y.length : ℚ) < (2 * τ + d) * a.length := by exact_mod_cast hMf a ha y hyM fy
  have hap : (0 : ℚ) < a.length := by exact_mod_cast S47.root_pos hC ha
  nlinarith

theorem seamProd_holds38 (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n)
    (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo k) :
    SeamProd T ((n : ℚ) - (9 * (τ : ℚ) + 5)) := by
  have h := seamProd_holdsW_at T hτ (9 * τ + 5) le_rfl (by omega) (by omega) hodd hT
  push_cast at h
  exact h

end P719a

end BurnsideOdd
