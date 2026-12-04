import BurnsideOdd.ZoneY

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

section SeamN

open S47 S47h Ind RankR S71d Final P719a

variable {m n τ k : ℕ}

theorem seamData_n (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 5 ≤ τ) (d : ℕ) (hd : 9 * τ + 5 ≤ d)
    (hn : 2 * d + 14 * τ + 2 ≤ n) (hn2 : 38 * τ + 18 ≤ n) (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo k)
    {A B : Wd m} (hA : A ∈ (DF T).Can) (hB : B ∈ (DF T).Can) (hx : Through T A B ((n : ℚ) - d)) :
    ∃ X L₀ Mf R₀ r r' x y a : Wd m,
      X ∈ S47.SCan (ctxR T) ((n : ℚ) - d) ∧ X = L₀ ++ Mf ++ R₀ ∧
      (T.dec k A B).A' = L₀ ++ r ∧ (T.dec k A B).B' = r' ++ R₀ ∧ x <:+: r ∧ y <:+: r' ∧
      a ∈ (ctxR T).Root ∧ FracPower a x ∧ FracPower a y ∧
      ((n : ℚ) - d - 4 * τ) * a.length < (x.length : ℚ) + y.length ∧
      S47.Short (ctxR T) (2 * τ + d) Mf ∧ MidForm (ctxR T) Mf ∧
      (DF T).can (A ++ B) = canRw T (tieCR T) X := by
  unfold Through at hx
  have H := hyp_tieCR T hτ (by omega) hodd hT
  have hnq : (2 * (d : ℚ) + 14 * τ + 2) ≤ n := by exact_mod_cast hn
  have hdq : (9 * (τ : ℚ) + 5) ≤ d := by exact_mod_cast hd
  have t0 : (5 : ℚ) ≤ τ := by exact_mod_cast hτ
  have hlam := P719.Can_sub_lam_H T (tieCR T) (T.dec k) H
  have hA' := hlam hA
  have hB' := hlam hB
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
  obtain ⟨hRS, -, -⟩ := S47h.lemma_4_70 hC hS (show 1 ≤ τ by omega) hcl hch (κ := (n : ℚ) / 2 + 3 * (τ : ℚ) + 1)
    (m := 4 * τ) (by show (n : ℚ) / 2 + τ ≤ _; linarith)
    (by show _ + ((4 * τ : ℕ) : ℚ) ≤ (n : ℚ); push_cast; linarith)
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
  have hθ : ∀ b, S47h.thr (ctxR T) ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1) (4 * τ) b ≤ κ₀ := by
    intro b
    cases b <;> simp only [S47h.thr, S47.eps, ctxR_τ, Bool.false_eq_true, ↓reduceIte] <;>
      (push_cast; linarith)
  have hθ2 : (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 + S47.eps (ctxR T) ≤ κ₀ := by
    simp only [S47.eps, ctxR_τ]; linarith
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
  obtain ⟨L₀, Mf, R₀, hXe, hL₀, hR₀, hMf, hForm⟩ := turn_form hC hcl hch t (q := d)
    (h := 10 * τ + 2) (by rw [ctxR_τ]; omega) (by rw [ctxR_τ]; omega) (by rw [ctxR_S]; omega)
    (by rw [ctxR_τ]; omega) hlo hhi hτw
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

end SeamN

open RankCtx Ind S71 S71b S71c S71d L510

section AnchorN

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem seamDataA_holds_n (hτ : 5 ≤ τ) (d : ℕ) (hd : 9 * τ + 5 ≤ d) (hn : 2 * d + 14 * τ + 2 ≤ n)
    (hn2 : 38 * τ + 18 ≤ n) (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo k) : SeamDataA T dec d := by
  intro A B A'' E B'' hI hZ
  have hC := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have H := Final.hyp_tieCR T hτ (by omega) hodd hT
  obtain ⟨hH, hAct, -⟩ := hI
  obtain ⟨c, hc, xa, xb, hxa, hxb, hf, hlt, -, hlb⟩ :=
    seamThrough_d T (RankR.tieCR T) dec H hτ (by omega) d (by omega) hH hZ
  rcases hAct with ⟨A0, B0, hA0, hB0, e1, e2, e3⟩ | ⟨rfl, -⟩
  · subst e1 e2 e3
    obtain ⟨X, L₀, Mf, R₀, r, r', x, y, a, hX, hXe, hr, hr', hx, hy, ha, hfx, hfy, hlen, hsh,
      hForm, hcan⟩ := seamData_n T hτ d hd hn hn2 hodd hT hA0 hB0 ⟨c, hc, xa, xb, hxa, hxb, hf, hlt⟩
    subst hXe
    have i2 := Final.comp_ih2 T (T.dec k) hτ (by omega)
    obtain ⟨-, -, -, -, ec⟩ := T.ih10 k le_rfl A0 B0 (i2 hA0) (i2 hB0)
    have hcZ : cZ T (RankR.tieCR T) dec (T.dec k A0 B0).A' (T.dec k A0 B0).D₃ (T.dec k A0 B0).B' =
        RankR.canRw T (RankR.tieCR T) (L₀ ++ Mf ++ R₀) := by
      rw [← hcan]
      show (RankR.rankData T (RankR.tieCR T) dec).can _ = (Final.DF T).can _
      rw [Final.comp_can_ext T (T.dec k) (A0 ++ B0), ec]
      rfl
    exact ⟨_, L₀, Mf, R₀, hX, hcZ, rfl, ⟨r, hr.symm⟩, ⟨r', hr'.symm⟩,
      Or.inr ⟨hZ, r, r', x, y, a, hr, hr', hx, hy, ha, hfx, hfy, hlen, hsh, hForm⟩⟩
  · exfalso
    rw [List.prefix_nil.mp hxb, List.length_nil, Nat.cast_zero] at hlb
    have c0 : (0 : ℚ) < c.length := by exact_mod_cast S47.root_pos hC hc
    have hnq : (2 * (d : ℚ) + 14 * τ + 2) ≤ n := by exact_mod_cast hn
    have : 0 ≤ ((n : ℚ) / 2 - d - 4 * (τ : ℚ) - 1) * c.length := mul_nonneg (by linarith) c0.le
    linarith

end AnchorN

end GapMid

end BurnsideOdd
