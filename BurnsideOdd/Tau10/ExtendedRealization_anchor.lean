import BurnsideOdd.Tau10.ExtendedRealization_classifier

namespace BurnsideOdd.TenRows.ExtendedRealization

open RowConstruction

open S47 S47h P719a AnchS Sp12E

section SeamE

variable {m n τ k : ℕ}

open Ind RankR S71d Final BurnsideOdd.TwoWide

set_option maxHeartbeats 1600000 in
theorem selected_shapeX (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 5 ≤ τ) (d : ℕ) (hd : 9 * τ + 5 ≤ d)
    (hn : 2 * d + 14 * τ + 2 ≤ n) (hn2 : 36 * τ + 17 ≤ n) (hodd : n % 2 = 1)
    (hT : T.toTower.RelSpecUpTo k)
    {A B : Wd m} (hA : A ∈ (DF T).Can) (hB : B ∈ (DF T).Can) (hx : Through T A B ((n : ℚ) - d)) :
    ∃ X L₀ Mf R₀ P x t w S y u a v Y Q : Wd m,
      X ∈ S47.SCan (ctxR T) ((n : ℚ) - d) ∧ X = L₀ ++ Mf ++ R₀ ∧
      S47.Short (ctxR T) (2 * τ + d) Mf ∧ MidForm (ctxR T) Mf ∧
      (DF T).can (A ++ B) = canRw T (tieCR T) X ∧
      (T.dec k A B).A' = P ++ x ++ t ∧ (T.dec k A B).B' = u ++ y ++ S ∧
      (T.dec k A B).A' <+: A ∧ (T.dec k A B).B' <:+ B ∧ L₀ <+: P ∧ R₀ <:+ S ∧
      TurnG (ctxR T) Y X P w S a v ∧ a ∈ (ctxR T).Root ∧ FracPower a w ∧ x <+: w ∧ y <:+ w ∧
      (ctxR T).MaxOcc P w S ∧
      ((n : ℚ) - d - 4 * τ) * a.length < (x.length : ℚ) + y.length ∧
      (x.length : ℚ) ≤ ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1) * a.length ∧
      (y.length : ℚ) ≤ ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1) * a.length ∧
      ((t = [] ∧ u = [] ∧ ((n : ℚ) - d - τ) * a.length < (x.length : ℚ) + y.length) ∨
        (t ≠ [] ∧ u ≠ [] ∧ ((n : ℚ) / 2 + 7 * τ + 1) * a.length < (w.length : ℚ))) ∧
      w = x ++ Q ++ y ∧ S47.Short (ctxR T) (4 * τ) Q ∧ FinWide.TurnShapeZ (ctxR T) P L₀ Mf w a ∧
      ChosenTypeX (firstAt (setData T (D0 T)) k) (forwardAt (setData T (D0 T)) k)
        (UnpreparedAndEmpty.ExactPiece4 (setData T (D0 T)) k)
        (ctxR T) P L₀ Mf R₀ w S a v ∧
      (n-d)*a.length < w.length ∧ ∃ N, w <+: (List.replicate N a).flatten := by
  unfold Through at hx
  have H := N37.hyp_tieCRB T hτ (by omega) hodd hT
  have hnq : (2 * (d : ℚ) + 14 * τ + 2) ≤ n := by exact_mod_cast hn
  have hdq : (9 * (τ : ℚ) + 5) ≤ d := by exact_mod_cast hd
  have t0 : (5 : ℚ) ≤ τ := by exact_mod_cast hτ
  have hlam := N37.S.P719.Can_sub_lam_H T (tieCR T) (T.dec k) H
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
  let T' := setData T (D0 T)
  have h3 := T'.ih3At_of_relSpec (relSpec0 T) (sub_cast k) (by omega) (by omega)
  have small := small_at T' (k+1) τ (by omega) (sub_cast k) h3 (by omega) (by omega)
  have low := low_atX T' (k+1) τ (by omega) (sub_cast k) h3 (by omega) (by omega)
  have high := high_atX T' (k+1) τ (by omega) (sub_cast k) h3 (by omega)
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
  obtain ⟨Y, X, P, w, S, a, v, x, y, Q, L, R, t, -, hw, hL, hR, hLA, hRB, hQs, hbig, hX, hchain,
    hcase⟩ := navF hC hθ hθ2 hκ1 hRS hQ0 hZnot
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
  obtain ⟨L₀, Mf, R₀, hXe, hL₀, hR₀, hMf, hForm, hshape, htype⟩ := chosen_formX (C:=ctxR T) (fun _ _ _ _ _ _ _ _ ne => (ne rfl).elim) small hC low high
    (by rw [ctxR_τ]; omega) hS t (q := d)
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
    rw [(R557.Floor.N37.W.N37.S.Final.comp_ih8 T (T.dec k) hτ (by omega) hodd hT _ _).mp e2]
    exact R557.Floor.N37.W.N37.S.P719a.canEqAt_ext T (T.dec k) hτ (by omega) hodd hT X
      (S47.scan_mono hκle hX)
  obtain ⟨t', ht'⟩ := hLA
  obtain ⟨u', hu'⟩ := hRB
  have hAe : dd.A' = P ++ x ++ t' := by rw [← ht', hL]
  have hBe : dd.B' = u' ++ y ++ S := by rw [← hu', hR]; simp only [List.append_assoc]
  have hsum : ((n : ℚ) - d - 4 * τ) * a.length < (x.length : ℚ) + y.length := by nlinarith
  refine ⟨X, L₀, Mf, R₀, P, x, t', w, S, y, u', a, v, Y, Q, hX, hXe, hMf', hForm, hcan, hAe, hBe,
    hA₁, hC₁, hL₀, hR₀, t, ha, hfw, ⟨Q ++ y, by rw [hw]; simp only [List.append_assoc]⟩,
    ⟨x ++ Q, by rw [hw]⟩, t.max, hsum, lx, ly, ?_, hw, hQs, hshape, htype, ?_, ?_⟩
  rotate_left
  · rw [ctxR_n] at hlo
    have eq : (n-d)*a.length + d*a.length = n*a.length := by
      rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
    omega
  · rcases t.compl with low | high
    · obtain ⟨z,eq,_⟩ := low
      exact ⟨n,z,eq⟩
    · exact high.prefix
  rcases hcase with ⟨-, e1, e2, e3⟩ | ⟨hth, hl1, hl2⟩
  · left
    have ht0 : t' = [] := by
      have := congrArg List.length ht'
      rw [List.length_append, ← e1] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hu0 : u' = [] := by
      have := congrArg List.length hu'
      rw [List.length_append, ← e2] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨ht0, hu0, ?_⟩
    have hQD : S47.Short (ctxR T) τ Q := by
      rw [e3, List.nil_append]
      have := S47.side_short hC hD
      rwa [ctxR_S] at this
    have lQ' : (Q.length : ℚ) < τ * a.length := by
      have := hQD a ha Q (List.infix_refl _) fQ
      exact_mod_cast this
    nlinarith
  · right
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      have := congrArg List.length ht'
      rw [List.length_append, List.length_nil] at this
      omega
    · rintro rfl
      have := congrArg List.length hu'
      rw [List.length_append, List.length_nil] at this
      omega
    · simp only [S47h.thr, Bool.false_eq_true, ↓reduceIte] at hth
      have hth' : ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1 + ((4 * τ : ℕ) : ℚ)) * a.length < w.length := hth
      push_cast at hth'
      linarith

end SeamE

section AnchorE

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

open Ind RankR S71d Final GapMid

def SelectedSeamX (A'' E B'' Z L M R : Wd m) : Prop :=
  ∃ A₀ B₀ P x t w S y u a v Y Q, SeamEW T A'' E B'' Z L M R A₀ B₀ P x t w S y u a v Y Q ∧
    (n-(11*τ+5))*a.length < w.length ∧ (∃ N, w <+: (List.replicate N a).flatten) ∧
    ChosenTypeX (firstAt (setData T (D0 T)) k) (forwardAt (setData T (D0 T)) k)
        (UnpreparedAndEmpty.ExactPiece4 (setData T (D0 T)) k)
      (ctxR T) P L M R w S a v

theorem forget_chosenX {α : Type*} {C : RankCtx α} {o : Ordinary α} {f : Forward α} {loss : Loss α}
    {P L M R w S a v : List α} (h : ChosenTypeX o f loss C P L M R w S a v) :
    CLB3.TurnTypeET C P L M R w S a v := by
  rcases h with h | ⟨d₁,d₂,d₃,v',e₁,e₂,e₃,t,eq,_⟩ |
    ⟨p,d,e,ρ,hP,hM,hR,hor,hs,hf,hl,pt,rtc,deep,_⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨d₁,d₂,d₃,v',e₁,e₂,e₃,t,eq⟩)
  · exact Or.inr (Or.inr ⟨p,d,e,ρ,hP,hM,hR,hor,hs,hf,hl,pt,rtc,deep⟩)

set_option maxHeartbeats 1600000 in
theorem prepared_anchorX (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) (hodd : n % 2 = 1)
    (hT : T.toTower.RelSpecUpTo k) {A B A'' E B'' : Wd m}
    (hI : Inst T (RankR.tieCR T) dec A B A'' E B'')
    (hZ : A'' ++ E ++ B'' ∉ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ))) :
    ∃ X L₀ Mm R₀ : Wd m, X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ)) ∧
      cZ T (RankR.tieCR T) dec A'' E B'' = RankR.canRw T (RankR.tieCR T) X ∧
      AnchorD T (11*τ+5) A'' E B'' X L₀ Mm R₀ ∧ SelectedSeamX T A'' E B'' X L₀ Mm R₀ := by
  have hC := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have H := N37.hyp_tieCRB T hτ (by omega) hodd hT
  obtain ⟨hH, hAct, -⟩ := hI
  obtain ⟨c, hc, xa, xb, hxa, hxb, hf, hlt, -, hlb⟩ :=
    N37.S.GapMid.seamThrough_d T (RankR.tieCR T) dec H hτ (by omega) (11*τ+5) (by omega) hH hZ
  rcases hAct with ⟨A0, B0, hA0, hB0, e1, e2, e3⟩ | ⟨rfl, -⟩
  · subst e1 e2 e3
    obtain ⟨X, L₀, Mf, R₀, P, x, t, w, S, y, u, a, v, Y, Q, hX, hXe, hMf, hForm, hcan, hAe, hBe,
      hA₁, hC₁, hL₀, hR₀, tg, ha, hfw, hxw, hyw, hmax, hsum, lx, ly, htu, hw, hQs, hshape, htype, deep, phase⟩ :=
      selected_shapeX T hτ (11*τ+5) (by omega) (by omega) hn hodd hT hA0 hB0
        ⟨c, hc, xa, xb, hxa, hxb, hf, hlt⟩
    subst hXe
    have i2 := Final.comp_ih2 T (T.dec k) hτ (by omega)
    obtain ⟨-, -, -, -, ec⟩ := T.ih10 k le_rfl A0 B0 (i2 hA0) (i2 hB0)
    have hcZ : cZ T (RankR.tieCR T) dec (T.dec k A0 B0).A' (T.dec k A0 B0).D₃ (T.dec k A0 B0).B' =
        RankR.canRw T (RankR.tieCR T) (L₀ ++ Mf ++ R₀) := by
      rw [← hcan]
      show (RankR.rankData T (RankR.tieCR T) dec).can _ = (Final.DF T).can _
      rw [Final.comp_can_ext T (T.dec k) (A0 ++ B0), ec]
      rfl
    have hL₀' := hL₀
    have hR₀' := hR₀
    obtain ⟨p₀, hp₀⟩ := hL₀'
    obtain ⟨s₀, hs₀⟩ := hR₀'
    have hfx : FracPower a x := S47.frac_sub hfw hxw.isInfix
    have hfy : FracPower a y := S47.frac_sub hfw hyw.isInfix
    have hAr : (T.dec k A0 B0).A' = L₀ ++ (p₀ ++ x ++ t) := by
      rw [hAe, ← hp₀]; simp only [List.append_assoc]
    have hBr : (T.dec k A0 B0).B' = (u ++ y ++ s₀) ++ R₀ := by
      rw [hBe, ← hs₀]; simp only [List.append_assoc]
    have hsum' : ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ) - 4 * τ) * a.length < (x.length : ℚ) + y.length := by
      push_cast at hsum ⊢; linarith
    have htu' : ((t = [] ∧ u = [] ∧ ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ) - τ) * a.length <
        (x.length : ℚ) + y.length) ∨
        (t ≠ [] ∧ u ≠ [] ∧ ((n : ℚ) / 2 + 7 * τ + 1) * a.length < (w.length : ℚ))) := htu
    refine ⟨_, L₀, Mf, R₀, hX, hcZ, ⟨rfl, ⟨_, hAr.symm⟩, ⟨_, hBr.symm⟩,
      Or.inr ⟨hZ, p₀ ++ x ++ t, u ++ y ++ s₀, x, y, a, hAr, hBr, ⟨p₀, t, rfl⟩, ⟨u, s₀, rfl⟩, ha,
        hfx, hfy, hsum', hMf, hForm⟩⟩,
      A0, B0, P, x, t, w, S, y, u, a, v, Y, Q, ⟨hA0, hB0, rfl, rfl, rfl, hA₁, hC₁, rfl, tg, hAe,
      hBe, hL₀, hR₀, ha, hfw, hmax, hw, hQs, hsum', lx, ly, htu', hshape, CLB3.typeE_of_T (forget_chosenX htype)⟩, deep, phase, htype⟩
  · exfalso
    rw [List.prefix_nil.mp hxb, List.length_nil, Nat.cast_zero] at hlb
    have c0 : (0 : ℚ) < c.length := by exact_mod_cast S47.root_pos hC hc
    have hnq : (36 * (τ : ℚ) + 17) ≤ n := by exact_mod_cast hn
    have : 0 ≤ ((n : ℚ) / 2 - ((11*τ+5 : ℕ) : ℚ) - 4 * (τ : ℚ) - 1) * c.length :=
      mul_nonneg (by push_cast; linarith) c0.le
    linarith

end AnchorE

end BurnsideOdd.TenRows.ExtendedRealization
