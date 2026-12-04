import BurnsideOdd.Letter6

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Letter6

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RankR GapMid2

section Shape

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)

include hT hcan1 in
theorem can1_three' (hodd : n % 2 = 1) (hn3 : 3 ≤ n) {P v S : Wd m} (hP : Low.NF n P)
    (hv : Low.NF n v) (hS : Low.NF n S) :
    ∃ L₀ m₁ m₂ m₃ R₀ : Wd m, Low.can1 n (P ++ v ++ S) = L₀ ++ m₁ ++ m₂ ++ m₃ ++ R₀ ∧
      L₀ <+: P ∧ R₀ <:+ S ∧ P719a.Lr m₁ ∧ (P719a.Lr m₂ ∨ m₂ <:+: v) ∧
      P719a.Lr m₃ := by
  obtain ⟨P', J₁, v', h1, hP', hv', hJ₁⟩ := can1_app T hT hcan1 hodd hn3 P.length P v le_rfl hP hv
  have nQ : Low.NF n (P' ++ J₁ ++ v') := by rw [← h1]; exact Low.nf_can1 hn3 hodd _
  obtain ⟨Q', J₂, S', h2, hQ', hS', hJ₂⟩ :=
    can1_app T hT hcan1 hodd hn3 _ (P' ++ J₁ ++ v') S le_rfl nQ hS
  have hcl : Rank2.cl T (P ++ v ++ S) = Rank2.cl T (P' ++ J₁ ++ v' ++ S) := by
    rw [Rank2.cl_append T (P ++ v) S, Rank2.cl_append T (P' ++ J₁ ++ v') S, ← h1,
      Rank2.cl_can1 T hT hodd]
  have e : Low.can1 n (P ++ v ++ S) = Q' ++ J₂ ++ S' := by
    rw [can1_of_cl T hcan1 hcl, h2]
  have hv'v : v' <:+: v := hv'.isInfix
  rcases Nat.le_total Q'.length P'.length with hl | hl
  · have hQP : Q' <+: P' := List.prefix_of_prefix_length_le hQ' (List.prefix_append _ _ |>.trans
      (List.prefix_append _ _)) hl
    exact ⟨Q', J₂, [], [], S', by rw [e]; simp, hQP.trans hP', hS', hJ₂,
      Or.inl P719a.lr_nil, P719a.lr_nil⟩
  · obtain ⟨t, ht⟩ : P' <+: Q' := List.prefix_of_prefix_length_le
      ((List.prefix_append _ _).trans (List.prefix_append _ _)) hQ' hl
    have hrest : t <+: J₁ ++ v' := by
      obtain ⟨u, hu⟩ := hQ'
      refine ⟨u, ?_⟩
      have : P' ++ (t ++ u) = P' ++ (J₁ ++ v') := by
        rw [← List.append_assoc, ht, hu, List.append_assoc]
      exact List.append_cancel_left this
    rcases Nat.le_total t.length J₁.length with hl2 | hl2
    · have htJ : t <+: J₁ := List.prefix_of_prefix_length_le hrest (List.prefix_append _ _) hl2
      exact ⟨P', t, J₂, [], S', by rw [e, ← ht]; simp, hP', hS',
        (P719a.lr_infix hJ₁ htJ.isInfix), Or.inl hJ₂, P719a.lr_nil⟩
    · obtain ⟨t', ht'⟩ : J₁ <+: t := List.prefix_of_prefix_length_le (List.prefix_append _ _)
        hrest hl2
      have ht'v : t' <+: v' := by
        obtain ⟨u, hu⟩ := hrest
        refine ⟨u, ?_⟩
        have : J₁ ++ (t' ++ u) = J₁ ++ v' := by rw [← List.append_assoc, ht', hu]
        exact List.append_cancel_left this
      exact ⟨P', J₁, t', J₂, S', by rw [e, ← ht, ← ht']; simp, hP', hS', hJ₁,
        Or.inr (ht'v.isInfix.trans hv'v), hJ₂⟩

end Shape

section Seam

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)

include hT hcan1 in
theorem three_poor' (hodd : n % 2 = 1) (hn3 : 3 ≤ n) {P v S c : Wd m} (hP : Low.NF n P)
    (hv : Low.NF n v) (hS : Low.NF n S) (hc : c ∈ (ctxR T).Root) (hfv : FracPower c v) :
    ∃ L₀ m₁ m₂ m₃ R₀ : Wd m, Low.can1 n (P ++ v ++ S) = L₀ ++ m₁ ++ m₂ ++ m₃ ++ R₀ ∧
      L₀ <+: P ∧ R₀ <:+ S ∧ P719a.Lr m₁ ∧ Poor T m₂ ∧ P719a.Lr m₃ := by
  obtain ⟨L₀, m₁, m₂, m₃, R₀, h, h1, h2, q1, q2, q3⟩ := can1_three' T hT hcan1 hodd hn3 hP hv hS
  have hp : ∀ w : Wd m, (P719a.Lr w ∨ w <:+: v) → Poor T w := by
    rintro w (hl | hi)
    · exact Or.inl hl
    · exact Or.inr ⟨c, hc, S71.fracPower_infix hfv hi⟩
  exact ⟨L₀, m₁, m₂, m₃, R₀, h, h1, h2, q1, hp _ q2, q3⟩

include hT hcan1 in
theorem turn_poor' (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {Y X P w S a v : Wd m}
    (t : S47h.TurnG (ctxR T) Y X P w S a v) :
    ∃ L₀ m₁ m₂ m₃ R₀ : Wd m, X = L₀ ++ m₁ ++ m₂ ++ m₃ ++ R₀ ∧ L₀ <+: P ∧ R₀ <:+ S ∧
      P719a.Lr m₁ ∧ Poor T m₂ ∧ P719a.Lr m₃ := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hY : Low.NF n (P ++ w ++ S) := by
    rw [← t.hA]; exact (Rank2.mem_Can_ctxR1 T hcan1 hodd (by omega)).mp t.can
  have nP : Low.NF n P := hY.infix (by rw [List.append_assoc]; exact List.infix_append_left)
  have nS : Low.NF n S := hY.infix List.infix_append_right
  have hX : X = Low.can1 n (P ++ v ++ S) := by rw [t.hB, Rank2.can_ctxR1 T hcan1]
  rw [hX]
  rcases t.compl with hv | hv
  · have nv : Low.NF n v := Rank2.compl_nf T hT hodd (by omega) (by omega) (by omega) t.root hv
    have hvb : v <+: (List.replicate (ctxR T).n (winv (ctxR T).inv a)).flatten :=
      ⟨_, hv.append_winv⟩
    exact three_poor' T hT hcan1 hodd (by omega) nP nv nS (hC.root_inv a t.root)
      ⟨(ctxR T).n, hvb.isInfix⟩
  · obtain ⟨hw, N, hN⟩ := hv
    have nv : Low.NF n v := hY.infix (by
      rw [hw]
      exact (List.infix_append_right (l₁ := (List.replicate (ctxR T).n a).flatten)).trans
        (by rw [List.append_assoc]; exact List.infix_append_left |>.trans List.infix_append_right))
    exact three_poor' T hT hcan1 hodd (by omega) nP nv nS t.root ⟨N, hN.isInfix⟩

end Seam

section SeamData

open P719a S47 S47h Ind RankR S71d Final

variable {m n τ : ℕ}

theorem seam_data2' (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n)
    (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo 1) (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)
    {A B : Wd m} (hA : A ∈ (DF T).Can)
    (hB : B ∈ (DF T).Can) (hx : Through T A B ((n : ℚ) - (9 * (τ : ℚ) + 5))) :
    ∃ X L₀ m₁ m₂ m₃ R₀ r r' : Wd m,
      X ∈ S47.SCan (ctxR T) ((n : ℚ) - (9 * (τ : ℚ) + 5)) ∧ X = L₀ ++ m₁ ++ m₂ ++ m₃ ++ R₀ ∧
      (T.dec 1 A B).A' = L₀ ++ r ∧ (T.dec 1 A B).B' = r' ++ R₀ ∧
      P719a.Lr m₁ ∧ Poor T m₂ ∧ P719a.Lr m₃ ∧
      (DF T).can (A ++ B) = canRw T (tieCR T) X := by
  unfold Through at hx
  have H := hyp_tieCR T hτ (by omega) hodd hT
  have hnq : (38 * (τ : ℚ) + 18) ≤ n := by exact_mod_cast hn
  have t0 : (5 : ℚ) ≤ τ := by exact_mod_cast hτ
  have hlam := P719.Can_sub_lam_H T (tieCR T) (T.dec 1) H
  have hκ : (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 ≤ kapEQ n τ := by unfold kapEQ; linarith
  have hA' := S47.scan_mono hκ (hlam hA)
  have hB' := S47.scan_mono hκ (hlam hB)
  obtain ⟨hC0, hcl0, hS0⟩ := TowerFull.s47_hyps (setData T (D0 T)) (1 + 1) (by omega)
    (sub_cast 1) (by omega) (by omega) (by omega) (relSpec0 T)
  have hch0 := TowerFull.classifHigh_zero (setData T (D0 T)) (1 + 1) τ (by omega) (sub_cast 1)
    ((setData T (D0 T)).ih3At_of_relSpec (relSpec0 T) (sub_cast 1) (by omega) (by omega))
    (by omega)
  have hC : (ctxR T).Axioms := hC0
  have hcl : S47.Classif (ctxR T) := hcl0
  have hS : (ctxR T).S ≤ (ctxR T).τ := hS0
  have hch : S47h.ClassifHigh (ctxR T) := hch0
  have i2 := comp_ih2 T (T.dec 1) hτ (by omega)
  have hA0 : A ∈ (setData T (D0 T)).Can 1 := by rw [setData_Can_of_le T _ le_rfl]; exact i2 hA
  have hB0 : B ∈ (setData T (D0 T)).Can 1 := by rw [setData_Can_of_le T _ le_rfl]; exact i2 hB
  have hMid := (setData T (D0 T)).ih10 1 (sub_cast 1) A B hA0 hB0
  rw [setData_dec_of_le T _ le_rfl] at hMid
  obtain ⟨htri, eA, eB, -, ec⟩ := hMid
  have ec' : T.can 1 (A ++ B) = (T.dec 1 A B).A' ++ (T.dec 1 A B).D₃ ++ (T.dec 1 A B).B' := by
    rw [← ec, setData_can_of_le T _ le_rfl]
  have hZ : (ctxR T).can (A ++ B) = (T.dec 1 A B).A' ++ (T.dec 1 A B).D₃ ++ (T.dec 1 A B).B' := by
    rw [ctxR_can, ec']
  have hA₁ : (T.dec 1 A B).A' <+: A :=
    ⟨(T.dec 1 A B).D₁ ++ (T.dec 1 A B).X, by rw [← List.append_assoc]; exact eA.symm⟩
  have hC₁ : (T.dec 1 A B).B' <:+ B :=
    ⟨FreeGroup.invRev (T.dec 1 A B).X ++ (T.dec 1 A B).D₂, eB.symm⟩
  have hD : (ctxR T).Side (T.dec 1 A B).D₃ := ⟨_, _, _, htri, Or.inr (Or.inr rfl)⟩
  obtain ⟨hRS, -, -⟩ := S47h.lemma_4_70 hC hS (show 1 ≤ τ by omega) hcl hch (κ := kapEQ n τ)
    (m := 4 * τ) (by unfold kapEQ; show (n : ℚ) / 2 + τ ≤ _; linarith)
    (by unfold kapEQ; show _ + ((4 * τ : ℕ) : ℚ) ≤ (n : ℚ); push_cast; linarith)
    (show 3 * τ + 1 ≤ 4 * τ by omega) (show 2 * τ + 2 * τ ≤ 4 * τ by omega) hA' hB' hZ hA₁ hC₁ hD
  generalize hdec : T.dec 1 A B = d at *
  set κ₀ : ℚ := (n : ℚ) - (9 * (τ : ℚ) + 5) with hκ₀
  have hZnot : d.A' ++ ([] ++ d.D₃) ++ d.B' ∉ S47.SCan (ctxR T) κ₀ := by
    intro hst
    obtain ⟨c, hc', xa, xb, hxa, hxb, hf, hlt⟩ := hx
    obtain ⟨sa, hsa⟩ := hxa
    obtain ⟨tb, htb⟩ := hxb
    have hin : xa ++ d.D₃ ++ xb <:+: d.A' ++ ([] ++ d.D₃) ++ d.B' :=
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
  have hQ0 : S47.Short (ctxR T) (4 * τ) ([] ++ d.D₃) := by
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
  have hxA : x <:+: d.A' := hxL.trans hLA.isInfix
  have hyB : y <:+: d.B' := hyR.trans hRB.isInfix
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
  obtain ⟨L₀, m₁, m₂, m₃, R₀, hXe, hL₀, hR₀, hp₁, hp₂, hp₃⟩ := turn_poor' T hT hcan1 hodd hτ (by omega) t
  have hw0 : w ≠ [] := by
    intro h0
    rw [h0, List.length_nil] at hτa
    have := S47.root_pos hC ha
    rw [ctxR_τ] at hτa
    have : 1 * 1 ≤ (τ + 1) * a.length := Nat.mul_le_mul (by omega) this
    omega
  have hZX := steps_eqv T (hchain.tail ⟨P, w, S, a, v, t, hw0⟩)
  have e0 : (FreeGroup.mk (A ++ B))⁻¹ * FreeGroup.mk (T.can 1 (A ++ B)) ∈ NR T :=
    relN_le_NR T (T.toTower.can_equiv le_rfl _)
  have e2 : (FreeGroup.mk (A ++ B))⁻¹ * FreeGroup.mk X ∈ relN (setData T (DF T)).Rel (1 + 1) := by
    rw [relN_rankData T (tieCR T) (T.dec 1)]
    show _ ∈ NR T
    have e1 : Sec6.Eqv (NR T) (T.can 1 (A ++ B)) X := by
      rw [ec', show d.A' ++ d.D₃ ++ d.B' = d.A' ++ ([] ++ d.D₃) ++ d.B' by simp]
      exact hZX
    have e : (FreeGroup.mk (A ++ B))⁻¹ * FreeGroup.mk X =
        ((FreeGroup.mk (A ++ B))⁻¹ * FreeGroup.mk (T.can 1 (A ++ B))) *
          ((FreeGroup.mk (T.can 1 (A ++ B)))⁻¹ * FreeGroup.mk X) := by group
    rw [e]
    exact Subgroup.mul_mem _ e0 e1
  have hcan : (DF T).can (A ++ B) = canRw T (tieCR T) X := by
    rw [(comp_ih8 T (T.dec 1) hτ (by omega) hodd hT _ _).mp e2]
    exact canEqAt_ext T (T.dec 1) hτ (by omega) hodd hT X hX
  have hPL : P <+: L := ⟨x, hL.symm⟩
  have hSR : S <:+ R := ⟨y, hR.symm⟩
  obtain ⟨p, hp⟩ := hL₀
  obtain ⟨t', ht'⟩ := hLA
  obtain ⟨q', hq'⟩ := hR₀
  obtain ⟨u', hu'⟩ := hRB
  refine ⟨X, L₀, m₁, m₂, m₃, R₀, p ++ x ++ t', u' ++ y ++ q', hX, hXe, ?_, ?_, hp₁, hp₂, hp₃,
    hcan⟩
  · rw [← ht', hL, ← hp]; simp [List.append_assoc]
  · rw [← hu', hR, ← hq']; simp [List.append_assoc]

end SeamData

section Data

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞))

def MidPoorData' (A'' E B'' : Wd m) (κ : ℚ) : Prop :=
  ∃ X L m₁ m₂ m₃ R : Wd m, X ∈ S47.SCan (ctxR T) κ ∧ X = L ++ m₁ ++ m₂ ++ m₃ ++ R ∧
    P719a.Lr m₁ ∧ Poor T m₂ ∧ P719a.Lr m₃ ∧ L <+: A'' ∧ R <:+ B'' ∧
    cZ T (tieCR T) (T.dec 1) A'' E B'' = canRw T (tieCR T) X

def SeamPoor2' (κ : ℚ) : Prop :=
  ∀ A B A'' E B'' : Wd m, Inst T (tieCR T) (T.dec 1) A B A'' E B'' →
    A'' ++ E ++ B'' ∉ S47.SCan (ctxR T) κ → MidPoorData' T A'' E B'' κ

end Data

section Final

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)

include hT in
theorem seamPoor2_holds' (hcan1 : ∀ X, T.can 1 X = Low.can1 n X) (hτ : 5 ≤ τ)
    (hn : 38 * τ + 18 ≤ n) (hodd : n % 2 = 1) :
    SeamPoor2' T ((n : ℚ) - (9 * (τ : ℚ) + 5)) := by
  intro A B A'' E B'' hI hZ
  have hC := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have H := Final.hyp_tieCR T hτ (by omega) hodd hT
  have hnq : (38 * (τ : ℚ) + 18) ≤ n := by exact_mod_cast hn
  obtain ⟨hH, hAct, -⟩ := hI
  obtain ⟨c, hc, xa, xb, hxa, hxb, hf, hlt, -, hlb⟩ :=
    P719a.seam_through T (RankR.tieCR T) (T.dec 1) H hτ (by omega) hH hZ
  rcases hAct with ⟨A0, B0, hA0, hB0, e1, e2, e3⟩ | ⟨rfl, -⟩
  · subst e1 e2 e3
    obtain ⟨X, L₀, m₁, m₂, m₃, R₀, r, r', hX, hXe, hr, hr', hp₁, hp₂, hp₃, hcan⟩ :=
      seam_data2' T hτ hn hodd hT hcan1 hA0 hB0 ⟨c, hc, xa, xb, hxa, hxb, hf, hlt⟩
    subst hXe
    have i2 := Final.comp_ih2 T (T.dec 1) hτ (by omega)
    obtain ⟨-, -, -, -, ec⟩ := T.ih10 1 le_rfl A0 B0 (i2 hA0) (i2 hB0)
    have hcZ : cZ T (RankR.tieCR T) (T.dec 1) (T.dec 1 A0 B0).A' (T.dec 1 A0 B0).D₃
        (T.dec 1 A0 B0).B' = RankR.canRw T (RankR.tieCR T) (L₀ ++ m₁ ++ m₂ ++ m₃ ++ R₀) := by
      rw [← hcan]
      show (RankR.rankData T (RankR.tieCR T) (T.dec 1)).can _ = (Final.DF T).can _
      rw [Final.comp_can_ext T (T.dec 1) (A0 ++ B0), ec]
    exact ⟨_, L₀, m₁, m₂, m₃, R₀, hX, rfl, hp₁, hp₂, hp₃, ⟨r, hr.symm⟩, ⟨r', hr'.symm⟩, hcZ⟩
  · exfalso
    rw [List.prefix_nil.mp hxb, List.length_nil, Nat.cast_zero] at hlb
    have c0 : (0 : ℚ) < c.length := by exact_mod_cast S47.root_pos hC hc
    have hτq : (5 : ℚ) ≤ τ := by exact_mod_cast hτ
    have : 0 ≤ ((n : ℚ) / 2 - 13 * (τ : ℚ) - 6) * c.length := mul_nonneg (by linarith) c0.le
    linarith

include hT in
theorem midPoorData_prod' (hI3 : Final5.Inv3 T) (hodd : n % 2 = 1) (hτ : 5 ≤ τ)
    (hn : 38 * τ + 18 ≤ n) {A'' E B'' : Wd m}
    (h : ProdSC T A'' E B'' ((n : ℚ) - (9 * (τ : ℚ) + 5))) :
    MidPoorData' T A'' E B'' ((n : ℚ) - (9 * (τ : ℚ) + 5)) := by
  obtain ⟨hZ, A0, B0, hA0, hB0, e1, e2, e3⟩ := h
  have hcan := P719a.canEqAt_ext T (T.dec 1) hτ hn hodd hT _ hZ
  have hthin := hI3.1.2 rfl A0 B0 (Final.comp_ih2 T (T.dec 1) hτ (by omega) hA0)
    (Final.comp_ih2 T (T.dec 1) hτ (by omega) hB0)
  rw [e2] at hthin
  exact ⟨A'' ++ E ++ B'', A'', E, [], [], B'', hZ, by simp, hthin.2.2,
    Or.inl P719a.lr_nil, P719a.lr_nil, List.prefix_refl _, List.suffix_refl _, hcan⟩

end Final

section Count

theorem junction {α : Type*} {X A M Bq P0 P1 : List α} {d e : α} (hed : e ≠ d)
    (hl : ∀ a ∈ M, ∀ b ∈ M, a = b) (h1 : X = A ++ M ++ Bq) (h2 : X = P0 ++ [d, e] ++ P1) :
    P0.length + 1 ≤ A.length ∨ A.length + M.length ≤ P0.length + 1 := by
  by_contra h
  simp only [not_or, not_le] at h
  have hin := GapMid.infix_of_pos h1 h2 (by omega) (by simp only [List.length_cons, List.length_nil]; omega)
  exact hed (hl e (hin.subset (by simp)) d (hin.subset (by simp)))

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)

include hT hcan1 in
theorem letter_core' (hodd : n % 2 = 1) (hτ : 18 ≤ τ) (hn : 38 * τ + 18 ≤ n) {κ : ℚ}
    (hκ : κ + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ)) {A B A'' B'' X L m₁ m₂ m₃ R C : Wd m}
    (hA : A ∈ (rankData T (tieCR T) (T.dec 1)).Can) (hB : B ∈ (rankData T (tieCR T) (T.dec 1)).Can)
    (hA'' : A'' <+: A) (hB'' : B'' <:+ B) (hX : X ∈ S47.SCan (ctxR T) κ)
    (hXd : X = L ++ m₁ ++ m₂ ++ m₃ ++ R) (hp₁ : P719a.Lr m₁) (hp₂ : Poor T m₂) (hp₃ : P719a.Lr m₃)
    (hLA : L <+: A'') (hRB : R <:+ B'') {q₀ t : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)}
    (hAlt : AltL2 T X q₀ t Bk) (hCalt : C = CanAlt.altWord X q₀ Bk t)
    {V : Wd m} (hV : LetterV T V)
    (hmid : (List.replicate τ V).flatten <:+: P719.dM C A'' B'') : False := by
  have hdM : P719.dM C A'' B'' ≠ [] := by
    intro h
    rw [h] at hmid
    have := hmid.length_le
    simp only [List.length_nil, length_flatten_replicate] at this
    have : 1 ≤ τ * V.length := Nat.mul_pos (by omega) hV.1.1.length_pos
    omega
  obtain ⟨Y, d, Cpre, J₁, Xa, Xs, Xb, J₂, Csuf, B₁, B₂, hYw, hdk, ⟨e, E, hed, hYe⟩, hCg, hXg, hXs,
    hgl, hgr, hlcB, hdqB⟩ := stretch T (by omega) hn hAlt hCalt hV hmid 15 (by omega)
  have hYp : Primitive Y := hYw.1
  have hYτ : τ ≤ Y.length := by have := hdk.length_le; rwa [List.length_replicate] at this
  have hnlr : ¬ P719a.Lr Y := not_lr_of_block (by omega) hYp hdk
  have hpoor : ∀ w, Poor T w → ¬ Y <:+: w := by
    rintro w (hl | ⟨c, hc, hf⟩) hYw'
    · exact hnlr (P719a.lr_infix hl hYw')
    · exact Rank2.root_no_letter T (by omega) hc (S71.fracPower_infix hf hYw') d hdk
  have hpl : ∀ k, (GapMid.pw Y k).length = k * Y.length := fun k => length_flatten_replicate _ _
  set y := Y.length with hy
  have hy0 : 0 < y := by omega
  set lc := P719.lcp C A'' with hlc
  set dq := P719.dQ C A'' B'' with hdq
  have hXsl : Xs.length = B₁.length + 15 * y + B₂.length := by
    rw [hXs]; simp only [List.length_append, hpl]
  have p15 : GapMid.pw Y 15 = GapMid.pw Y 6 ++ (Y ++ (Y ++ (Y ++ GapMid.pw Y 6))) := by
    simp only [GapMid.pw, show 15 = 6 + (1 + (1 + (1 + 6))) from rfl, rep_add2,
      List.replicate_one, List.flatten_singleton]
  have p7l : GapMid.pw Y 7 = GapMid.pw Y 6 ++ Y := by
    simp only [GapMid.pw, show 7 = 6 + 1 from rfl, rep_add2, List.replicate_one, List.flatten_singleton]
  have p7r : GapMid.pw Y 7 = Y ++ GapMid.pw Y 6 := by
    simp only [GapMid.pw, show 7 = 1 + 6 from rfl, rep_add2, List.replicate_one, List.flatten_singleton]
  set z := Xa.length + B₁.length with hz
  set lam := L.length with hlam
  set mu := L.length + m₁.length + m₂.length + m₃.length with hmu
  have hXl : X.length = mu + R.length := by rw [hXd]; simp only [List.length_append]; omega
  have hXl' : X.length = Xa.length + Xs.length + Xb.length := by
    rw [hXg]; simp only [List.length_append]
  have hLX : L <+: X := ⟨m₁ ++ m₂ ++ m₃ ++ R, by rw [hXd]; simp only [List.append_assoc]⟩
  have hRX : R <:+ X := ⟨L ++ m₁ ++ m₂ ++ m₃, hXd.symm⟩
  have hLA' : L <+: A := hLA.trans hA''
  have hRB' : R <:+ B := hRB.trans hB''
  rcases Nat.lt_or_ge lam (z + 7 * y) with hcl | hcl
  · rcases Nat.lt_or_ge (z + 8 * y) mu with hcr | hcr
    ·
      have hp := fun (U W : Wd m) (hP : X = U ++ Y ++ W) (h1 : lam < U.length + y)
          (h2 : U.length < mu) =>
        period_hits hXd hP h1 h2 (hpoor _ (Or.inl hp₁)) (hpoor _ hp₂) (hpoor _ (Or.inl hp₃))
      have base : X = (Xa ++ B₁ ++ GapMid.pw Y 6) ++ (Y ++ (Y ++ (Y ++ GapMid.pw Y 6))) ++
          (B₂ ++ Xb) := by
        rw [hXg, hXs, p15]; simp only [List.append_assoc]
      have h6 := hp (Xa ++ B₁ ++ GapMid.pw Y 6) (Y ++ Y ++ GapMid.pw Y 6 ++ B₂ ++ Xb)
        (by rw [base]; simp only [List.append_assoc])
        (by simp only [List.length_append, hpl]; omega) (by simp only [List.length_append, hpl]; omega)
      have h7 := hp (Xa ++ B₁ ++ GapMid.pw Y 6 ++ Y) (Y ++ GapMid.pw Y 6 ++ B₂ ++ Xb)
        (by rw [base]; simp only [List.append_assoc])
        (by simp only [List.length_append, hpl]; omega) (by simp only [List.length_append, hpl]; omega)
      have h8 := hp (Xa ++ B₁ ++ GapMid.pw Y 6 ++ Y ++ Y) (GapMid.pw Y 6 ++ B₂ ++ Xb)
        (by rw [base]; simp only [List.append_assoc])
        (by simp only [List.length_append, hpl]; omega) (by simp only [List.length_append, hpl]; omega)
      simp only [List.length_append, hpl] at h6 h7 h8
      have hDs : List.replicate τ d = List.replicate (τ - 1) d ++ [d] := by
        rw [← List.replicate_succ']; congr 1; omega
      have hYj : Y ++ Y = (e :: (E ++ List.replicate (τ - 1) d)) ++ [d, e] ++
          (E ++ List.replicate τ d) := by
        conv_lhs => rw [hYe]
        conv_lhs => arg 1; rw [hDs]
        simp
      have hYi : (e :: (E ++ List.replicate (τ - 1) d)).length + 1 = y := by
        rw [hy, hYe]; simp only [List.length_cons, List.length_append, List.length_replicate]; omega
      have j1 : X = (Xa ++ B₁ ++ GapMid.pw Y 6 ++ (e :: (E ++ List.replicate (τ - 1) d))) ++ [d, e] ++
          ((E ++ List.replicate τ d) ++ Y ++ GapMid.pw Y 6 ++ B₂ ++ Xb) := by
        rw [base]
        have : Y ++ (Y ++ (Y ++ GapMid.pw Y 6)) = (Y ++ Y) ++ (Y ++ GapMid.pw Y 6) := by
          simp only [List.append_assoc]
        rw [this, hYj]; simp only [List.append_assoc]
      have j2 : X = (Xa ++ B₁ ++ GapMid.pw Y 6 ++ Y ++ (e :: (E ++ List.replicate (τ - 1) d))) ++ [d, e] ++
          ((E ++ List.replicate τ d) ++ GapMid.pw Y 6 ++ B₂ ++ Xb) := by
        rw [base]
        have : Y ++ (Y ++ (Y ++ GapMid.pw Y 6)) = Y ++ (Y ++ Y) ++ GapMid.pw Y 6 := by
          simp only [List.append_assoc]
        rw [this, hYj]; simp only [List.append_assoc]
      have hX1 : X = L ++ m₁ ++ (m₂ ++ m₃ ++ R) := by rw [hXd]; simp only [List.append_assoc]
      have hX3 : X = (L ++ m₁ ++ m₂) ++ m₃ ++ R := by rw [hXd]
      have k1 := junction hed hp₁ hX1 j1
      have k2 := junction hed hp₁ hX1 j2
      have k3 := junction hed hp₃ hX3 j1
      have k4 := junction hed hp₃ hX3 j2
      simp only [List.length_append, hpl] at k1 k2 k3 k4
      omega
    ·
      have hw7 : X = (Xa ++ B₁ ++ GapMid.pw Y 6 ++ Y ++ Y) ++ GapMid.pw Y 7 ++ (B₂ ++ Xb) := by
        rw [hXg, hXs, p15, p7r]; simp only [List.append_assoc]
      have hPrel : (Xa ++ B₁ ++ GapMid.pw Y 6 ++ Y ++ Y).length = z + 8 * y := by
        simp only [List.length_append, hpl]; omega
      rcases hgr with ⟨rfl, rfl, rfl⟩ | ⟨P, u, S, hTu, hPu⟩
      ·
        have pTop : GapMid.pw Y 15 = GapMid.pw Y 14 ++ Y := by
          simp only [GapMid.pw, show 15 = 14 + 1 from rfl, rep_add2, List.replicate_one,
            List.flatten_singleton]
        have hQX : Y ++ B₂ <:+ X := ⟨Xa ++ B₁ ++ GapMid.pw Y 14, by
          rw [hXg, hXs, pTop]; simp only [List.append_assoc, List.append_nil]⟩
        have hQC : Y ++ B₂ <:+ C := ⟨Cpre ++ J₁ ++ B₁ ++ GapMid.pw Y 14, by
          rw [hCg, hXs, pTop]; simp only [List.append_assoc, List.append_nil]⟩
        have hQR : Y ++ B₂ <:+ R := List.suffix_of_suffix_length_le hQX hRX
          (by simp only [List.length_append] at hXl' ⊢; omega)
        have := GapMid.suf_dQ hQC (hQR.trans hRB) hdM
        rw [← hdq] at this
        have hCl2 : C.length = Cpre.length + J₁.length + Xs.length := by
          rw [hCg]; simp only [List.length_append, List.length_nil]; omega
        simp only [List.length_append] at this
        omega
      · have h3 : (Xa ++ B₁ ++ GapMid.pw Y 6 ++ Y ++ Y).length + 7 * y ≤ P.length + u.length := by
          rw [hPrel]; simp only [List.length_append] at hPu; omega
        refine oldLetterGenR T hT hcan1 hodd (by omega) hn hκ hB hRX hRB' hX hYw hTu hw7
          (by rw [hPrel]; omega) ?_ h3
        by_contra hPP
        push Not at hPP
        have hin : GapMid.pw Y 7 <:+: u := GapMid.infix_of_pos hTu.1.1 hw7 hPP (by rw [hpl]; exact h3)
        obtain ⟨c, hc, hfc, -⟩ := hTu.1.2.2
        exact Rank2.root_no_letter T (by omega) hc (S71.fracPower_infix hfc hin) d
          (hdk.trans (by rw [p7r]; exact List.infix_append_left))
  ·
    have hw7 : X = (Xa ++ B₁) ++ GapMid.pw Y 7 ++ (Y ++ Y ++ GapMid.pw Y 6 ++ B₂ ++ Xb) := by
      rw [hXg, hXs, p15, p7l]; simp only [List.append_assoc]
    rcases hgl with ⟨rfl, rfl, rfl⟩ | ⟨P, u, S, hTu, hPu⟩
    ·
      simp only [List.length_nil, zero_add, List.nil_append] at hlcB hz hw7 hXg hCg
      have he : (X.take (z + y)).length = z + y := by rw [List.length_take]; omega
      have hPC : X.take (z + y) <+: C := by
        have h1 : X.take (z + y) = Xs.take (z + y) := by
          rw [hXg, List.take_append_of_le_length (by omega)]
        rw [h1, hCg]
        exact (List.take_prefix _ _).trans ⟨J₂ ++ Csuf, by simp only [List.append_assoc]⟩
      have hPA : X.take (z + y) <+: A'' :=
        (List.prefix_of_prefix_length_le (List.take_prefix _ _) hLX (by omega)).trans hLA
      have := GapMid.pre_off hPC hPA
      rw [he, ← hlc] at this
      omega
    · exact oldLetterGenL T hT hcan1 hodd (by omega) hn hκ hA hLX hLA' hX hYw hTu hw7
        (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)

end Count

end Letter6

end BurnsideOdd
