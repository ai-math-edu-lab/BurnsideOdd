import BurnsideOdd.GapMid2H

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Letter6

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RankR GapMid2

section Words

variable {α : Type*}

theorem mem_tw {p : α → Bool} : ∀ {l : List α} {x : α}, x ∈ l.takeWhile p → p x = true
  | [], x, h => by simp at h
  | a :: l, x, h => by
    simp only [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · assumption
      · exact mem_tw h
    · simp at h

theorem block_rot [DecidableEq α] {V : List α} {d : α} {τ kd : ℕ}
    (hd : List.replicate τ d <:+: V.rotate kd) (hnot : ∃ x ∈ V, x ≠ d) :
    ∃ r e E, V.rotate r = List.replicate τ d ++ e :: E ∧ e ≠ d := by
  obtain ⟨P, Q, h⟩ := hd
  have h1 : V.rotate (kd + P.length) = List.replicate τ d ++ (Q ++ P) := by
    rw [← List.rotate_rotate, ← h, List.append_assoc, List.rotate_append_length_eq,
      List.append_assoc]
  set W := Q ++ P with hW
  set p : α → Bool := fun x => decide (x = d) with hp
  have hsplit := List.takeWhile_append_dropWhile (p := p) (l := W)
  have htw : W.takeWhile p = List.replicate (W.takeWhile p).length d :=
    List.eq_replicate_iff.2 ⟨rfl, fun b hb => by
      have := mem_tw hb
      simpa [hp] using this⟩
  set a := (W.takeWhile p).length
  rcases hdw : W.dropWhile p with _ | ⟨e, E⟩
  · exfalso
    obtain ⟨x, hx, hxd⟩ := hnot
    have hx' : x ∈ V.rotate (kd + P.length) := List.mem_rotate.2 hx
    rw [h1, ← hsplit, hdw, htw] at hx'
    simp only [List.append_nil, List.mem_append, List.mem_replicate] at hx'
    rcases hx' with h | h
    · exact hxd h.2
    · exact hxd h.2
  · have he : ¬ p e = true := by
      have := List.head_dropWhile_not p (l := W) (by rw [hdw]; simp)
      simpa [hdw] using this
    refine ⟨kd + P.length + a, e, E ++ List.replicate a d, ?_, by simpa [hp] using he⟩
    have h2 : V.rotate (kd + P.length) =
        List.replicate a d ++ (List.replicate τ d ++ e :: E) := by
      rw [h1, ← hsplit, hdw, htw, ← List.append_assoc, ← List.append_assoc, ← List.replicate_add,
        ← List.replicate_add, Nat.add_comm]
    rw [← List.rotate_rotate, h2]
    have h3 := List.rotate_append_length_eq (List.replicate a d) (List.replicate τ d ++ e :: E)
    rw [List.length_replicate] at h3
    rw [h3]
    simp

theorem pw_shift (D E : List α) (k : ℕ) :
    GapMid.pw (D ++ E) k ++ D = D ++ GapMid.pw (E ++ D) k := by
  induction k with
  | zero => simp [GapMid.pw]
  | succ k ih =>
    simp only [GapMid.pw, List.replicate_succ', List.flatten_append, List.flatten_singleton] at ih ⊢
    have e : (List.replicate k (D ++ E)).flatten ++ (D ++ E) ++ D =
        ((List.replicate k (D ++ E)).flatten ++ D) ++ (E ++ D) := by simp
    rw [e, ih]
    simp

end Words

section Avoid

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞))

theorem frac_avoid2 (hn : 36 * τ + 14 ≤ n) (hτ : 2 ≤ τ) {C Cw Cw' Rg Y U F Wr c : Wd m}
    {d : Fin m × Bool} (hd : List.replicate τ d <:+: Y)
    (hno : ∀ c ∈ (ctxR T).Root, ¬ CycContains Y (List.replicate τ c).flatten)
    (hRg : FracPower Y Rg) (hpre : List.replicate τ d <+: Rg) (hsuf : List.replicate τ d <:+ Rg)
    (hCw : C = Cw ++ Rg ++ Cw') (hCF : C = U ++ F ++ Wr)
    (hc : c ∈ (ctxR T).Root) (hF : FracPower c F) (hFl : (2 * τ + 2) * c.length ≤ F.length) :
    U.length + F.length + 1 ≤ Cw.length + τ ∨ Cw.length + Rg.length + 1 ≤ U.length + τ := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hcl := (hC.root_primitive c hc).length_pos
  have hYτ : τ ≤ Y.length := by have := hd.length_le; rwa [List.length_replicate] at this
  have hRτ : τ ≤ Rg.length := by have := hpre.length_le; rwa [List.length_replicate] at this
  have hCl : C.length = Cw.length + Rg.length + Cw'.length := by
    rw [hCw]; simp only [List.length_append]
  have hCl' : C.length = U.length + F.length + Wr.length := by
    rw [hCF]; simp only [List.length_append]
  by_contra hcon
  simp only [not_or, not_le] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hnoF : ¬ List.replicate τ d <:+: F := Rank2.root_no_letter T (by omega) hc hF d
  rcases Nat.lt_or_ge Cw.length U.length with hU | hU
  · rcases Nat.lt_or_ge (U.length + F.length) (Cw.length + Rg.length) with hE | hE
    ·
      have hFR : F <:+: Rg := GapMid.infix_of_pos hCw hCF (by omega) (by omega)
      have hfY : FracPower Y F := S71.fracPower_infix hRg hFR
      have hFshort : F.length + 1 < Y.length + τ := by
        by_contra hh
        exact hnoF (Rank2.rep_infix_of_frac (k := 0) (by rw [List.rotate_zero]; exact hd) hfY
          (by omega))
      have hcτ : τ * c.length ≤ Y.length := by
        have : τ * c.length + (τ + 2) * c.length = (2 * τ + 2) * c.length := by ring
        have : (τ + 2) * 1 ≤ (τ + 2) * c.length := Nat.mul_le_mul_left _ hcl
        omega
      set q := F.take (τ * c.length) with hq
      have hqi : q <+: F := List.take_prefix _ _
      have hql : q.length = τ * c.length := by
        rw [hq, List.length_take]
        have : τ * c.length ≤ (2 * τ + 2) * c.length := Nat.mul_le_mul_right _ (by omega)
        omega
      obtain ⟨c', hc', hpre'⟩ := hC.pow_prefix_of_frac hc (S71.fracPower_infix hF hqi.isInfix)
        (N := τ) (by rw [hql])
      have hfX : FracPower Y (List.replicate τ c').flatten :=
        S71.fracPower_infix hfY (hpre'.trans hqi).isInfix
      obtain ⟨k, hk⟩ := Rank2.cyc_of_short hfX (by have := hpre'.length_le; omega)
      exact hno c' hc' ⟨k, hk⟩
    ·
      obtain ⟨R₀, hR₀⟩ := hsuf
      have e : C = (Cw ++ R₀) ++ List.replicate τ d ++ Cw' := by
        rw [hCw, ← hR₀]; simp only [List.append_assoc]
      have hl := congrArg List.length hR₀
      simp only [List.length_append, List.length_replicate] at hl
      exact hnoF (GapMid.infix_of_pos hCF e (by simp only [List.length_append]; omega)
        (by simp only [List.length_append, List.length_replicate]; omega))
  ·
    obtain ⟨R₀, hR₀⟩ := hpre
    have e : C = Cw ++ List.replicate τ d ++ (R₀ ++ Cw') := by
      rw [hCw, ← hR₀]; simp only [List.append_assoc]
    exact hnoF (GapMid.infix_of_pos hCF e hU (by simp only [List.length_replicate]; omega))

end Avoid

section Stretch

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞))

theorem stretch (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {X C A'' B'' : Wd m} {q₀ t : ℕ}
    {Bk : ℕ → CanAlt.Blk (Fin m × Bool)}
    (hAlt : AltL2 T X q₀ t Bk) (hCalt : C = CanAlt.altWord X q₀ Bk t)
    {V : Wd m} (hV : LetterV T V) (hmid : (List.replicate τ V).flatten <:+: P719.dM C A'' B'')
    (K : ℕ) (hK : K + 3 ≤ τ) :
    ∃ (Y : Wd m) (d : Fin m × Bool) (Cpre J₁ Xa Xs Xb J₂ Csuf B₁ B₂ : Wd m),
      Rank2.LetterWord T Y ∧ List.replicate τ d <:+: Y ∧
      (∃ e E, e ≠ d ∧ Y = e :: (E ++ List.replicate τ d)) ∧
      C = Cpre ++ J₁ ++ Xs ++ J₂ ++ Csuf ∧ X = Xa ++ Xs ++ Xb ∧
      Xs = B₁ ++ GapMid.pw Y K ++ B₂ ∧
      ((Xa = [] ∧ Cpre = [] ∧ J₁ = []) ∨
        ∃ P u S, Turned T (tieCR T) X P u S ∧ P.length + u.length ≤ Xa.length) ∧
      ((Xb = [] ∧ J₂ = [] ∧ Csuf = []) ∨
        ∃ P u S, Turned T (tieCR T) X P u S ∧ (Xa ++ Xs).length ≤ P.length + u.length) ∧
      (P719.lcp C A'').length ≤ Cpre.length + J₁.length + B₁.length ∧
      Cpre.length + J₁.length + B₁.length + K * Y.length + Y.length +
        (P719.dQ C A'' B'').length ≤ C.length := by
  classical
  have hV' := hV
  obtain ⟨hVn, ⟨d, kd, hdk⟩, -⟩ := hV'
  have hVl : 0 < V.length := hVn.1.length_pos
  have hnot : ∃ x ∈ V, x ≠ d := by
    have hY0 := not_lr_of_block (by omega) (S71.primitive_rotate hVn.1 kd) hdk
    by_contra hall
    push Not at hall
    exact hY0 fun a ha b hb => by
      rw [hall a (List.mem_rotate.1 ha), hall b (List.mem_rotate.1 hb)]
  obtain ⟨r, e, E, hrot, hed⟩ := block_rot hdk hnot
  set D := List.replicate τ d with hD
  set Ee := e :: E with hEe
  set Y := V.rotate r with hYdef
  set Y₂ := Ee ++ D with hY₂
  have hY₂r : Y₂ = V.rotate (r + τ) := by
    rw [← List.rotate_rotate, ← hYdef, hrot, hY₂]
    have : τ = D.length := by rw [hD, List.length_replicate]
    conv_rhs => rw [this]
    rw [List.rotate_append_length_eq]
  have hdY₂ : D <:+: Y₂ := (List.suffix_append _ _).isInfix
  have hY₂w : Rank2.LetterWord T Y₂ :=
    hY₂r ▸ letterWord_rot T (by omega) hV (hY₂r ▸ hdY₂)
  have hY₂p : Primitive Y₂ := hY₂w.1
  have hnoY₂ : ∀ c ∈ (ctxR T).Root, ¬ CycContains Y₂ (List.replicate τ c).flatten := hY₂w.2.2.2.2
  have hYl : Y.length = V.length := List.length_rotate _ _
  have hY₂l : Y₂.length = Y.length := by
    rw [hY₂r, hYdef, List.length_rotate, List.length_rotate]
  have hYr : Y = V.rotate (r % V.length) := (List.rotate_mod V r).symm
  have hYDE : Y = D ++ Ee := hrot
  set y := Y.length with hy
  have hEl : Ee.length + τ = y := by
    rw [hy, hYDE, List.length_append, hD, List.length_replicate]; omega
  have hEl1 : 1 ≤ Ee.length := by rw [hEe]; simp
  have hpl : ∀ k, (GapMid.pw Y k).length = k * y := fun k => length_flatten_replicate _ _
  have hpl₂ : ∀ k, (GapMid.pw Y₂ k).length = k * y := fun k => by
    rw [length_flatten_replicate, hY₂l]
  set M := τ - 3 - K with hM
  have h3 : GapMid.pw Y₂ (K + 1) = GapMid.pw Y₂ K ++ Y₂ := by
    simp only [GapMid.pw, List.replicate_succ', List.flatten_append, List.flatten_singleton]
  have h2 := pw_shift D Ee (K + 1)
  rw [← hYDE, ← hY₂, h3] at h2
  have hpwY : GapMid.pw Y (τ - 1) = D ++ GapMid.pw Y₂ K ++ Y₂ ++ Ee ++ GapMid.pw Y M := by
    calc GapMid.pw Y (τ - 1) = GapMid.pw Y (K + 1) ++ Y ++ GapMid.pw Y M := by
          rw [show τ - 1 = (K + 1) + 1 + M by omega, GapMid.pw, rep_add2 Y ((K + 1) + 1) M,
            rep_add2 Y (K + 1) 1, List.replicate_one, List.flatten_singleton]
      _ = GapMid.pw Y (K + 1) ++ (D ++ Ee) ++ GapMid.pw Y M := by rw [← hYDE]
      _ = (GapMid.pw Y (K + 1) ++ D) ++ Ee ++ GapMid.pw Y M := by simp only [List.append_assoc]
      _ = D ++ GapMid.pw Y₂ K ++ Y₂ ++ Ee ++ GapMid.pw Y M := by
          rw [h2]; simp only [List.append_assoc]
  have hVτ : (List.replicate τ V).flatten = V.take (r % V.length) ++
      (D ++ GapMid.pw Y₂ K ++ Y₂ ++ Ee ++ GapMid.pw Y M) ++ V.drop (r % V.length) := by
    have e1 : τ = (τ - 1) + 1 := by omega
    rw [e1, rot_rep2 V (Nat.mod_lt _ hVl).le, ← hYr]
    rw [show (List.replicate (τ - 1) Y).flatten = GapMid.pw Y (τ - 1) from rfl, hpwY]
  obtain ⟨s, t', hst⟩ := hmid
  have hdec := P719.decomp C A'' B''
  set lc := P719.lcp C A'' with hlc
  set dq := P719.dQ C A'' B'' with hdq
  set Cw := lc ++ s ++ V.take (r % V.length) with hCwd
  set Cw' := Ee ++ GapMid.pw Y M ++ V.drop (r % V.length) ++ t' ++ dq with hCw'd
  have hCwin : C = Cw ++ (D ++ GapMid.pw Y₂ K ++ Y₂) ++ Cw' := by
    conv_lhs => rw [hdec, ← hst, hVτ]
    simp only [hCwd, hCw'd, List.append_assoc]
  set g := Cw.length with hg
  have hglc : lc.length ≤ g := by simp only [hg, hCwd, List.length_append]; omega
  have hdql : y - τ + dq.length ≤ Cw'.length := by
    simp only [hCw'd, List.length_append]; omega
  have hCl : C.length = g + τ + K * y + y + Cw'.length := by
    rw [hCwin]; simp only [List.length_append, hpl₂, hD, List.length_replicate, hY₂l]; omega
  set Rg := D ++ GapMid.pw Y₂ K ++ Y₂ with hRg
  have hRgl : Rg.length = τ + K * y + y := by
    simp only [hRg, List.length_append, hpl₂, hD, List.length_replicate, hY₂l]
  have hpw2 : GapMid.pw Y₂ (K + 2) = Ee ++ Rg := by
    rw [GapMid.pw, List.replicate_succ, List.flatten_cons]
    change Y₂ ++ GapMid.pw Y₂ (K + 1) = _
    rw [h3, hRg, hY₂]; simp only [List.append_assoc]
  have hRgF : FracPower Y₂ Rg := ⟨K + 2, ⟨Ee, [], by rw [List.append_nil]; exact hpw2.symm⟩⟩
  have hDpre : D <+: Rg := by rw [hRg, List.append_assoc]; exact List.prefix_append _ _
  have hDsuf : D <:+ Rg := (List.suffix_append Ee D).trans (List.suffix_append _ _)
  obtain ⟨hq₀X, ht0, hq₀g, hBk⟩ := hAlt
  have havoid : ∀ j, j < t →
      (CanAlt.altWord X q₀ Bk j).length + (Bk j).D.length + (Bk j).v.length ≤ g + τ - 1 ∨
        g + (K * y + y + 1) ≤ (CanAlt.altWord X q₀ Bk j).length + (Bk j).D.length := by
    intro j hj
    obtain ⟨hl, -, -, ⟨c, hc, hfc, hcl⟩, -⟩ := hBk j hj
    have hsp := CanAlt.altWord_split X q₀ Bk hj
    rw [word_full X _ hl] at hsp
    have hCF : C = (CanAlt.altWord X q₀ Bk j ++ (Bk j).D) ++ (Bk j).v ++
        ((Bk j).E ++ CanAlt.wseg X (Bk j).p (Bk j).q ++
          ((List.range (t - (j + 1))).map (fun r => (Bk (j + 1 + r)).word X)).flatten) := by
      rw [hCalt, hsp]; simp only [List.append_assoc]
    have := frac_avoid2 T (by omega) (by omega) hdY₂ hnoY₂ hRgF hDpre hDsuf hCwin hCF hc hfc hcl
    rw [hRgl] at this
    simp only [List.length_append] at this
    omega
  have hAlt' : AltL2 T X q₀ t Bk := ⟨hq₀X, ht0, hq₀g, hBk⟩
  have hCl0 : g + (K * y + y + 1) ≤ C.length := by rw [hCl]; omega
  obtain ⟨Cpre, J₁, Xa, Xs, Xb, J₂, Csuf, hCg, hXg, hJ₁, hJ₂, hpre, hsuf, hgl, hgr⟩ :=
    gap_of_alt T hAlt' hCalt (ds := g + τ - 1) (de := g + (K * y + y + 1)) hCl0 havoid
  simp only [List.length_append] at hsuf
  have hcomm : GapMid.pw Y₂ K ++ Y₂ = Y₂ ++ GapMid.pw Y₂ K := by
    rw [← h3]; simp only [GapMid.pw, List.replicate_succ, List.flatten_cons]
  have hDs : D = List.replicate (τ - 1) d ++ [d] := by
    rw [hD, ← List.replicate_succ']; congr 1; omega
  have hDs' : D = [d] ++ List.replicate (τ - 1) d := by
    rw [hD, List.singleton_append, ← List.replicate_succ]; congr 1; omega
  have hs1 : Cpre.length + J₁.length ≤ g + τ := by
    by_contra h
    have e' : C = (Cw ++ List.replicate (τ - 1) d) ++ [d, e] ++ (E ++ D ++ GapMid.pw Y₂ K ++ Cw') := by
      rw [hCwin, hRg]
      have : D ++ GapMid.pw Y₂ K ++ Y₂ =
          List.replicate (τ - 1) d ++ [d, e] ++ (E ++ D ++ GapMid.pw Y₂ K) := by
        rw [List.append_assoc, hcomm]
        conv_lhs => rw [hDs]
        rw [hY₂, hEe]; simp
      rw [this]; simp only [List.append_assoc]
    have hin := GapMid.infix_of_pos (A := Cpre) (B := J₁) (C := Xs ++ J₂ ++ Csuf)
      (by rw [hCg]; simp only [List.append_assoc]) e'
      (by simp only [List.length_append, List.length_replicate]; omega)
      (by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega)
    exact hed (P719a.lr_infix hJ₁ hin e (by simp) d (by simp))
  have hs2 : g + τ + K * y + 1 ≤ Cpre.length + J₁.length + Xs.length := by
    by_contra h
    have e' : C = (Cw ++ D ++ GapMid.pw Y₂ K) ++ (e :: E ++ [d]) ++
        (List.replicate (τ - 1) d ++ Cw') := by
      rw [hCwin, hRg]
      have : Y₂ = e :: E ++ [d] ++ List.replicate (τ - 1) d := by
        rw [hY₂, hEe]; conv_lhs => rw [hDs']
        simp
      rw [this]; simp only [List.append_assoc]
    have hEl' : (e :: E ++ [d]).length + τ = y + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [hEe, List.length_cons] at hEl; omega
    have hin := GapMid.infix_of_pos (A := Cpre ++ J₁ ++ Xs) (B := J₂) (C := Csuf) hCg e'
      (by simp only [List.length_append, hD, List.length_replicate, hpl₂]; omega)
      (by simp only [List.length_append, hD, List.length_replicate, hpl₂] at hEl' ⊢; omega)
    exact hed (P719a.lr_infix hJ₂ hin e (by simp) d (by simp))
  obtain ⟨B₁, B₂, hXs, hB₁⟩ := pos_split (C := C) (A := Cpre ++ J₁) (B := Xs) (D := J₂ ++ Csuf)
    (w := GapMid.pw Y₂ K) (U := Cw ++ D) (V := Y₂ ++ Cw')
    (by rw [hCg]; simp only [List.append_assoc]) (by rw [hCwin, hRg]; simp only [List.append_assoc])
    (by simp only [List.length_append, hD, List.length_replicate]; omega)
    (by simp only [List.length_append, hpl₂, hD, List.length_replicate]; omega)
  simp only [List.length_append, hD, List.length_replicate] at hB₁
  refine ⟨Y₂, d, Cpre, J₁, Xa, Xs, Xb, J₂, Csuf, B₁, B₂, hY₂w, hdY₂,
    ⟨e, E, hed, by simp [hY₂, hEe, hD]⟩, hCg, hXg, hXs, hgl, hgr,
    by omega, ?_⟩
  rw [hY₂l]; omega

end Stretch

section Count

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)

include hT hcan1 in
include hT hcan1 in
theorem letter_prefix' (hodd : n % 2 = 1) (hτ : 10 ≤ τ) (hn : 38 * τ + 18 ≤ n) {κ : ℚ}
    (hκ : κ + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ)) {A A'' B'' X C : Wd m}
    (hA : A ∈ (rankData T (tieCR T) (T.dec 1)).Can) (hXA : X <+: A) (hA''X : A'' <+: X)
    (hX : X ∈ S47.SCan (ctxR T) κ)
    (hstart : ∀ P u S, Turned T (tieCR T) X P u S → P.length < A''.length)
    {q₀ t : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)}
    (hAlt : AltL2 T X q₀ t Bk) (hCalt : C = CanAlt.altWord X q₀ Bk t) (hne : C ≠ X)
    {V : Wd m} (hV : LetterV T V)
    (hmid : (List.replicate τ V).flatten <:+: P719.dM C A'' B'') : False := by
  obtain ⟨Y, d, Cpre, J₁, Xa, Xs, Xb, J₂, Csuf, B₁, B₂, hYw, hdk, -, hCg, hXg, hXs, hgl, hgr,
    hlcB, -⟩ := stretch T (by omega) hn hAlt hCalt hV hmid 7 (by omega)
  have hYτ : τ ≤ Y.length := by have := hdk.length_le; rwa [List.length_replicate] at this
  have hpl : ∀ k, (GapMid.pw Y k).length = k * Y.length := fun k => length_flatten_replicate _ _
  set y := Y.length with hy
  set lc := P719.lcp C A'' with hlc
  have hXsl : Xs.length = B₁.length + 7 * y + B₂.length := by
    rw [hXs]; simp only [List.length_append, hpl]
  have pWide' : GapMid.pw Y 7 = Y ++ (Y ++ GapMid.pw Y 5) := by
    simp only [GapMid.pw, show 7 = 1 + (1 + 5) from rfl, rep_add2, List.replicate_one,
      List.flatten_singleton]
  rcases hgl with ⟨rfl, rfl, rfl⟩ | ⟨P, u, S, hTu, hPu⟩
  ·
    simp only [List.length_nil, zero_add, List.nil_append] at hlcB hXg hCg
    rcases hgr with ⟨rfl, rfl, rfl⟩ | ⟨P, u, S, hTu, hq⟩
    · exact hne (by rw [hCg, hXg]; simp)
    · have hP := hstart P u S hTu
      simp only [List.nil_append] at hq
      rcases Nat.lt_or_ge A''.length (B₁.length + y) with hlt | hge
      ·
        have e : X = (B₁ ++ Y) ++ Y ++ (GapMid.pw Y 5 ++ B₂ ++ Xb) := by
          rw [hXg, hXs, pWide']; simp only [List.append_assoc]
        have hin : Y <:+: u := GapMid.infix_of_pos hTu.1.1 e
          (by simp only [List.length_append]; omega)
          (by simp only [List.length_append]; omega)
        obtain ⟨c, hc, hfc, -⟩ := hTu.1.2.2
        exact Rank2.root_no_letter T (by omega) hc (S71.fracPower_infix hfc hin) d hdk
      ·
        have hle : B₁.length + y ≤ Xs.length := by omega
        have hPC : X.take (B₁.length + y) <+: C := by
          have h1 : X.take (B₁.length + y) = Xs.take (B₁.length + y) := by
            rw [hXg, List.take_append_of_le_length hle]
          rw [h1, hCg]
          exact (List.take_prefix _ _).trans ⟨J₂ ++ Csuf, by simp only [List.append_assoc]⟩
        have hXl : B₁.length + y ≤ X.length := by
          rw [hXg]; simp only [List.length_append]; omega
        have hPA : X.take (B₁.length + y) <+: A'' :=
          List.prefix_of_prefix_length_le (List.take_prefix _ _) hA''X
            (by rw [List.length_take]; omega)
        have := GapMid.pre_off hPC hPA
        rw [List.length_take, ← hlc] at this
        omega
  ·
    have hw7 : X = (Xa ++ B₁) ++ GapMid.pw Y 7 ++ (B₂ ++ Xb) := by
      rw [hXg, hXs]; simp only [List.append_assoc]
    have hXl : X.length = Xa.length + Xs.length + Xb.length := by
      rw [hXg]; simp only [List.length_append]
    exact oldLetterGenL T hT hcan1 hodd (by omega) hn hκ hA (List.prefix_refl X) hXA hX hYw hTu hw7
      (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)

end Count

end Letter6

end BurnsideOdd
