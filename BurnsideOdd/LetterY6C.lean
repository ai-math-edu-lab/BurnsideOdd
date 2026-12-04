import BurnsideOdd.LetterY6B
import BurnsideOdd.Letter6C
import BurnsideOdd.NLow2C
import BurnsideOdd.RunClsI

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace LetterY6

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RankR GapMid2 Letter6

section Letter

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)

include hT hcan1 in
theorem decLetterL4 (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {X : Wd m}
    (hX : Rank2.LetterWord T X) {P u M' R R' Pre : Wd m}
    (H : (ctxR T).WordHyp (5 * τ + 3) (P ++ u ++ (M' ++ R)))
    (H' : (ctxR T).WordHyp (5 * τ + 3) (P ++ u ++ (M' ++ R')))
    (hl : (ctxR T).LongOcc (5 * τ + 3) (P ++ u ++ (M' ++ R)) P u (M' ++ R))
    (hreg : Pre ++ (List.replicate 4 X).flatten = P ++ u ++ M')
    (hpre : P.length + u.length ≤ Pre.length) :
    (P.length ∈ (ctxR T).canCfgW (5 * τ + 3) (thr n τ) mSeq (tieCR T (P ++ u ++ (M' ++ R)))
        (P ++ u ++ (M' ++ R)) ↔
      P.length ∈ (ctxR T).canCfgW (5 * τ + 3) (thr n τ) mSeq (tieCR T (P ++ u ++ (M' ++ R')))
        (P ++ u ++ (M' ++ R'))) := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨hR7, hL7, hTR, hTL⟩ := letter_tools4 T hT hcan1 hodd hτ hn hX
  have K₀ := ctxR_std T (by omega) (by omega)
  have hXl : 0 < X.length := hX.1.length_pos
  have e7 : ((List.replicate 4 X).flatten).length = 4 * X.length := length_flatten_replicate _ _
  have hQl : (P ++ u ++ M').length = Pre.length + 4 * X.length := by
    rw [← hreg, List.length_append, e7]
  have eW : ∀ Q : Wd m, P ++ u ++ (M' ++ Q) = (P ++ u ++ M') ++ Q := fun Q => by
    simp only [List.append_assoc]
  have hwin : ∀ Q : Wd m, win (P ++ u ++ (M' ++ Q)) 0 ((P ++ u ++ M').length - 0) = P ++ u ++ M' := by
    intro Q
    rw [eW, Nat.sub_zero]
    simp only [win, List.drop_zero]
    exact List.take_left' rfl
  have ho : OccAt (ctxR T) (5 * τ + 3) (P ++ u ++ (M' ++ R)) P.length u := ⟨P, M' ++ R, hl, rfl⟩
  have hX7 : win (P ++ u ++ (M' ++ R)) Pre.length (4 * X.length) = (List.replicate 4 X).flatten := by
    have e : P ++ u ++ (M' ++ R) = Pre ++ (List.replicate 4 X).flatten ++ R := by
      rw [eW, ← hreg]
    rw [← e7]; exact win_of_eq e
  have hlenW : ∀ Q : Wd m, (P ++ u ++ (M' ++ Q)).length = (P ++ u ++ M').length + Q.length := by
    intro Q; simp only [List.length_append]; omega
  have key := decide_eqBN (C := ctxR T) (θ := 5 * τ + 3) (lam := thr n τ) (m := mSeq) (lo := 0)
    (hi := 2 * (ctxR T).n + 1) (X := X) (tieW := tieCR T) hC K₀ (ctxR_can_winv T)
    (ctxR_tri_winv T) hR7 hL7 (L510.tieAgree_tieCR T (by omega) (by omega) 0 _) hTR hTL
    (W := P ++ u ++ (M' ++ R)) (W' := P ++ u ++ (M' ++ R')) (s := 0) (e := (P ++ u ++ M').length)
    (s' := 0) (a := P.length) (u := u) H H' ho (by rw [hwin R, hwin R']) (Nat.zero_le _)
    (by simp only [List.length_append]; omega) (by rw [hlenW]; omega) (by rw [hlenW]; omega)
    (by rcases Nat.eq_zero_or_pos P.length with h | h
        · exact Or.inr ⟨h, rfl⟩
        · exact Or.inl h)
    (Or.inl (by omega)) (meas_all hC H ho) (Or.inl ⟨rfl, rfl⟩)
    (Or.inr ⟨Pre.length, by omega, Nat.zero_le _, by omega, hX7⟩)
    (Or.inr (Or.inr ⟨rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩)
  simpa using key

include hT hcan1 in
theorem decLetterR4 (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {X : Wd m}
    (hX : Rank2.LetterWord T X) {L L' M u R Suf : Wd m}
    (H : (ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ R))
    (H' : (ctxR T).WordHyp (5 * τ + 3) (L' ++ M ++ u ++ R))
    (hl : (ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ R) (L ++ M) u R)
    (hreg : (List.replicate 4 X).flatten ++ Suf = M ++ u) (hM : 0 < M.length) :
    ((L ++ M).length ∈ (ctxR T).canCfgW (5 * τ + 3) (thr n τ) mSeq (tieCR T (L ++ M ++ u ++ R))
        (L ++ M ++ u ++ R) ↔
      (L' ++ M).length ∈ (ctxR T).canCfgW (5 * τ + 3) (thr n τ) mSeq (tieCR T (L' ++ M ++ u ++ R))
        (L' ++ M ++ u ++ R)) := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨hR7, hL7, hTR, hTL⟩ := letter_tools4 T hT hcan1 hodd hτ hn hX
  have K₀ := ctxR_std T (by omega) (by omega)
  have hXl : 0 < X.length := hX.1.length_pos
  have e7 : ((List.replicate 4 X).flatten).length = 4 * X.length := length_flatten_replicate _ _
  have hlen : ∀ L₀ : Wd m, (L₀ ++ M ++ u ++ R).length = L₀.length + (M ++ u ++ R).length := by
    intro L₀; simp only [List.length_append]; omega
  have hdrop : ∀ L₀ : Wd m, (L₀ ++ M ++ u ++ R).drop L₀.length = M ++ u ++ R := by
    intro L₀; simp [List.append_assoc]
  have ho : OccAt (ctxR T) (5 * τ + 3) (L ++ M ++ u ++ R) (L ++ M).length u := ⟨L ++ M, R, hl, rfl⟩
  have hw : win (L ++ M ++ u ++ R) L.length ((L ++ M ++ u ++ R).length - L.length) =
      win (L' ++ M ++ u ++ R) L'.length ((L ++ M ++ u ++ R).length - L.length) := by
    rw [win_full, hdrop, show (L ++ M ++ u ++ R).length - L.length =
      (L' ++ M ++ u ++ R).length - L'.length by rw [hlen, hlen]; omega, win_full, hdrop]
  have hLE : LeftEndN 4 X (L ++ M ++ u ++ R) L.length (L ++ M).length u.length := by
    refine ⟨Suf, ?_⟩
    have e : L ++ M ++ u ++ R = L ++ (M ++ u) ++ R := by simp only [List.append_assoc]
    have h1 := win_of_eq e
    rw [show (L ++ M).length + u.length - L.length = (M ++ u).length by
      simp only [List.length_append]; omega, h1, ← hreg]
  have key := decide_eqBN (C := ctxR T) (θ := 5 * τ + 3) (lam := thr n τ) (m := mSeq) (lo := 0)
    (hi := 2 * (ctxR T).n + 1) (X := X) (tieW := tieCR T) hC K₀ (ctxR_can_winv T)
    (ctxR_tri_winv T) hR7 hL7 (L510.tieAgree_tieCR T (by omega) (by omega) 0 _) hTR hTL
    (W := L ++ M ++ u ++ R) (W' := L' ++ M ++ u ++ R) (s := L.length)
    (e := (L ++ M ++ u ++ R).length) (s' := L'.length) (a := (L ++ M).length) (u := u) H H' ho hw
    (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega) le_rfl
    (by rw [hlen, hlen]; omega)
    (Or.inl (by simp only [List.length_append]; omega))
    (Or.inr ⟨rfl, by rw [hlen, hlen]; omega⟩) (meas_all hC H ho) (Or.inr hLE)
    (Or.inl ⟨rfl, by rw [hlen, hlen]; omega⟩) (Or.inl ⟨rfl, by rw [hlen, hlen]; omega⟩)
    (Or.inr (Or.inr ⟨rfl, by rw [hlen, hlen]; omega⟩))
  have e : L'.length + ((L ++ M).length - L.length) = (L' ++ M).length := by
    simp only [List.length_append]; omega
  rw [e] at key
  exact key

end Letter

section OldGen

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)

include hT hcan1 in
theorem oldLetterGenL4 (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {κ : ℚ}
    (hκ : κ + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ)) {A W L : Wd m}
    (hA : A ∈ (rankData T (tieCR T) (T.dec 1)).Can) (hLW : L <+: W) (hLA : L <+: A)
    (hW : W ∈ S47.SCan (ctxR T) κ) {Y : Wd m} (hY : Rank2.LetterWord T Y)
    {P u S Pre Suf : Wd m} (hTu : Turned T (tieCR T) W P u S)
    (hw : W = Pre ++ (List.replicate 4 Y).flatten ++ Suf)
    (h1 : P.length + u.length ≤ Pre.length) (h2 : Pre.length + 4 * Y.length ≤ L.length) :
    False := by
  obtain ⟨hl, hmem⟩ := hTu
  have HW := wordHyp_Z T hτ hκ hW
  obtain ⟨HA, hfix⟩ := canon_data T (T.dec 1) hT hodd hτ hn hA
  set Q := Pre ++ (List.replicate 4 Y).flatten with hQ
  have e7 : ((List.replicate 4 Y).flatten).length = 4 * Y.length := length_flatten_replicate _ _
  have hQl : Q.length = Pre.length + 4 * Y.length := by rw [hQ, List.length_append, e7]
  have hQW : Q <+: W := ⟨Suf, hw.symm⟩
  have hQA : Q <+: A := (List.prefix_of_prefix_length_le hQW hLW (by omega)).trans hLA
  obtain ⟨Arest, hArest⟩ := hQA
  have hPuQ : P ++ u <+: Q := by
    have hPuW : P ++ u <+: W := ⟨S, hl.1.symm⟩
    exact List.prefix_of_prefix_length_le hPuW hQW
      (by simp only [List.length_append] at *; omega)
  obtain ⟨M', hM'⟩ := hPuQ
  have eW : W = P ++ u ++ (M' ++ Suf) := by rw [hw, ← hM']; simp only [List.append_assoc]
  have eA : A = P ++ u ++ (M' ++ Arest) := by rw [← hArest, ← hM']; simp only [List.append_assoc]
  have hSeq : S = M' ++ Suf := by
    have h := hl.1.symm.trans eW
    simpa only [List.append_assoc, List.append_cancel_left_eq] using h
  rw [hSeq] at hl
  have key := decLetterL4 T hT hcan1 hodd hτ (by omega) hY (R := Suf) (R' := Arest)
    (by rw [← eW]; exact HW) (by rw [← eA]; exact HA) (by rw [← eW]; exact hl) hM'.symm h1
  rw [← eW, ← eA, hfix] at key
  exact List.not_mem_nil (key.mp hmem)

include hT hcan1 in
theorem oldLetterGenR4 (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {κ : ℚ}
    (hκ : κ + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ)) {B W R : Wd m}
    (hB : B ∈ (rankData T (tieCR T) (T.dec 1)).Can) (hRW : R <:+ W) (hRB : R <:+ B)
    (hW : W ∈ S47.SCan (ctxR T) κ) {Y : Wd m} (hY : Rank2.LetterWord T Y)
    {P u S Pre Suf : Wd m} (hTu : Turned T (tieCR T) W P u S)
    (hw : W = Pre ++ (List.replicate 4 Y).flatten ++ Suf)
    (h1 : W.length ≤ Pre.length + R.length) (h2 : Pre.length < P.length)
    (h3 : Pre.length + 4 * Y.length ≤ P.length + u.length) : False := by
  obtain ⟨hl, hmem⟩ := hTu
  have HW := wordHyp_Z T hτ hκ hW
  obtain ⟨HB, hfix⟩ := canon_data T (T.dec 1) hT hodd hτ hn hB
  have e7 : ((List.replicate 4 Y).flatten).length = 4 * Y.length := length_flatten_replicate _ _
  have hPW : P <+: W := ⟨u ++ S, by rw [hl.1]; simp only [List.append_assoc]⟩
  have hPreP : Pre <+: P :=
    List.prefix_of_prefix_length_le ⟨(List.replicate 4 Y).flatten ++ Suf,
      by rw [hw]; simp only [List.append_assoc]⟩ hPW h2.le
  obtain ⟨M, hPM'⟩ := hPreP
  have hPM : P = Pre ++ M := hPM'.symm
  have eW : W = Pre ++ M ++ u ++ S := by rw [← hPM]; exact hl.1
  have hQPu : Pre ++ (List.replicate 4 Y).flatten <+: Pre ++ M ++ u := by
    have hPuW : Pre ++ M ++ u <+: W := ⟨S, eW.symm⟩
    exact List.prefix_of_prefix_length_le ⟨Suf, hw.symm⟩ hPuW
      (by rw [← hPM]; simp only [List.length_append, e7]; omega)
  obtain ⟨Suf₀, hSuf₀⟩ := hQPu
  have hreg : (List.replicate 4 Y).flatten ++ Suf₀ = M ++ u := by
    have h : Pre ++ ((List.replicate 4 Y).flatten ++ Suf₀) = Pre ++ (M ++ u) := by
      rw [← List.append_assoc, hSuf₀]; simp only [List.append_assoc]
    exact List.append_cancel_left h
  obtain ⟨W₀, hW₀⟩ := hRW
  obtain ⟨B₀, hB₀⟩ := hRB
  have hW0P : W₀ <+: Pre := by
    have hW0W : W₀ <+: W := ⟨R, hW₀⟩
    have hPreW : Pre <+: W := ⟨M ++ u ++ S, by rw [eW]; simp only [List.append_assoc]⟩
    have := congrArg List.length hW₀
    simp only [List.length_append] at this
    exact List.prefix_of_prefix_length_le hW0W hPreW (by omega)
  obtain ⟨Pre', hPre'⟩ := hW0P
  have hR : R = Pre' ++ M ++ u ++ S := by
    have h : W₀ ++ R = W₀ ++ (Pre' ++ M ++ u ++ S) := by
      rw [hW₀, eW, ← hPre']; simp only [List.append_assoc]
    exact List.append_cancel_left h
  have eB : B = (B₀ ++ Pre') ++ M ++ u ++ S := by
    rw [← hB₀, hR]; simp only [List.append_assoc]
  have hlZ : (ctxR T).LongOcc (5 * τ + 3) (Pre ++ M ++ u ++ S) (Pre ++ M) u S := by
    rw [← eW, ← hPM]; exact hl
  have key := decLetterR4 T hT hcan1 hodd hτ (by omega) hY (L := Pre) (L' := B₀ ++ Pre')
    (by rw [← eW]; exact HW) (by rw [← eB]; exact HB) hlZ hreg
    (by have := congrArg List.length hPM; simp only [List.length_append] at this; omega)
  rw [← eW, ← hPM, ← eB, hfix] at key
  exact List.not_mem_nil (key.mp hmem)

end OldGen

section Count

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)

include hT hcan1 in
theorem letter_core'' (hodd : n % 2 = 1) (hτ : 12 ≤ τ) (hn : 38 * τ + 18 ≤ n) {κ : ℚ}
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
    hgl, hgr, hlcB, hdqB⟩ := stretch T (by omega) hn hAlt hCalt hV hmid 9 (by omega)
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
  have hXsl : Xs.length = B₁.length + 9 * y + B₂.length := by
    rw [hXs]; simp only [List.length_append, hpl]
  have pBase : GapMid.pw Y 9 = GapMid.pw Y 3 ++ (Y ++ (Y ++ (Y ++ GapMid.pw Y 3))) := by
    simp only [GapMid.pw, show 9 = 3 + (1 + (1 + (1 + 3))) from rfl, rep_add2,
      List.replicate_one, List.flatten_singleton]
  have p4l : GapMid.pw Y 4 = GapMid.pw Y 3 ++ Y := by
    simp only [GapMid.pw, show 4 = 3 + 1 from rfl, rep_add2, List.replicate_one, List.flatten_singleton]
  have p4r : GapMid.pw Y 4 = Y ++ GapMid.pw Y 3 := by
    simp only [GapMid.pw, show 4 = 1 + 3 from rfl, rep_add2, List.replicate_one, List.flatten_singleton]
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
  rcases Nat.lt_or_ge lam (z + 4 * y) with hcl | hcl
  · rcases Nat.lt_or_ge (z + 5 * y) mu with hcr | hcr
    ·
      have hp := fun (U W : Wd m) (hP : X = U ++ Y ++ W) (h1 : lam < U.length + y)
          (h2 : U.length < mu) =>
        period_hits hXd hP h1 h2 (hpoor _ (Or.inl hp₁)) (hpoor _ hp₂) (hpoor _ (Or.inl hp₃))
      have base : X = (Xa ++ B₁ ++ GapMid.pw Y 3) ++ (Y ++ (Y ++ (Y ++ GapMid.pw Y 3))) ++
          (B₂ ++ Xb) := by
        rw [hXg, hXs, pBase]; simp only [List.append_assoc]
      have h6 := hp (Xa ++ B₁ ++ GapMid.pw Y 3) (Y ++ Y ++ GapMid.pw Y 3 ++ B₂ ++ Xb)
        (by rw [base]; simp only [List.append_assoc])
        (by simp only [List.length_append, hpl]; omega) (by simp only [List.length_append, hpl]; omega)
      have h7 := hp (Xa ++ B₁ ++ GapMid.pw Y 3 ++ Y) (Y ++ GapMid.pw Y 3 ++ B₂ ++ Xb)
        (by rw [base]; simp only [List.append_assoc])
        (by simp only [List.length_append, hpl]; omega) (by simp only [List.length_append, hpl]; omega)
      have h8 := hp (Xa ++ B₁ ++ GapMid.pw Y 3 ++ Y ++ Y) (GapMid.pw Y 3 ++ B₂ ++ Xb)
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
      have j1 : X = (Xa ++ B₁ ++ GapMid.pw Y 3 ++ (e :: (E ++ List.replicate (τ - 1) d))) ++ [d, e] ++
          ((E ++ List.replicate τ d) ++ Y ++ GapMid.pw Y 3 ++ B₂ ++ Xb) := by
        rw [base]
        have : Y ++ (Y ++ (Y ++ GapMid.pw Y 3)) = (Y ++ Y) ++ (Y ++ GapMid.pw Y 3) := by
          simp only [List.append_assoc]
        rw [this, hYj]; simp only [List.append_assoc]
      have j2 : X = (Xa ++ B₁ ++ GapMid.pw Y 3 ++ Y ++ (e :: (E ++ List.replicate (τ - 1) d))) ++ [d, e] ++
          ((E ++ List.replicate τ d) ++ GapMid.pw Y 3 ++ B₂ ++ Xb) := by
        rw [base]
        have : Y ++ (Y ++ (Y ++ GapMid.pw Y 3)) = Y ++ (Y ++ Y) ++ GapMid.pw Y 3 := by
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
      have hw7 : X = (Xa ++ B₁ ++ GapMid.pw Y 3 ++ Y ++ Y) ++ GapMid.pw Y 4 ++ (B₂ ++ Xb) := by
        rw [hXg, hXs, pBase, p4r]; simp only [List.append_assoc]
      have hPrel : (Xa ++ B₁ ++ GapMid.pw Y 3 ++ Y ++ Y).length = z + 5 * y := by
        simp only [List.length_append, hpl]; omega
      rcases hgr with ⟨rfl, rfl, rfl⟩ | ⟨P, u, S, hTu, hPu⟩
      ·
        have p8 : GapMid.pw Y 9 = GapMid.pw Y 8 ++ Y := by
          simp only [GapMid.pw, show 9 = 8 + 1 from rfl, rep_add2, List.replicate_one,
            List.flatten_singleton]
        have hQX : Y ++ B₂ <:+ X := ⟨Xa ++ B₁ ++ GapMid.pw Y 8, by
          rw [hXg, hXs, p8]; simp only [List.append_assoc, List.append_nil]⟩
        have hQC : Y ++ B₂ <:+ C := ⟨Cpre ++ J₁ ++ B₁ ++ GapMid.pw Y 8, by
          rw [hCg, hXs, p8]; simp only [List.append_assoc, List.append_nil]⟩
        have hQR : Y ++ B₂ <:+ R := List.suffix_of_suffix_length_le hQX hRX
          (by simp only [List.length_append] at hXl' ⊢; omega)
        have := GapMid.suf_dQ hQC (hQR.trans hRB) hdM
        rw [← hdq] at this
        have hCl2 : C.length = Cpre.length + J₁.length + Xs.length := by
          rw [hCg]; simp only [List.length_append, List.length_nil]; omega
        simp only [List.length_append] at this
        omega
      · have h3 : (Xa ++ B₁ ++ GapMid.pw Y 3 ++ Y ++ Y).length + 4 * y ≤ P.length + u.length := by
          rw [hPrel]; simp only [List.length_append] at hPu; omega
        refine oldLetterGenR4 T hT hcan1 hodd (by omega) hn hκ hB hRX hRB' hX hYw hTu hw7
          (by rw [hPrel]; omega) ?_ h3
        by_contra hPP
        push Not at hPP
        have hin : GapMid.pw Y 4 <:+: u := GapMid.infix_of_pos hTu.1.1 hw7 hPP (by rw [hpl]; exact h3)
        obtain ⟨c, hc, hfc, -⟩ := hTu.1.2.2
        exact Rank2.root_no_letter T (by omega) hc (S71.fracPower_infix hfc hin) d
          (hdk.trans (by rw [p4r]; exact List.infix_append_left))
  ·
    have hw7 : X = (Xa ++ B₁) ++ GapMid.pw Y 4 ++ (Y ++ Y ++ GapMid.pw Y 3 ++ B₂ ++ Xb) := by
      rw [hXg, hXs, pBase, p4l]; simp only [List.append_assoc]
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
    · exact oldLetterGenL4 T hT hcan1 hodd (by omega) hn hκ hA hLX hLA' hX hYw hTu hw7
        (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)

end Count

section Final

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)

include hT in
theorem letter_of_data'' (hI3 : Final5.Inv3 T) (hodd : n % 2 = 1) (hτ : 12 ≤ τ)
    (hn : 38 * τ + 18 ≤ n) (HA : AltLetter2 T ((n : ℚ) - (9 * (τ : ℚ) + 5)))
    {A B A'' E B'' : Wd m} (hI : Inst T (tieCR T) (T.dec 1) A B A'' E B'')
    (hdata : MidPoorData' T A'' E B'' ((n : ℚ) - (9 * (τ : ℚ) + 5))) {V : Wd m} (hV : LetterV T V)
    (hmid : (List.replicate τ V).flatten <:+: P719.mid (Final.DF T) A'' E B'') : False := by
  have hcan1 : ∀ X, T.can 1 X = Low.can1 n X := hI3.2 rfl
  obtain ⟨X, L, m₁, m₂, m₃, R, hX, hXd, hp₁, hp₂, hp₃, hLA, hRB, hcZ⟩ := hdata
  obtain ⟨q₀, t, Bk, hCalt, hAlt⟩ := HA X hX
  obtain ⟨A₁, hA₁⟩ := hI.1.2.2.1
  obtain ⟨B₀, hB₀⟩ := hI.1.2.2.2.1
  exact letter_core'' T hT hcan1 hodd hτ hn kappa0_ok hI.1.1 hI.1.2.1 ⟨A₁, hA₁⟩ ⟨B₀, hB₀⟩ hX hXd
    hp₁ hp₂ hp₃ hLA hRB hAlt (C := cZ T (tieCR T) (T.dec 1) A'' E B'') (hcZ.trans hCalt) hV hmid

include hT in
theorem midLetter2_full'' (hI3 : Final5.Inv3 T) (hodd : n % 2 = 1) (hτ : 12 ≤ τ)
    (hn : 38 * τ + 18 ≤ n) (HA : AltLetter2 T ((n : ℚ) - (9 * (τ : ℚ) + 5)))
    (HS : SeamPoor2' T ((n : ℚ) - (9 * (τ : ℚ) + 5))) : MidLetter2 T := by
  intro A B A'' E B'' hI V hV hd hno hmid
  have hcan1 : ∀ X, T.can 1 X = Low.can1 n X := hI3.2 rfl
  have hLV : LetterV T V := ⟨hV, hd, hno⟩
  by_cases hZ : A'' ++ E ++ B'' ∈ S47.SCan (ctxR T) ((n : ℚ) - (9 * (τ : ℚ) + 5))
  · rcases hI.2.1 with ⟨A0, B0, hA0, hB0, e1, e2, e3⟩ | h2
    · exact letter_of_data'' T hT hI3 hodd hτ hn HA hI
        (midPoorData_prod' T hT hI3 hodd (by omega) hn ⟨hZ, A0, B0, hA0, hB0, e1, e2, e3⟩) hLV hmid
    · exact prefix_branch_letter' T hT hcan1 hodd (by omega) hn HA hI hZ h2 hLV hmid
  · exact letter_of_data'' T hT hI3 hodd hτ hn HA hI (HS A B A'' E B'' hI hZ) hLV hmid

include hT in
theorem midLetter2_closed'' (hI3 : Final5.Inv3 T) (hodd : n % 2 = 1) (hτ : 12 ≤ τ)
    (hn : 38 * τ + 18 ≤ n) : MidLetter2 T :=
  midLetter2_full'' T hT hI3 hodd hτ hn
    (altLetter2_holds T hT (hI3.2 rfl) hodd (by omega) hn)
    (seamPoor2_holds' T hT (hI3.2 rfl) (by omega) hn hodd)

include hT in
theorem gapMidAct_rank2_of_r78'' (hI3 : Final5.Inv3 T) (hodd : n % 2 = 1) (hτ : 12 ≤ τ)
    (hn : 38 * τ + 18 ≤ n)
    (H78 : ∀ (A B A'' E B'' V : Wd m), Inst T (tieCR T) (T.dec 1) A B A'' E B'' → NonRoot T V →
      R78 (ctxR T) V →
      ¬ (List.replicate τ V).flatten <:+: P719.mid (Final.DF T) A'' E B'') :
    P719a.GapMidAct T (Final.DF T) (CyclFree T (Final.DF T)) := by
  have HLet := midLetter2_closed'' T hT hI3 hodd hτ hn
  intro A B A'' E B'' hH hAct hne V hVp hVc hVrel hV
  have hI : Inst T (tieCR T) (T.dec 1) A B A'' E B'' := ⟨hH, hAct, hne⟩
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hlow : ∀ j, 1 ≤ j → j ≤ 1 → (List.replicate n V).flatten ∉ T.Rel j := by
    intro j h1 h2
    have := hVrel j h1 (by omega)
    rwa [setData_rel_of_le T _ h2] at this
  have htop : (List.replicate n V).flatten ∉ relDef T := by
    have := hVrel (1 + 1) (by omega) le_rfl
    rw [setData_rel_succ] at this
    exact this
  have hNR : NonRoot T V := ⟨hVp, hVc, hlow, htop⟩
  by_cases hroot : ∃ c ∈ (ctxR T).Root, CycContains V (List.replicate τ c).flatten
  · obtain ⟨c, hcR, hcc⟩ := hroot
    exact H78 A B A'' E B'' V hI hNR (Rank2.r78_of_cyc T hC hcR (by omega) hcc) hV
  · simp only [not_exists, not_and] at hroot
    rcases Low.r78_or_letter_two T hT hC (by omega) (by omega) hVc hVp hlow htop with h78 | ⟨d', hd'⟩
    · exfalso
      obtain ⟨a₀, a₁, X₁, kr, mm, ha, -, hmm, hrot, -⟩ := h78
      apply hroot (a₀ ++ a₁) ha ⟨kr, ?_⟩
      rw [hrot]
      exact (S71.pow_infix_block a₀ hmm).trans (List.prefix_append _ _).isInfix
    · exact HLet A B A'' E B'' hI V hNR ⟨d', hd'⟩ hroot hV

end Final

end LetterY6

end BurnsideOdd
