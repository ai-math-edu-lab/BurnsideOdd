import BurnsideOdd.GapMid2B
import BurnsideOdd.GapLongC
import BurnsideOdd.GapMidD
import BurnsideOdd.GapMidE
import BurnsideOdd.CanAlt
import BurnsideOdd.Prop719ActB

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid2

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RankR

section Words

variable {α : Type*}

theorem pos_split {C A B D U w V : List α} (h1 : C = A ++ B ++ D) (h2 : C = U ++ w ++ V)
    (hA : A.length ≤ U.length) (hB : U.length + w.length ≤ A.length + B.length) :
    ∃ B₁ B₂, B = B₁ ++ w ++ B₂ ∧ B₁.length = U.length - A.length := by
  set k := U.length - A.length with hk
  have e1 : C.drop U.length = w ++ V := by rw [h2, List.append_assoc, List.drop_left]
  have e2 : C.drop U.length = B.drop k ++ D := by
    have : U.length = A.length + k := by omega
    rw [h1, this, List.append_assoc, ← List.drop_drop, List.drop_left,
      List.drop_append_of_le_length (by omega)]
  have hw : w <+: B.drop k :=
    List.prefix_of_prefix_length_le ⟨V, e1.symm.trans e2⟩ (List.prefix_append _ _)
      (by rw [List.length_drop]; omega)
  obtain ⟨B₂, hB₂⟩ := hw
  refine ⟨B.take k, B₂, ?_, by rw [List.length_take]; omega⟩
  rw [List.append_assoc, hB₂, List.take_append_drop]

theorem rot_rep2 (V : List α) {r : ℕ} (hr : r ≤ V.length) (N : ℕ) :
    (List.replicate (N + 1) V).flatten =
      V.take r ++ (List.replicate N (V.rotate r)).flatten ++ V.drop r := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_succ, List.flatten_cons,
      List.rotate_eq_drop_append_take hr]
    conv_lhs => lhs; rw [← List.take_append_drop r V]
    simp only [List.append_assoc]

theorem rep_add2 (Y : List α) (i j : ℕ) :
    (List.replicate (i + j) Y).flatten =
      (List.replicate i Y).flatten ++ (List.replicate j Y).flatten := by
  rw [List.replicate_add, List.flatten_append]

theorem not_lr_of_block {m : ℕ} {Y : Wd m} {d : Fin m × Bool} {τ : ℕ} (hτ : 2 ≤ τ)
    (hY : Primitive Y) (hd : List.replicate τ d <:+: Y) : ¬ P719a.Lr Y := by
  intro hL
  have hdY : d ∈ Y := hd.subset (List.mem_replicate.2 ⟨by omega, rfl⟩)
  have hrep : Y = List.replicate Y.length d :=
    List.eq_replicate_iff.2 ⟨rfl, fun b hb => hL b hb d hdY⟩
  have hl := hd.length_le
  rw [List.length_replicate] at hl
  have := hY [d] Y.length (by rw [List.flatten_replicate_singleton]; exact hrep)
  omega

end Words

section OldGen

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)

include hT hcan1 in
theorem oldLetterGenL (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {κ : ℚ}
    (hκ : κ + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ)) {A W L : Wd m}
    (hA : A ∈ (rankData T (tieCR T) (T.dec 1)).Can) (hLW : L <+: W) (hLA : L <+: A)
    (hW : W ∈ S47.SCan (ctxR T) κ) {Y : Wd m} (hY : Rank2.LetterWord T Y)
    {P u S Pre Suf : Wd m} (hTu : Turned T (tieCR T) W P u S)
    (hw : W = Pre ++ (List.replicate 7 Y).flatten ++ Suf)
    (h1 : P.length + u.length ≤ Pre.length) (h2 : Pre.length + 7 * Y.length ≤ L.length) :
    False := by
  obtain ⟨hl, hmem⟩ := hTu
  have HW := wordHyp_Z T hτ hκ hW
  obtain ⟨HA, hfix⟩ := canon_data T (T.dec 1) hT hodd hτ hn hA
  set Q := Pre ++ (List.replicate 7 Y).flatten with hQ
  have e7 : ((List.replicate 7 Y).flatten).length = 7 * Y.length := length_flatten_replicate _ _
  have hQl : Q.length = Pre.length + 7 * Y.length := by rw [hQ, List.length_append, e7]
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
  have key := decLetterL T hT hcan1 hodd hτ (by omega) hY (R := Suf) (R' := Arest)
    (by rw [← eW]; exact HW) (by rw [← eA]; exact HA) (by rw [← eW]; exact hl) hM'.symm h1
  rw [← eW, ← eA, hfix] at key
  exact List.not_mem_nil (key.mp hmem)

include hT hcan1 in
theorem oldLetterGenR (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {κ : ℚ}
    (hκ : κ + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ)) {B W R : Wd m}
    (hB : B ∈ (rankData T (tieCR T) (T.dec 1)).Can) (hRW : R <:+ W) (hRB : R <:+ B)
    (hW : W ∈ S47.SCan (ctxR T) κ) {Y : Wd m} (hY : Rank2.LetterWord T Y)
    {P u S Pre Suf : Wd m} (hTu : Turned T (tieCR T) W P u S)
    (hw : W = Pre ++ (List.replicate 7 Y).flatten ++ Suf)
    (h1 : W.length ≤ Pre.length + R.length) (h2 : Pre.length < P.length)
    (h3 : Pre.length + 7 * Y.length ≤ P.length + u.length) : False := by
  obtain ⟨hl, hmem⟩ := hTu
  have HW := wordHyp_Z T hτ hκ hW
  obtain ⟨HB, hfix⟩ := canon_data T (T.dec 1) hT hodd hτ hn hB
  have e7 : ((List.replicate 7 Y).flatten).length = 7 * Y.length := length_flatten_replicate _ _
  have hPW : P <+: W := ⟨u ++ S, by rw [hl.1]; simp only [List.append_assoc]⟩
  have hPreP : Pre <+: P :=
    List.prefix_of_prefix_length_le ⟨(List.replicate 7 Y).flatten ++ Suf,
      by rw [hw]; simp only [List.append_assoc]⟩ hPW h2.le
  obtain ⟨M, hPM'⟩ := hPreP
  have hPM : P = Pre ++ M := hPM'.symm
  have eW : W = Pre ++ M ++ u ++ S := by rw [← hPM]; exact hl.1
  have hQPu : Pre ++ (List.replicate 7 Y).flatten <+: Pre ++ M ++ u := by
    have hPuW : Pre ++ M ++ u <+: W := ⟨S, eW.symm⟩
    exact List.prefix_of_prefix_length_le ⟨Suf, hw.symm⟩ hPuW
      (by rw [← hPM]; simp only [List.length_append, e7]; omega)
  obtain ⟨Suf₀, hSuf₀⟩ := hQPu
  have hreg : (List.replicate 7 Y).flatten ++ Suf₀ = M ++ u := by
    have h : Pre ++ ((List.replicate 7 Y).flatten ++ Suf₀) = Pre ++ (M ++ u) := by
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
  have key := decLetterR T hT hcan1 hodd hτ (by omega) hY (L := Pre) (L' := B₀ ++ Pre')
    (by rw [← eW]; exact HW) (by rw [← eB]; exact HB) hlZ hreg
    (by have := congrArg List.length hPM; simp only [List.length_append] at this; omega)
  rw [← eW, ← hPM, ← eB, hfix] at key
  exact List.not_mem_nil (key.mp hmem)

end OldGen

section Gap

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞))

open CanAlt

def AltL2 (X : Wd m) (q₀ t : ℕ) (Bk : ℕ → Blk (Fin m × Bool)) : Prop :=
  q₀ ≤ X.length ∧ (t = 0 → q₀ = X.length) ∧
  (0 < t → ∃ P u S, Turned T (tieCR T) X P u S ∧ q₀ ≤ P.length + u.length) ∧
  ∀ j, j < t →
    (Bk j).ℓ = ((Bk j).D ++ (Bk j).v ++ (Bk j).E).length ∧
    P719a.Lr (Bk j).D ∧ P719a.Lr (Bk j).E ∧
    (∃ c ∈ (ctxR T).Root, FracPower c (Bk j).v ∧ (2 * τ + 2) * c.length ≤ (Bk j).v.length) ∧
    (Bk j).p ≤ (Bk j).q ∧ (Bk j).q ≤ X.length ∧
    (∃ P u S, Turned T (tieCR T) X P u S ∧ P.length + u.length ≤ (Bk j).p) ∧
    (j + 1 < t → ∃ P u S, Turned T (tieCR T) X P u S ∧ (Bk j).q ≤ P.length + u.length) ∧
    (j + 1 = t → (Bk j).q = X.length)

def GapOut (X C : Wd m) (ds de : ℕ) : Prop :=
  ∃ Cpre J₁ Xa Xs Xb J₂ Csuf : Wd m,
    C = Cpre ++ J₁ ++ Xs ++ J₂ ++ Csuf ∧ X = Xa ++ Xs ++ Xb ∧ P719a.Lr J₁ ∧ P719a.Lr J₂ ∧
    Cpre.length ≤ ds ∧ de ≤ (Cpre ++ J₁ ++ Xs ++ J₂).length ∧
    ((Xa = [] ∧ Cpre = [] ∧ J₁ = []) ∨
      ∃ P u S, Turned T (tieCR T) X P u S ∧ P.length + u.length ≤ Xa.length) ∧
    ((Xb = [] ∧ J₂ = [] ∧ Csuf = []) ∨
      ∃ P u S, Turned T (tieCR T) X P u S ∧ (Xa ++ Xs).length ≤ P.length + u.length)

theorem wseg_split {α : Type*} (W : List α) {p q : ℕ} (hpq : p ≤ q) (_hq : q ≤ W.length) :
    W = W.take p ++ wseg W p q ++ W.drop q := by
  unfold wseg
  have e : (W.drop p).drop (q - p) = W.drop q := by
    rw [List.drop_drop]; congr 1; omega
  rw [List.append_assoc, ← e, List.take_append_drop, List.take_append_drop]

theorem word_full {α : Type*} (W : List α) (b : Blk α) (h : b.ℓ = (b.D ++ b.v ++ b.E).length) :
    b.word W = b.D ++ b.v ++ b.E ++ wseg W b.p b.q := by
  unfold Blk.word
  rw [h, List.take_length]

theorem altWord_zero {α : Type*} (W : List α) (q₀ : ℕ) (Bk : ℕ → Blk α) :
    altWord W q₀ Bk 0 = W.take q₀ := by
  simp [altWord]

theorem gap_of_alt {X C : Wd m} {q₀ t : ℕ} {Bk : ℕ → Blk (Fin m × Bool)}
    (hA : AltL2 T X q₀ t Bk) (hC : C = altWord X q₀ Bk t) {ds de : ℕ}
    (hdeC : de ≤ C.length)
    (havoid : ∀ j, j < t →
      (altWord X q₀ Bk j).length + (Bk j).D.length + (Bk j).v.length ≤ ds ∨
        de ≤ (altWord X q₀ Bk j).length + (Bk j).D.length) :
    GapOut T X C ds de := by
  classical
  obtain ⟨-, ht0, hq₀g, hB⟩ := hA
  let Q : ℕ → Prop := fun j => j = t ∨
    (j < t ∧ ds < (altWord X q₀ Bk j).length + (Bk j).D.length + (Bk j).v.length)
  have hQ : ∃ j, Q j := ⟨t, Or.inl rfl⟩
  have hJt : Nat.find hQ ≤ t := Nat.find_min' hQ (Or.inl rfl)
  have hJ := Nat.find_spec hQ
  rcases Nat.eq_zero_or_pos (Nat.find hQ) with hJ0 | hJpos
  ·
    rw [hJ0] at hJ
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      have hq := ht0 rfl
      have hCX : C = X := by rw [hC, altWord_zero, hq, List.take_length]
      refine ⟨[], [], [], X, [], [], [], by simp [hCX], by simp, P719a.lr_nil, P719a.lr_nil,
        by simp, by simp only [List.nil_append, List.append_nil]; rw [← hCX]; exact hdeC,
        Or.inl ⟨rfl, rfl, rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · obtain ⟨hl0, -, -, -, -, -, -, -, -⟩ := hB 0 ht
      have hQ0 : ds < (altWord X q₀ Bk 0).length + (Bk 0).D.length + (Bk 0).v.length := by
        rcases hJ with h | h
        · omega
        · exact h.2
      have hde0 : de ≤ (altWord X q₀ Bk 0).length + (Bk 0).D.length := by
        rcases havoid 0 ht with h | h
        · omega
        · exact h
      rw [altWord_zero] at hde0
      obtain ⟨P, u, S, hTu, hqg⟩ := hq₀g ht
      have hsplit := altWord_split X q₀ Bk ht
      rw [altWord_zero, word_full X _ hl0] at hsplit
      refine ⟨[], [], [], X.take q₀, X.drop q₀, (Bk 0).D,
        (Bk 0).v ++ (Bk 0).E ++ wseg X (Bk 0).p (Bk 0).q ++
          ((List.range (t - (0 + 1))).map (fun r => (Bk (0 + 1 + r)).word X)).flatten,
        by rw [hC, hsplit]; simp only [List.append_assoc, List.nil_append],
        by simp, P719a.lr_nil, hB 0 ht |>.2.1, by simp,
        by simp only [List.nil_append, List.length_append]; simpa using hde0,
        Or.inl ⟨rfl, rfl, rfl⟩, Or.inr ⟨P, u, S, hTu, ?_⟩⟩
      simp only [List.nil_append, List.length_take]; omega
  ·
    obtain ⟨j, hj⟩ : ∃ j, Nat.find hQ = j + 1 := ⟨Nat.find hQ - 1, by omega⟩
    have hjt : j < t := by omega
    have hnQ : ¬ Q j := Nat.find_min hQ (by omega)
    have hFe : (altWord X q₀ Bk j).length + (Bk j).D.length + (Bk j).v.length ≤ ds := by
      by_contra h
      exact hnQ (Or.inr ⟨hjt, by omega⟩)
    obtain ⟨hl, -, hLE, -, hpq, hqX, ⟨P, u, S, hTu, hpg⟩, hnext, hlast⟩ := hB j hjt
    have hsp := wseg_split X hpq hqX
    have hpl : (X.take (Bk j).p).length = (Bk j).p := by rw [List.length_take]; omega
    rcases Nat.lt_or_ge (j + 1) t with hj1 | hj1
    ·
      rw [hj] at hJ
      obtain ⟨hl', hLD', -, -, -, -, -, -, -⟩ := hB (j + 1) hj1
      have hQ1 : ds < (altWord X q₀ Bk (j + 1)).length + (Bk (j + 1)).D.length +
          (Bk (j + 1)).v.length := by
        rcases hJ with h | h
        · omega
        · exact h.2
      have hde1 : de ≤ (altWord X q₀ Bk (j + 1)).length + (Bk (j + 1)).D.length := by
        rcases havoid (j + 1) hj1 with h | h
        · omega
        · exact h
      rw [altWord_succ, word_full X _ hl] at hde1
      obtain ⟨rest, hrest⟩ := altWord_two X q₀ Bk hj1
      rw [hl, List.take_length, hl', List.take_length] at hrest
      obtain ⟨P', u', S', hTu', hqg'⟩ := hnext hj1
      refine ⟨altWord X q₀ Bk j ++ (Bk j).D ++ (Bk j).v, (Bk j).E, X.take (Bk j).p,
        wseg X (Bk j).p (Bk j).q, X.drop (Bk j).q, (Bk (j + 1)).D,
        (Bk (j + 1)).v ++ (Bk (j + 1)).E ++ wseg X (Bk (j + 1)).p (Bk (j + 1)).q ++ rest,
        by rw [hC, hrest]; simp only [List.append_assoc], hsp, hLE, hLD',
        by simp only [List.length_append]; omega,
        by simp only [List.length_append] at hde1 ⊢; omega,
        Or.inr ⟨P, u, S, hTu, by rw [hpl]; exact hpg⟩, Or.inr ⟨P', u', S', hTu', ?_⟩⟩
      have := congrArg List.length hsp
      simp only [List.length_append] at this ⊢
      have hdl : (X.drop (Bk j).q).length = X.length - (Bk j).q := List.length_drop
      omega
    ·
      have hjt' : j + 1 = t := by omega
      have hq := hlast hjt'
      have hCe : C = altWord X q₀ Bk j ++ (Bk j).D ++ (Bk j).v ++ (Bk j).E ++
          X.drop (Bk j).p := by
        rw [hC, ← hjt', altWord_succ, word_full X _ hl, hq, wseg_drop]
        simp only [List.append_assoc]
      refine ⟨altWord X q₀ Bk j ++ (Bk j).D ++ (Bk j).v, (Bk j).E, X.take (Bk j).p,
        X.drop (Bk j).p, [], [], [], by rw [hCe]; simp, by simp, hLE, P719a.lr_nil,
        by simp only [List.length_append]; omega,
        by rw [hCe] at hdeC; simp only [List.length_append, List.length_nil] at hdeC ⊢; omega,
        Or.inr ⟨P, u, S, hTu, by rw [hpl]; exact hpg⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩

end Gap

section Count

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞))

def Poor (w : Wd m) : Prop := P719a.Lr w ∨ ∃ c ∈ (ctxR T).Root, FracPower c w

theorem letterWord_rot (hn : 1 ≤ n) {V : Wd m} (hV : LetterV T V) {d : Fin m × Bool} {kd : ℕ}
    (hd : List.replicate τ d <:+: V.rotate kd) : Rank2.LetterWord T (V.rotate kd) := by
  obtain ⟨hVn, -, hno⟩ := hV
  refine ⟨S71.primitive_rotate hVn.1 kd, S41.cycRed_rotate hVn.2.1.1 kd, fun hr => ?_,
    ⟨d, 0, by rw [List.rotate_zero]; exact hd⟩, fun c hc h => hno c hc (cycContains_rotate h)⟩
  exact Rank2.root_no_letter T hn hr ⟨1, by simp⟩ d hd

theorem period_hits {α : Type*} {X L m₁ m₂ m₃ R U Y W : List α}
    (hX : X = L ++ m₁ ++ m₂ ++ m₃ ++ R) (hP : X = U ++ Y ++ W)
    (h1 : L.length < U.length + Y.length)
    (h2 : U.length < L.length + m₁.length + m₂.length + m₃.length)
    (n1 : ¬ Y <:+: m₁) (n2 : ¬ Y <:+: m₂) (n3 : ¬ Y <:+: m₃) :
    (U.length < L.length ∧ L.length < U.length + Y.length) ∨
    (U.length < L.length + m₁.length ∧ L.length + m₁.length < U.length + Y.length) ∨
    (U.length < L.length + m₁.length + m₂.length ∧
      L.length + m₁.length + m₂.length < U.length + Y.length) ∨
    (U.length < L.length + m₁.length + m₂.length + m₃.length ∧
      L.length + m₁.length + m₂.length + m₃.length < U.length + Y.length) := by
  by_contra hcon
  simp only [not_or, not_and, not_lt] at hcon
  obtain ⟨c0, c1, c2, c3⟩ := hcon
  have hb0 : L.length ≤ U.length := by
    by_contra h; exact absurd (c0 (by omega)) (by omega)
  have hb3 : U.length + Y.length ≤ L.length + m₁.length + m₂.length + m₃.length := by
    by_contra h; exact absurd (c3 h2) (by omega)
  rcases Nat.lt_or_ge (L.length + m₁.length) (U.length + Y.length) with h | h
  · have hb1 : L.length + m₁.length ≤ U.length := by
      by_contra h'; exact absurd (c1 (by omega)) (by omega)
    rcases Nat.lt_or_ge (L.length + m₁.length + m₂.length) (U.length + Y.length) with h' | h'
    · have hb2 : L.length + m₁.length + m₂.length ≤ U.length := by
        by_contra h''; exact absurd (c2 (by omega)) (by omega)
      exact n3 (GapMid.infix_of_pos (A := L ++ m₁ ++ m₂) (C := R) (by rw [hX])
        hP (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega))
    · exact n2 (GapMid.infix_of_pos (A := L ++ m₁) (C := m₃ ++ R)
        (by rw [hX]; simp only [List.append_assoc]) hP (by simp only [List.length_append]; omega)
        (by simp only [List.length_append]; omega))
  · exact n1 (GapMid.infix_of_pos (A := L) (C := m₂ ++ m₃ ++ R)
      (by rw [hX]; simp only [List.append_assoc]) hP (by omega) (by omega))

variable (hT : T.toTower.RelSpecUpTo 1) (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)

end Count

end GapMid2

end BurnsideOdd
