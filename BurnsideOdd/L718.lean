import BurnsideOdd.WinLowD
import BurnsideOdd.Loc4C

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

namespace BurnsideOdd

namespace L718

open RankCtx Ind S71 S71b S71c L510 GapMid

section Lists

variable {α : Type*}

theorem seg_eq_win (W : List α) (i j : ℕ) : S71d.seg W i j = S71b.win W i (j - i) := by
  unfold S71d.seg S71b.win
  rw [List.drop_take]

theorem seg_nil_of_le (W : List α) {i j : ℕ} (h : j ≤ i) : S71d.seg W i j = [] := by
  unfold S71d.seg
  apply List.drop_eq_nil_of_le
  rw [List.length_take]; omega

theorem seg_min_len (W : List α) (i j : ℕ) :
    S71d.seg W i (min j W.length) = S71d.seg W i j := by
  unfold S71d.seg
  congr 1
  rcases le_total j W.length with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, List.take_length, List.take_of_length_le h]

theorem seg_clip (W : List α) {q₀ q₁ : ℕ} (hq : q₀ ≤ q₁) (a b : ℕ) :
    S71d.seg W (min (max a q₀) q₁) (min (max b q₀) q₁) <:+: S71d.seg W a b := by
  by_cases h : min (max b q₀) q₁ ≤ min (max a q₀) q₁
  · rw [seg_nil_of_le W h]; exact ⟨[], S71d.seg W a b, by simp⟩
  · apply S71d.seg_sub <;> omega

theorem clip_exists {q₀ q₁ : ℕ} (hq : q₀ ≤ q₁) (s : ℕ) :
    ∃ t, t = min (max s q₀) q₁ ∧ q₀ ≤ t ∧ t ≤ q₁ ∧ (q₀ ≤ s → s ≤ q₁ → t = s) ∧
      (s ≤ q₀ → t = q₀) ∧ (q₁ ≤ s → t = q₁) :=
  ⟨_, rfl, by omega, by omega, by omega, by omega, by omega⟩

theorem clip_pair {q₀ q₁ a b ta tb : ℕ} (ha0 : q₀ ≤ ta) (ha1 : ta ≤ q₁)
    (ha2 : q₀ ≤ a → a ≤ q₁ → ta = a) (ha3 : a ≤ q₀ → ta = q₀) (ha4 : q₁ ≤ a → ta = q₁)
    (hb0 : q₀ ≤ tb) (hb1 : tb ≤ q₁)
    (hb2 : q₀ ≤ b → b ≤ q₁ → tb = b) (hb3 : b ≤ q₀ → tb = q₀) (hb4 : q₁ ≤ b → tb = q₁) :
    ta < tb → a ≤ ta ∧ tb ≤ b := by
  intro h
  constructor
  · rcases le_total a q₀ with h1 | h1
    · rw [ha3 h1]; exact h1
    · rcases le_total a q₁ with h2 | h2
      · rw [ha2 h1 h2]
      · have := ha4 h2; omega
  · rcases le_total b q₀ with h1 | h1
    · have := hb3 h1; omega
    · rcases le_total b q₁ with h2 | h2
      · rw [hb2 h1 h2]
      · rw [hb4 h2]; exact h2

theorem hin_clip {q₀ q₁ s₀ s₃ t₀ t₃ r j V w N : ℕ}
    (h : s₀ ≤ q₀ + r + j * V ∧ q₀ + r + j * V + w ≤ s₃) (hr : r < V) (hw : w ≤ V)
    (hjN : j + 2 ≤ N)
    (ha0 : q₀ ≤ t₀) (ha1 : t₀ ≤ q₁)
    (ha2 : q₀ ≤ s₀ → s₀ ≤ q₁ → t₀ = s₀) (ha3 : s₀ ≤ q₀ → t₀ = q₀) (ha4 : q₁ ≤ s₀ → t₀ = q₁)
    (hb0 : q₀ ≤ t₃) (hb1 : t₃ ≤ q₁)
    (hb2 : q₀ ≤ s₃ → s₃ ≤ q₁ → t₃ = s₃) (hb3 : s₃ ≤ q₀ → t₃ = q₀) (hb4 : q₁ ≤ s₃ → t₃ = q₁)
    (hq : q₀ + N * V = q₁) :
    t₀ ≤ q₀ + r + j * V ∧ q₀ + r + j * V + w ≤ t₃ := by
  have hmul := Nat.mul_le_mul_right V hjN
  rw [Nat.add_mul] at hmul
  obtain ⟨h1, h2⟩ := h
  constructor
  · rcases le_total s₀ q₀ with c1 | c1
    · rw [ha3 c1]; omega
    · rcases le_total s₀ q₁ with c2 | c2
      · rw [ha2 c1 c2]; exact h1
      · rw [ha4 c2]; omega
  · rcases le_total s₃ q₀ with c1 | c1
    · rw [hb3 c1]; omega
    · rcases le_total s₃ q₁ with c2 | c2
      · rw [hb2 c1 c2]; exact h2
      · rw [hb4 c2]; omega

theorem seg_aligned {W Z : List α} {c d g : ℕ} (hd : d ≤ W.length) (hcd : c ≤ d)
    (hg : g + (d - c) ≤ Z.length)
    (heq : S71d.seg W c d = S71d.seg Z g (g + (d - c))) {i ℓ : ℕ} (hi : c ≤ i)
    (hiℓ : i + ℓ ≤ d) :
    S71d.seg W i (i + ℓ) = S71d.seg Z (g + (i - c)) (g + (i - c) + ℓ) := by
  rw [seg_eq_win, seg_eq_win] at heq ⊢
  rw [Nat.add_sub_cancel_left] at heq
  have := S71c.win_congr (j := i - c) (m := ℓ) heq (by omega) (by omega) (by omega)
  rw [show c + (i - c) = i by omega] at this
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  exact this

theorem eq_of_seg {X K : List α} {x ℓ : ℕ} (h : S71d.seg X x (x + ℓ) = K)
    (hx : x + ℓ ≤ X.length) : X = X.take x ++ K ++ X.drop (x + ℓ) := by
  have := GapMid.split3 X (show x ≤ x + ℓ by omega) hx
  rw [h] at this
  exact this

end Lists

section Long

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem longIn_of_occAt {C : Wd m} {c : ℕ} {v : Wd m}
    (ho : OccAt (RankR.ctxR T) (5 * τ + 3) C c v) {q₀ q₁ : ℕ} (h0 : q₀ < c)
    (h1 : c + v.length < q₁) : LongIn T C q₀ q₁ := by
  obtain ⟨P, S, ⟨he, hmax, a, ha, hf, hθ⟩, hP⟩ := ho
  exact ⟨P, v, S, a, he, hmax, ha, hf, hθ, by omega, by omega⟩

theorem noLong_transfer {C X : Wd m} {x y ℓ q₀ q₁ : ℕ}
    (hseg : S71d.seg C y (y + ℓ) = S71d.seg X x (x + ℓ)) (hy : y + ℓ ≤ C.length)
    (hx : x + ℓ ≤ X.length) (hq0 : q₀ ≤ y) (hq1 : y + ℓ ≤ q₁) (hl : ¬ LongIn T C q₀ q₁) :
    ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) X b v → x < b → b + v.length < x + ℓ → False := by
  intro b v ho hb hbe
  have h1 := seg_eq_win X x (x + ℓ)
  have h2 := seg_eq_win C y (y + ℓ)
  rw [Nat.add_sub_cancel_left] at h1 h2
  have hw : S71b.win X x (x + ℓ - x) = S71b.win C y (x + ℓ - x) := by
    rw [Nat.add_sub_cancel_left, ← h1, ← h2, hseg]
  have ho' := ho.transfer (W' := C) (s := x) (e := x + ℓ) (s' := y) hw (by omega) (by omega) hx
    (by omega) (Or.inl hb) (Or.inl hbe)
  exact hl (longIn_of_occAt T ho' (by omega) (by omega))

end Long

section Old

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem oldWindowL6 (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1) (hτ : 5 ≤ τ)
    (hn : 38 * τ + 18 ≤ n) {κ : ℚ} (hκ : κ + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ))
    {A L₀ M R₀ : Wd m} (hAc : A ∈ (RankR.rankData T (RankR.tieCR T) dec).Can) (hL₀A : L₀ <+: A)
    (hZ : L₀ ++ M ++ R₀ ∈ S47.SCan (RankR.ctxR T) κ) {V a₀ a₁ X₁ : Wd m} {kr mm : ℕ}
    (hV : NonRoot T V) (hR : R78Data T V a₀ a₁ X₁ kr mm) {P u S : Wd m}
    (hTu : Turned T (RankR.tieCR T) (L₀ ++ M ++ R₀) P u S) {x : ℕ}
    (hPu : P.length + u.length ≤ x)
    (hxe : x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6).length ≤ L₀.length)
    (hZx : L₀ ++ M ++ R₀ = (L₀ ++ M ++ R₀).take x ++
      GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6 ++
      (L₀ ++ M ++ R₀).drop (x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6).length))
    (hno : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ M ++ R₀) b v → x < b →
      b + v.length < x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6).length →
      False) : False := by
  obtain ⟨hl, hmem⟩ := hTu
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HZ := GapMid.wordHyp_Z T hτ hκ hZ
  have heA : x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6).length ≤
      L₀.length := hxe
  generalize hZdef : L₀ ++ M ++ R₀ = Z at hl hmem HZ hZx hno
  obtain ⟨HA, hfix⟩ := GapMid.canon_data T dec hT hodd hτ hn hAc
  obtain ⟨A₁, hA₁⟩ := hL₀A
  have D := Loc4.patD_rotV T hC hV hR
  generalize hGdef : GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6 = G
    at hZx hno heA
  have hlZ0 := congrArg List.length hl.1
  simp only [List.length_append] at hlZ0
  have hZlen : x + G.length ≤ Z.length := by
    rw [← hZdef]; simp only [List.length_append]; omega
  obtain ⟨e, he⟩ : ∃ e, e = x + G.length := ⟨_, rfl⟩
  rw [← he] at hZx hno heA hZlen
  have hxZ : (Z.take x).length = x := by rw [List.length_take]; omega
  have hQ : Z.take e = Z.take x ++ G := by
    conv_lhs => rw [hZx]
    rw [List.take_left' (by rw [List.length_append, hxZ, he])]
  have hZe : Z.take e = L₀.take e := by
    rw [← hZdef, List.append_assoc, List.take_append_of_le_length heA]
  have hAe : A.take e = L₀.take e := by
    rw [← hA₁, List.take_append_of_le_length heA]
  have eZQ : Z = Z.take e ++ Z.drop e := (List.take_append_drop e _).symm
  have eAQ : A = Z.take e ++ A.drop e := by
    rw [hZe, ← hAe, List.take_append_drop]
  have hPuQ : P ++ u <+: Z.take e :=
    List.prefix_of_prefix_length_le ⟨S, hl.1.symm⟩ (List.take_prefix e _)
      (by simp only [List.length_append, List.length_take]; omega)
  obtain ⟨M', hM'⟩ := hPuQ
  have eZ : Z = P ++ u ++ (M' ++ Z.drop e) := by
    conv_lhs => rw [eZQ, ← hM']
    simp only [List.append_assoc]
  have hA2 : Z.take e ++ A.drop e = P ++ u ++ (M' ++ A.drop e) := by
    rw [← hM']; simp only [List.append_assoc]
  have hSeq : S = M' ++ Z.drop e := by
    have h2 := hl.1.symm.trans eZ
    simpa only [List.append_assoc, List.append_cancel_left_eq] using h2
  rw [hSeq] at hl
  have hlt : P.length + u.length < (Z.take e).length := by
    have hG0 : 0 < G.length := by
      rw [← hGdef, Loc4.length_pat6]; have := D.ypos; omega
    simp only [List.length_take]; omega
  have hlQ : (RankR.ctxR T).LongOcc (5 * τ + 3)
      (Z.take e ++ Z.drop e) P u (M' ++ Z.drop e) := by
    rw [← eZQ]; exact hl
  obtain ⟨S', hS'⟩ := L519.longOcc_common_prefix (R' := A.drop e) hlQ hlt
  have hS'eq : S' = M' ++ A.drop e := by
    have h2 := hS'.1.symm.trans hA2
    simpa only [List.append_assoc, List.append_cancel_left_eq] using h2
  rw [hS'eq, hA2] at hS'
  have hreg : Z.take x ++ GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6 =
      [] ++ P ++ u ++ M' := by
    rw [List.nil_append, hM', hGdef]; exact hQ.symm
  have hpre : ([] ++ P).length ≤ (Z.take x).length := by
    rw [List.nil_append, hxZ]; omega
  have hlZ : (RankR.ctxR T).LongOcc (5 * τ + 3) (P ++ u ++ (M' ++ Z.drop e)) P u
      (M' ++ Z.drop e) := by
    rw [← eZ]; exact hl
  have HZ' : (RankR.ctxR T).WordHyp (5 * τ + 3) ([] ++ P ++ u ++ (M' ++ Z.drop e)) := by
    rw [List.nil_append, ← eZ]; exact HZ
  have HA' : (RankR.ctxR T).WordHyp (5 * τ + 3) ([] ++ P ++ u ++ (M' ++ A.drop e)) := by
    rw [List.nil_append, ← hA2, ← eAQ]; exact HA
  have hPl : ([] ++ P ++ u ++ M').length = e := by
    rw [List.nil_append, hM', List.length_take]; omega
  have hno' : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) ([] ++ P ++ u ++ (M' ++ Z.drop e)) b v →
      (Z.take x).length < b → b + v.length < ([] ++ P ++ u ++ M').length → False := by
    intro b v hov hb hend
    rw [List.nil_append, ← eZ] at hov
    rw [hxZ] at hb
    rw [hPl] at hend
    exact hno b v hov hb hend
  have key := Loc4.decTransfer6L T hτ (by omega) D (L := []) HZ' HA' (by simpa using hlZ)
    (by simpa using hS') hreg hpre hno'
  simp only [List.nil_append] at key
  rw [← eZ, ← hA2, ← eAQ, hfix] at key
  exact List.not_mem_nil (key.mp hmem)

theorem oldWindowR6 (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {κ : ℚ} (hκ : κ + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ))
    {B L₀ Mm R₀ : Wd m} (hBc : B ∈ (RankR.rankData T (RankR.tieCR T) dec).Can) (hR₀B : R₀ <:+ B)
    (hZ : L₀ ++ Mm ++ R₀ ∈ S47.SCan (RankR.ctxR T) κ) {V a₀ a₁ X₁ : Wd m} {kr mm : ℕ}
    (hV : NonRoot T V) (hR : R78Data T V a₀ a₁ X₁ kr mm) {P u S : Wd m}
    (hTu : Turned T (RankR.tieCR T) (L₀ ++ Mm ++ R₀) P u S) {x : ℕ}
    (hd : (L₀ ++ Mm).length ≤ x) (hxP : x < P.length)
    (hxe : x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6).length ≤
      P.length + u.length)
    (hZx : L₀ ++ Mm ++ R₀ = (L₀ ++ Mm ++ R₀).take x ++
      GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6 ++
      (L₀ ++ Mm ++ R₀).drop (x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6).length))
    (hno : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L₀ ++ Mm ++ R₀) b v → x < b →
      b + v.length < x + (GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6).length →
      False) : False := by
  obtain ⟨hl, hmem⟩ := hTu
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HZ := GapMid.wordHyp_Z T hτ hκ hZ
  have hd' := hd
  generalize hZdef : L₀ ++ Mm ++ R₀ = Z at hl hmem HZ hZx hno
  obtain ⟨HB, hfix⟩ := GapMid.canon_data T dec hT hodd hτ hn hBc
  obtain ⟨B₀, hB₀⟩ := hR₀B
  have D := Loc4.patD_rotV T hC hV hR
  have Di := Loc4.patD_inv T hC D
  have hGinv : winv (RankR.ctxR T).inv (GapMid.Pat (winv (RankR.ctxR T).inv
      (X₁ ++ (GapMid.pw (a₀ ++ a₁) mm ++ a₀))) (winv (RankR.ctxR T).inv
      (GapMid.pw (a₀ ++ a₁) mm ++ a₀)) 6) =
      GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6 := by
    rw [Loc4.winv_pat _ hC.inv_inv, ← D.eq]
  generalize hGdef : GapMid.Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 6 = G
    at hZx hno hGinv hxe
  have hGl : G.length = 6 * (V.rotate kr).length + (GapMid.pw (a₀ ++ a₁) mm ++ a₀).length := by
    rw [← hGdef, Loc4.length_pat6]
  have hlZ := congrArg List.length hl.1
  simp only [List.length_append] at hlZ
  have hxZ : (Z.take x).length = x := by
    rw [List.length_take]; omega
  have hPZ : P <+: Z := ⟨u ++ S, by rw [hl.1]; simp only [List.append_assoc]⟩
  have hxP' : Z.take x <+: P :=
    List.prefix_of_prefix_length_le (List.take_prefix x _) hPZ (by rw [hxZ]; omega)
  obtain ⟨M, hM⟩ := hxP'
  have eZ : Z = Z.take x ++ M ++ u ++ S := by rw [hM]; exact hl.1
  have hG : Z.drop x = M ++ u ++ S := by
    have h2 : Z.take x ++ Z.drop x =
        Z.take x ++ (M ++ u ++ S) := by
      rw [List.take_append_drop]
      conv_lhs => rw [eZ]
      simp only [List.append_assoc]
    exact List.append_cancel_left h2
  have hreg0 : G ++ Z.drop (x + G.length) = M ++ u ++ S := by
    rw [← hG]
    conv_rhs => rw [hZx]
    rw [List.append_assoc, List.drop_left' hxZ]
  have hreg : winv (RankR.ctxR T).inv (GapMid.Pat (winv (RankR.ctxR T).inv
      (X₁ ++ (GapMid.pw (a₀ ++ a₁) mm ++ a₀))) (winv (RankR.ctxR T).inv
      (GapMid.pw (a₀ ++ a₁) mm ++ a₀)) 6) ++ Z.drop (x + G.length) = M ++ u ++ S := by
    rw [hGinv]; exact hreg0
  have hsuf : S.length ≤ (Z.drop (x + G.length)).length := by
    rw [List.length_drop]; omega
  have hZd : Z.drop x = R₀.drop (x - (L₀ ++ Mm).length) := by
    rw [← hZdef]
    obtain ⟨d, hdx⟩ : ∃ d, x = (L₀ ++ Mm).length + d := ⟨x - (L₀ ++ Mm).length, by omega⟩
    rw [hdx, List.drop_append, Nat.add_sub_cancel_left]
    simp
  have eB : B = (B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ M ++ u ++ S := by
    rw [← hB₀]
    conv_lhs => rw [← List.take_append_drop (x - (L₀ ++ Mm).length) R₀, ← hZd, hG]
    simp only [List.append_assoc]
  have hlZ' : (RankR.ctxR T).LongOcc (5 * τ + 3)
      (Z.take x ++ (M ++ u ++ S)) P u S := by
    rw [← hG, List.take_append_drop]; exact hl
  have hlt : (Z.take x).length < P.length := by rw [hxZ]; omega
  obtain ⟨P', hP', hPl⟩ := L510.longOcc_common_suffix
    (L' := B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) hC hlZ' hlt
  have hPM := congrArg List.length hM
  simp only [List.length_append, hxZ] at hPM
  rw [hxZ] at hPl
  have hP'eq : P' = (B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ M := by
    have h1 := hP'.prefix_eq
    have hlen : P'.length = ((B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ M).length := by
      rw [List.length_append]; omega
    rw [hlen, show (B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ (M ++ u ++ S) =
      ((B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ M) ++ (u ++ S) by simp only [List.append_assoc],
      List.take_left' rfl] at h1
    exact h1.symm
  rw [hP'eq, show (B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ (M ++ u ++ S) =
    (B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ M ++ u ++ S by simp only [List.append_assoc],
    ← eB] at hP'
  have HZ' : (RankR.ctxR T).WordHyp (5 * τ + 3) (Z.take x ++ M ++ u ++ S) := by
    rw [← eZ]; exact HZ
  have HB' : (RankR.ctxR T).WordHyp (5 * τ + 3)
      ((B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ M ++ u ++ S) := by
    rw [← eB]; exact HB
  have hlZ2 : (RankR.ctxR T).LongOcc (5 * τ + 3) (Z.take x ++ M ++ u ++ S)
      (Z.take x ++ M) u S := by
    rw [← eZ, hM]; exact hl
  have hlB2 : (RankR.ctxR T).LongOcc (5 * τ + 3)
      ((B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ M ++ u ++ S)
      ((B₀ ++ R₀.take (x - (L₀ ++ Mm).length)) ++ M) u S := by
    rw [← eB]; exact hP'
  have hYi : (winv (RankR.ctxR T).inv (X₁ ++ (GapMid.pw (a₀ ++ a₁) mm ++ a₀))).length =
      (V.rotate kr).length := by
    rw [winv_length, D.eq]; simp only [List.length_append]; omega
  have hno' : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (Z.take x ++ M ++ u ++ S) b v →
      (Z.take x).length < b → b + v.length < (Z.take x).length +
        (6 * (winv (RankR.ctxR T).inv (X₁ ++ (GapMid.pw (a₀ ++ a₁) mm ++ a₀))).length +
          (winv (RankR.ctxR T).inv (GapMid.pw (a₀ ++ a₁) mm ++ a₀)).length) → False := by
    intro b v hov hb hend
    rw [← eZ] at hov
    rw [hxZ] at hb hend
    rw [hYi, winv_length] at hend
    exact hno b v hov hb (by rw [hGl]; exact hend)
  have key := Loc4.decTransfer6R T hτ (by omega) Di HZ' HB' hlZ2 hlB2 hreg hsuf hno'
  rw [← eZ, hM, ← eB, hfix] at key
  exact List.not_mem_nil (key.mp hmem)

end Old

section Sides

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem left_side {Cw X S₀ Y w₀ X₁ a : Wd m} {s₀ s₁ g₀ g₁ t₀ t₁ q₀ q₁ : ℕ}
    (hY : Y = w₀ ++ X₁) (hYpos : 0 < Y.length) (ha : a <:+: w₀) (hS : ¬ a <:+: S₀)
    (e0 : S71d.seg Cw s₀ s₁ = S₀ ++ S71d.seg X g₀ g₁) (hg₁ : g₁ ≤ X.length)
    (hlt : t₀ < t₁ → s₀ ≤ t₀ ∧ t₁ ≤ s₁) (hq₀ : q₀ ≤ t₀) (hq₁ : t₁ ≤ q₁) (hC : t₁ ≤ Cw.length)
    (hl : ¬ LongIn T Cw q₀ q₁)
    (hold : ∀ x, g₀ ≤ x → x + (Pat Y w₀ 6).length ≤ g₁ →
      X = X.take x ++ Pat Y w₀ 6 ++ X.drop (x + (Pat Y w₀ 6).length) →
      (∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) X b v → x < b →
        b + v.length < x + (Pat Y w₀ 6).length → False) → False) :
    ¬ Pat Y w₀ 7 <:+: S71d.seg Cw t₀ t₁ := by
  intro hpat
  have hP7 : (Pat Y w₀ 7).length = 7 * Y.length + w₀.length := GapMid.length_pat Y w₀ 7
  have hP6 : (Pat Y w₀ 6).length = 6 * Y.length + w₀.length := GapMid.length_pat Y w₀ 6
  have hYw : Y.length = w₀.length + X₁.length := by rw [hY, List.length_append]
  obtain ⟨y, hy0, hy1, hCy⟩ := GapMid.pat_window (w := []) (Y := Pat Y w₀ 7)
    (by omega) hC (by rw [List.append_nil]; exact hpat)
  obtain ⟨hs0, hs1⟩ := hlt (by omega)
  have hCl : y + (Pat Y w₀ 7).length ≤ Cw.length := by omega
  have e0' : S71d.seg Cw s₀ (min s₁ Cw.length) = S₀ ++ S71d.seg X g₀ g₁ := by
    rw [seg_min_len]; exact e0
  obtain ⟨h1, h2⟩ := GapMid.seg_split Cw S₀ (S71d.seg X g₀ g₁)
    (show s₀ ≤ min s₁ Cw.length by omega) (Nat.min_le_right _ _) e0'
  have hOl : (S71d.seg X g₀ g₁).length = g₁ - g₀ := S71d.length_seg X hg₁
  have hsl : (S71d.seg Cw s₀ (min s₁ Cw.length)).length = min s₁ Cw.length - s₀ :=
    S71d.length_seg Cw (Nat.min_le_right _ _)
  rw [e0', List.length_append, hOl] at hsl
  have eP : Pat Y w₀ 7 = Y ++ Pat Y w₀ 6 := by simp only [Pat, pw_succ, List.append_assoc]
  have hty : (Cw.take y).length = y := by rw [List.length_take]; omega
  by_cases hc : y + w₀.length ≤ s₀ + S₀.length
  · apply hS
    refine ha.trans ?_
    have hw0 : S71d.seg Cw y (y + w₀.length) = w₀ := by
      refine S71d.seg_eq (P := Cw.take y)
        (Q := X₁ ++ Pat Y w₀ 6 ++ Cw.drop (y + (Pat Y w₀ 7).length)) ?_ hty.symm (by rw [hty])
      refine hCy.trans ?_
      rw [eP, hY]; simp only [List.append_assoc]
    rw [← h1, ← hw0]
    exact S71d.seg_sub Cw (by omega) (by omega)
  · have hG6 : S71d.seg Cw (y + Y.length) (y + Y.length + (Pat Y w₀ 6).length) = Pat Y w₀ 6 := by
      refine S71d.seg_eq (P := Cw.take y ++ Y)
        (Q := Cw.drop (y + (Pat Y w₀ 7).length)) ?_ (by rw [List.length_append, hty])
        (by rw [List.length_append, hty])
      refine hCy.trans ?_
      rw [eP]; simp only [List.append_assoc]
    have hg01 : g₀ ≤ g₁ := by omega
    have heq : S71d.seg Cw (s₀ + S₀.length) (min s₁ Cw.length) =
        S71d.seg X g₀ (g₀ + (min s₁ Cw.length - (s₀ + S₀.length))) := by
      rw [h2, show g₀ + (min s₁ Cw.length - (s₀ + S₀.length)) = g₁ by omega]
    have hal := seg_aligned (Nat.min_le_right _ _) (by omega) (by omega) heq
      (i := y + Y.length) (ℓ := (Pat Y w₀ 6).length) (by omega) (by omega)
    generalize hx : g₀ + (y + Y.length - (s₀ + S₀.length)) = x at hal
    have hxl : x + (Pat Y w₀ 6).length ≤ g₁ := by omega
    refine hold x (by omega) hxl (eq_of_seg (by rw [← hal, hG6]) (by omega)) ?_
    exact noLong_transfer T hal (by omega) (by omega) (by omega) (by omega) hl

theorem right_side {Cw X S₁ Xp Y w₀ X₁ a : Wd m} {s₂ s₃ h₀ h₁ t₂ t₃ q₀ q₁ : ℕ}
    (hY : Y = w₀ ++ X₁) (hYpos : 0 < Y.length) (ha : a <:+: w₀) (hS : ¬ a <:+: S₁)
    (e1 : S71d.seg Cw s₂ s₃ = S71d.seg X h₀ h₁ ++ Xp ++ S₁)
    (hlt : t₂ < t₃ → s₂ ≤ t₂ ∧ t₃ ≤ s₃) (hq₀ : q₀ ≤ t₂) (hq₁ : t₃ ≤ q₁) (hC : t₃ ≤ Cw.length)
    (hl : ¬ LongIn T Cw q₀ q₁)
    (hXp : ¬ Pat Y w₀ 6 <:+: Xp)
    (hO : 0 < (S71d.seg X h₀ h₁).length →
      ∃ f, h₀ ≤ f ∧ S71d.seg X h₀ h₁ ++ Xp = S71d.seg X h₀ f ∧ f ≤ X.length)
    (hold : ∀ x, h₀ ≤ x → x < h₀ + (S71d.seg X h₀ h₁).length →
      x + (Pat Y w₀ 6).length ≤ h₀ + (S71d.seg X h₀ h₁).length + Xp.length →
      X = X.take x ++ Pat Y w₀ 6 ++ X.drop (x + (Pat Y w₀ 6).length) →
      (∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) X b v → x < b →
        b + v.length < x + (Pat Y w₀ 6).length → False) → False) :
    ¬ Pat Y w₀ 7 <:+: S71d.seg Cw t₂ t₃ := by
  intro hpat
  have hP7 : (Pat Y w₀ 7).length = 7 * Y.length + w₀.length := GapMid.length_pat Y w₀ 7
  have hP6 : (Pat Y w₀ 6).length = 6 * Y.length + w₀.length := GapMid.length_pat Y w₀ 6
  have hYw : Y.length = w₀.length + X₁.length := by rw [hY, List.length_append]
  obtain ⟨y, hy0, hy1, hCy⟩ := GapMid.pat_window (w := []) (Y := Pat Y w₀ 7)
    (by omega) hC (by rw [List.append_nil]; exact hpat)
  obtain ⟨hs0, hs1⟩ := hlt (by omega)
  have hCl : y + (Pat Y w₀ 7).length ≤ Cw.length := by omega
  have e1' : S71d.seg Cw s₂ (min s₃ Cw.length) = (S71d.seg X h₀ h₁ ++ Xp) ++ S₁ := by
    rw [seg_min_len]; exact e1
  obtain ⟨h1, h2⟩ := GapMid.seg_split Cw (S71d.seg X h₀ h₁ ++ Xp) S₁
    (show s₂ ≤ min s₃ Cw.length by omega) (Nat.min_le_right _ _) e1'
  have hsl : (S71d.seg Cw s₂ (min s₃ Cw.length)).length = min s₃ Cw.length - s₂ :=
    S71d.length_seg Cw (Nat.min_le_right _ _)
  rw [e1', List.length_append] at hsl
  have eP : Pat Y w₀ 7 = Pat Y w₀ 6 ++ (X₁ ++ w₀) := by
    simp only [Pat, pw_succ', hY, List.append_assoc]
  have hty : (Cw.take y).length = y := by rw [List.length_take]; omega
  generalize hOdef : S71d.seg X h₀ h₁ ++ Xp = O at h1 h2 hsl
  by_cases hc : s₂ + O.length ≤ y + (Pat Y w₀ 6).length + X₁.length
  · apply hS
    refine ha.trans ?_
    have hw0 : S71d.seg Cw (y + (Pat Y w₀ 6).length + X₁.length)
        (y + (Pat Y w₀ 6).length + X₁.length + w₀.length) = w₀ := by
      refine S71d.seg_eq (P := Cw.take y ++ Pat Y w₀ 6 ++ X₁)
        (Q := Cw.drop (y + (Pat Y w₀ 7).length)) ?_
        (by simp only [List.length_append, hty]) (by simp only [List.length_append, hty])
      refine hCy.trans ?_
      rw [eP]; simp only [List.append_assoc]
    rw [← h2, ← hw0]
    exact S71d.seg_sub Cw (by omega) (by omega)
  · have hG6 : S71d.seg Cw y (y + (Pat Y w₀ 6).length) = Pat Y w₀ 6 := by
      refine S71d.seg_eq (P := Cw.take y)
        (Q := X₁ ++ w₀ ++ Cw.drop (y + (Pat Y w₀ 7).length)) ?_ hty.symm (by rw [hty])
      refine hCy.trans ?_
      rw [eP]; simp only [List.append_assoc]
    have hlam : (S71d.seg X h₀ h₁ ++ Xp).length = (S71d.seg X h₀ h₁).length + Xp.length :=
      List.length_append
    rw [hOdef] at hlam
    by_cases hc2 : y < s₂ + (S71d.seg X h₀ h₁).length
    · obtain ⟨f, hf0, hfO, hfX⟩ := hO (by omega)
      rw [hOdef] at hfO
      have hOl : O.length = f - h₀ := by rw [hfO]; exact S71d.length_seg X hfX
      have heq : S71d.seg Cw s₂ (s₂ + O.length) =
          S71d.seg X h₀ (h₀ + (s₂ + O.length - s₂)) := by
        rw [h1, hfO, show h₀ + (s₂ + (S71d.seg X h₀ f).length - s₂) = f by
          rw [← hfO, hOl]; omega]
      have hal := seg_aligned (by omega) (by omega) (by omega) heq
        (i := y) (ℓ := (Pat Y w₀ 6).length) (by omega) (by omega)
      generalize hx : h₀ + (y - s₂) = x at hal
      refine hold x (by omega) (by omega) (by omega)
        (eq_of_seg (by rw [← hal, hG6]) (by omega)) ?_
      exact noLong_transfer T hal (by omega) (by omega) (by omega) (by omega) hl
    · apply hXp
      have e2 : S71d.seg Cw s₂ (s₂ + O.length) = S71d.seg X h₀ h₁ ++ Xp := by rw [h1, hOdef]
      obtain ⟨-, h4⟩ := GapMid.seg_split Cw (S71d.seg X h₀ h₁) Xp (by omega) (by omega) e2
      rw [← h4, ← hG6]
      exact S71d.seg_sub Cw (by omega) (by omega)

end Sides

end L718

end BurnsideOdd
