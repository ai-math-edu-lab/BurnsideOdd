import BurnsideOdd.CoreWideD
import BurnsideOdd.SpBroad

namespace BurnsideOdd.CoreWide

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls

section Words

variable {α : Type*}

theorem core_word {C U W Y w G : List α} {N j K : ℕ} (frame : C = U ++ GapMid.pw Y N ++ W)
    (rot : Y = w ++ G) (room : j + K + 1 ≤ N) :
    ∃ S, C = (U ++ GapMid.pw Y j) ++ Pat Y w K ++ S ∧
      (U ++ GapMid.pw Y j).length = U.length + j * Y.length := by
  have f1 : C = U ++ GapMid.pw Y (j + (N - j)) ++ W := by
    rw [Nat.add_sub_cancel' (by omega : j ≤ N)]; exact frame
  obtain ⟨S, hS⟩ := pat_of_frame (frame_shift f1) rot (by omega : K + 1 ≤ N - j)
  exact ⟨S, hS, by rw [List.length_append, length_pw]⟩

end Words

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem block_of_midWide {A'' E B'' V L₁ R₁ : Wd m} {N : ℕ} (kr : ℕ) (hV : 0 < V.length)
    (hw : P719.mid (RankR.rankData T (tieCR T) dec) A'' E B'' = L₁ ++ GapMid.pw V (N + 1) ++ R₁) :
    ∃ U W : Wd m, cZ T (tieCR T) dec A'' E B'' =
        U ++ GapMid.pw (V.rotate kr) N ++ (V.drop (kr % V.length) ++ W) ∧
      U.length = off T (tieCR T) dec A'' E B'' + L₁.length + kr % V.length := by
  have hd : kr % V.length < V.length := Nat.mod_lt _ hV
  have e := P719.decomp (cZ T (tieCR T) dec A'' E B'') A'' B''
  have hm : P719.dM (cZ T (tieCR T) dec A'' E B'') A'' B'' =
      P719.mid (RankR.rankData T (tieCR T) dec) A'' E B'' := rfl
  rw [hm, hw, GapMid.pw_rotate V kr N] at e
  refine ⟨P719.lcp (cZ T (tieCR T) dec A'' E B'') A'' ++ L₁ ++ V.take (kr % V.length),
    R₁ ++ P719.dQ (cZ T (tieCR T) dec A'' E B'') A'' B'', ?_, ?_⟩
  · refine e.trans ?_
    simp only [List.append_assoc]
  · simp only [List.length_append, List.length_take, off]
    omega

theorem gap_left (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {d : ℕ}
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm N : ℕ}
    (fw : FreeWin T dec d A B A' E B' V a₀ a₁ G kr mm N L₁ R₁ Z L M R)
    (thick : τ+1 ≤ mm) (hG : G ≠ []) {U S : Wd m} {K t s : ℕ} (hK : 1 ≤ K)
    (word : Cw T dec A' E B' = U ++ Pat (V.rotate kr) (w0 a₀ a₁ mm) K ++ S)
    (ts : t ≤ U.length)
    (frac : ∃ B ∈ (ctxR T).Root, FracPower B (S71d.seg (Cw T dec A' E B') t s)) :
    s ≤ U.length + V.length := by
  obtain ⟨_,nr,data,_⟩ := fw
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have eqY : V.rotate kr = w0 a₀ a₁ mm ++ G := data.2.2.2.1
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  by_contra! hbig
  obtain ⟨B₀, hB, hfB⟩ := frac
  have p1a := pat_at eqY (i := 0) (j := 1) (by omega) word
  simp only [Nat.zero_mul, Nat.add_zero] at p1a
  have pat1 : Pat (V.rotate kr) (w0 a₀ a₁ mm) 1 = w0 a₀ a₁ mm ++ G ++ w0 a₀ a₁ mm := by
    change GapMid.pw (V.rotate kr) 1 ++ w0 a₀ a₁ mm = _
    simp [GapMid.pw, eqY]
  have lp1 := length_pat (V.rotate kr) (w0 a₀ a₁ mm) 1
  have lK := length_pat (V.rotate kr) (w0 a₀ a₁ mm) K
  have lC := congrArg List.length word
  simp only [List.length_append] at lC
  have e : Pat (V.rotate kr) (w0 a₀ a₁ mm) 1 =
      (w0 a₀ a₁ mm ++ G.take 1) ++ (G.drop 1 ++ w0 a₀ a₁ mm) := by
    rw [pat1]; symm
    rw [List.append_assoc, ← List.append_assoc (List.take _ G), List.take_append_drop]
    simp only [List.append_assoc]
  have hGl : 0 < G.length := List.length_pos_of_ne_nil hG
  have wl1 : (w0 a₀ a₁ mm).length + G.length = V.length := by
    have := congrArg List.length eqY; rw [List.length_append, yl] at this; omega
  have mK : 1 * (V.rotate kr).length ≤ K * (V.rotate kr).length := Nat.mul_le_mul_right _ hK
  obtain ⟨s1, -⟩ := GapMid.seg_split (Cw T dec A' E B') (w0 a₀ a₁ mm ++ G.take 1) _
    (by omega) (by rw [lp1]; omega) (p1a.trans e)
  have lt1 : (w0 a₀ a₁ mm ++ G.take 1).length = (w0 a₀ a₁ mm).length + 1 := by
    rw [List.length_append, List.length_take]; omega
  have sub : w0 a₀ a₁ mm ++ G.take 1 <:+: S71d.seg (Cw T dec A' E B') t s := by
    rw [← s1]; exact S71d.seg_sub _ ts (by rw [lt1]; omega)
  exact CoreWider.thick_max_right T hC (by omega) data thick hG hB (S71.fracPower_infix hfB sub)

theorem gap_right (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {d : ℕ}
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm N : ℕ}
    (fw : FreeWin T dec d A B A' E B' V a₀ a₁ G kr mm N L₁ R₁ Z L M R)
    (thick : τ+1 ≤ mm) (hG : G ≠ []) {U S : Wd m} {K i s e : ℕ} (hiK : i + 1 ≤ K)
    (word : Cw T dec A' E B' = U ++ Pat (V.rotate kr) (w0 a₀ a₁ mm) K ++ S)
    (he : U.length + (i+1)*V.length + (w0 a₀ a₁ mm).length ≤ e)
    (frac : ∃ b ∈ (ctxR T).Root, FracPower b (S71d.seg (Cw T dec A' E B') s e)) :
    U.length + i*V.length + (w0 a₀ a₁ mm).length ≤ s := by
  obtain ⟨_,nr,data,_⟩ := fw
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have eqY : V.rotate kr = w0 a₀ a₁ mm ++ G := data.2.2.2.1
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  by_contra! hsmall
  obtain ⟨b₀, hb, hfb⟩ := frac
  have p1b := pat_at eqY (i := i) (j := 1) hiK word
  have pat1 : Pat (V.rotate kr) (w0 a₀ a₁ mm) 1 = w0 a₀ a₁ mm ++ G ++ w0 a₀ a₁ mm := by
    change GapMid.pw (V.rotate kr) 1 ++ w0 a₀ a₁ mm = _
    simp [GapMid.pw, eqY]
  have lp1 := length_pat (V.rotate kr) (w0 a₀ a₁ mm) 1
  have lK := length_pat (V.rotate kr) (w0 a₀ a₁ mm) K
  have lC := congrArg List.length word
  simp only [List.length_append] at lC
  have e' : Pat (V.rotate kr) (w0 a₀ a₁ mm) 1 =
      (w0 a₀ a₁ mm ++ G.take (G.length - 1)) ++ (G.drop (G.length - 1) ++ w0 a₀ a₁ mm) := by
    rw [pat1]; symm
    rw [List.append_assoc, ← List.append_assoc (List.take _ G), List.take_append_drop]
    simp only [List.append_assoc]
  have hGl : 0 < G.length := List.length_pos_of_ne_nil hG
  have wl1 : (w0 a₀ a₁ mm).length + G.length = V.length := by
    have := congrArg List.length eqY; rw [List.length_append, yl] at this; omega
  have lt1 : (w0 a₀ a₁ mm ++ G.take (G.length - 1)).length =
      (w0 a₀ a₁ mm).length + (G.length - 1) := by
    rw [List.length_append, List.length_take]; omega
  have mi : i * (V.rotate kr).length = i * V.length := by rw [yl]
  have mi1 : (i+1) * V.length = i * V.length + V.length := Nat.succ_mul _ _
  have mK : (i+1) * (V.rotate kr).length ≤ K * (V.rotate kr).length := Nat.mul_le_mul_right _ hiK
  rw [yl] at mK lK
  obtain ⟨-, s2⟩ := GapMid.seg_split (Cw T dec A' E B') (w0 a₀ a₁ mm ++ G.take (G.length - 1)) _
    (by omega) (by rw [lp1]; omega) (p1b.trans e')
  have sub : G.drop (G.length - 1) ++ w0 a₀ a₁ mm <:+: S71d.seg (Cw T dec A' E B') s e := by
    rw [← s2]
    apply S71d.seg_sub _ (by rw [lt1]; omega) (by rw [lp1]; omega)
  exact CoreWider.thick_max_left T hC (by omega) data thick hG hb (S71.fracPower_infix hfb sub)

theorem thick_cross (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (hτ : 5 ≤ τ)
    (hn : 36*τ+17 ≤ n)
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R S₀ S₁ P Q : Wd m} {kr mm s₀ s₃ pp qq K : ℕ}
    (fw : FreeWin T dec (11*τ+5) A B A' E B' V a₀ a₁ G kr mm τ L₁ R₁ Z L M R)
    (bad : A' ++ E ++ B' ∉ S47.SCan (ctxR T) ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ)))
    (thick : τ+1 ≤ mm)
    (stE : Align.StretchE T (tieCR T) Z L M (Cw T dec A' E B') s₀ s₃ pp qq S₀ S₁)
    (hK : 14 ≤ K ∨ (13 ≤ K ∧ 2*τ+1 ≤ mm))
    (word : Cw T dec A' E B' = P ++ Pat (V.rotate kr) (w0 a₀ a₁ mm) K ++ Q)
    (lo : min (max s₀ (q0 T dec A' E B' L₁)) (q0 T dec A' E B' L₁ + τ*V.length) ≤ P.length)
    (hi : P.length + (Pat (V.rotate kr) (w0 a₀ a₁ mm) K).length ≤
      min (max s₃ (q0 T dec A' E B' L₁)) (q0 T dec A' E B' L₁ + τ*V.length)) : False := by
  obtain ⟨s₁, cut₁⟩ : ∃ s₁, s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)) := ⟨_, rfl⟩
  obtain ⟨s₂, cut₂⟩ : ∃ s₂, s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq) := ⟨_, rfl⟩
  have eqY : V.rotate kr = w0 a₀ a₁ mm ++ G := fw.2.2.1.2.2.2.1
  obtain ⟨left, right, noThree, noTwo, mid⟩ :=
    thick_setup T dec hk hT hodd hτ hn fw bad thick stE cut₁ cut₂
  have inM := (L718.seg_clip (Cw T dec A' E B') (Nat.le_add_right (q0 T dec A' E B' L₁) (τ*V.length))
    s₁ s₂).trans mid
  rcases hK with hK | ⟨hK, big⟩
  · exact cross_core2 (a := 5) (b := 2) (c := 5) eqY word (by omega) lo hi left
      (fun inside => noThree (inside.trans inM)) right
  · exact cross_core2 (a := 5) (b := 1) (c := 5) eqY word (by omega) lo hi left
      (fun inside => noTwo big (inside.trans inM)) right

end BurnsideOdd.CoreWide
