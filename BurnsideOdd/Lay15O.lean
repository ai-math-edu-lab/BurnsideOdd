import BurnsideOdd.Lay15N

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide
  BurnsideOdd.FinWide S47h BurnsideOdd.LayLarge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem lap_rotG (hτ : 2 ≤ τ) {d : ℕ} {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm : ℕ}
    (fw : FreeWin T dec d A B A' E B' V a₀ a₁ G kr mm τ L₁ R₁ Z L M R) (δ : ℕ) :
    S71d.seg (Cw T dec A' E B') (q0 T dec A' E B' L₁ + δ % V.length)
      (q0 T dec A' E B' L₁ + δ % V.length + V.length) = V.rotate δ := by
  obtain ⟨inst,nr,data,window,scan,anc,can,noLong⟩ := fw
  have word' : P719.mid (RankR.rankData T (tieCR T) dec) A' E B' = L₁ ++ GapMid.pw V (τ-1+1) ++ R₁ := by
    rw [Nat.sub_add_cancel (by omega)]; exact window
  obtain ⟨U'', W'', fr, off''⟩ := block_of_midWide T dec δ nr.1.length_pos word'
  have off' : U''.length = q0 T dec A' E B' L₁ + δ % V.length := off''
  have e : GapMid.pw (V.rotate δ) (τ-1) = V.rotate δ ++ GapMid.pw (V.rotate δ) (τ-2) := by
    rw [show τ - 1 = 1 + (τ-2) by omega, GapMid.pw_add]; simp [GapMid.pw]
  apply S71d.seg_eq (P := U'') (Q := GapMid.pw (V.rotate δ) (τ-2) ++ (V.drop (δ % V.length) ++ W''))
  · change cZ T (tieCR T) dec A' E B' = _
    rw [fr, e]; simp only [List.append_assoc]
  · exact off'.symm
  · rw [List.length_rotate]; omega

def ProdEq15At : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L R : Wd m} {kr mm s₀ s₁ s₂ s₃ pp qq : ℕ} {S₀ S₁ P Q : Wd m},
    τ+1 ≤ mm →
    FreeWin T dec (11*τ+5) A B A' E B' V a₀ a₁ G kr mm τ L R (A' ++ E ++ B') A' E B' →
    Align.StretchE T (tieCR T) (A' ++ E ++ B') A' E (Cw T dec A' E B') s₀ s₃ pp qq S₀ S₁ →
    RightS T (A' ++ E ++ B') A' E pp qq →
    s₁ = s₀+(S₀.length+(WinLow.cut1 A' pp qq-pp)) →
    s₂ = s₁+(WinLow.cut2 A' E pp qq-WinLow.cut1 A' pp qq) →
    Cw T dec A' E B' = P ++ Pat (V.rotate kr) (w0 a₀ a₁ mm) 11 ++ Q →
    min (max s₀ (q0 T dec A' E B' L)) (q0 T dec A' E B' L + τ*V.length) ≤ P.length →
    P.length + (Pat (V.rotate kr) (w0 a₀ a₁ mm) 11).length ≤
      min (max s₃ (q0 T dec A' E B' L)) (q0 T dec A' E B' L + τ*V.length) →
    P.length + 5*V.length < s₁ → s₁ < P.length + 5*V.length + (w0 a₀ a₁ mm).length →
    P.length + 6*V.length < s₂ → s₂ < P.length + 6*V.length + (w0 a₀ a₁ mm).length → False

set_option maxHeartbeats 3200000 in
theorem prodThick15E (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) (rE : ProdEq15At T dec) {A B A' E B' V a₀ a₁ G L R : Wd m}
    {kr mm s₀ s₁ s₂ s₃ pp qq g₀ g₁ h₀ h₁ : ℕ} {S₀ Xp S₁ U W : Wd m}
    (thick : τ+1 ≤ mm)
    (fw : FreeWin T dec (11*τ+5) A B A' E B' V a₀ a₁ G kr mm τ L R (A' ++ E ++ B') A' E B')
    (stE : Align.StretchE T (tieCR T) (A' ++ E ++ B') A' E (Cw T dec A' E B') s₀ s₃ pp qq S₀ S₁)
    (rightS : RightS T (A' ++ E ++ B') A' E pp qq)
    (cut₁ : s₁ = s₀+(S₀.length+(WinLow.cut1 A' pp qq-pp)))
    (cut₂ : s₂ = s₁+(WinLow.cut2 A' E pp qq-WinLow.cut1 A' pp qq))
    (lay : RunCls.Layout T (A' ++ E ++ B') A' E (Cw T dec A' E B') s₀ s₁ s₂ s₃ g₀ g₁ h₀ h₁
      S₀ Xp S₁)
    (mid : S71d.seg (Cw T dec A' E B') s₁ s₂ <:+: E)
    (frameTop : Cw T dec A' E B' = U ++ GapMid.pw (V.rotate kr) 14 ++ W)
    (op : U.length = q0 T dec A' E B' L + kr % V.length)
    (leftFl : s₀ ≤ q0 T dec A' E B' L + 2*V.length)
    (rightBound : q0 T dec A' E B' L + τ*V.length ≤ s₃ + 2*V.length)
    (rightFrac : s₃ ≤ q0 T dec A' E B' L + τ*V.length → ∃ b ∈ (ctxR T).Root,
      FracPower b (S71d.seg (Cw T dec A' E B') s₃ (q0 T dec A' E B' L + τ*V.length)))
    (leftFrac : q0 T dec A' E B' L < s₀ → ∃ b ∈ (ctxR T).Root,
      FracPower b (S71d.seg (Cw T dec A' E B') (q0 T dec A' E B' L) s₀)) : False := by
  have hτ : 5 ≤ τ := by omega
  have hd : 7*τ+4 ≤ 11*τ+5 := by omega
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have fw0 := fw
  obtain ⟨inst,nr,data,word,scan,anc,can,noLong⟩ := fw
  have hVR : V ∉ (ctxR T).Root := fun hh => nr.2.2.2 ((mem_root T).1 hh)
  have tv : τ*V.length = 15*V.length := by rw [h]
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have eqY : V.rotate kr = w0 a₀ a₁ mm ++ G := data.2.2.2.1
  obtain ⟨wp, wy, vp⟩ := core_len T dec hτ hn fw0
  have rm := Nat.mod_lt kr vp
  have close12 : ∀ {a₀' a₁' G' : Wd m} {kr' : ℕ}, R78Data T V a₀' a₁' G' kr' mm →
      ∀ {P Q : Wd m}, Cw T dec A' E B' = P ++ Pat (V.rotate kr') (w0 a₀' a₁' mm) 11 ++ Q →
      min (max s₀ (q0 T dec A' E B' L)) (q0 T dec A' E B' L + τ*V.length) ≤ P.length →
      P.length + (Pat (V.rotate kr') (w0 a₀' a₁' mm) 11).length ≤
        min (max s₃ (q0 T dec A' E B' L)) (q0 T dec A' E B' L + τ*V.length) → False := by
    intro a₀' a₁' G' kr' data' P Q w11 lo hi
    have fw' : FreeWin T dec (11*τ+5) A B A' E B' V a₀' a₁' G' kr' mm τ L R (A' ++ E ++ B') A' E B' :=
      ⟨inst,nr,data',word,scan,anc,can,noLong⟩
    have eqY' : V.rotate kr' = w0 a₀' a₁' mm ++ G' := data'.2.2.2.1
    obtain ⟨left,_,right⟩ := Sp718.Floor.RouteB36.W.RouteB36.S.RunCls.side_factsS
      T dec hk hT hodd hτ hn hd thick fw' lay
    have noCore : ¬ w0 a₀' a₁' mm <:+: E := fun hit =>
      E_noPow T hk (by omega) (ctxR_std T (by omega) (by omega)).ax inst.1.2.2.2.2.1 data'.1
        ((pw_infix_of_le (a₀' ++ a₁') data'.2.2.1 a₀').trans hit)
    have zero : ¬ Pat (V.rotate kr') (w0 a₀' a₁' mm) 0 <:+: S71d.seg (Cw T dec A' E B')
        (min (max s₁ (q0 T dec A' E B' L)) (q0 T dec A' E B' L + τ*V.length))
        (min (max s₂ (q0 T dec A' E B' L)) (q0 T dec A' E B' L + τ*V.length)) := by
      rw [GapMid.pat_zero]
      exact fun hit => noCore ((hit.trans (L718.seg_clip _ (Nat.le_add_right _ _) s₁ s₂)).trans mid)
    obtain ⟨wp', wy', vp'⟩ := core_len T dec hτ hn fw'
    have yl' : (V.rotate kr').length = V.length := List.length_rotate _ _
    have l11 := length_pat (V.rotate kr') (w0 a₀' a₁' mm) 11
    have l5 := length_pat (V.rotate kr') (w0 a₀' a₁' mm) 5
    have l0 := length_pat (V.rotate kr') (w0 a₀' a₁' mm) 0
    have st := stE.1
    obtain ⟨hs03,hs3C,hpq,hqZ,-,-,-,-,-⟩ := st
    have c1 : pp ≤ WinLow.cut1 A' pp qq := by unfold WinLow.cut1; omega
    have c2 : WinLow.cut1 A' pp qq ≤ WinLow.cut2 A' E pp qq := by unfold WinLow.cut2; omega
    have s01 : s₀ ≤ s₁ := by omega
    have s12 : s₁ ≤ s₂ := by omega
    have p0 := pat_at eqY' (i := 0) (j := 5) (by norm_num) w11
    simp only [Nat.zero_mul, Nat.add_zero] at p0
    have p6 := pat_at eqY' (i := 6) (j := 5) (by norm_num) w11
    have c5 := pat_at eqY' (i := 5) (j := 0) (by norm_num) w11
    have c6 := pat_at eqY' (i := 6) (j := 0) (by norm_num) w11
    rw [yl'] at p6 c5 c6
    have hq0 : off T (RankR.tieCR T) dec A' E B' + L.length = q0 T dec A' E B' L := by
      simp [q0]
    by_cases a1 : P.length + (Pat (V.rotate kr') (w0 a₀' a₁' mm) 5).length ≤ s₁
    · apply left
      rw [← p0]; refine S71d.seg_sub _ ?_ ?_ <;> omega
    by_cases a2 : s₂ ≤ P.length + 6*V.length
    · apply right
      rw [← p6]; refine S71d.seg_sub _ ?_ ?_ <;> omega
    by_cases a3 : s₁ ≤ P.length + 5*V.length
    · apply zero
      rw [← c5]; refine S71d.seg_sub _ ?_ ?_ <;> omega
    by_cases a4 : P.length + 6*V.length + (w0 a₀' a₁' mm).length ≤ s₂
    · apply zero
      rw [← c6]; refine S71d.seg_sub _ ?_ ?_ <;> omega
    exact rE thick fw' stE rightS cut₁ cut₂ w11 lo hi (by omega) (by omega) (by omega) (by omega)
  have l11 := length_pat (V.rotate kr) (w0 a₀ a₁ mm) 11
  have lUpper := length_pat (V.rotate kr) (w0 a₀ a₁ mm) 13
  obtain ⟨SUpper, wUpper⟩ := pat_of_frame frameTop eqY (by norm_num : 13+1 ≤ 14)
  obtain ⟨S11, w11⟩ := pat_of_frame frameTop eqY (by norm_num : 11+1 ≤ 14)
  obtain ⟨S11', w11', lP1⟩ := core_word frameTop eqY (j := 1) (K := 11) (by norm_num)
  obtain ⟨S11'', w11'', lP2⟩ := core_word frameTop eqY (j := 2) (K := 11) (by norm_num)
  rw [yl] at lP1 lP2
  by_cases hG : G = []
  swap
  ·
    have hR : s₃ < q0 T dec A' E B' L + τ*V.length →
        U.length + 12*V.length + (w0 a₀ a₁ mm).length ≤ s₃ := fun inW => by
      have := gap_right T dec hτ hn fw0 thick hG (i := 12) (by norm_num) wUpper
        (e := q0 T dec A' E B' L + τ*V.length) (by omega) (rightFrac inW.le)
      omega
    by_cases early : s₀ ≤ q0 T dec A' E B' L
    · apply close12 data w11 (by omega)
      rcases Nat.lt_or_ge s₃ (q0 T dec A' E B' L + τ*V.length) with i3 | i3
      · have := hR i3; omega
      · omega
    · have hL := gap_left T dec hτ hn fw0 thick hG (by norm_num : 1 ≤ 13) wUpper
        (t := q0 T dec A' E B' L) (by omega) (leftFrac (by omega))
      apply close12 data w11' (by rw [lP1]; omega)
      rw [lP1]
      rcases Nat.lt_or_ge s₃ (q0 T dec A' E B' L + τ*V.length) with i3 | i3
      · have := hR i3; omega
      · omega
  subst hG
  have wV : (w0 a₀ a₁ mm).length = V.length := by
    have e := congrArg List.length eqY
    rw [List.append_nil, yl] at e; exact e.symm
  by_cases early : s₀ ≤ q0 T dec A' E B' L
  · exact close12 data w11 (by omega) (by omega)
  have late : q0 T dec A' E B' L < s₀ := by omega
  by_cases inW : s₃ < q0 T dec A' E B' L + τ*V.length
  swap
  · by_cases c1 : s₀ ≤ U.length + V.length
    · exact close12 data w11' (by rw [lP1]; omega) (by rw [lP1]; omega)
    · exact close12 data w11'' (by rw [lP2]; omega) (by rw [lP2]; omega)
  have lw : (w0 a₀ a₁ mm).length = mm*(a₀++a₁).length + a₀.length := by
    change (GapMid.pw (a₀++a₁) mm ++ a₀).length = _
    rw [List.length_append, GapMid.length_pw]
  have vLarge : 16*(a₀++a₁).length ≤ V.length := by
    have := Nat.mul_le_mul_right (a₀++a₁).length (show 16 ≤ mm by omega); omega
  have apos : 0 < (a₀++a₁).length := (hC.root_primitive _ data.1).length_pos
  by_cases a1 : s₀ ≤ U.length + V.length ∧ U.length + 13*V.length ≤ s₃
  · exact close12 data w11' (by rw [lP1]; omega) (by rw [lP1]; omega)
  have lap0 := win_lap T dec fw0 (j := 0) (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at lap0
  have lapTop := win_lap T dec fw0 (j := 14) (by omega)
  obtain ⟨a₀', a₁', data0, la'⟩ : ∃ a₀' a₁' : Wd m, R78Data T V a₀' a₁' [] 0 mm ∧
      (a₀'++a₁').length = (a₀++a₁).length := by
    by_cases s1 : U.length + V.length < s₀
    · obtain ⟨b, hb, fb⟩ := leftFrac late
      have bl := flank_root T dec hτ hn fw0 thick wUpper (i := 0) (by norm_num) (by omega) (by omega)
        hb fb
      have fV : FracPower b (V.rotate 0) := by
        rw [List.rotate_zero, ← lap0]
        exact S71.fracPower_infix fb (S71d.seg_sub _ (by omega) (by omega))
      exact rephase_data T hC data rfl hb fV bl
    · obtain ⟨b, hb, fb⟩ := rightFrac (by omega)
      have bl := flank_root T dec hτ hn fw0 thick wUpper (i := 13) (by norm_num) (by rw [yl]; omega)
        (by rw [yl]; omega) hb fb
      have fV : FracPower b (V.rotate 0) := by
        rw [List.rotate_zero, ← lapTop]
        exact S71.fracPower_infix fb (S71d.seg_sub _ (by omega) (by omega))
      exact rephase_data T hC data rfl hb fV bl
  have hV : V = GapMid.pw (a₀'++a₁') mm ++ a₀' := by
    have := data0.2.2.2.1
    rwa [List.rotate_zero, List.append_nil] at this
  have powV : GapMid.pw (a₀'++a₁') ((ctxR T).τ + 1) <:+: V := by
    rw [ctxR_τ, hV]; exact pw_infix_of_le (a₀'++a₁') thick a₀'
  have lapRoot {b : Wd m} (hb : b ∈ (ctxR T).Root) {x y : ℕ}
      (fb : FracPower b (S71d.seg (Cw T dec A' E B') x y)) {j : ℕ} (hj : j + 1 ≤ τ)
      (hx : x ≤ q0 T dec A' E B' L + j*V.length)
      (hy : q0 T dec A' E B' L + j*V.length + V.length ≤ y) : b.length = (a₀++a₁).length := by
    have lapj := win_lap T dec fw0 (j := j) hj
    have fbV : FracPower b V := by
      rw [← lapj]; exact S71.fracPower_infix fb (S71d.seg_sub _ hx hy)
    obtain ⟨kk, hkk⟩ := LeftEntry.root_of_pow_succ hC (by rw [ctxR_τ]; omega) data0.1 hb fbV powV
    have := congrArg List.length hkk
    rw [List.length_rotate] at this
    omega
  have Cl : q0 T dec A' E B' L + τ*V.length ≤ (Cw T dec A' E B').length := by
    obtain ⟨wh, hq⟩ := win_whole T dec fw0
    have := congrArg List.length wh
    simp only [List.length_append, GapMid.length_pw] at this hq; omega
  have leftB : s₀ < q0 T dec A' E B' L + V.length + (a₀++a₁).length := by
    by_contra! hL
    obtain ⟨b, hb, fb⟩ := leftFrac late
    have bl := lapRoot hb fb (j := 0) (by omega) (by omega) (by omega)
    have sh := flank_short hC nr.1 hVR hb fb (win_frac T dec fw0 le_rfl (by omega) (by omega))
    rw [S71d.length_seg _ (by omega)] at sh
    omega
  have rightB : q0 T dec A' E B' L + 15*V.length < s₃ + V.length + (a₀++a₁).length := by
    by_contra! hR
    obtain ⟨b, hb, fb⟩ := rightFrac (by omega)
    have bl := lapRoot hb fb (j := 14) (by omega) (by omega) (by omega)
    have sh := flank_short hC nr.1 hVR hb fb (win_frac T dec fw0 (by omega) (by omega) (by omega))
    rw [S71d.length_seg _ (by omega)] at sh
    omega
  have word' : P719.mid (RankR.rankData T (tieCR T) dec) A' E B' = L ++ GapMid.pw V (τ-1+1) ++ R := by
    rw [Nat.sub_add_cancel (by omega)]; exact word
  have atPhase : ∀ {a₀'' a₁'' : Wd m} {δ : ℕ}, R78Data T V a₀'' a₁'' [] δ mm → δ < V.length →
      s₀ ≤ q0 T dec A' E B' L + δ + V.length →
      q0 T dec A' E B' L + δ + 13*V.length ≤ s₃ → False := by
    intro a₀'' a₁'' δ dataδ δv lo hi
    obtain ⟨U', W', frame', off'⟩ := block_of_midWide T dec δ nr.1.length_pos word'
    have op' : U'.length = q0 T dec A' E B' L + δ % V.length := off'
    rw [Nat.mod_eq_of_lt δv] at op'
    have frameTop' : Cw T dec A' E B' = U' ++ GapMid.pw (V.rotate δ) 14 ++
        (V.drop (δ % V.length) ++ W') := by
      have eTop : τ - 1 = 14 := by rw [h]
      rw [← eTop]; exact frame'
    have eqYδ : V.rotate δ = w0 a₀'' a₁'' mm ++ [] := dataδ.2.2.2.1
    have ylδ : (V.rotate δ).length = V.length := List.length_rotate _ _
    have wVδ : (w0 a₀'' a₁'' mm).length = V.length := by
      have e := congrArg List.length eqYδ
      rw [List.append_nil, ylδ] at e; exact e.symm
    obtain ⟨S11δ, w11δ, lP1δ⟩ := core_word frameTop' eqYδ (j := 1) (K := 11) (by norm_num)
    have l11' := length_pat (V.rotate δ) (w0 a₀'' a₁'' mm) 11
    rw [ylδ] at lP1δ
    exact close12 dataδ w11δ (by rw [lP1δ]; omega) (by rw [lP1δ]; omega)
  by_cases s0v : s₀ ≤ q0 T dec A' E B' L + V.length
  · exact atPhase data0 nr.1.length_pos (by omega) (by omega)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = s₀ - q0 T dec A' E B' L - V.length := ⟨_, rfl⟩
  have δv : δ < V.length := by omega
  have δm : δ % V.length = δ := Nat.mod_eq_of_lt δv
  have lapδ := lap_rotG T dec (by omega) fw0 δ
  rw [δm] at lapδ
  obtain ⟨b, hb, fb⟩ := leftFrac late
  have bl := lapRoot hb fb (j := 0) (by omega) (by omega) (by omega)
  have fVδ : FracPower b (V.rotate δ) := by
    rw [← lapδ]; exact S71.fracPower_infix fb (S71d.seg_sub _ (by omega) (by omega))
  obtain ⟨a₀'', a₁'', dataδ, -⟩ := rephase_data T hC data rfl hb fVδ bl
  exact atPhase dataδ δv (by omega) (by omega)

set_option maxHeartbeats 1600000 in
theorem product15_ofE (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k)
    (h : τ = 15) (hodd : n%2=1) (hn : 36*τ+17 ≤ n) (rE : ProdEq15At T dec) :
    Product15At T dec := by
  intro A B A' E B' V a₀ a₁ G L R kr mm pre choice base
  obtain ⟨inst,nr,data,word,noLong⟩ := pre
  have hκ : (n : ℚ) - ((11*τ+5 : ℕ) : ℚ) ≤ (n : ℚ)-(9*(τ : ℚ)+5) := by push_cast; linarith
  have can := R557.Floor.N37.W.N37.S.P719a.canEqAt_ext T dec (by omega) hn hodd
    hT _ (S47.scan_mono hκ base)
  have anc : AnchorD T (11*τ+5) A' E B' (A' ++ E ++ B') A' E B' :=
    ⟨rfl,List.prefix_refl _,List.suffix_refl _,Or.inl ⟨base,rfl,rfl,rfl⟩⟩
  have fw : FreeWin T dec (11*τ+5) A B A' E B' V a₀ a₁ G kr mm τ L R (A' ++ E ++ B') A' E B' :=
    ⟨inst,nr,data,word,base,anc,can,noLong⟩
  obtain ⟨s₀,s₃,J₀,J₁,pp,qq,S₀,S₁,_,hJ1,hJ3,hin,rightBound,rightFrac,leftFl,leftFrac,rightS,stE⟩ :=
    CoreWider.cWider_stretchBounds_holds T (tieCR T) dec (CoreBroad.altLeftSides m n τ)
      (κ := (n : ℚ) - ((11*τ+5 : ℕ) : ℚ)) (by omega) (by omega)
      (by linarith) A B A' E B' V a₀ a₁ G kr mm τ L R (A' ++ E ++ B') A' E B' inst nr data word
      (by omega) base anc.1 anc.2.1 anc.2.2.1 can (noRemHitW_of_noLong T (tieCR T) noLong)
  have rightS' : RightS T (A' ++ E ++ B') A' E pp qq := rightS
  have st := stE.1
  obtain ⟨s₁, cut₁⟩ : ∃ s₁, s₁ = s₀+(S₀.length+(WinLow.cut1 A' pp qq-pp)) := ⟨_, rfl⟩
  obtain ⟨s₂, cut₂⟩ : ∃ s₂, s₂ = s₁+(WinLow.cut2 A' E pp qq-WinLow.cut1 A' pp qq) := ⟨_, rfl⟩
  obtain ⟨g₀,g₁,h₀,h₁,Xp,e0,hg₁,hgT,mid,e1,hXp,hh₀,hhT⟩ :=
    WinLow.assembleSpace3 T (tieCR T) anc.1 st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1
      st.2.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.2 cut₁ cut₂
  have lay : RunCls.Layout T (A' ++ E ++ B') A' E (Cw T dec A' E B') s₀ s₁ s₂ s₃ g₀ g₁ h₀ h₁
      S₀ Xp S₁ :=
    ⟨e0,st.2.2.2.2.2.1,hg₁,hgT,mid,e1,st.2.2.2.2.2.2.1,hXp,hh₀,hhT⟩
  have noCore : ¬ w0 a₀ a₁ mm <:+: E := fun hit =>
    E_noPow T hk (by omega) (ctxR_std T (by omega) (by omega)).ax inst.1.2.2.2.2.1 data.1
      ((pw_infix_of_le (a₀ ++ a₁) data.2.2.1 a₀).trans hit)
  have noM : ¬ Pat (V.rotate kr) (w0 a₀ a₁ mm) 0 <:+: E := by rw [GapMid.pat_zero]; exact noCore
  have word' : P719.mid (rankData T (tieCR T) dec) A' E B' = L ++ GapMid.pw V (τ-1+1) ++ R := by
    rw [Nat.sub_add_cancel (by omega)]; exact word
  obtain ⟨U,W₀,frame,offset⟩ := block_of_midWide T dec kr nr.1.length_pos word'
  have op : U.length = q0 T dec A' E B' L + kr%V.length := offset
  have frameTop : Cw T dec A' E B' =
      U ++ GapMid.pw (V.rotate kr) 14 ++ (V.drop (kr % V.length) ++ W₀) := by
    have eTop : τ - 1 = 14 := by rw [h]
    rw [← eTop]; exact frame
  have leftFl' : s₀ ≤ q0 T dec A' E B' L + 2*V.length := leftFl
  have rightBound' : q0 T dec A' E B' L + τ*V.length ≤ s₃ + 2*V.length := rightBound
  have lateJ : q0 T dec A' E B' L < s₀ → s₃ < q0 T dec A' E B' L + τ*V.length →
      s₀ ≤ U.length + J₀*V.length ∧
      U.length + (J₀+10)*V.length + (w0 a₀ a₁ mm).length ≤ s₃ ∧ J₀ + 11 ≤ τ - 1 := by
    intro late inW
    have idx : J₀+10 < J₁ := by clear * - h hJ1 hJ3; omega
    have start := (hin J₀ le_rfl (by clear * - idx; omega)).1
    have stop := (hin (J₀+10) (Nat.le_add_right _ _) idx).2
    change s₀ ≤ q0 T dec A' E B' L + kr%V.length + J₀*V.length at start
    change q0 T dec A' E B' L + kr%V.length + (J₀+10)*V.length + (w0 a₀ a₁ mm).length ≤ s₃
      at stop
    refine ⟨?_, ?_, ?_⟩
    · clear * - start op; omega
    · clear * - stop op; omega
    · clear * - idx hJ1; omega
  by_cases thick : τ+1 ≤ mm
  · exact prodThick15E T dec hk hT hodd h hn rE thick fw stE rightS' cut₁ cut₂ lay mid frameTop op leftFl'
      rightBound' rightFrac leftFrac
  have tight := choice.resolve_left thick
  have same := tight_mm T tight data
  subst mm
  have D : ProdTight15 T dec A B A' E B' V a₀ a₁ G L R kr s₀ s₁ s₂ s₃ pp qq S₀ S₁ U
      (V.drop (kr % V.length) ++ W₀) :=
    ⟨tight, fw, stE, rightS', cut₁, cut₂, mid, noM, frameTop, op, leftFl', rightBound', rightFrac⟩
  by_cases early : s₀ ≤ q0 T dec A' E B' L
  · by_cases past : q0 T dec A' E B' L + τ*V.length ≤ s₃
    · exact prodT15_ep T dec hT hodd h hn D early past
    · exact prodT15_ei T dec hT hodd h hn D early (by clear * - past; omega)
  · by_cases inW : s₃ < q0 T dec A' E B' L + τ*V.length
    · obtain ⟨j1, j2, j3⟩ := lateJ (by clear * - early; omega) inW
      exact prodT15_li T dec hT hodd h hn D (by clear * - early; omega) inW j1 j2
        (by clear * - j3 h; omega)
    · exact prodT15_lp T dec hT hodd h hn D (by clear * - early; omega) (by clear * - inW; omega)

end BurnsideOdd.Lay15
