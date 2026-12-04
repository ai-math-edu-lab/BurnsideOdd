import BurnsideOdd.Shifts12B

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace BurnsideOdd.Shifts12

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls

section Count

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem zone_pack (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) (hn : 36 * τ + 16 ≤ n)
    {W Pre Y Post u a : Wd m} {N p M e : ℕ}
    (hW : W = Pre ++ GapMid.pw Y N ++ Post) (hY : Primitive Y) (hYR : Y ∉ (RankR.ctxR T).Root)
    (hscan : W ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1))
    (hM : 1 ≤ M) (hp : Pre.length < p) (hpv : p ≤ Pre.length + Y.length)
    (hend : p + (M - 1) * Y.length + u.length < Pre.length + N * Y.length)
    (hocc : ∀ s, s < M → OccAt (RankR.ctxR T) (5 * τ + 3) W (p + s * Y.length) u)
    (h2u : u.length < 2 * Y.length)
    (ha : a ∈ (RankR.ctxR T).Root) (hfa : FracPower a u)
    (hZ : p + 2 * Y.length ≤ e → 3 ≤ M → ZoneSide T W Pre.length e) :
    ∃ z, z ≤ 4 ∧ (∀ s, s < M → p + s * Y.length ≤ e → s < z) ∧
      (z = 4 → 4 ≤ M ∧
        (∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) W c w → ¬ (p < c ∧ c < p + Y.length)) ∧
        (LemmaF T → AllSh T W Pre.length N Y.length p M →
          (8 * τ + 4) * a.length < u.length ∧
            p - Pre.length < (Y.length - u.length) + (4 * τ + 1) * a.length)) := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T hn1 hτ hτn).1
  have hθ : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3 := by rw [RankR.ctxR_τ]; omega
  obtain ⟨z, hz4, hzs, hz⟩ := zone_side T hn1 hτ hτn hn hW hY hYR hM hp hend hocc hZ
  refine ⟨z, hz4, hzs, fun h4 => ?_⟩
  obtain ⟨h4M, H, hnb, kind, seq, σ, r, hc, hr, e1, e2, e3, e4, hm, hodd⟩ := hz h4
  refine ⟨h4M, hnb, fun HF hAll => ?_⟩
  have hs : seq.Pairwise (· < ·) :=
    (TState.ofWord_sorted hC H).sublist hc.common.consecutive.sublist
  have hlt : pt seq r < pt seq (r + 1) := pt_lt hs (by omega) (by omega)
  obtain ⟨wr, hor⟩ := OccAt.of_label hC H
    (hc.common.consecutive.subset (pt_mem (l := seq) (i := r) (by omega)))
  have o0 := hocc 0 hM
  rw [Nat.zero_mul, Nat.add_zero] at o0
  have hm3 : 3 * Y.length ≤ (M - 1) * Y.length := Nat.mul_le_mul_right _ (by omega)
  have hr0 : pt seq r ≤ Pre.length := by
    by_contra hgt
    push Not at hgt
    have hend' := OccAt.lt_end hC hθ hor o0 (by omega)
    obtain ⟨j, hj, hpj⟩ := hAll _ _ hor hgt (by omega)
    have := Nat.zero_le (j * Y.length)
    omega
  exact HF W Pre Y Post u a N p r kind seq σ hW hY hYR hscan H hc hp hpv (by omega)
    (fun s hs' => hocc s (by omega)) h2u hr e1 e2 e3 e4 hr0 hm hodd ha hfa

set_option maxHeartbeats 3200000 in
theorem no_high (hn1 : 1 ≤ n) (hτ : 12 ≤ τ) (hτn : τ ≤ n) (hn : 36 * τ + 16 ≤ n)
    (HF : τ ≤ 13 → LemmaF T)
    {W Pre Y Post : Wd m} {eA eB : ℕ} {Tu Nw : ℕ → Prop}
    (hW : W = Pre ++ GapMid.pw Y τ ++ Post) (hY : Primitive Y) (hYR : Y ∉ (RankR.ctxR T).Root)
    (hscan : W ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1))
    (h2v : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) W c w → Pre.length < c →
      c + w.length < Pre.length + τ * Y.length → w.length < 2 * Y.length)
    (HS : HStruct T W Pre.length (Pre.length + τ * Y.length) Tu Nw eA eB)
    {c : ℕ} {w : Wd m} (ho : OccAt (RankR.ctxR T) (5 * τ + 3) W c w) (h1 : Pre.length < c)
    (h2 : c + w.length < Pre.length + τ * Y.length) : False := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T hn1 (by omega) hτn).1
  have hYl := hY.length_pos
  obtain ⟨p, M, hqp, hpv, -, -, hM1, hend, hex, hocc⟩ := family_exact T hW hYl ho h1 h2
  have o0 := hocc 0 hM1
  rw [Nat.zero_mul, Nat.add_zero] at o0
  have h2u : w.length < 2 * Y.length :=
    h2v p w o0 hqp (by have := Nat.zero_le ((M - 1) * Y.length); omega)
  obtain ⟨a, ha, hfa, hθa⟩ := o0.root
  have hA := (hC.root_primitive a ha).length_pos
  have hMlo : τ ≤ M + 2 := strict_count hYl hM1 hpv h2u hex
  have hMhi : M ≤ τ := strict_count_le hYl hM1 hqp hend
  have hm3 : 3 * Y.length ≤ (M - 1) * Y.length := Nat.mul_le_mul_right _ (by omega)
  have eMv : M * Y.length = (M - 1) * Y.length + Y.length := by
    conv_lhs => rw [show M = (M - 1) + 1 by omega]
    ring
  have hM21 : (M - 1) * Y.length = (M - 2) * Y.length + Y.length := by
    conv_lhs => rw [show M - 1 = (M - 2) + 1 by omega]
    ring
  have hM32 : (M - 2) * Y.length = (M - 3) * Y.length + Y.length := by
    conv_lhs => rw [show M - 2 = (M - 3) + 1 by omega]
    ring
  have o1 := hocc 1 (by omega)
  rw [Nat.one_mul] at o1
  have hWl : W.length = Pre.length + τ * Y.length + Post.length := by
    rw [hW]; simp only [List.length_append, length_pw]
  obtain ⟨zL, hzL4, hzL, hzLF⟩ := zone_pack T hn1 (by omega) hτn hn hW hY hYR hscan hM1 hqp hpv
    hend hocc h2u ha hfa (e := eA)
    (fun h _ => HS.zoneL ⟨p, w, p + Y.length, w, p + 2 * Y.length, w, o0, o1,
      hocc 2 (by omega), hqp, by omega, by omega, h⟩)
  have hW' := mirror_window T hW
  have hYil : (winv (RankR.ctxR T).inv Y).length = Y.length := winv_length _ _
  have hPostl : (winv (RankR.ctxR T).inv Post).length = Post.length := winv_length _ _
  have hul : (winv (RankR.ctxR T).inv w).length = w.length := winv_length _ _
  have hal : (winv (RankR.ctxR T).inv a).length = a.length := winv_length _ _
  obtain ⟨p', hp'⟩ : ∃ p', p' = W.length - (p + (M - 1) * Y.length + w.length) := ⟨_, rfl⟩
  have hocc' : ∀ s, s < M → OccAt (RankR.ctxR T) (5 * τ + 3) (winv (RankR.ctxR T).inv W)
      (p' + s * (winv (RankR.ctxR T).inv Y).length) (winv (RankR.ctxR T).inv w) := by
    intro s hs
    have h1' := occAt_winv T hC (hocc (M - 1 - s) (by omega))
    have hsplit : (M - 1) * Y.length = (M - 1 - s) * Y.length + s * Y.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    rw [hYil]
    have : p' + s * Y.length = W.length - (p + (M - 1 - s) * Y.length) - w.length := by omega
    rw [this]; exact h1'
  obtain ⟨zR, hzR4, hzR, hzRF⟩ := zone_pack T hn1 (by omega) hτn hn hW'
    (primitive_winv hC.inv_inv hY) (notRoot_winv T hC hYR)
    (GapMid.scan_winv_ctxR T hn1 (by omega) hτn hscan) hM1
    (by rw [hPostl]; omega) (by rw [hPostl, hYil]; omega) (by rw [hPostl, hYil, hul]; omega)
    hocc' (by rw [hul, hYil]; exact h2u) (hC.root_inv a ha) (fracPower_winv _ hfa) (e := eB)
    (fun h _ => by
      rw [hYil] at h
      have hz := HS.zoneR ⟨p + (M - 3) * Y.length, w, p + (M - 2) * Y.length, w,
        p + (M - 1) * Y.length, w, hocc (M - 3) (by omega), hocc (M - 2) (by omega),
        hocc (M - 1) (by omega), by omega, by omega, by omega, by omega⟩
      rw [show W.length - (Pre.length + τ * Y.length) =
        (winv (RankR.ctxR T).inv Post).length by rw [hPostl]; omega] at hz
      exact hz)
  rw [hYil] at hzR
  by_cases hall : ∀ c w', OccAt (RankR.ctxR T) (5 * τ + 3) W c w' → Pre.length < c →
      c + w'.length < Pre.length + τ * Y.length → c % Y.length = p % Y.length
  ·
    obtain ⟨hAll, hword⟩ := allSh_of_mod T hC hW hYl hqp hpv hex o0 hall
    have hI : ∀ j, 1 ≤ j → j + 1 < M → ¬ Nw (p + j * Y.length) := fun j g1 g2 =>
      interior_not_new T hC (by omega) HS hYl hocc hqp hend hAll ha hfa g1 g2
    obtain ⟨mL, hmL⟩ : ∃ mL, mL = max zL 1 := ⟨_, rfl⟩
    obtain ⟨mR, hmR⟩ : ∃ mR, mR = max zR 1 := ⟨_, rfl⟩
    have hmL1 : zL ≤ mL ∧ 1 ≤ mL ∧ (mL = zL ∨ mL = 1) := by
      rw [hmL]; refine ⟨le_max_left _ _, le_max_right _ _, ?_⟩
      rcases le_total zL 1 with h | h
      · right; exact max_eq_right h
      · left; exact max_eq_left h
    have hmR1 : zR ≤ mR ∧ 1 ≤ mR ∧ (mR = zR ∨ mR = 1) := by
      rw [hmR]; refine ⟨le_max_left _ _, le_max_right _ _, ?_⟩
      rcases le_total zR 1 with h | h
      · right; exact max_eq_right h
      · left; exact max_eq_left h
    have hcount : M ≤ mL + mR + 3 := by
      by_contra hc
      push Not at hc
      have hb := bridge_run_le T HS hYl (p := p) (lo := mL) (hi := M - 1 - mR) (by omega)
        (fun j hj1 hj2 => by
          have hjM : j * Y.length ≤ (M - 1) * Y.length := Nat.mul_le_mul_right _ (by omega)
          refine ⟨hI j (by omega) (by omega), w, hocc j (by omega), by omega, ?_, by omega, ?_⟩
          · by_contra hle
            push Not at hle
            have := hzL j (by omega) hle
            omega
          · by_contra hle
            push Not at hle
            have hsplit : (M - 1) * Y.length = j * Y.length + (M - 1 - j) * Y.length := by
              rw [← Nat.add_mul]; congr 1; omega
            have := hzR (M - 1 - j) (by omega) (by omega)
            omega)
      omega
    have hAll' : AllSh T (winv (RankR.ctxR T).inv W) (winv (RankR.ctxR T).inv Post).length τ
        (winv (RankR.ctxR T).inv Y).length p' M := by
      intro c' w' hc' g1 g2
      rw [hPostl] at g1
      rw [hPostl, hYil] at g2
      have hmo := mirror_occ T hC hc'
      have hend' := hc'.end_le
      rw [winv_length] at hend'
      have hwl : (winv (RankR.ctxR T).inv w').length = w'.length := winv_length _ _
      obtain ⟨j, hj, hcj⟩ := hAll _ _ hmo (by omega) (by rw [hwl]; omega)
      have hwu := hword _ _ hmo (by omega) (by rw [hwl]; omega)
      have hlen : w'.length = w.length := by rw [← hwl, hwu]
      have hsplit : (M - 1) * Y.length = j * Y.length + (M - 1 - j) * Y.length := by
        rw [← Nat.add_mul]; congr 1; omega
      refine ⟨M - 1 - j, by omega, ?_⟩
      rw [hYil]; omega
    have hov : w.length < Y.length + a.length := span_overhang T hC hYl o0 o1 ha hfa
    have h8 : (8 * τ + 4) * a.length = 8 * (τ * a.length) + 4 * a.length := by ring
    have h4 : (4 * τ + 1) * a.length = 4 * (τ * a.length) + a.length := by ring
    have hτUpper : τ ≤ 13 := by omega
    have hFL : zL = 4 → (8 * τ + 4) * a.length < w.length ∧
        p - Pre.length < (Y.length - w.length) + (4 * τ + 1) * a.length :=
      fun hz => (hzLF hz).2.2 (HF hτUpper) hAll
    have hFR : zR = 4 → (8 * τ + 4) * a.length < w.length ∧
        p' - Post.length < (Y.length - w.length) + (4 * τ + 1) * a.length := by
      intro hz
      have := (hzRF hz).2.2 (HF hτUpper) hAll'
      rwa [hPostl, hYil, hul, hal] at this
    rcases (show M + 2 = τ ∨ M + 1 = τ ∨ M = τ by omega) with hj | hj | hj
    · have eN := split_N (v := Y.length) hM1 hj
      have hsp : Y.length ≤ w.length := by
        by_contra hs
        push Not at hs
        have := strict_count_short hYl hM1 hpv hs hex
        omega
      have hz : zL = 4 ∨ zR = 4 := by omega
      rcases hz with hz | hz
      · obtain ⟨f1, f2⟩ := hFL hz
        omega
      · obtain ⟨f1, f2⟩ := hFR hz
        omega
    · have eN := split_N (v := Y.length) hM1 hj
      have hzz : zL = 4 ∧ zR = 4 := by omega
      obtain ⟨f1, f2⟩ := hFL hzz.1
      obtain ⟨-, f3⟩ := hFR hzz.2
      omega
    · omega
  ·
    push Not at hall
    obtain ⟨c0, w0, hc0, g1, g2, hne⟩ := hall
    have hw0 := h2v c0 w0 hc0 g1 g2
    have hshort : w.length < Y.length := by
      by_contra hs
      push Not at hs
      exact hne (span_all T hC (by omega) hW hYl hqp (by omega) o0 o1 hs h2v c0 w0 hc0 g1 g2)
    have hM11 : τ ≤ M + 1 := strict_count_short hYl hM1 hpv hshort hex
    have hzL3 : zL ≤ 3 := by
      by_contra h
      obtain ⟨-, hnb, -⟩ := hzLF (by omega)
      obtain ⟨c', hc', l1, l2⟩ :=
        between_of_nonshift T hW hYl hc0 g1 g2 hw0 hqp (by omega) hne
      exact hnb c' w0 hc' ⟨l1, l2⟩
    have hzR3 : zR ≤ 3 := by
      by_contra h
      obtain ⟨-, hnb, -⟩ := hzRF (by omega)
      have hm0 := occAt_winv T hC hc0
      have hw0l : (winv (RankR.ctxR T).inv w0).length = w0.length := winv_length _ _
      have hc0e := hc0.end_le
      have hne' : (W.length - c0 - w0.length) % (winv (RankR.ctxR T).inv Y).length ≠
          p' % (winv (RankR.ctxR T).inv Y).length := by
        intro hmod
        rw [hYil] at hmod
        have hle : p' ≤ W.length - c0 - w0.length := by
          by_contra hlt
          push Not at hlt
          have h3 : Nat.ModEq Y.length (W.length - c0 - w0.length) p' := hmod
          have hd := (Nat.modEq_iff_dvd' hlt.le).mp h3
          have := Nat.le_of_dvd (by omega) hd
          omega
        have hsh : OccAt (RankR.ctxR T) (5 * τ + 3) (winv (RankR.ctxR T).inv W) p'
            (winv (RankR.ctxR T).inv w0) :=
          OccAt.shift hW' hm0 (by rw [hPostl]; omega) (by rw [hPostl, hYil, hw0l]; omega)
            (by rw [hPostl]; omega) (by rw [hPostl, hYil, hw0l]; omega)
            (by rw [hYil]; exact hmod.symm)
        have ho'0 := hocc' 0 hM1
        rw [Nat.zero_mul, Nat.add_zero] at ho'0
        have hww := congrArg List.length (OccAt.unique hsh ho'0)
        rw [hw0l, hul] at hww
        have hsum : c0 + (W.length - c0 - w0.length) = p + p' + (M - 1) * Y.length := by omega
        have hm1 : Nat.ModEq Y.length (c0 + (W.length - c0 - w0.length)) (p + p') := by
          show (c0 + (W.length - c0 - w0.length)) % Y.length = (p + p') % Y.length
          rw [hsum, Nat.add_mul_mod_self_right]
        exact hne (Nat.ModEq.add_right_cancel hmod hm1)
      obtain ⟨c', hc', l1, l2⟩ := between_of_nonshift T hW' (by rw [hYil]; exact hYl) hm0
        (by rw [hPostl]; omega) (by rw [hPostl, hYil, hw0l]; omega)
        (by rw [hw0l, hYil]; exact hw0) (show (winv (RankR.ctxR T).inv Post).length < p' by
          rw [hPostl]; omega) (by rw [hPostl, hYil]; omega) hne'
      exact hnb c' _ hc' ⟨l1, l2⟩
    have hz4 : (zL + 4) * Y.length ≤ (M - 1) * Y.length := Nat.mul_le_mul_right _ (by omega)
    have ez4 : (zL + 4) * Y.length = zL * Y.length + 4 * Y.length := by ring
    refine no_five_bridge T hC (by omega) hW hYl HS (t := p + zL * Y.length) (u := w)
      (fun j hj => ?_) (by omega) (by omega) ?_ ?_ hc0 g1 g2 hw0 ?_
    · have := hocc (zL + j) (by omega)
      rwa [Nat.add_mul, ← Nat.add_assoc] at this
    · by_contra hle
      push Not at hle
      have := hzL zL (by omega) hle
      omega
    · by_contra hle
      push Not at hle
      have hsplit : (M - 1) * Y.length =
          (zL + 4) * Y.length + (M - 1 - (zL + 4)) * Y.length := by
        rw [← Nat.add_mul]; congr 1; omega
      have := hzR (M - 1 - (zL + 4)) (by omega) (by omega)
      omega
    · rw [Nat.add_mul_mod_self_right]; exact hne

end Count

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def HighStruct : Prop :=
  ∀ (A B A'' E B'' V L₁ R₁ : Wd m),
    Inst T (RankR.tieCR T) dec A B A'' E B'' → NonRoot T V → R78 (RankR.ctxR T) V →
    P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L₁ ++ GapMid.pw V τ ++ R₁ →
    LongIn T (Cw T dec A'' E B'') (q0 T dec A'' E B'' L₁)
      (q0 T dec A'' E B'' L₁ + τ * V.length) →
    ∃ (Tu Nw : ℕ → Prop) (eA eB : ℕ),
      HStruct T (Cw T dec A'' E B'') (q0 T dec A'' E B'' L₁)
        (q0 T dec A'' E B'' L₁ + τ * V.length) Tu Nw eA eB

theorem noLong_of_struct (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1) (hτ : 12 ≤ τ)
    (hn : 36 * τ + 17 ≤ n) (HS : HighStruct T dec) (HF : τ ≤ 13 → LemmaF T)
    {A B A'' E B'' V L₁ R₁ : Wd m}
    (hI : Inst T (RankR.tieCR T) dec A B A'' E B'') (hV : NonRoot T V)
    (h78 : R78 (RankR.ctxR T) V)
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' =
      L₁ ++ GapMid.pw V τ ++ R₁) :
    ¬ LongIn T (Cw T dec A'' E B'') (q0 T dec A'' E B'' L₁)
      (q0 T dec A'' E B'' L₁ + τ * V.length) := by
  intro hl
  obtain ⟨Tu, Nw, eA, eB, HS'⟩ := HS A B A'' E B'' V L₁ R₁ hI hV h78 hw hl
  obtain ⟨Pre, Post, eC, hPrel⟩ := window_split T dec hw
  have hCan : cZ T (RankR.tieCR T) dec A'' E B'' ∈ (RankR.rankData T (RankR.tieCR T) dec).Can :=
    ⟨_, rfl⟩
  have hscan := N37.S.P719.Can_sub_lam_H T (RankR.tieCR T) dec
    (N37.hyp_tieCRB T (by omega) (by omega) hodd hT) hCan
  obtain ⟨L, u, R, a, hCe, hmax, ha, hfrac, hmeas, h1, h2⟩ := hl
  have ho : OccAt (RankR.ctxR T) (5 * τ + 3) (cZ T (RankR.tieCR T) dec A'' E B'') L.length u :=
    ⟨L, R, ⟨hCe, hmax, a, ha, hfrac, hmeas⟩, rfl⟩
  have hVR : V ∉ (RankR.ctxR T).Root := fun h => hV.2.2.2 ((RankR.mem_root T).1 h)
  have hq : q0 T dec A'' E B'' L₁ = Pre.length := hPrel.symm
  rw [hq] at HS' h1 h2
  exact no_high T (by omega) hτ (by omega) (by omega) HF eC hV.1 hVR hscan
    (fun c w hc g1 g2 => Cnt11.win_short T (by omega) (by omega) (by omega) hV h78 eC hc g1 g2)
    HS' ho h1 h2

end Tower

def HighStructAt (m n τ : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n τ (k + 1)), HighStruct s.val (s.val.dec (k + 1))

def LemmaFAt (m n τ : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n τ (k + 1)), LemmaF s.val

theorem shifts719_of_struct {m n τ : ℕ} (hτ : 12 ≤ τ) (hodd : n % 2 = 1)
    (hn : 36 * τ + 17 ≤ n) (HS : HighStructAt m n τ) (HF : τ ≤ 13 → LemmaFAt m n τ) :
    R557.Shifts719 m n τ :=
  shifts719_of_noLong (by omega) fun k s A B A'' E B'' V L R hI hNR h78 hw =>
    noLong_of_struct s.val (s.val.dec (k + 1)) s.prop.1 hodd hτ hn (HS k s)
      (fun h => HF h k s) hI hNR h78 hw

theorem shifts719_12_of_struct {m n : ℕ} (odd : n % 2 = 1) (hn : 449 ≤ n)
    (HS : HighStructAt m n 12) (HF : LemmaFAt m n 12) : R557.Shifts719 m n 12 :=
  shifts719_of_struct le_rfl odd (by omega) HS (fun _ => HF)

end BurnsideOdd.Shifts12
