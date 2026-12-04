import BurnsideOdd.Sp12RChain

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12R

open RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C Sp12D Sp12X Sp12Y Sp12Z

variable {m n : ℕ}

theorem lr_of_winv {inv : Fin m × Bool → Fin m × Bool} (hinv : ∀ x, inv (inv x) = x) {w : Wd m}
    (h : P719a.Lr (winv inv w)) : P719a.Lr w := by
  intro a ha b hb
  have ha' : inv a ∈ winv inv w := List.mem_map.mpr ⟨a, List.mem_reverse.mpr ha, rfl⟩
  have hb' : inv b ∈ winv inv w := List.mem_map.mpr ⟨b, List.mem_reverse.mpr hb, rfl⟩
  have e := h _ ha' _ hb'
  rw [← hinv a, e, hinv]

theorem rightChain_of_left (s : Final5.Stage3 m n 12 1) (hn : 449 ≤ n) {X P u S : Wd m} {h hL : ℕ}
    (hX : X.length = P.length + u.length + S.length) (hhL : h + hL = X.length)
    (lc : LeftChain (ctxR s.val) (winv (ctxR s.val).inv X) (winv (ctxR s.val).inv S)
      (winv (ctxR s.val).inv u) hL) :
    RightChain (ctxR s.val) X P u h := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  set inv := (ctxR s.val).inv with hinvdef
  set N := X.length with hN
  have hXl : (winv inv X).length = N := winv_length _ _
  have segw : ∀ a b, a ≤ b → b ≤ N → seg (winv inv X) a b = winv inv (seg X (N - b) (N - a)) := by
    intro a b hab hb
    rw [LayLarge.seg_winv inv X hab hb]
  obtain ⟨sites, r, rh, slot, hsites, gaps⟩ := lc
  refine ⟨sites.map (fun st => (N - st.2, N - st.1)), N - r, by omega, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, fc⟩ := slot
    rw [segw r hL rh (by omega), show N - hL = h by omega] at fc
    refine ⟨winv inv c, ax.root_inv c hc, ?_⟩
    have := fracPower_winv inv fc
    rwa [winv_winv ax.inv_inv] at this
  · intro st hst
    obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hst
    obtain ⟨oc, Ss, sh, c, hc, fc, big⟩ := hsites s0 hs0
    simp only [List.length_map, winv_length] at Ss
    have pos := occ_pos ax oc
    have hab : s0.1 < s0.2 := by
      by_contra hge
      push_neg at hge
      rw [GapMid.seg_empty _ hge] at pos
      simp at pos
    rw [segw s0.1 s0.2 hab.le (by omega)] at oc fc
    have oc' := GapMid.occAt_winv s.val ax oc
    rw [winv_winv ax.inv_inv, winv_winv ax.inv_inv, winv_length, winv_length] at oc'
    have hsl : (seg X (N - s0.2) (N - s0.1)).length = s0.2 - s0.1 := by
      rw [S71d.seg, List.length_drop, List.length_take]; omega
    rw [hsl, show X.length - s0.1 - (s0.2 - s0.1) = N - s0.2 by omega] at oc'
    refine ⟨oc', by omega, by omega, winv inv c, ax.root_inv c hc, ?_, ?_⟩
    · have := fracPower_winv inv fc
      rwa [winv_winv ax.inv_inv] at this
    · rw [winv_length]
      omega
  · intro i j hi hij hj hx
    have hjN : j ≤ N := by omega
    have g := gaps (N - j) (N - i) (by simp only [winv_length]; omega) (by omega) (by omega) (by
      intro x hx1 hx2
      have hy := hx (N - 1 - x) (by omega) (by omega)
      refine ⟨by omega, fun s0 hs0 hin => hy.2 _ (List.mem_map.mpr ⟨s0, hs0, rfl⟩) ?_⟩
      have := (hsites s0 hs0).2.2.1
      constructor <;> omega)
    rw [segw (N - j) (N - i) (by omega) (by omega), show N - (N - i) = i by omega,
      show N - (N - j) = j by omega] at g
    exact lr_of_winv ax.inv_inv g

theorem suffixChain_of (odd : n % 2 = 1) (hn : 449 ≤ n) (gi : GapIso m n) (sl : StrictLarge m n) :
    SuffixChain m n := by
  intro s X B R P u S scan can sX sB turn hlt
  have pc := prefixChain_of odd hn gi sl
  set inv := (ctxR s.val).inv with hinvdef
  have spec : s.val.toTower.RelSpecUpTo 1 := s.property.1
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-137+88 ≤ n; linarith) scan
  have sc := GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) scan
  have cb : winv inv B ∈ (rankData s.val (tieCR s.val) (s.val.dec 1)).Can := by
    obtain ⟨B₀, rfl⟩ := can
    rw [hinvdef, ctxR_winv]
    exact ⟨FreeGroup.invRev B₀, R557.Floor.N37.W.N37.S.Final.comp_ih7 s.val (s.val.dec 1) (by decide)
      (by omega) odd spec B₀⟩
  have it : Turned s.val (tieCR s.val) (winv inv X) (winv inv S) (winv inv u) (winv inv P) :=
    ⟨longOcc_winv ax turn.1, by
      rw [winv_length]; exact (GapMid.turned_winv s.val (by decide) (by omega) H turn.1).mp turn.2⟩
  have pX : winv inv R <+: winv inv X := by
    obtain ⟨Q, rfl⟩ := sX
    exact ⟨winv inv Q, by rw [winv_append]⟩
  have pB : winv inv R <+: winv inv B := by
    obtain ⟨Q, rfl⟩ := sB
    exact ⟨winv inv Q, by rw [winv_append]⟩
  have hX : X.length = P.length + u.length + S.length := by
    rw [turn.1.1]; simp only [List.length_append]
  have hRX : R.length ≤ X.length := sX.length_le
  have lc := pc s sc cb pX pB it (by simp only [winv_length]; omega)
  rw [winv_length] at lc
  exact rightChain_of_left s hn hX (by omega) lc

theorem rankTwoProduct_of_gapIso (odd : n % 2 = 1) (hn : 449 ≤ n) (gi : GapIso m n)
    (sl : StrictLarge m n) : RankTwoProduct m n 12 :=
  rankTwoProduct_of_lemma3 odd hn (prefixChain_of odd hn gi sl) (suffixChain_of odd hn gi sl)

end BurnsideOdd.Sp12R
