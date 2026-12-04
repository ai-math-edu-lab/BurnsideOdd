import BurnsideOdd.Lay15ZP

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide
  BurnsideOdd.FinWide S47h BurnsideOdd.LayLarge

section Words

variable {α : Type*} [DecidableEq α]

theorem pw_shift (x y : List α) : ∀ k, GapMid.pw (y ++ x) (k+1) = y ++ GapMid.pw (x ++ y) k ++ x
  | 0 => by simp [GapMid.pw]
  | k+1 => by
    rw [GapMid.pw_succ', pw_shift x y k, GapMid.pw_succ']
    simp only [List.append_assoc]

theorem drop_pw_prefix (a : List α) {t N : ℕ} (ht : t ≤ a.length) (hN : 1 ≤ N) :
    (GapMid.pw a N).drop t <+: GapMid.pw (a.rotate t) N := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have ha : a = a.take t ++ a.drop t := (List.take_append_drop t a).symm
  have hr : a.rotate t = a.drop t ++ a.take t := List.rotate_eq_drop_append_take ht
  have lt : (a.take t).length = t := by rw [List.length_take]; omega
  rw [hr, pw_shift, GapMid.pw_succ]
  conv_lhs => rw [ha]
  rw [List.append_assoc, List.drop_left' lt, ← ha]
  exact ⟨a.take t, by simp only [List.append_assoc]⟩

theorem noGap_phase {a₀ a₁ : List α} {mm : ℕ} (hp : Primitive (a₀ ++ a₁)) (h0 : a₀ ≠ [])
    (h1 : a₁ ≠ []) (hmm : 1 ≤ mm) :
    ∃ t, t < (a₀ ++ a₁).length ∧
      (GapMid.pw (a₀ ++ a₁) mm ++ a₀).rotate t <+:
        GapMid.pw ((a₀ ++ a₁).rotate t) (2*mm+1) ∧
      ∀ N, ¬ ((GapMid.pw (a₀ ++ a₁) mm ++ a₀).rotate t ++
        ((GapMid.pw (a₀ ++ a₁) mm ++ a₀).rotate t).take 1 <+:
          GapMid.pw ((a₀ ++ a₁).rotate t) N) := by
  obtain ⟨a, ha⟩ : ∃ a, a = a₀ ++ a₁ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = GapMid.pw a mm ++ a₀ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = a₁ ++ GapMid.pw a mm := ⟨_, rfl⟩
  rw [← ha, ← hY]
  rw [← ha] at hp
  obtain ⟨p, hpd⟩ : ∃ p, p = P719.lcp Y s := ⟨_, rfl⟩
  have hpY : p <+: Y := hpd ▸ P719.lcp_prefix_left Y s
  have hps : p <+: s := hpd ▸ P719.lcp_prefix_right Y s
  have la : a.length = a₀.length + a₁.length := by rw [ha, List.length_append]
  have l0 : 0 < a₀.length := List.length_pos_iff.mpr h0
  have l1 : 0 < a₁.length := List.length_pos_iff.mpr h1
  have pwm : GapMid.pw a mm = a ++ GapMid.pw a (mm - 1) := by
    rw [← GapMid.pw_succ, Nat.sub_add_cancel hmm]
  have lpw : (GapMid.pw a mm).length = mm * a.length := GapMid.length_pw a mm
  have lY : Y.length = mm * a.length + a₀.length := by rw [hY, List.length_append, lpw]
  have ls : s.length = a₁.length + mm * a.length := by rw [hs, List.length_append, lpw]
  have hma : a.length ≤ mm * a.length := Nat.le_mul_of_pos_left _ hmm
  have lpY := hpY.length_le
  have tlt : p.length < a.length := by
    by_contra! hge
    have eY : Y.take a.length = p.take a.length := by
      rw [List.prefix_iff_eq_take.mp hpY, List.take_take, Nat.min_eq_left hge]
    have es : s.take a.length = p.take a.length := by
      rw [List.prefix_iff_eq_take.mp hps, List.take_take, Nat.min_eq_left hge]
    have eY' : Y.take a.length = a := by
      rw [hY, pwm, List.append_assoc]; exact List.take_left' rfl
    have es' : s.take a.length = a₁ ++ a₀ := by
      rw [hs, pwm, ha]
      rw [show a₁ ++ (a₀ ++ a₁ ++ GapMid.pw (a₀ ++ a₁) (mm - 1)) =
        (a₁ ++ a₀) ++ (a₁ ++ GapMid.pw (a₀ ++ a₁) (mm - 1)) by simp only [List.append_assoc]]
      exact List.take_left' (by simp only [List.length_append]; omega)
    have hc : a₀ ++ a₁ = a₁ ++ a₀ := by rw [← ha, ← eY', eY, ← es, es']
    exact LeftEntry.not_comm_of_primitive (ha ▸ hp) h0 h1 hc
  refine ⟨p.length, tlt, ?_⟩
  have tY : p.length ≤ Y.length := by omega
  have rot : Y.rotate p.length = Y.drop p.length ++ p := by
    rw [List.rotate_eq_drop_append_take tY, ← List.prefix_iff_eq_take.mp hpY]
  have Ys : Y ++ s = GapMid.pw a (mm + 1 + mm) := by
    rw [GapMid.pw_add, GapMid.pw_succ', hY, hs, ha]; simp only [List.append_assoc]
  have hR : Y.drop p.length ++ s = (Y ++ s).drop p.length :=
    (List.drop_append_of_le_length tY).symm
  have Rpre : Y.drop p.length ++ s <+: GapMid.pw (a.rotate p.length) (2*mm+1) := by
    rw [hR, Ys, show mm + 1 + mm = 2*mm+1 by ring]
    exact drop_pw_prefix a tlt.le (by omega)
  have rotPre : Y.rotate p.length <+: Y.drop p.length ++ s := by
    rw [rot]; exact (List.prefix_append_right_inj _).mpr hps
  refine ⟨rotPre.trans Rpre, ?_⟩
  intro N hN
  have dne : Y.drop p.length ≠ [] := by
    intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this
    omega
  have tk : (Y.rotate p.length).take 1 = (Y.drop p.length).take 1 := by
    rw [rot, List.take_append_of_le_length (by
      have := List.length_pos_iff.mpr dne; omega)]
  have big1 : GapMid.pw (a.rotate p.length) N <+: GapMid.pw (a.rotate p.length) (N + (2*mm+1)) := by
    rw [GapMid.pw_add (a.rotate p.length) N (2*mm+1)]; exact List.prefix_append _ _
  have big2 : GapMid.pw (a.rotate p.length) (2*mm+1) <+:
      GapMid.pw (a.rotate p.length) (N + (2*mm+1)) := by
    rw [show N + (2*mm+1) = (2*mm+1) + N by ring, GapMid.pw_add (a.rotate p.length) (2*mm+1) N]
    exact List.prefix_append _ _
  have l1t : ((Y.drop p.length).take 1).length = 1 := by
    rw [List.length_take, Nat.min_eq_left (by have := List.length_pos_iff.mpr dne; omega)]
  have W1 : Y.drop p.length ++ (p ++ (Y.drop p.length).take 1) <+: Y.drop p.length ++ s := by
    apply List.prefix_of_prefix_length_le (l₃ := GapMid.pw (a.rotate p.length) (N + (2*mm+1)))
    · have h := hN.trans big1
      rw [tk, rot] at h
      simpa only [List.append_assoc] using h
    · exact Rpre.trans big2
    · simp only [List.length_append, l1t, List.length_drop]; omega
  have ps : p ++ (Y.drop p.length).take 1 <+: s := (List.prefix_append_right_inj _).mp W1
  have pY : p ++ (Y.drop p.length).take 1 <+: Y := by
    obtain ⟨r, hr⟩ := hpY
    have e : Y.drop p.length = r := by rw [← hr, List.drop_left]
    rw [e, ← hr]
    exact (List.prefix_append_right_inj p).mpr (List.take_prefix 1 r)
  have := (P719.prefix_lcp _ Y s pY ps).length_le
  rw [← hpd, List.length_append, l1t] at this
  omega

end Words

section Laps

variable {α : Type*}

theorem lapAt {C U Y Wr : List α} (hC : C = U ++ GapMid.pw Y 14 ++ Wr) {j K : ℕ} (hjK : j + K ≤ 14) :
    S71d.seg C (U.length + j * Y.length) (U.length + j * Y.length + K * Y.length) = GapMid.pw Y K := by
  have e : GapMid.pw Y 14 = GapMid.pw Y j ++ GapMid.pw Y K ++ GapMid.pw Y (14 - j - K) := by
    rw [← GapMid.pw_add, ← GapMid.pw_add]; congr 1; omega
  apply S71d.seg_eq (P := U ++ GapMid.pw Y j) (Q := GapMid.pw Y (14 - j - K) ++ Wr)
  · rw [hC, e]; simp only [List.append_assoc]
  · simp only [List.length_append, GapMid.length_pw]
  · simp only [List.length_append, GapMid.length_pw]

theorem lapNext {C U Y W : List α} (hY : Y ≠ []) (hC : C = U ++ GapMid.pw Y 14 ++ (Y.take 1 ++ W))
    {j : ℕ} (hj : j ≤ 13) :
    S71d.seg C (U.length + j * Y.length) (U.length + j * Y.length + (Y.length + 1)) =
      Y ++ Y.take 1 := by
  have l1 : (Y.take 1).length = 1 := by
    rw [List.length_take]; have := List.length_pos_iff.mpr hY; omega
  have hpre : ∀ i, Y.take 1 <+: GapMid.pw Y i ++ Y.take 1 := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [GapMid.pw]
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [GapMid.pw_succ, List.append_assoc]
      exact (List.take_prefix 1 Y).trans (List.prefix_append _ _)
  obtain ⟨Rest, hRest⟩ := hpre (13 - j)
  have e : GapMid.pw Y 14 = GapMid.pw Y j ++ Y ++ GapMid.pw Y (13 - j) := by
    rw [← GapMid.pw_succ', ← GapMid.pw_add]; congr 1; omega
  apply S71d.seg_eq (P := U ++ GapMid.pw Y j) (Q := Rest ++ W)
  · rw [hC, e]
    have : GapMid.pw Y (13 - j) ++ (Y.take 1 ++ W) = Y.take 1 ++ (Rest ++ W) := by
      rw [← List.append_assoc, ← hRest, List.append_assoc]
    simp only [List.append_assoc] at this ⊢
    rw [this]
  · simp only [List.length_append, GapMid.length_pw]
  · simp only [List.length_append, GapMid.length_pw, l1]

end Laps

section Ctx

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def NoGapBrk (a₀ a₁ : Wd m) (Y : Wd m) : Prop :=
  ∀ N, ¬ (Y ++ Y.take 1 <+: GapMid.pw (a₀ ++ a₁) N)

set_option maxHeartbeats 1600000 in
theorem noGap_marks (h : τ = 15) (hn : 36*τ+17 ≤ n)
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq : ℕ} {S₀ S₁ U W : Wd m}
    (win : WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W)
    (thick : τ+1 ≤ mm) (hG : G = []) :
    ∃ (kr' : ℕ) (a₀' a₁' U₀ W₀ : Wd m), R78Data T V a₀' a₁' [] kr' mm ∧
      NoGapBrk a₀' a₁' (V.rotate kr') ∧
      Cw T dec A' E B' = U₀ ++ GapMid.pw (V.rotate kr') 14 ++ ((V.rotate kr').take 1 ++ W₀) ∧
      U₀.length = q0 T dec A' E B' L₁ + kr' % V.length := by
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨fw,bad,stE,rightS,sx,frame,op,leftFl,rightBound,rightFrac,leftFrac⟩ := win
  obtain ⟨inst,nr,data,window,scan,anc,can,noLong⟩ := fw
  subst hG
  have hp : Primitive (a₀ ++ a₁) := hC.root_primitive _ data.1
  have eY : V.rotate kr = GapMid.pw (a₀ ++ a₁) mm ++ a₀ := by
    have := data.2.2.2.1; rw [List.append_nil] at this; exact this
  have h0 : a₀ ≠ [] := by
    intro h0
    rw [h0, List.append_nil, List.nil_append] at eY
    have hpV : Primitive (V.rotate kr) := primitive_rotate nr.1 kr
    rw [eY] at hpV
    have := hpV a₁ mm rfl
    omega
  obtain ⟨t, tlt, hpre, hbrk⟩ := noGap_phase (mm := mm) hp h0 data.2.1 (by omega)
  rw [← eY] at hpre hbrk
  have hrt : V.rotate (kr + t) = (V.rotate kr).rotate t := (List.rotate_rotate V kr t).symm
  have hf : (a₀ ++ a₁).rotate t ∈ (ctxR T).Root := hC.root_rotate _ data.1 t
  have hff : FracPower ((a₀ ++ a₁).rotate t) (V.rotate (kr + t)) := by
    rw [hrt]; exact ⟨2*mm+1, hpre.isInfix⟩
  obtain ⟨a₀', a₁', data', hl'⟩ := rephase_data T hC data rfl hf hff (List.length_rotate _ _)
  have ha' : a₀' ++ a₁' = (a₀ ++ a₁).rotate t := by
    have e' : V.rotate (kr + t) = GapMid.pw (a₀' ++ a₁') mm ++ a₀' := by
      have := data'.2.2.2.1; rw [List.append_nil] at this; exact this
    have lr : ((a₀ ++ a₁).rotate t).length = (a₀ ++ a₁).length := List.length_rotate _ _
    have t1 : (V.rotate (kr + t)).take (a₀ ++ a₁).length = a₀' ++ a₁' := by
      rw [e', ← Nat.sub_add_cancel (show 1 ≤ mm by omega), GapMid.pw_succ, List.append_assoc]
      exact List.take_left' hl'
    have t2 : (V.rotate (kr + t)).take (a₀ ++ a₁).length = (a₀ ++ a₁).rotate t := by
      rw [hrt]
      have hlen : (a₀ ++ a₁).length ≤ ((V.rotate kr).rotate t).length := by
        simp only [List.length_rotate, eY, List.length_append, GapMid.length_pw]
        have := Nat.le_mul_of_pos_left (a₀.length + a₁.length) (show 0 < mm by omega)
        omega
      rw [List.prefix_iff_eq_take.mp hpre, List.take_take, Nat.min_eq_left hlen,
        show 2*mm+1 = (2*mm) + 1 by ring, GapMid.pw_succ]
      exact List.take_left' lr
    rw [← t1, t2]
  refine ⟨kr + t, a₀', a₁', ?_⟩
  have word' : P719.mid (RankR.rankData T (tieCR T) dec) A' E B' = L₁ ++ GapMid.pw V (14+1) ++ R₁ := by
    rw [show 14 + 1 = τ by omega]; exact window
  obtain ⟨U', W₀, frame', offset⟩ := block_of_midWide T dec (kr + t) nr.1.length_pos word'
  have rlt : (kr + t) % V.length < V.length := Nat.mod_lt _ nr.1.length_pos
  have hd : V.drop ((kr + t) % V.length) ≠ [] := by
    intro hd; have := congrArg List.length hd; simp only [List.length_drop, List.length_nil] at this
    omega
  have tk : (V.rotate (kr + t)).take 1 = (V.drop ((kr + t) % V.length)).take 1 := by
    rw [← List.rotate_mod, List.rotate_eq_drop_append_take rlt.le, List.take_append_of_le_length
      (by have := List.length_pos_iff.mpr hd; omega)]
  refine ⟨U', (V.drop ((kr + t) % V.length)).drop 1 ++ W₀, data', ?_, ?_, ?_⟩
  · intro N hN
    rw [hrt] at hN
    rw [ha'] at hN
    exact hbrk N hN
  · rw [tk, show (V.drop ((kr + t) % V.length)).take 1 ++ ((V.drop ((kr + t) % V.length)).drop 1 ++ W₀) =
      V.drop ((kr + t) % V.length) ++ W₀ by rw [← List.append_assoc, List.take_append_drop]]
    exact frame'
  · rw [offset]

set_option maxHeartbeats 1600000 in
theorem noGap_two (hτ : τ = 15) (hC : (ctxR T).Axioms) {C U₀ W₀ V a₀' a₁' : Wd m} {kr' mm : ℕ}
    (data' : R78Data T V a₀' a₁' [] kr' mm) (thick : τ+1 ≤ mm) (brk : NoGapBrk a₀' a₁' (V.rotate kr'))
    (frame : C = U₀ ++ GapMid.pw (V.rotate kr') 14 ++ ((V.rotate kr').take 1 ++ W₀))
    {b : Wd m} (hb : b ∈ (ctxR T).Root) {x y j : ℕ} (hj : j ≤ 13)
    (hx : x ≤ U₀.length + j * V.length) (hy : U₀.length + (j + 1) * V.length < y)
    (hyC : y ≤ C.length) (fb : FracPower b (S71d.seg C x y)) : False := by
  have yl : (V.rotate kr').length = V.length := List.length_rotate _ _
  have eY : V.rotate kr' = GapMid.pw (a₀' ++ a₁') mm ++ a₀' := by
    have := data'.2.2.2.1; rw [List.append_nil] at this; exact this
  have ha := data'.1
  have hal := (hC.root_primitive _ ha).length_pos
  have hY : V.rotate kr' ≠ [] := by
    intro h0
    rw [eY] at h0
    have := congrArg List.length h0
    simp only [List.length_append, GapMid.length_pw, List.length_nil] at this
    have := Nat.le_mul_of_pos_left (a₀'.length + a₁'.length) (show 0 < mm by omega)
    have := List.length_pos_iff.mpr data'.2.1
    omega
  have piece := lapNext hY frame hj
  rw [yl] at piece
  have e1 : (j + 1) * V.length = j * V.length + V.length := by ring
  have fp : FracPower b ((V.rotate kr') ++ (V.rotate kr').take 1) := by
    rw [← piece]
    exact S71.fracPower_infix fb (S71d.seg_sub C hx (by omega))
  have pow : GapMid.pw (a₀' ++ a₁') ((ctxR T).τ + 1) <:+: V.rotate kr' ++ (V.rotate kr').take 1 := by
    rw [ctxR_τ, eY]
    have e : GapMid.pw (a₀' ++ a₁') mm = GapMid.pw (a₀' ++ a₁') (τ+1) ++
        GapMid.pw (a₀' ++ a₁') (mm - (τ+1)) := by
      rw [← GapMid.pw_add]; congr 1; omega
    rw [e]
    simp only [List.append_assoc]
    exact (List.prefix_append _ _).isInfix
  obtain ⟨r, hr⟩ := LeftEntry.root_of_pow_succ hC (by rw [ctxR_τ]; omega) ha hb fp pow
  have fa : FracPower (a₀' ++ a₁') ((V.rotate kr') ++ (V.rotate kr').take 1) := by
    rw [hr]; exact S71b.fracPower_rotate (hC.root_primitive _ hb).length_pos fp r
  have pre0 : a₀' ++ a₁' <+: V.rotate kr' := by
    rw [eY]
    have p1 : a₀' ++ a₁' <+: GapMid.pw (a₀' ++ a₁') mm := by
      rw [← Nat.sub_add_cancel (show 1 ≤ mm by omega), GapMid.pw_succ]
      exact List.prefix_append _ _
    exact p1.trans (List.prefix_append _ _)
  have pre : a₀' ++ a₁' <+: (V.rotate kr') ++ (V.rotate kr').take 1 :=
    pre0.trans (List.prefix_append _ _)
  exact brk _ (LeftEntry.frac_phase0 hal fa pre)

theorem noGap_capFrac (hτ : τ = 15) (hC : (ctxR T).Axioms) {C U₀ W₀ V a₀' a₁' : Wd m} {kr' mm : ℕ}
    (data' : R78Data T V a₀' a₁' [] kr' mm) (thick : τ+1 ≤ mm) (brk : NoGapBrk a₀' a₁' (V.rotate kr'))
    (frame : C = U₀ ++ GapMid.pw (V.rotate kr') 14 ++ ((V.rotate kr').take 1 ++ W₀))
    (vp : 0 < V.length) {b : Wd m} (hb : b ∈ (ctxR T).Root) {x y : ℕ} (hyC : y ≤ C.length)
    (fb : FracPower b (S71d.seg C x y)) :
    markIdx15 (U₀.length + 1) V.length y ≤ markIdx15 (U₀.length + 1) V.length x + 1 :=
  cap15_of vp (fun j hj h1 h2 =>
    noGap_two T hτ hC data' thick brk frame hb (j := j) (by omega) (by omega) (by omega) hyC fb)

theorem noGap_capSide (hC : (ctxR T).Axioms) {C U₀ W₀ V a₀' a₁' : Wd m} {kr' mm : ℕ}
    (data' : R78Data T V a₀' a₁' [] kr' mm) (frame : C = U₀ ++ GapMid.pw (V.rotate kr') 14 ++ W₀)
    (vp : 0 < V.length) {x y : ℕ} (hyC : y ≤ C.length) (side : SideBit T (S71d.seg C x y)) :
    markIdx15 (U₀.length + 1) V.length y ≤ markIdx15 (U₀.length + 1) V.length x + 1 :=
  cap15_of vp (fun j hj h1 h2 => by
    have yl : (V.rotate kr').length = V.length := List.length_rotate _ _
    have lap := lapAt frame (j := j) (K := 1) (by omega)
    rw [yl] at lap
    have e1 : (j + 1) * V.length = j * V.length + V.length := by ring
    have sub : V.rotate kr' <:+: S71d.seg C x y := by
      have hs := S71d.seg_sub C (i := x) (j := y) (i' := U₀.length + j * V.length)
        (j' := U₀.length + j * V.length + 1 * V.length) (by omega) (by omega)
      rwa [lap, show GapMid.pw (V.rotate kr') 1 = V.rotate kr' by simp [GapMid.pw]] at hs
    have eY : V.rotate kr' = GapMid.pw (a₀' ++ a₁') mm ++ a₀' := by
      have := data'.2.2.2.1; rw [List.append_nil] at this; exact this
    have pow : GapMid.pw (a₀' ++ a₁') τ <:+: S71d.seg C x y :=
      ((pw_infix_of_le (a₀' ++ a₁') data'.2.2.1 a₀').trans (by rw [← eY])).trans sub
    rcases side with h0 | ⟨F, hF, hs⟩
    · rw [h0] at sub
      have := sub.length_le
      rw [yl] at this
      simp only [List.length_nil] at this
      omega
    · exact side_noPow T hC hF hs data'.1 pow)

theorem noGap_capMid {C U₀ W₀ V a₀' a₁' : Wd m} {kr' mm : ℕ}
    (data' : R78Data T V a₀' a₁' [] kr' mm) (frame : C = U₀ ++ GapMid.pw (V.rotate kr') 14 ++ W₀)
    (vp : 0 < V.length) {x y : ℕ}
    (hM : ¬ Pat (V.rotate kr') (w0 a₀' a₁' mm) 2 <:+: S71d.seg C x y) :
    markIdx15 (U₀.length + 1) V.length y ≤ markIdx15 (U₀.length + 1) V.length x + 3 :=
  cap15_of vp (fun j hj h1 h2 => by
    have yl : (V.rotate kr').length = V.length := List.length_rotate _ _
    have lap := lapAt frame (j := j) (K := 3) (by omega)
    rw [yl] at lap
    have e3 : (j + 3) * V.length = j * V.length + 3 * V.length := by ring
    have eY : V.rotate kr' = w0 a₀' a₁' mm := by
      have := data'.2.2.2.1; rw [List.append_nil] at this; exact this
    have p2 : Pat (V.rotate kr') (w0 a₀' a₁' mm) 2 = GapMid.pw (V.rotate kr') 3 := by
      rw [← eY]; simp only [Pat, GapMid.pw_succ' _ 2]
    apply hM
    rw [p2, ← lap]
    exact S71d.seg_sub C (by omega) (by omega))

end Ctx

end BurnsideOdd.Lay15
