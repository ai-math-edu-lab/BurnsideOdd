import BurnsideOdd.Tau11.LayoutChains_hats
import BurnsideOdd.Sp12VGap

namespace BurnsideOdd.LayoutChains

section
open Sp12R RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C Sp12D Sp12X Sp12Y Sp12Z
variable {m n : ℕ}

def GapIso11 (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 11 1) {Y : Wd m}, (ctxR s.val).WordHyp 58 Y →
    ∀ {c c' : ℕ} {v : Wd m}, OccAt (ctxR s.val) 58 Y c v →
      succOf c (TState.ofWord (ctxR s.val) 58 Y).labels = some c' →
      ¬ P719a.Lr (seg Y (c + v.length) c') →
      ¬ (TState.ofWord (ctxR s.val) 58 Y).EssNonIso (ctxR s.val) c c'

def StrictLarge11 (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 11 1) {X A L P u S : Wd m},
    X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-126) → A ∈ (rankData s.val (tieCR s.val) (s.val.dec 1)).Can →
    L <+: X → L <+: A → Turned s.val (tieCR s.val) X P u S → P.length+u.length < L.length →
    ∀ {i : ℕ} {v : Wd m}, OccAt (ctxR s.val) 58 X i v → P.length < i → i + v.length < L.length →
      ∃ c ∈ (ctxR s.val).Root, FracPower c v ∧ 71 * c.length ≤ v.length

theorem occ_pos11 {C : RankCtx (Fin m × Bool)} (hC : C.Axioms) {Y : Wd m} {t : ℕ} {w : Wd m}
    (ow : OccAt C 58 Y t w) : 0 < w.length := by
  obtain ⟨a, ha, -, hl⟩ := ow.root
  have := (hC.root_primitive a ha).length_pos
  omega

theorem occ_end_le11 {C : RankCtx (Fin m × Bool)} (hC : C.Axioms) (hτ : C.τ + 1 ≤ 58) {Y : Wd m}
    {t t' : ℕ} {w w' : Wd m} (ow : OccAt C 58 Y t w) (ow' : OccAt C 58 Y t' w') (le : t ≤ t') :
    t + w.length ≤ t' + w'.length := by
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · rw [OccAt.unique ow ow']
  · exact (ow.lt_end hC hτ ow' lt).le

theorem occ_common11 {C : RankCtx (Fin m × Bool)} {L R R' : Wd m} {t : ℕ} {w : Wd m}
    (ow : OccAt C 58 (L ++ R) t w) (lt : t + w.length < L.length) : OccAt C 58 (L ++ R') t w := by
  obtain ⟨P', S', hl, hP'⟩ := ow
  obtain ⟨S'', hl'⟩ := L519.longOcc_common_prefix (R' := R') hl (by rw [hP']; exact lt)
  exact ⟨P', S'', hl', hP'⟩

theorem seg_occ11 {C : RankCtx (Fin m × Bool)} {Y : Wd m} {t : ℕ} {w : Wd m}
    (ow : OccAt C 58 Y t w) : seg Y t (t + w.length) = w := by
  obtain ⟨P', S', hl, hP'⟩ := ow
  exact S71d.seg_eq hl.1 hP'.symm (by rw [hP'])

theorem no_transfer11 (gi : GapIso11 m n) (s : Final5.Stage3 m n 11 1) (odd : n % 2 = 1) (hn : 413 ≤ n)
    {X A P u S : Wd m}
    (scan : X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-126))
    (can : A ∈ (rankData s.val (tieCR s.val) (s.val.dec 1)).Can)
    (turn : Turned s.val (tieCR s.val) X P u S)
    {X₀ : Wd m} (pX : X₀ <+: X) (pA : X₀ <+: A) (inX₀ : P.length + u.length < X₀.length)
    {z : ℕ} {v : Wd m} (ov : OccAt (ctxR s.val) 58 X z v) (hz : P.length ≤ z)
    (zend : z + v.length < X₀.length)
    (two : ¬ P719a.Lr (X₀.drop (z + v.length)))
    (isoX : ∀ c', succOf z (TState.ofWord (ctxR s.val) 58 X).labels = some c' →
      ¬ P719a.Lr (seg X (z + v.length) c'))
    (isoA : ∀ c', succOf z (TState.ofWord (ctxR s.val) 58 A).labels = some c' →
      ¬ P719a.Lr (seg A (z + v.length) c')) : False := by
  classical
  letI := fbOrd m
  have hT : s.val.toTower.RelSpecUpTo 1 := s.property.1
  have hcan1 : ∀ X, s.val.can 1 X = Low.can1 n X := s.property.2.2 rfl
  have K := ctxR_std s.val (by decide) (by omega)
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-126+81 ≤ n; linarith) scan
  obtain ⟨H', fixed⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val (s.val.dec 1) hT odd (by decide) hn can
  obtain ⟨R, rfl⟩ := pX
  obtain ⟨R', rfl⟩ := pA
  have hlong : (ctxR s.val).LongOcc 58 (X₀ ++ R) P u S := turn.1
  obtain ⟨S', hl'⟩ := L519.longOcc_common_prefix (R' := R') hlong inX₀
  have ez : L510.EndIn (ctxR s.val) 58 (X₀ ++ R) X₀ z := by
    obtain ⟨Pz, Sz, hlz, hPz⟩ := ov
    refine ⟨v, Sz, ?_, zend⟩
    have : (X₀ ++ R).take z = Pz := by rw [hlz.1, ← hPz, List.append_assoc, List.take_left]
    rw [this]; exact hlz
  obtain ⟨V, B₁, B₂, l₁, l₂, inV⟩ := L510.longStarts_split (R' := R') ez
  have e₁ : (TState.ofWord (ctxR s.val) 58 (X₀ ++ R)).labels = (V ++ [z]) ++ B₁ := by
    rw [TState.ofWord_labels K.ax H, l₁]; simp
  have e₂ : (TState.ofWord (ctxR s.val) 58 (X₀ ++ R')).labels = (V ++ [z]) ++ B₂ := by
    rw [TState.ofWord_labels K.ax H', l₂]; simp
  have zW : z ∈ V ++ [z] := by simp
  have ord₁ := TState.ofWord_sorted K.ax H
  have ord₂ := TState.ofWord_sorted K.ax H'
  have big₁ : ∀ b ∈ B₁, z < b := by
    intro b hb
    have o := ord₁
    rw [e₁] at o
    exact (List.pairwise_append.mp o).2.2 z zW b hb
  have big₂ : ∀ b ∈ B₂, z < b := by
    intro b hb
    have o := ord₂
    rw [e₂] at o
    exact (List.pairwise_append.mp o).2.2 z zW b hb
  have en : ∀ i ∈ V ++ [z], L510.EndIn (ctxR s.val) 58 (X₀ ++ R) X₀ i := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact (inV i hi).2.1
    · rw [List.mem_singleton.mp hi]; exact ez
  have zmax : ∀ i ∈ V ++ [z], i ≤ z := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact (inV i hi).1.le
    · rw [List.mem_singleton.mp hi]
  have aw : P.length ∈ V ++ [z] := by
    have hm : P.length ∈ (TState.ofWord (ctxR s.val) 58 (X₀ ++ R)).labels :=
      (TState.ofWord_occ_of_long K.ax H hlong).1
    rw [e₁] at hm
    rcases List.mem_append.mp hm with h | h
    · exact h
    · exact absurd (big₁ _ h) (by omega)
  have hs := prefix_sides11 s.val hT hcan1 odd hn H H' e₁ e₂ en zW zmax ov two
  have succW {B : List ℕ} {Y : Wd m} (e : (TState.ofWord (ctxR s.val) 58 Y).labels = (V ++ [z]) ++ B)
      (ord : (TState.ofWord (ctxR s.val) 58 Y).labels.Pairwise (· < ·)) (big : ∀ b ∈ B, z < b)
      {a b : ℕ} (ha : a ∈ V ++ [z]) (hb : b ∉ V ++ [z])
      (su : succOf a (TState.ofWord (ctxR s.val) 58 Y).labels = some b) : a = z := by
    by_contra ne
    have az : a < z := lt_of_le_of_ne (zmax a ha) ne
    obtain ⟨-, between⟩ := CertM.succOf_lt_le _ ord su
    have bz := between z (by rw [e]; exact List.mem_append_left _ zW) az
    have bm := succOf_mem _ su
    rw [e] at bm
    rcases List.mem_append.mp bm with h | h
    · exact hb h
    · have := big b h; omega
  have ovA : OccAt (ctxR s.val) 58 (X₀ ++ R') z v := occ_common11 ov zend
  have iso₁ : ∀ a ∈ V ++ [z], ∀ b, b ∉ V ++ [z] →
      succOf a (TState.ofWord (ctxR s.val) 58 (X₀ ++ R)).labels = some b →
      ¬ (TState.ofWord (ctxR s.val) 58 (X₀ ++ R)).EssNonIso (ctxR s.val) a b := by
    intro a ha b hb su
    obtain rfl := succW e₁ ord₁ big₁ ha hb su
    exact gi s H ov su (isoX b su)
  have iso₂ : ∀ a ∈ V ++ [z], ∀ b, b ∉ V ++ [z] →
      succOf a (TState.ofWord (ctxR s.val) 58 (X₀ ++ R')).labels = some b →
      ¬ (TState.ofWord (ctxR s.val) 58 (X₀ ++ R')).EssNonIso (ctxR s.val) a b := by
    intro a ha b hb su
    obtain rfl := succW e₂ ord₂ big₂ ha hb su
    exact gi s H' ovA su (isoA b su)
  obtain ⟨hlam, -, -⟩ := thr_ok (by decide : 4 ≤ 11) (by omega : 32*11+14 ≤ n)
  have dec := marked_prefix K.ax hlam H H' hlong hl' e₁ e₂ aw hs iso₁ iso₂
  have win : P.length ∈ (ctxR s.val).canCfgW (5*11+3) (thr n 11) mSeq
      (tieCR s.val (X₀ ++ R')) (X₀ ++ R') := dec.mp turn.2
  rw [fixed] at win
  exact List.not_mem_nil win

theorem gap_run11 (gi : GapIso11 m n) (s : Final5.Stage3 m n 11 1) (odd : n % 2 = 1) (hn : 413 ≤ n)
    {X A L P u S : Wd m}
    (scan : X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-126))
    (can : A ∈ (rankData s.val (tieCR s.val) (s.val.dec 1)).Can)
    (pX : L <+: X) (pA : L <+: A) (turn : Turned s.val (tieCR s.val) X P u S)
    {c c' : ℕ} {v v' : Wd m} (ov : OccAt (ctxR s.val) 58 X c v) (hc : P.length ≤ c)
    (su : succOf c (TState.ofWord (ctxR s.val) 58 X).labels = some c')
    (ov' : OccAt (ctxR s.val) 58 X c' v') (strict : c' + v'.length < L.length) :
    P719a.Lr (seg X (c + v.length) c') := by
  classical
  by_contra hnot
  have hT : s.val.toTower.RelSpecUpTo 1 := s.property.1
  have K := ctxR_std s.val (by decide) (by omega)
  have hτ : (ctxR s.val).τ + 1 ≤ 58 := by rw [ctxR_τ]; norm_num
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-126+81 ≤ n; linarith) scan
  obtain ⟨H', -⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val (s.val.dec 1) hT odd (by decide) hn can
  have ord := TState.ofWord_sorted K.ax H
  have ord' := TState.ofWord_sorted K.ax H'
  obtain ⟨cc', between⟩ := CertM.succOf_lt_le _ ord su
  have hlt : c + v.length < c' := by
    by_contra hge
    push_neg at hge
    exact hnot (by rw [GapMid.seg_empty X hge]; exact P719a.lr_nil)
  have ou : OccAt (ctxR s.val) 58 X P.length u := ⟨P, S, turn.1, rfl⟩
  have hu : P.length + u.length ≤ c + v.length := occ_end_le11 K.ax hτ ou ov hc
  obtain ⟨R, rfl⟩ := pX
  obtain ⟨R', rfl⟩ := pA
  have hcL : c' ≤ L.length := by omega
  have tk : (L ++ R).take c' = L.take c' := List.take_append_of_le_length hcL
  have tkl : (L.take c').length = c' := by rw [List.length_take]; omega
  apply no_transfer11 gi s odd hn scan can turn (X₀ := (L ++ R).take c') (List.take_prefix _ _)
    (by rw [tk]; exact (List.take_prefix _ _).trans (List.prefix_append _ _))
    (by rw [tk, tkl]; omega) ov hc (by rw [tk, tkl]; exact hlt) hnot
  · intro c'' su''
    rw [su] at su''
    obtain rfl := Option.some.inj su''
    exact hnot
  · intro c'' su''
    have ovA' : OccAt (ctxR s.val) 58 (L ++ R') c' v' := occ_common11 ov' strict
    have hK : ∀ t, t ≤ c' → (t ∈ (TState.ofWord (ctxR s.val) 58 (L ++ R)).labels ↔
        t ∈ (TState.ofWord (ctxR s.val) 58 (L ++ R')).labels) := by
      intro t ht
      constructor
      · intro hm
        obtain ⟨w, ow⟩ := OccAt.of_label K.ax H hm
        have := occ_end_le11 K.ax hτ ow ov' ht
        exact (occ_common11 ow (by omega)).mem_labels K.ax H'
      · intro hm
        obtain ⟨w, ow⟩ := OccAt.of_label K.ax H' hm
        have := occ_end_le11 K.ax hτ ow ovA' ht
        exact (occ_common11 ow (by omega)).mem_labels K.ax H
    have suA := L510.succOf_transfer ord ord' hK su le_rfl
    rw [suA] at su''
    obtain rfl := Option.some.inj su''
    rw [← seg_common (R := R) _ hcL]
    exact hnot

theorem terminal_run11 (gi : GapIso11 m n) (s : Final5.Stage3 m n 11 1) (odd : n % 2 = 1) (hn : 413 ≤ n)
    {X A L P u S : Wd m}
    (scan : X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-126))
    (can : A ∈ (rankData s.val (tieCR s.val) (s.val.dec 1)).Can)
    (pX : L <+: X) (pA : L <+: A) (turn : Turned s.val (tieCR s.val) X P u S)
    (inL : P.length + u.length < L.length)
    {z : ℕ} {v : Wd m} (ov : OccAt (ctxR s.val) 58 X z v) (hz : P.length ≤ z)
    (zend : z + v.length < L.length)
    (zlast : ∀ i w, OccAt (ctxR s.val) 58 X i w → z < i → L.length ≤ i + w.length) :
    ∃ r, r ≤ L.length ∧ PeriodSlot (ctxR s.val) (seg X r L.length) ∧
      P719a.Lr (seg X (z + v.length) r) := by
  classical
  by_contra hno
  push_neg at hno
  have hT : s.val.toTower.RelSpecUpTo 1 := s.property.1
  have K := ctxR_std s.val (by decide) (by omega)
  have hτ : (ctxR s.val).τ + 1 ≤ 58 := by rw [ctxR_τ]; norm_num
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-126+81 ≤ n; linarith) scan
  obtain ⟨H', -⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val (s.val.dec 1) hT odd (by decide) hn can
  have ord := TState.ofWord_sorted K.ax H
  have ord' := TState.ofWord_sorted K.ax H'
  obtain ⟨a0, ha0, -, -⟩ := turn.1.2.2
  have slot_of : ∀ {Y : Wd m} {q : ℕ} {w : Wd m}, OccAt (ctxR s.val) 58 Y q w →
      L.length ≤ q + w.length → PeriodSlot (ctxR s.val) (seg Y q L.length) := by
    intro Y q w ow reach
    obtain ⟨b0, hb0, fb, -⟩ := ow.root
    refine ⟨b0, hb0, S47.frac_sub fb ?_⟩
    rw [← seg_occ11 ow]
    exact seg_sub Y le_rfl reach
  obtain ⟨R, rfl⟩ := pX
  obtain ⟨R', rfl⟩ := pA
  have tL : (L ++ R).take L.length = L := List.take_left
  have two : ¬ P719a.Lr (seg (L ++ R) (z + v.length) L.length) :=
    hno _ le_rfl ⟨a0, ha0, by rw [GapMid.seg_empty _ le_rfl]; exact ⟨0, [], [], by simp⟩⟩
  have two' : ¬ P719a.Lr (L.drop (z + v.length)) := by
    intro h; apply two; unfold seg; rw [tL]; exact h
  apply no_transfer11 gi s odd hn scan can turn (X₀ := L) (List.prefix_append _ _)
    (List.prefix_append _ _) inL ov hz zend two'
  · intro q su
    obtain ⟨w, ow⟩ := OccAt.of_label K.ax H (succOf_mem _ su)
    have zq := ofWord_succOf_lt _ ord su
    by_cases hq : q < L.length
    · exact hno q hq.le (slot_of ow (zlast q w ow zq))
    · intro hlr
      exact two (P719a.lr_infix hlr (seg_sub _ le_rfl (by omega)))
  · intro q su
    obtain ⟨w, ow⟩ := OccAt.of_label K.ax H' (succOf_mem _ su)
    have zq := ofWord_succOf_lt _ ord' su
    by_cases hq : q < L.length
    · have reach : L.length ≤ q + w.length := by
        by_contra hlt
        push_neg at hlt
        have := zlast q w (occ_common11 ow hlt) zq
        omega
      rw [← seg_common (R := R) _ hq.le]
      exact hno q hq.le (by rw [seg_common (R' := R') _ le_rfl]; exact slot_of ow reach)
    · intro hlr
      apply two
      rw [seg_common (R' := R') _ le_rfl]
      exact P719a.lr_infix hlr (seg_sub _ le_rfl (by omega))

theorem prefixChain_of11 (odd : n % 2 = 1) (hn : 413 ≤ n) (gi : GapIso11 m n) (sl : StrictLarge11 m n) :
    PrefixChain11 m n := by
  intro s X A L P u S scan can pX pA turn inL
  classical
  have K := ctxR_std s.val (by decide) (by omega)
  have hτ : (ctxR s.val).τ + 1 ≤ 58 := by rw [ctxR_τ]; norm_num
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-126+81 ≤ n; linarith) scan
  have ord := TState.ofWord_sorted K.ax H
  have ou : OccAt (ctxR s.val) 58 X P.length u := ⟨P, S, turn.1, rfl⟩
  let Str : ℕ → Prop := fun t => ∃ w, OccAt (ctxR s.val) 58 X t w ∧ t + w.length < L.length
  have hStr0 : Str P.length := ⟨u, ou, inL⟩
  have hPz : P.length ≤ Nat.findGreatest Str L.length := Nat.le_findGreatest (by omega) hStr0
  obtain ⟨vz, ovz, zend⟩ : Str (Nat.findGreatest Str L.length) :=
    Nat.findGreatest_spec (P := Str) (by omega : P.length ≤ L.length) hStr0
  set z := Nat.findGreatest Str L.length with hzdef
  have zlast : ∀ i w, OccAt (ctxR s.val) 58 X i w → z < i → L.length ≤ i + w.length := by
    intro i w ow zi
    by_contra hlt
    push_neg at hlt
    have := Nat.le_findGreatest (P := Str) (by omega : i ≤ L.length) ⟨w, ow, hlt⟩
    omega
  have zmaxS : ∀ t, Str t → t ≤ z := by
    intro t ⟨w, ow, tw⟩
    exact Nat.le_findGreatest (P := Str) (by omega) ⟨w, ow, tw⟩
  obtain ⟨r, rL, slot, runr⟩ := terminal_run11 gi s odd hn scan can pX pA turn inL ovz hPz zend zlast
  let occL : ℕ → ℕ := fun t =>
    if h : ∃ w, OccAt (ctxR s.val) 58 X t w then (Classical.choose h).length else 0
  have occL_eq : ∀ t w, OccAt (ctxR s.val) 58 X t w → occL t = w.length := by
    intro t w ow
    have h : ∃ w, OccAt (ctxR s.val) 58 X t w := ⟨w, ow⟩
    simp only [occL, dif_pos h]
    rw [OccAt.unique (Classical.choose_spec h) ow]
  let sites : List (ℕ × ℕ) :=
    ((List.range L.length).filter (fun t => decide (P.length < t ∧ Str t))).map
      (fun t => (t, t + occL t))
  have mem_sites : ∀ t w, OccAt (ctxR s.val) 58 X t w → P.length < t → t + w.length < L.length →
      (t, t + w.length) ∈ sites := by
    intro t w ow Pt tw
    simp only [sites, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨t, ⟨by omega, Pt, w, ow, tw⟩, by rw [occL_eq t w ow]⟩
  refine ⟨sites, r, rL, slot, ?_, ?_⟩
  · intro st hst
    simp only [sites, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hst
    obtain ⟨t, ⟨-, Pt, w, ow, tw⟩, rfl⟩ := hst
    simp only
    rw [occL_eq t w ow, seg_occ11 ow]
    obtain ⟨c0, hc0, fc, big⟩ := sl s scan can pX pA turn inL ow Pt tw
    exact ⟨ow, Pt, tw, c0, hc0, fc, by omega⟩
  · intro i j hi hij hj hx
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · rw [GapMid.seg_empty X le_rfl]; exact P719a.lr_nil
    · let Q : ℕ → Prop := fun t => P.length ≤ t ∧ ∃ w, OccAt (ctxR s.val) 58 X t w ∧
          t + w.length ≤ i ∧ t + w.length < L.length
      have Q0 : Q P.length := ⟨le_rfl, u, ou, hi, inL⟩
      have hPc : P.length ≤ Nat.findGreatest Q i := Nat.le_findGreatest (by omega) Q0
      obtain ⟨Pc, wc, owc, ci, cL⟩ : Q (Nat.findGreatest Q i) :=
        Nat.findGreatest_spec (P := Q) (by omega : P.length ≤ i) Q0
      set c := Nat.findGreatest Q i with hcdef
      have cmax : ∀ t, t ≤ i → Q t → t ≤ c := fun t ht hq => Nat.le_findGreatest ht hq
      have cm := owc.mem_labels K.ax H
      have cz : c ≤ z := zmaxS c ⟨wc, owc, cL⟩
      have jr : j ≤ r := by
        have := (hx (j - 1) (by omega) (by omega)).1
        omega
      have last : c = z → P719a.Lr (seg X i j) := by
        intro e
        rw [e] at owc ci
        rw [OccAt.unique owc ovz] at ci
        exact P719a.lr_infix runr (seg_sub X ci jr)
      cases hsu : succOf c (TState.ofWord (ctxR s.val) 58 X).labels with
      | none =>
        apply last
        by_contra ne
        exact succOf_none_lt _ ord cm (ovz.mem_labels K.ax H) (lt_of_le_of_ne cz ne) hsu
      | some c' =>
        obtain ⟨w', ow'⟩ := OccAt.of_label K.ax H (succOf_mem _ hsu)
        obtain ⟨cc', between⟩ := CertM.succOf_lt_le _ ord hsu
        by_cases st : c' + w'.length < L.length
        · have gap := gap_run11 gi s odd hn scan can pX pA turn owc Pc hsu ow' st
          have hw' := occ_pos11 K.ax ow'
          have jc : j ≤ c' := by
            by_contra hjc
            push_neg at hjc
            have site := mem_sites c' w' ow' (by omega) st
            by_cases ic : i ≤ c'
            · exact (hx c' ic hjc).2 _ site ⟨le_rfl, by omega⟩
            · push_neg at ic
              by_cases iw : i < c' + w'.length
              · exact (hx i le_rfl hlt).2 _ site ⟨ic.le, iw⟩
              · push_neg at iw
                have := cmax c' ic.le ⟨by omega, w', ow', iw, st⟩
                omega
          exact P719a.lr_infix gap (seg_sub X ci jc)
        · apply last
          by_contra ne
          have cz' : c < z := lt_of_le_of_ne cz ne
          have c'z : c' ≤ z := between z (ovz.mem_labels K.ax H) cz'
          have := occ_end_le11 K.ax hτ ow' ovz c'z
          exact st (by omega)

end

section
open Sp12R RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C Sp12D Sp12X Sp12Y Sp12Z
variable {m n : ℕ}

theorem rightChain_of_left11 (s : Final5.Stage3 m n 11 1) (hn : 413 ≤ n) {X P u S : Wd m} {h hL : ℕ}
    (hX : X.length = P.length + u.length + S.length) (hhL : h + hL = X.length)
    (lc : LeftChain11 (ctxR s.val) (winv (ctxR s.val).inv X) (winv (ctxR s.val).inv S)
      (winv (ctxR s.val).inv u) hL) :
    RightChain11 (ctxR s.val) X P u h := by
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
    have pos := occ_pos11 ax oc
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

theorem suffixChain_of11 (odd : n % 2 = 1) (hn : 413 ≤ n) (gi : GapIso11 m n) (sl : StrictLarge11 m n) :
    SuffixChain11 m n := by
  intro s X B R P u S scan can sX sB turn hlt
  have pc := prefixChain_of11 odd hn gi sl
  set inv := (ctxR s.val).inv with hinvdef
  have spec : s.val.toTower.RelSpecUpTo 1 := s.property.1
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-126+81 ≤ n; linarith) scan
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
  exact rightChain_of_left11 s hn hX (by omega) lc

end

section
open Sp12V Sp12R RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C Sp12D Sp12X Sp12Y Sp12Z Low
variable {m n : ℕ}

theorem step_succ_occ11 (s : Final5.Stage3 m n 11 1) (odd : n % 2 = 1) (hn : 413 ≤ n)
    {Y : Wd m} (H : (ctxR s.val).WordHyp 58 Y)
    {c c' : ℕ} {P x k y S b P' x' k' y' S' b' : Wd m}
    (ho : (TState.ofWord (ctxR s.val) 58 Y).Occ (ctxR s.val) c P x k y S b)
    (ho' : (TState.ofWord (ctxR s.val) 58 Y).Occ (ctxR s.val) c' P' x' k' y' S' b')
    (gap : ¬ P719a.Lr (S71d.seg Y (P.length + (x ++ k ++ y).length) c')) :
    ∃ (x0 y0 : Fin m × Bool) (g : ℕ) (N : Wd m), 1 ≤ g ∧ y0.1 ≠ x0.1 ∧
      S = List.replicate g x0 ++ y0 :: N ∧
      ∀ P₁ x₁ k₁ y₁ S₁ b₁,
        ((TState.ofWord (ctxR s.val) 58 Y).step (ctxR s.val) c').Occ (ctxR s.val) c P₁ x₁ k₁ y₁ S₁ b₁ →
        P₁ = P ∧ x₁ ++ k₁ ++ y₁ = x ++ k ++ y ∧
          ∃ y0' Z, y0'.1 = y0.1 ∧ S₁ = List.replicate g x0 ++ y0' :: Z := by
  classical
  have K := ctxR_std s.val (by decide) (by omega)
  have hcan1 : ∀ X, s.val.can 1 X = can1 n X := s.property.2.2 rfl
  have hs := TState.ofWord_invG K.ax H
  have hnd := TState.ofWord_nodup K.ax H
  have ord := TState.ofWord_sorted K.ax H
  obtain ⟨pz, long⟩ := TState.ofWord_occ K.ax H ho
  obtain ⟨pz', long'⟩ := TState.ofWord_occ K.ax H ho'
  have nY : NF n Y := (Rank2.mem_Can_ctxR1 s.val hcan1 odd (by omega)).mp H.can
  have hlt : P.length + (x ++ k ++ y).length < c' := by
    by_contra hge
    push_neg at hge
    exact gap (by rw [GapMid.seg_empty Y hge]; exact P719a.lr_nil)
  obtain ⟨eP', eS⟩ := gap_split long.1 long'.1 (by rw [pz']; omega)
  rw [pz'] at eP' eS
  obtain ⟨G, hG⟩ : ∃ G, G = S71d.seg Y (P.length + (x ++ k ++ y).length) c' := ⟨_, rfl⟩
  rw [← hG] at eP' eS gap
  have nG : FreeGroup.IsReduced G := FreeGroup.IsReduced.infix nY.1
    ⟨P ++ (x ++ k ++ y), x' ++ k' ++ y' ++ S', by rw [long'.1, eP']; simp [List.append_assoc]⟩
  obtain ⟨g, x0, y0, N, hg, hxy, hGN⟩ := syll_split nG gap
  have hSform : S = List.replicate g x0 ++ y0 :: (N ++ (x' ++ k' ++ y') ++ S') := by
    rw [eS, hGN]; simp
  refine ⟨x0, y0, g, N ++ (x' ++ k' ++ y') ++ S', hg, hxy, hSform, ?_⟩
  obtain ⟨hM', hb', hfb', -⟩ := occAux_data _ _ _ ho'
  have hμ := Blk.mu_run K.ax K.S1 K.Sle K.τS hs hnd (TState.ofWord_bounded K.ax H) ho'
    (σ := []) List.nodup_nil (by simp) ho'
  rw [ctxR_S, ctxR_τ, ctxR_n] at hμ
  have hbl' := (K.ax.root_primitive b' hb').length_pos
  obtain ⟨a', ha', hal', v', hv'⟩ := K.ax.exists_compl hb' hfb' (by rw [ctxR_n]; nlinarith)
  have hvlen := hv'.length
  rw [ctxR_n] at hvlen
  have hw := TState.step_word_of_occ K.ax K.S1 K.Sle K.τS _ hs ho' ha' hv'
  obtain ⟨L₀, V, S₀, c₀, c₁, d₁, d, e, f, h, g₂, hL, -, -, hf, -, hf11, -, -, -, hcan, -⟩ :=
    signed_turn11 s odd hn ha' (by rw [← long'.1]; exact nY) hM' hv' (by rw [hal']; nlinarith)
      (by rw [hal'] at hvlen; nlinarith)
  have hnew : ∃ y0' Z, y0'.1 = y0.1 ∧
      ((TState.ofWord (ctxR s.val) 58 Y).step (ctxR s.val) c').word =
        P ++ (x ++ k ++ y) ++ (List.replicate g x0 ++ y0' :: Z) := by
    rw [hw, hcan]
    have hP'1 : P' = (P ++ (x ++ k ++ y) ++ List.replicate g x0) ++ y0 :: N := by
      rw [eP', hGN]; simp [List.append_assoc]
    have heinf : List.replicate e c₀ <:+: Y :=
      ⟨L₀, x' ++ k' ++ y' ++ S', by rw [long'.1, hL]; simp [List.append_assoc]⟩
    have he2 := nY.2 c₀ e heinf
    rw [hP'1] at hL
    have alt : (L₀ = P ++ (x ++ k ++ y) ++ List.replicate g x0 ∧ List.replicate e c₀ = y0 :: N) ∨
        ∃ c'', L₀ = P ++ (x ++ k ++ y) ++ List.replicate g x0 ++ y0 :: c'' := by
      rcases List.append_eq_append_iff.mp hL.symm with ⟨a₁, hQ, hR⟩ | ⟨c₂, hQ, hR⟩
      · rcases List.eq_nil_or_concat a₁ with rfl | ⟨a₂, l, rfl⟩
        · left
          simp only [List.append_nil, List.nil_append] at hQ hR
          exact ⟨hQ.symm, hR⟩
        · exfalso
          have hlx : l = x0 := by
            obtain ⟨g₀, rfl⟩ : ∃ g₀, g = g₀ + 1 := ⟨g - 1, by omega⟩
            have e1 := congrArg List.getLast? hQ
            rw [List.replicate_succ', ← List.append_assoc, List.getLast?_append, List.getLast?_append]
              at e1
            simpa using e1.symm
          have hl : l ∈ List.replicate e c₀ := by rw [hR]; simp
          have hy : y0 ∈ List.replicate e c₀ := by rw [hR]; simp
          rw [List.eq_of_mem_replicate hl] at hlx
          rw [List.eq_of_mem_replicate hy] at hxy
          exact hxy (by rw [hlx])
      · rcases c₂ with _ | ⟨c₃, c''⟩
        · left
          simp only [List.append_nil, List.nil_append] at hQ hR
          exact ⟨hQ, hR.symm⟩
        · right
          simp only [List.cons_append, List.cons.injEq] at hR
          refine ⟨c'', ?_⟩
          rw [hQ, ← hR.1]
    rcases alt with ⟨e1, e2⟩ | ⟨c'', e1⟩
    · have he : 1 ≤ e := by
        have := congrArg List.length e2
        simp only [List.length_replicate, List.length_cons] at this
        omega
      have hc0 : c₀ = y0 := (List.eq_of_mem_replicate (show y0 ∈ List.replicate e c₀ by
        rw [e2]; simp)).symm
      obtain ⟨y0', Z, hy0', hsj⟩ := signedJoin_head (n := n) (c := c₀) (d := c₁) (f := f) he
        (by omega)
      refine ⟨y0', Z ++ V ++ signedJoin n d₁ h d g₂ ++ S₀, by rw [hy0', hc0], ?_⟩
      rw [e1, hsj]
      simp [List.append_assoc]
    · refine ⟨y0, c'' ++ signedJoin n c₀ e c₁ f ++ V ++ signedJoin n d₁ h d g₂ ++ S₀, rfl, ?_⟩
      rw [e1]
      simp [List.append_assoc]
  have hc := occAux_mem _ _ _ ho
  have hc' := occAux_mem _ _ _ ho'
  have hbef : Before c c' (TState.ofWord (ctxR s.val) 58 Y).labels :=
    (L510.before_iff_lt _ ord hc hc').mpr (by simp only [List.length_append] at hlt; omega)
  obtain ⟨y₂, S₂, b₂, ho₂, -⟩ := TC.occ_step_keep_left K hs hnd hbef ho
  obtain ⟨y0', Z, hy0', hword⟩ := hnew
  have hw₂ := TState.occ_word ho₂
  obtain ⟨hM₂, hb₂, hfb₂, hkb₂⟩ := occAux_data _ _ _ ho₂
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ ho
  obtain ⟨g₀, rfl⟩ : ∃ g₀, g = g₀ + 1 := ⟨g - 1, by omega⟩
  have hM₁ : (ctxR s.val).MaxOcc P (x ++ k ++ y)
      ([x0] ++ (List.replicate g₀ x0 ++ y0 :: (N ++ (x' ++ k' ++ y') ++ S'))) := by
    rw [hSform] at hM
    simpa [List.replicate_succ] using hM
  have hM₀ := hM₁.change_right (Q := List.replicate g₀ x0 ++ y0' :: Z) (by simp)
  have hss := TC.same_start K.ax
    (show P ++ (x ++ k ++ y) ++ ([x0] ++ (List.replicate g₀ x0 ++ y0' :: Z)) =
      P ++ (x ++ k ++ y₂) ++ S₂ by
        rw [← hw₂, hword]; simp [List.replicate_succ])
    hM₀ hM₂ hb (fracPower_core hfb) hkb hb₂ (fracPower_core hfb₂) hkb₂
  intro P₁ x₁ k₁ y₁ S₁ b₁ h₁
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := TState.occ_unique K.ax h₁ ho₂
  rw [e1, e2, e3, e4, e5]
  refine ⟨rfl, hss.1.symm, y0', Z, hy0', ?_⟩
  rw [← hss.2]
  simp [List.replicate_succ]

theorem side_succ_inert11 (s : Final5.Stage3 m n 11 1) (odd : n % 2 = 1) (hn : 413 ≤ n)
    {Y : Wd m} (H : (ctxR s.val).WordHyp 58 Y)
    {c c' : ℕ} {P x k y S b P' x' k' y' S' b' : Wd m}
    (ho : (TState.ofWord (ctxR s.val) 58 Y).Occ (ctxR s.val) c P x k y S b)
    (ho' : (TState.ofWord (ctxR s.val) 58 Y).Occ (ctxR s.val) c' P' x' k' y' S' b')
    (gap : ¬ P719a.Lr (S71d.seg Y (P.length + (x ++ k ++ y).length) c'))
    {ρ : List ℕ} (nd : ρ.Nodup) (hρ : ∀ a ∈ ρ, a = c ∨ a = c')
    {z z' : Wd m} {B B' : ℕ}
    (h₁ : (TState.ofWord (ctxR s.val) 58 Y).Side (ctxR s.val) ρ c z B)
    (h₂ : (TState.ofWord (ctxR s.val) 58 Y).Side (ctxR s.val) (toggle c' ρ) c z' B') :
    z = z' := by
  classical
  have K := ctxR_std s.val (by decide) (by omega)
  have hT := s.property.1
  have hcan1 : ∀ X, s.val.can 1 X = can1 n X := s.property.2.2 rfl
  have hs := TState.ofWord_invG K.ax H
  have hnd := TState.ofWord_nodup K.ax H
  obtain ⟨pz, -⟩ := TState.ofWord_occ K.ax H ho
  have hlt : P.length + (x ++ k ++ y).length < c' := by
    by_contra hge
    push_neg at hge
    exact gap (by rw [GapMid.seg_empty Y hge]; exact P719a.lr_nil)
  have hcc : c ≠ c' := by
    intro e
    simp only [List.length_append] at hlt
    omega
  obtain ⟨x0, y0, g, N, hg, hxy, hSf, hstep⟩ := step_succ_occ11 s odd hn H ho ho' gap
  have form : ∀ γ : List ℕ, γ.Nodup → (∀ a ∈ γ, a = c') → ∀ P₁ x₁ k₁ y₁ S₁ b₁,
      ((TState.ofWord (ctxR s.val) 58 Y).run (ctxR s.val) γ).Occ (ctxR s.val) c P₁ x₁ k₁ y₁ S₁ b₁ →
      P₁ = P ∧ x₁ ++ k₁ ++ y₁ = x ++ k ++ y ∧
        ∃ y0' Z, y0'.1 = y0.1 ∧ S₁ = List.replicate g x0 ++ y0' :: Z := by
    intro γ hγ hγc P₁ x₁ k₁ y₁ S₁ b₁ h
    rcases eq_nil_or_single hγ hγc with rfl | rfl
    · obtain ⟨e1, e2, e3, e4, e5, -⟩ := TState.occ_unique K.ax (s := TState.ofWord (ctxR s.val) 58 Y) h ho
      rw [e1, e2, e3, e4, e5]
      exact ⟨rfl, rfl, y0, N, rfl, hSf⟩
    · exact hstep P₁ x₁ k₁ y₁ S₁ b₁ h
  obtain ⟨-, hb, hfb, hkb⟩ := occAux_data _ _ _ ho
  have h1 : ((ctxR s.val).τ + 1) * b.length ≤ (x ++ k ++ y).length := by
    simp only [List.length_append]; omega
  have hμ := Blk.mu_run K.ax K.S1 K.Sle K.τS hs hnd (TState.ofWord_bounded K.ax H) ho
    (σ := []) List.nodup_nil (by simp) ho
  have hγ₁ : ∀ σ : List ℕ, σ.Nodup → (∀ a ∈ σ, a = c ∨ a = c') →
      (σ.erase c).Nodup ∧ ∀ a ∈ σ.erase c, a = c' := by
    intro σ hσ hσc
    refine ⟨hσ.erase c, fun a ha => ?_⟩
    obtain ⟨hac, ha'⟩ := (List.Nodup.mem_erase_iff hσ).mp ha
    exact (hσc a ha').resolve_left hac
  have hρ₂ : ∀ a ∈ toggle c' ρ, a = c ∨ a = c' := fun a ha =>
    (mem_of_mem_toggle ha).elim Or.inr (hρ a)
  have nd₂ : (toggle c' ρ).Nodup := toggle_nodup nd
  by_cases hcρ : c ∈ ρ
  · have hcρ₂ : c ∈ toggle c' ρ := (mem_toggle_of_ne hcc).mpr hcρ
    rw [TState.side_of_mem hcρ] at h₁
    rw [TState.side_of_mem hcρ₂] at h₂
    obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, Q₁, T₁, o₁, H₁, -⟩ := h₁
    obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, Q₂, T₂, o₂, H₂, -⟩ := h₂
    obtain ⟨n₁, e₁⟩ := hγ₁ ρ nd hρ
    obtain ⟨n₂, e₂⟩ := hγ₁ _ nd₂ hρ₂
    obtain ⟨eP₁, eu₁, y01, Z₁, hy01, eS₁⟩ := form _ n₁ e₁ _ _ _ _ _ _ o₁
    obtain ⟨eP₂, eu₂, y02, Z₂, hy02, eS₂⟩ := form _ n₂ e₂ _ _ _ _ _ _ o₂
    have hA₁ := (TState.invG_run K.ax K.S1 K.Sle K.τS (ρ.erase c) _ hs).1
    rw [TState.occ_word o₁, eP₁, eu₁, eS₁] at hA₁
    have hA₂ := (TState.invG_run K.ax K.S1 K.Sle K.τS ((toggle c' ρ).erase c) _ hs).1
    rw [TState.occ_word o₂, eP₂, eu₂, eS₂] at hA₂
    obtain ⟨hM₁, -⟩ := occAux_data _ _ _ o₁
    rw [eP₁, eu₁, eS₁] at hM₁ H₁
    rw [eP₂, eu₂, eS₂] at H₂
    exact (hat_local_right_syll211 s.val hT hcan1 odd hn hg (by rw [hy01]; exact hxy)
      (by rw [hy02]; exact hxy) hA₁ hA₂ hM₁ hb hfb h1 hμ H₁ H₂).symm
  · have hcρ₂ : c ∉ toggle c' ρ := fun hm => hcρ ((mem_toggle_of_ne hcc).mp hm)
    rw [TState.side_of_not_mem hcρ] at h₁
    rw [TState.side_of_not_mem hcρ₂] at h₂
    obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, o₁, rfl, -⟩ := h₁
    obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, o₂, rfl, -⟩ := h₂
    have e₁ : ∀ a ∈ ρ, a = c' := fun a ha =>
      (hρ a ha).resolve_left (fun e => hcρ (e ▸ ha))
    have e₂ : ∀ a ∈ toggle c' ρ, a = c' := fun a ha =>
      (hρ₂ a ha).resolve_left (fun e => hcρ₂ (e ▸ ha))
    rw [(form _ nd e₁ _ _ _ _ _ _ o₁).2.1, (form _ nd₂ e₂ _ _ _ _ _ _ o₂).2.1]

theorem side_pred_inert11 (s : Final5.Stage3 m n 11 1) (odd : n % 2 = 1) (hn : 413 ≤ n)
    {Y : Wd m} (H : (ctxR s.val).WordHyp 58 Y)
    {c c' : ℕ} {P x k y S b P' x' k' y' S' b' : Wd m}
    (ho : (TState.ofWord (ctxR s.val) 58 Y).Occ (ctxR s.val) c P x k y S b)
    (ho' : (TState.ofWord (ctxR s.val) 58 Y).Occ (ctxR s.val) c' P' x' k' y' S' b')
    (gap : ¬ P719a.Lr (S71d.seg Y (P.length + (x ++ k ++ y).length) c'))
    {ρ : List ℕ} (nd : ρ.Nodup) (hρ : ∀ a ∈ ρ, a = c ∨ a = c')
    {z z' : Wd m} {B B' : ℕ}
    (h₁ : (TState.ofWord (ctxR s.val) 58 Y).Side (ctxR s.val) ρ c' z B)
    (h₂ : (TState.ofWord (ctxR s.val) 58 Y).Side (ctxR s.val) (toggle c ρ) c' z' B') :
    z = z' := by
  classical
  have K := ctxR_std s.val (by decide) (by omega)
  have hcan := ctxR_can_winv s.val
  have htri := ctxR_tri_winv s.val
  have H' := L510.wordHyp_winv K.ax hcan H
  have hww := winv_winv K.ax.inv_inv
  have hs := TState.ofWord_invG K.ax H
  have hnd := TState.ofWord_nodup K.ax H
  have ht := TState.ofWord_invG K.ax H'
  have hndt := TState.ofWord_nodup K.ax H'
  have hM := ofWord_msim K.ax H H'
  have hleft : ∀ a ∈ (TState.ofWord (ctxR s.val) 58 Y).labels,
      mirLab (ctxR s.val) 58 (winv (ctxR s.val).inv Y) (mirLab (ctxR s.val) 58 Y a) = a := by
    intro a ha
    obtain ⟨P₀, u₀, S₀, h₀, hP₀⟩ := ofWord_label_occ K.ax H ha
    rw [← hP₀]
    exact mirLab_mirLab K.ax h₀
  have hinj : ∀ a ∈ (TState.ofWord (ctxR s.val) 58 Y).labels,
      ∀ b ∈ (TState.ofWord (ctxR s.val) 58 Y).labels,
      mirLab (ctxR s.val) 58 Y a = mirLab (ctxR s.val) 58 Y b → a = b := by
    intro a ha b hb e
    rw [← hleft a ha, ← hleft b hb, e]
  obtain ⟨pz, long⟩ := TState.ofWord_occ K.ax H ho
  obtain ⟨pz', long'⟩ := TState.ofWord_occ K.ax H ho'
  have hc := occAux_mem _ _ _ ho
  have hc' := occAux_mem _ _ _ ho'
  have hρL : ∀ a ∈ ρ, a ∈ (TState.ofWord (ctxR s.val) 58 Y).labels := by
    intro a ha
    rcases hρ a ha with rfl | rfl <;> assumption
  have hρL₂ : ∀ a ∈ toggle c ρ, a ∈ (TState.ofWord (ctxR s.val) 58 Y).labels := by
    intro a ha
    rcases mem_of_mem_toggle ha with rfl | ha
    · exact hc
    · exact hρL a ha
  have t₁ := (msim_side K hcan htri hs hnd ht hndt hinj hM hρL hc'
    (winv (ctxR s.val).inv z) B).mpr ⟨z, h₁, rfl⟩
  have t₂ := (msim_side K hcan htri hs hnd ht hndt hinj hM hρL₂ hc'
    (winv (ctxR s.val).inv z') B').mpr ⟨z', h₂, rfl⟩
  rw [toggle_map' hinj hc hρL] at t₂
  obtain ⟨-, xa, ka, ya, ca, oa, ea⟩ := ofWord_mirOcc K.ax H H' ho'
  obtain ⟨-, xb, kb, yb, cb, ob, -⟩ := ofWord_mirOcc K.ax H H' ho
  have lY := congrArg List.length long.1
  have lY' := congrArg List.length long'.1
  simp only [List.length_append] at lY lY'
  have hlt : P.length + (x ++ k ++ y).length < c' := by
    by_contra hge
    push_neg at hge
    exact gap (by rw [GapMid.seg_empty Y hge]; exact P719a.lr_nil)
  simp only [List.length_append] at hlt
  have gap' : ¬ P719a.Lr (S71d.seg (winv (ctxR s.val).inv Y)
      ((winv (ctxR s.val).inv S').length + (xa ++ ka ++ ya).length)
      (mirLab (ctxR s.val) 58 Y c)) := by
    rw [ea, ← pz, mirLab_eq long, winv_length, winv_length,
      LayLarge.seg_winv _ Y (by simp only [List.length_append]; omega) (by omega)]
    intro hl
    apply gap
    have hl' := lr_of_winv K.ax.inv_inv hl
    have e1 : Y.length - S.length = P.length + (x ++ k ++ y).length := by
      simp only [List.length_append]; omega
    have e2 : Y.length - (S'.length + (x' ++ k' ++ y').length) = c' := by
      simp only [List.length_append]; omega
    rw [e1, e2] at hl'
    exact hl'
  have nd' : (ρ.map (mirLab (ctxR s.val) 58 Y)).Nodup :=
    List.Nodup.map_on (fun a ha b hb e => hinj a (hρL a ha) b (hρL b hb) e) nd
  have hρ' : ∀ a ∈ ρ.map (mirLab (ctxR s.val) 58 Y),
      a = mirLab (ctxR s.val) 58 Y c' ∨ a = mirLab (ctxR s.val) 58 Y c := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    rcases hρ b hb with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have e := side_succ_inert11 s odd hn H' oa ob gap' nd' hρ' t₁ t₂
  have e' := congrArg (winv (ctxR s.val).inv) e
  rwa [hww, hww] at e'

theorem gapIso11 (odd : n % 2 = 1) (hn : 413 ≤ n) : GapIso11 m n := by
  intro s Y H c c' v ov su gap hE
  classical
  have K := ctxR_std s.val (by decide) (by omega)
  obtain ⟨P, x, k, y, S, b, ho⟩ :=
    TState.occ_exists (TState.ofWord_invG K.ax H) (ov.mem_labels K.ax H)
  obtain ⟨P', x', k', y', S', b', ho'⟩ :=
    TState.occ_exists (TState.ofWord_invG K.ax H) (succOf_mem _ su)
  obtain ⟨pz, long⟩ := TState.ofWord_occ K.ax H ho
  have hv : v = x ++ k ++ y := OccAt.unique ov ⟨P, S, long, pz⟩
  have gap' : ¬ P719a.Lr (S71d.seg Y (P.length + (x ++ k ++ y).length) c') := by
    rw [pz, ← hv]; exact gap
  obtain ⟨ρ, nd, hρ, hA | hB⟩ := hE
  · obtain ⟨z, z', B, B', h₁, h₂, ne⟩ := hA
    exact ne (side_pred_inert11 s odd hn H ho ho' gap' nd hρ h₁ h₂)
  · obtain ⟨z, z', B, B', h₁, h₂, ne⟩ := hB
    exact ne (side_succ_inert11 s odd hn H ho ho' gap' nd hρ h₁ h₂)

end

theorem rankTwoCover_of_strictLarge {m n : ℕ} (odd : n%2=1) (floor : 413≤n)
    (large : StrictLarge11 m n) : AssemblyGeometry.RankTwoCover m n :=
  rankTwoCover_of_chains odd floor
    (prefixChain_of11 odd floor (gapIso11 odd floor) large)
    (suffixChain_of11 odd floor (gapIso11 odd floor) large)

end BurnsideOdd.LayoutChains
