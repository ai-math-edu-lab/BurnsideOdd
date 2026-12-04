import BurnsideOdd.Sp12RSides
import BurnsideOdd.Sp12ZLemma3

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12R

open RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C Sp12D Sp12X Sp12Y Sp12Z

variable {m n : ℕ}

def GapIso (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 12 1) {Y : Wd m}, (ctxR s.val).WordHyp 63 Y →
    ∀ {c c' : ℕ} {v : Wd m}, OccAt (ctxR s.val) 63 Y c v →
      succOf c (TState.ofWord (ctxR s.val) 63 Y).labels = some c' →
      ¬ P719a.Lr (seg Y (c + v.length) c') →
      ¬ (TState.ofWord (ctxR s.val) 63 Y).EssNonIso (ctxR s.val) c c'

def StrictLarge (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 12 1) {X A L P u S : Wd m},
    X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-137) → A ∈ (rankData s.val (tieCR s.val) (s.val.dec 1)).Can →
    L <+: X → L <+: A → Turned s.val (tieCR s.val) X P u S → P.length+u.length < L.length →
    ∀ {i : ℕ} {v : Wd m}, OccAt (ctxR s.val) 63 X i v → P.length < i → i + v.length < L.length →
      ∃ c ∈ (ctxR s.val).Root, FracPower c v ∧ 77 * c.length ≤ v.length

theorem succOf_none_lt {c y : ℕ} : ∀ l : List ℕ, l.Pairwise (· < ·) → c ∈ l → y ∈ l → c < y →
    succOf c l = none → False := by
  intro l
  induction l with
  | nil => intro _ hc; simp at hc
  | cons a l ih =>
    intro ord hc hy hcy hs
    rw [List.pairwise_cons] at ord
    by_cases e : a = c
    · subst e
      simp only [succOf, if_true] at hs
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · cases l with
        | nil => simp at hy
        | cons b l => simp at hs
    · simp only [succOf, e, if_false] at hs
      have hc' : c ∈ l := by
        rcases List.mem_cons.mp hc with h | h
        · exact absurd h.symm e
        · exact h
      rcases List.mem_cons.mp hy with rfl | hy
      · have := ord.1 c hc'; omega
      · exact ih ord.2 hc' hy hcy hs

theorem occ_pos {C : RankCtx (Fin m × Bool)} (hC : C.Axioms) {Y : Wd m} {t : ℕ} {w : Wd m}
    (ow : OccAt C 63 Y t w) : 0 < w.length := by
  obtain ⟨a, ha, -, hl⟩ := ow.root
  have := (hC.root_primitive a ha).length_pos
  omega

theorem occ_end_le {C : RankCtx (Fin m × Bool)} (hC : C.Axioms) (hτ : C.τ + 1 ≤ 63) {Y : Wd m}
    {t t' : ℕ} {w w' : Wd m} (ow : OccAt C 63 Y t w) (ow' : OccAt C 63 Y t' w') (le : t ≤ t') :
    t + w.length ≤ t' + w'.length := by
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · rw [OccAt.unique ow ow']
  · exact (ow.lt_end hC hτ ow' lt).le

theorem occ_common {C : RankCtx (Fin m × Bool)} {L R R' : Wd m} {t : ℕ} {w : Wd m}
    (ow : OccAt C 63 (L ++ R) t w) (lt : t + w.length < L.length) : OccAt C 63 (L ++ R') t w := by
  obtain ⟨P', S', hl, hP'⟩ := ow
  obtain ⟨S'', hl'⟩ := L519.longOcc_common_prefix (R' := R') hl (by rw [hP']; exact lt)
  exact ⟨P', S'', hl', hP'⟩

theorem seg_common {L R R' : Wd m} (i : ℕ) {j : ℕ} (hj : j ≤ L.length) :
    seg (L ++ R) i j = seg (L ++ R') i j := by
  unfold seg
  rw [List.take_append_of_le_length hj, List.take_append_of_le_length hj]

theorem seg_occ {C : RankCtx (Fin m × Bool)} {Y : Wd m} {t : ℕ} {w : Wd m}
    (ow : OccAt C 63 Y t w) : seg Y t (t + w.length) = w := by
  obtain ⟨P', S', hl, hP'⟩ := ow
  exact S71d.seg_eq hl.1 hP'.symm (by rw [hP'])

theorem no_transfer (gi : GapIso m n) (s : Final5.Stage3 m n 12 1) (odd : n % 2 = 1) (hn : 449 ≤ n)
    {X A P u S : Wd m}
    (scan : X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-137))
    (can : A ∈ (rankData s.val (tieCR s.val) (s.val.dec 1)).Can)
    (turn : Turned s.val (tieCR s.val) X P u S)
    {X₀ : Wd m} (pX : X₀ <+: X) (pA : X₀ <+: A) (inX₀ : P.length + u.length < X₀.length)
    {z : ℕ} {v : Wd m} (ov : OccAt (ctxR s.val) 63 X z v) (hz : P.length ≤ z)
    (zend : z + v.length < X₀.length)
    (two : ¬ P719a.Lr (X₀.drop (z + v.length)))
    (isoX : ∀ c', succOf z (TState.ofWord (ctxR s.val) 63 X).labels = some c' →
      ¬ P719a.Lr (seg X (z + v.length) c'))
    (isoA : ∀ c', succOf z (TState.ofWord (ctxR s.val) 63 A).labels = some c' →
      ¬ P719a.Lr (seg A (z + v.length) c')) : False := by
  classical
  letI := fbOrd m
  have hT : s.val.toTower.RelSpecUpTo 1 := s.property.1
  have hcan1 : ∀ X, s.val.can 1 X = Low.can1 n X := s.property.2.2 rfl
  have K := ctxR_std s.val (by decide) (by omega)
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-137+88 ≤ n; linarith) scan
  obtain ⟨H', fixed⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val (s.val.dec 1) hT odd (by decide) hn can
  obtain ⟨R, rfl⟩ := pX
  obtain ⟨R', rfl⟩ := pA
  have hlong : (ctxR s.val).LongOcc 63 (X₀ ++ R) P u S := turn.1
  obtain ⟨S', hl'⟩ := L519.longOcc_common_prefix (R' := R') hlong inX₀
  have ez : L510.EndIn (ctxR s.val) 63 (X₀ ++ R) X₀ z := by
    obtain ⟨Pz, Sz, hlz, hPz⟩ := ov
    refine ⟨v, Sz, ?_, zend⟩
    have : (X₀ ++ R).take z = Pz := by rw [hlz.1, ← hPz, List.append_assoc, List.take_left]
    rw [this]; exact hlz
  obtain ⟨V, B₁, B₂, l₁, l₂, inV⟩ := L510.longStarts_split (R' := R') ez
  have e₁ : (TState.ofWord (ctxR s.val) 63 (X₀ ++ R)).labels = (V ++ [z]) ++ B₁ := by
    rw [TState.ofWord_labels K.ax H, l₁]; simp
  have e₂ : (TState.ofWord (ctxR s.val) 63 (X₀ ++ R')).labels = (V ++ [z]) ++ B₂ := by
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
  have en : ∀ i ∈ V ++ [z], L510.EndIn (ctxR s.val) 63 (X₀ ++ R) X₀ i := by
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
    have hm : P.length ∈ (TState.ofWord (ctxR s.val) 63 (X₀ ++ R)).labels :=
      (TState.ofWord_occ_of_long K.ax H hlong).1
    rw [e₁] at hm
    rcases List.mem_append.mp hm with h | h
    · exact h
    · exact absurd (big₁ _ h) (by omega)
  have hs := prefix_sides s.val hT hcan1 odd hn H H' e₁ e₂ en zW zmax ov two
  have succW {B : List ℕ} {Y : Wd m} (e : (TState.ofWord (ctxR s.val) 63 Y).labels = (V ++ [z]) ++ B)
      (ord : (TState.ofWord (ctxR s.val) 63 Y).labels.Pairwise (· < ·)) (big : ∀ b ∈ B, z < b)
      {a b : ℕ} (ha : a ∈ V ++ [z]) (hb : b ∉ V ++ [z])
      (su : succOf a (TState.ofWord (ctxR s.val) 63 Y).labels = some b) : a = z := by
    by_contra ne
    have az : a < z := lt_of_le_of_ne (zmax a ha) ne
    obtain ⟨-, between⟩ := CertM.succOf_lt_le _ ord su
    have bz := between z (by rw [e]; exact List.mem_append_left _ zW) az
    have bm := succOf_mem _ su
    rw [e] at bm
    rcases List.mem_append.mp bm with h | h
    · exact hb h
    · have := big b h; omega
  have ovA : OccAt (ctxR s.val) 63 (X₀ ++ R') z v := occ_common ov zend
  have iso₁ : ∀ a ∈ V ++ [z], ∀ b, b ∉ V ++ [z] →
      succOf a (TState.ofWord (ctxR s.val) 63 (X₀ ++ R)).labels = some b →
      ¬ (TState.ofWord (ctxR s.val) 63 (X₀ ++ R)).EssNonIso (ctxR s.val) a b := by
    intro a ha b hb su
    obtain rfl := succW e₁ ord₁ big₁ ha hb su
    exact gi s H ov su (isoX b su)
  have iso₂ : ∀ a ∈ V ++ [z], ∀ b, b ∉ V ++ [z] →
      succOf a (TState.ofWord (ctxR s.val) 63 (X₀ ++ R')).labels = some b →
      ¬ (TState.ofWord (ctxR s.val) 63 (X₀ ++ R')).EssNonIso (ctxR s.val) a b := by
    intro a ha b hb su
    obtain rfl := succW e₂ ord₂ big₂ ha hb su
    exact gi s H' ovA su (isoA b su)
  obtain ⟨hlam, -, -⟩ := thr_ok (by decide : 4 ≤ 12) (by omega : 32*12+14 ≤ n)
  have dec := marked_prefix K.ax hlam H H' hlong hl' e₁ e₂ aw hs iso₁ iso₂
  have win : P.length ∈ (ctxR s.val).canCfgW (5*12+3) (thr n 12) mSeq
      (tieCR s.val (X₀ ++ R')) (X₀ ++ R') := dec.mp turn.2
  rw [fixed] at win
  exact List.not_mem_nil win

theorem gap_run (gi : GapIso m n) (s : Final5.Stage3 m n 12 1) (odd : n % 2 = 1) (hn : 449 ≤ n)
    {X A L P u S : Wd m}
    (scan : X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-137))
    (can : A ∈ (rankData s.val (tieCR s.val) (s.val.dec 1)).Can)
    (pX : L <+: X) (pA : L <+: A) (turn : Turned s.val (tieCR s.val) X P u S)
    {c c' : ℕ} {v v' : Wd m} (ov : OccAt (ctxR s.val) 63 X c v) (hc : P.length ≤ c)
    (su : succOf c (TState.ofWord (ctxR s.val) 63 X).labels = some c')
    (ov' : OccAt (ctxR s.val) 63 X c' v') (strict : c' + v'.length < L.length) :
    P719a.Lr (seg X (c + v.length) c') := by
  classical
  by_contra hnot
  have hT : s.val.toTower.RelSpecUpTo 1 := s.property.1
  have K := ctxR_std s.val (by decide) (by omega)
  have hτ : (ctxR s.val).τ + 1 ≤ 63 := by rw [ctxR_τ]; norm_num
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-137+88 ≤ n; linarith) scan
  obtain ⟨H', -⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val (s.val.dec 1) hT odd (by decide) hn can
  have ord := TState.ofWord_sorted K.ax H
  have ord' := TState.ofWord_sorted K.ax H'
  obtain ⟨cc', between⟩ := CertM.succOf_lt_le _ ord su
  have hlt : c + v.length < c' := by
    by_contra hge
    push_neg at hge
    exact hnot (by rw [GapMid.seg_empty X hge]; exact P719a.lr_nil)
  have ou : OccAt (ctxR s.val) 63 X P.length u := ⟨P, S, turn.1, rfl⟩
  have hu : P.length + u.length ≤ c + v.length := occ_end_le K.ax hτ ou ov hc
  obtain ⟨R, rfl⟩ := pX
  obtain ⟨R', rfl⟩ := pA
  have hcL : c' ≤ L.length := by omega
  have tk : (L ++ R).take c' = L.take c' := List.take_append_of_le_length hcL
  have tkl : (L.take c').length = c' := by rw [List.length_take]; omega
  apply no_transfer gi s odd hn scan can turn (X₀ := (L ++ R).take c') (List.take_prefix _ _)
    (by rw [tk]; exact (List.take_prefix _ _).trans (List.prefix_append _ _))
    (by rw [tk, tkl]; omega) ov hc (by rw [tk, tkl]; exact hlt) hnot
  · intro c'' su''
    rw [su] at su''
    obtain rfl := Option.some.inj su''
    exact hnot
  · intro c'' su''
    have ovA' : OccAt (ctxR s.val) 63 (L ++ R') c' v' := occ_common ov' strict
    have hK : ∀ t, t ≤ c' → (t ∈ (TState.ofWord (ctxR s.val) 63 (L ++ R)).labels ↔
        t ∈ (TState.ofWord (ctxR s.val) 63 (L ++ R')).labels) := by
      intro t ht
      constructor
      · intro hm
        obtain ⟨w, ow⟩ := OccAt.of_label K.ax H hm
        have := occ_end_le K.ax hτ ow ov' ht
        exact (occ_common ow (by omega)).mem_labels K.ax H'
      · intro hm
        obtain ⟨w, ow⟩ := OccAt.of_label K.ax H' hm
        have := occ_end_le K.ax hτ ow ovA' ht
        exact (occ_common ow (by omega)).mem_labels K.ax H
    have suA := L510.succOf_transfer ord ord' hK su le_rfl
    rw [suA] at su''
    obtain rfl := Option.some.inj su''
    rw [← seg_common (R := R) _ hcL]
    exact hnot

theorem terminal_run (gi : GapIso m n) (s : Final5.Stage3 m n 12 1) (odd : n % 2 = 1) (hn : 449 ≤ n)
    {X A L P u S : Wd m}
    (scan : X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-137))
    (can : A ∈ (rankData s.val (tieCR s.val) (s.val.dec 1)).Can)
    (pX : L <+: X) (pA : L <+: A) (turn : Turned s.val (tieCR s.val) X P u S)
    (inL : P.length + u.length < L.length)
    {z : ℕ} {v : Wd m} (ov : OccAt (ctxR s.val) 63 X z v) (hz : P.length ≤ z)
    (zend : z + v.length < L.length)
    (zlast : ∀ i w, OccAt (ctxR s.val) 63 X i w → z < i → L.length ≤ i + w.length) :
    ∃ r, r ≤ L.length ∧ PeriodSlot (ctxR s.val) (seg X r L.length) ∧
      P719a.Lr (seg X (z + v.length) r) := by
  classical
  by_contra hno
  push_neg at hno
  have hT : s.val.toTower.RelSpecUpTo 1 := s.property.1
  have K := ctxR_std s.val (by decide) (by omega)
  have hτ : (ctxR s.val).τ + 1 ≤ 63 := by rw [ctxR_τ]; norm_num
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-137+88 ≤ n; linarith) scan
  obtain ⟨H', -⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val (s.val.dec 1) hT odd (by decide) hn can
  have ord := TState.ofWord_sorted K.ax H
  have ord' := TState.ofWord_sorted K.ax H'
  obtain ⟨a0, ha0, -, -⟩ := turn.1.2.2
  have slot_of : ∀ {Y : Wd m} {q : ℕ} {w : Wd m}, OccAt (ctxR s.val) 63 Y q w →
      L.length ≤ q + w.length → PeriodSlot (ctxR s.val) (seg Y q L.length) := by
    intro Y q w ow reach
    obtain ⟨b0, hb0, fb, -⟩ := ow.root
    refine ⟨b0, hb0, S47.frac_sub fb ?_⟩
    rw [← seg_occ ow]
    exact seg_sub Y le_rfl reach
  obtain ⟨R, rfl⟩ := pX
  obtain ⟨R', rfl⟩ := pA
  have tL : (L ++ R).take L.length = L := List.take_left
  have two : ¬ P719a.Lr (seg (L ++ R) (z + v.length) L.length) :=
    hno _ le_rfl ⟨a0, ha0, by rw [GapMid.seg_empty _ le_rfl]; exact ⟨0, [], [], by simp⟩⟩
  have two' : ¬ P719a.Lr (L.drop (z + v.length)) := by
    intro h; apply two; unfold seg; rw [tL]; exact h
  apply no_transfer gi s odd hn scan can turn (X₀ := L) (List.prefix_append _ _)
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
        have := zlast q w (occ_common ow hlt) zq
        omega
      rw [← seg_common (R := R) _ hq.le]
      exact hno q hq.le (by rw [seg_common (R' := R') _ le_rfl]; exact slot_of ow reach)
    · intro hlr
      apply two
      rw [seg_common (R' := R') _ le_rfl]
      exact P719a.lr_infix hlr (seg_sub _ le_rfl (by omega))

theorem prefixChain_of (odd : n % 2 = 1) (hn : 449 ≤ n) (gi : GapIso m n) (sl : StrictLarge m n) :
    PrefixChain m n := by
  intro s X A L P u S scan can pX pA turn inL
  classical
  have K := ctxR_std s.val (by decide) (by omega)
  have hτ : (ctxR s.val).τ + 1 ≤ 63 := by rw [ctxR_τ]; norm_num
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-137+88 ≤ n; linarith) scan
  have ord := TState.ofWord_sorted K.ax H
  have ou : OccAt (ctxR s.val) 63 X P.length u := ⟨P, S, turn.1, rfl⟩
  let Str : ℕ → Prop := fun t => ∃ w, OccAt (ctxR s.val) 63 X t w ∧ t + w.length < L.length
  have hStr0 : Str P.length := ⟨u, ou, inL⟩
  have hPz : P.length ≤ Nat.findGreatest Str L.length := Nat.le_findGreatest (by omega) hStr0
  obtain ⟨vz, ovz, zend⟩ : Str (Nat.findGreatest Str L.length) :=
    Nat.findGreatest_spec (P := Str) (by omega : P.length ≤ L.length) hStr0
  set z := Nat.findGreatest Str L.length with hzdef
  have zlast : ∀ i w, OccAt (ctxR s.val) 63 X i w → z < i → L.length ≤ i + w.length := by
    intro i w ow zi
    by_contra hlt
    push_neg at hlt
    have := Nat.le_findGreatest (P := Str) (by omega : i ≤ L.length) ⟨w, ow, hlt⟩
    omega
  have zmaxS : ∀ t, Str t → t ≤ z := by
    intro t ⟨w, ow, tw⟩
    exact Nat.le_findGreatest (P := Str) (by omega) ⟨w, ow, tw⟩
  obtain ⟨r, rL, slot, runr⟩ := terminal_run gi s odd hn scan can pX pA turn inL ovz hPz zend zlast
  let occL : ℕ → ℕ := fun t =>
    if h : ∃ w, OccAt (ctxR s.val) 63 X t w then (Classical.choose h).length else 0
  have occL_eq : ∀ t w, OccAt (ctxR s.val) 63 X t w → occL t = w.length := by
    intro t w ow
    have h : ∃ w, OccAt (ctxR s.val) 63 X t w := ⟨w, ow⟩
    simp only [occL, dif_pos h]
    rw [OccAt.unique (Classical.choose_spec h) ow]
  let sites : List (ℕ × ℕ) :=
    ((List.range L.length).filter (fun t => decide (P.length < t ∧ Str t))).map
      (fun t => (t, t + occL t))
  have mem_sites : ∀ t w, OccAt (ctxR s.val) 63 X t w → P.length < t → t + w.length < L.length →
      (t, t + w.length) ∈ sites := by
    intro t w ow Pt tw
    simp only [sites, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨t, ⟨by omega, Pt, w, ow, tw⟩, by rw [occL_eq t w ow]⟩
  refine ⟨sites, r, rL, slot, ?_, ?_⟩
  · intro st hst
    simp only [sites, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hst
    obtain ⟨t, ⟨-, Pt, w, ow, tw⟩, rfl⟩ := hst
    simp only
    rw [occL_eq t w ow, seg_occ ow]
    obtain ⟨c0, hc0, fc, big⟩ := sl s scan can pX pA turn inL ow Pt tw
    exact ⟨ow, Pt, tw, c0, hc0, fc, by omega⟩
  · intro i j hi hij hj hx
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · rw [GapMid.seg_empty X le_rfl]; exact P719a.lr_nil
    · let Q : ℕ → Prop := fun t => P.length ≤ t ∧ ∃ w, OccAt (ctxR s.val) 63 X t w ∧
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
      cases hsu : succOf c (TState.ofWord (ctxR s.val) 63 X).labels with
      | none =>
        apply last
        by_contra ne
        exact succOf_none_lt _ ord cm (ovz.mem_labels K.ax H) (lt_of_le_of_ne cz ne) hsu
      | some c' =>
        obtain ⟨w', ow'⟩ := OccAt.of_label K.ax H (succOf_mem _ hsu)
        obtain ⟨cc', between⟩ := CertM.succOf_lt_le _ ord hsu
        by_cases st : c' + w'.length < L.length
        · have gap := gap_run gi s odd hn scan can pX pA turn owc Pc hsu ow' st
          have hw' := occ_pos K.ax ow'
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
          have := occ_end_le K.ax hτ ow' ovz c'z
          exact st (by omega)

end BurnsideOdd.Sp12R
