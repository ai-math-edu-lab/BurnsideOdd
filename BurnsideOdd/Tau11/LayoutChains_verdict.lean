import BurnsideOdd.Tau11.LayoutChains_propagation
import BurnsideOdd.Sp12VMatched

namespace BurnsideOdd.LayoutChains

section
open Sp12V RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C Sp12D Sp12X Sp12Y Sp12Z Sp12R L510 Low
variable {m n : ℕ}

theorem prefix_sides_w11 (s : Final5.Stage3 m n 11 1) (hn : 413 ≤ n) {X R R' : Wd m}
    (H : (ctxR s.val).WordHyp 58 (X ++ R)) (H' : (ctxR s.val).WordHyp 58 (X ++ R'))
    {W T₁ T₂ : List ℕ}
    (e₁ : (TState.ofWord (ctxR s.val) 58 (X ++ R)).labels = W ++ T₁)
    (e₂ : (TState.ofWord (ctxR s.val) 58 (X ++ R')).labels = W ++ T₂)
    (en : ∀ i ∈ W, EndIn (ctxR s.val) 58 (X ++ R) X i)
    {z : ℕ} (zW : z ∈ W) (zmax : ∀ i ∈ W, i ≤ z) :
    ∀ ρ : List ℕ, ρ.Nodup → (∀ c ∈ ρ, c ∈ W) → ∀ i ∈ W, (i = z → z ∉ ρ) → ∀ (w : Wd m) (B : ℕ),
      ((TState.ofWord (ctxR s.val) 58 (X ++ R)).sys (ctxR s.val)).Side ρ i w B ↔
        ((TState.ofWord (ctxR s.val) 58 (X ++ R')).sys (ctxR s.val)).Side ρ i w B := by
  classical
  have K : TC.Std (ctxR s.val) := ctxR_std s.val (by omega) (by omega)
  have hSτ : (ctxR s.val).S ≤ (ctxR s.val).τ := by rw [ctxR_S, ctxR_τ]
  have sim := psim_ofWord K.ax H H'
  have sim' := psim_ofWord K.ax H' H
  have D₁ : ∀ i ∈ W, InX (ctxR s.val) 58 (X ++ R) X i := fun i hi => inX_of_endIn K.ax H (en i hi)
  have D₂ : ∀ i ∈ W, InX (ctxR s.val) 58 (X ++ R') X i := fun i hi =>
    inX_of_endIn K.ax H' (en i hi).transfer
  have ord₁ := TState.ofWord_sorted K.ax H
  have ord₂ := TState.ofWord_sorted K.ax H'
  have bef {J : Wd m} {tail : List ℕ}
      (ord : (TState.ofWord (ctxR s.val) 58 (X ++ J)).labels.Pairwise (· < ·))
      (l : (TState.ofWord (ctxR s.val) 58 (X ++ J)).labels = W ++ tail) (i) (hi : i ∈ W)
      (ne : i ≠ z) : Before i z (TState.ofWord (ctxR s.val) 58 (X ++ J)).labels :=
    (before_iff_lt _ ord (l ▸ List.mem_append_left _ hi) (l ▸ List.mem_append_left _ zW)).mpr
      (lt_of_le_of_ne (zmax i hi) ne)
  intro ρ nd sub i hi hiz w B
  constructor
  · exact side_dir_w K hSτ (TState.ofWord_invG K.ax H) (TState.ofWord_nodup K.ax H)
      (TState.ofWord_invG K.ax H') (TState.ofWord_nodup K.ax H') (TState.ofWord_bounded K.ax H)
      (TState.ofWord_bounded K.ax H') sim D₁ zW (bef ord₁ e₁) nd sub hi hiz
  · exact side_dir_w K hSτ (TState.ofWord_invG K.ax H') (TState.ofWord_nodup K.ax H')
      (TState.ofWord_invG K.ax H) (TState.ofWord_nodup K.ax H) (TState.ofWord_bounded K.ax H')
      (TState.ofWord_bounded K.ax H) sim' D₂ zW (bef ord₂ e₂) nd sub hi hiz

theorem fixed_no_transfer11 (s : Final5.Stage3 m n 11 1) (odd : n % 2 = 1) (hn : 413 ≤ n)
    {X A P u S : Wd m}
    (scan : X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-126))
    (can : A ∈ (rankData s.val (tieCR s.val) (s.val.dec 1)).Can)
    (turn : Turned s.val (tieCR s.val) X P u S)
    {X₀ : Wd m} (pX : X₀ <+: X) (pA : X₀ <+: A)
    {z : ℕ} {v : Wd m} (ov : OccAt (ctxR s.val) 58 X z v) (hz : P.length < z)
    (zend : z + v.length < X₀.length)
    (fix₁ : OwnVerdict ((TState.ofWord (ctxR s.val) 58 X).sys (ctxR s.val)) (thr n 11) z Bool.not)
    (fix₂ : OwnVerdict ((TState.ofWord (ctxR s.val) 58 A).sys (ctxR s.val)) (thr n 11) z Bool.not)
    (alt : ¬ P719a.Lr (X₀.drop (z + v.length)) ∨
      succOf P.length (TState.ofWord (ctxR s.val) 58 X).labels ≠ some z) : False := by
  classical
  letI := fbOrd m
  have hT : s.val.toTower.RelSpecUpTo 1 := s.property.1
  have hcan1 : ∀ X, s.val.can 1 X = Low.can1 n X := s.property.2.2 rfl
  have K := ctxR_std s.val (by decide) (by omega)
  have hτ : (ctxR s.val).τ + 1 ≤ 58 := by rw [ctxR_τ]; norm_num
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-126+81 ≤ n; linarith) scan
  obtain ⟨H', fixed⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val (s.val.dec 1) hT odd (by decide) hn can
  have ou : OccAt (ctxR s.val) 58 X P.length u := ⟨P, S, turn.1, rfl⟩
  have hu : P.length + u.length ≤ z + v.length := occ_end_le11 K.ax hτ ou ov hz.le
  obtain ⟨R, rfl⟩ := pX
  obtain ⟨R', rfl⟩ := pA
  have hlong : (ctxR s.val).LongOcc 58 (X₀ ++ R) P u S := turn.1
  obtain ⟨S', hl'⟩ := L519.longOcc_common_prefix (R' := R') hlong (by omega)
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
  have aV : P.length ∈ V := by
    have hm : P.length ∈ (TState.ofWord (ctxR s.val) 58 (X₀ ++ R)).labels :=
      (TState.ofWord_occ_of_long K.ax H hlong).1
    rw [e₁] at hm
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h | h
      · exact h
      · have := List.mem_singleton.mp h
        omega
    · exact absurd (big₁ _ h) (by omega)
  have aW : P.length ∈ V ++ [z] := List.mem_append_left _ aV
  have hw := prefix_sides_w11 s hn H H' e₁ e₂ en zW zmax
  have hsw : ∀ ρ : List ℕ, ρ.Nodup → (∀ c ∈ ρ, c ∈ V ++ [z]) → ∀ i ∈ V ++ [z], i ≠ z →
      ∀ (w : Wd m) (B : ℕ),
      ((TState.ofWord (ctxR s.val) 58 (X₀ ++ R)).sys (ctxR s.val)).Side ρ i w B ↔
        ((TState.ofWord (ctxR s.val) 58 (X₀ ++ R')).sys (ctxR s.val)).Side ρ i w B :=
    fun ρ nρ hρ i hi hiz w B => hw ρ nρ hρ i hi (fun e => absurd e hiz) w B
  have hfull : succOf P.length (TState.ofWord (ctxR s.val) 58 (X₀ ++ R)).labels = some z →
      SideEqOn ((TState.ofWord (ctxR s.val) 58 (X₀ ++ R)).sys (ctxR s.val))
        ((TState.ofWord (ctxR s.val) 58 (X₀ ++ R')).sys (ctxR s.val)) (· ∈ V ++ [z]) := by
    intro hsz
    rcases alt with two | nadj
    · exact prefix_sides11 s.val hT hcan1 odd hn H H' e₁ e₂ en zW zmax ov two
    · exact absurd hsz nadj
  have transfer : ∀ kind seq σ,
      ((TState.ofWord (ctxR s.val) 58 (X₀ ++ R)).sys (ctxR s.val)).Cand (thr n 11) mSeq kind seq σ →
      seq[0]? = some P.length →
      ((TState.ofWord (ctxR s.val) 58 (X₀ ++ R')).sys (ctxR s.val)).Cand (thr n 11) mSeq kind seq σ :=
    fun kind seq σ c h0 => fixed_candidate e₁ e₂ (H.sysAx K.ax) (H'.sysAx K.ax) ord₁ ord₂ zW zmax
      fix₁ fix₂ hsw aW (by omega) hfull c h0
  have zl : z ∈ (TState.ofWord (ctxR s.val) 58 (X₀ ++ R)).labels := by rw [e₁]; simp
  have al : P.length ∈ (TState.ofWord (ctxR s.val) 58 (X₀ ++ R)).labels := by rw [e₁]; simp [aV]
  obtain ⟨q, hq⟩ : ∃ q, succOf P.length (TState.ofWord (ctxR s.val) 58 (X₀ ++ R)).labels = some q := by
    cases h : succOf P.length (TState.ofWord (ctxR s.val) 58 (X₀ ++ R)).labels with
    | none => exact (succOf_none_lt _ ord₁ al zl hz h).elim
    | some q => exact ⟨q, rfl⟩
  obtain ⟨-, between⟩ := CertM.succOf_lt_le _ ord₁ hq
  have qz : q ≤ z := between z zl hz
  have qW : q ∈ V ++ [z] := by
    have hm := succOf_mem _ hq
    rw [e₁] at hm
    rcases List.mem_append.mp hm with h | h
    · exact h
    · have := big₁ _ h
      omega
  have nd₁ := TState.ofWord_nodup K.ax H
  rw [e₁] at nd₁
  have hqW : succOf P.length (V ++ [z]) = some q := by
    have h := hq
    rw [e₁] at h
    exact (succOf_append_iff _ _ nd₁ qW).mp h
  obtain ⟨hlam, -, -⟩ := thr_ok (by decide : 4 ≤ 11) (by omega : 32*11+14 ≤ n)
  have dec : P.length ∈ (ctxR s.val).canCfgW 58 (thr n 11) mSeq
        ((ctxR s.val).tieC 58 (thr n 11) mSeq (X₀ ++ R)) (X₀ ++ R) ↔
      P.length ∈ (ctxR s.val).canCfgW 58 (thr n 11) mSeq
        ((ctxR s.val).tieC 58 (thr n 11) mSeq (X₀ ++ R')) (X₀ ++ R') := by
    by_cases qz' : q = z
    · rw [qz'] at hqW hq
      have loc : LocAt ((TState.ofWord (ctxR s.val) 58 (X₀ ++ R)).sys (ctxR s.val))
          ((TState.ofWord (ctxR s.val) 58 (X₀ ++ R')).sys (ctxR s.val)) (V ++ [z]) B₁ B₂
          P.length z :=
        ⟨H.sysAx K.ax, H'.sysAx K.ax, e₁, e₂, hfull hq, aW, hqW⟩
      exact decision_of_loc K.ax hlam H H' hlong hl' loc transfer
    · have hqV : q ∈ V := by
        rcases List.mem_append.mp qW with h | h
        · exact h
        · exact absurd (List.mem_singleton.mp h) qz'
      have e₁' : (TState.ofWord (ctxR s.val) 58 (X₀ ++ R)).labels = V ++ (z :: B₁) := by
        rw [e₁]; simp
      have e₂' : (TState.ofWord (ctxR s.val) 58 (X₀ ++ R')).labels = V ++ (z :: B₂) := by
        rw [e₂]; simp
      have side' : SideEqOn ((TState.ofWord (ctxR s.val) 58 (X₀ ++ R)).sys (ctxR s.val))
          ((TState.ofWord (ctxR s.val) 58 (X₀ ++ R')).sys (ctxR s.val)) (· ∈ V) :=
        fun ρ nρ hρ i hi w B => hsw ρ nρ (fun c hc => List.mem_append_left _ (hρ c hc)) i
          (List.mem_append_left _ hi) (by have := (inV i hi).1; omega) w B
      have hqV' : succOf P.length V = some q :=
        (succOf_append_iff _ _ (List.nodup_append.mp nd₁).1 hqV).mp hqW
      have loc : LocAt ((TState.ofWord (ctxR s.val) 58 (X₀ ++ R)).sys (ctxR s.val))
          ((TState.ofWord (ctxR s.val) 58 (X₀ ++ R')).sys (ctxR s.val)) V (z :: B₁) (z :: B₂)
          P.length q :=
        ⟨H.sysAx K.ax, H'.sysAx K.ax, e₁', e₂', side', aV, hqV'⟩
      exact decision_of_loc K.ax hlam H H' hlong hl' loc transfer
  have win : P.length ∈ (ctxR s.val).canCfgW (5*11+3) (thr n 11) mSeq
      (tieCR s.val (X₀ ++ R')) (X₀ ++ R') := dec.mp turn.2
  rw [fixed] at win
  exact List.not_mem_nil win

def SmallVerdict11 (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 11 1) {Y : Wd m}, (ctxR s.val).WordHyp 58 Y →
    ∀ {i : ℕ} {v : Wd m}, OccAt (ctxR s.val) 58 Y i v →
      (∀ c ∈ (ctxR s.val).Root, FracPower c v → v.length < 71 * c.length) →
      OwnVerdict ((TState.ofWord (ctxR s.val) 58 Y).sys (ctxR s.val)) (thr n 11) i Bool.not

def SmallAdjRun11 (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 11 1) {X A L P u S : Wd m},
    X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-126) → A ∈ (rankData s.val (tieCR s.val) (s.val.dec 1)).Can →
    L <+: X → L <+: A → Turned s.val (tieCR s.val) X P u S → P.length+u.length < L.length →
    ∀ {i : ℕ} {v : Wd m}, OccAt (ctxR s.val) 58 X i v → P.length < i → i + v.length < L.length →
      succOf P.length (TState.ofWord (ctxR s.val) 58 X).labels = some i →
      P719a.Lr (L.drop (i + v.length)) →
      ∃ c ∈ (ctxR s.val).Root, FracPower c v ∧ 71 * c.length ≤ v.length

theorem strictLarge_of11 (odd : n % 2 = 1) (hn : 413 ≤ n) (sv : SmallVerdict11 m n)
    (sa : SmallAdjRun11 m n) : StrictLarge11 m n := by
  intro s X A L P u S scan can pX pA turn inL i v ov Pi iL
  by_contra hno
  push_neg at hno
  have hT : s.val.toTower.RelSpecUpTo 1 := s.property.1
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-126+81 ≤ n; linarith) scan
  obtain ⟨H', -⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val (s.val.dec 1) hT odd (by decide) hn can
  have fix₁ := sv s H ov hno
  obtain ⟨R, rfl⟩ := pX
  obtain ⟨R', rfl⟩ := pA
  have ovA : OccAt (ctxR s.val) 58 (L ++ R') i v := occ_common11 ov iL
  have fix₂ := sv s H' ovA hno
  by_cases two : P719a.Lr (L.drop (i + v.length))
  · by_cases adj : succOf P.length (TState.ofWord (ctxR s.val) 58 (L ++ R)).labels = some i
    · obtain ⟨c, hc, fc, big⟩ := sa s scan can (List.prefix_append _ _) (List.prefix_append _ _)
        turn inL ov Pi iL adj two
      have := hno c hc fc
      omega
    · exact fixed_no_transfer11 s odd hn scan can turn (List.prefix_append _ _)
        (List.prefix_append _ _) ov Pi iL fix₁ fix₂ (Or.inr adj)
  · exact fixed_no_transfer11 s odd hn scan can turn (List.prefix_append _ _)
      (List.prefix_append _ _) ov Pi iL fix₁ fix₂ (Or.inl two)

end

section
open Sp12V RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C Sp12D Sp12X Sp12Y Sp12Z Sp12R L510 Low
variable {m n : ℕ}

def HatMatched11 (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 11 1) {P u S P' w S' b : Wd m},
    P ++ u ++ S ∈ (ctxR s.val).Can → (ctxR s.val).MaxOcc P u S → b ∈ (ctxR s.val).Root →
    FracPower b u → ((ctxR s.val).τ + 1) * b.length ≤ u.length →
    u.length + (2 * (ctxR s.val).S + (ctxR s.val).τ + 1) * b.length ≤ (ctxR s.val).n * b.length →
    (ctxR s.val).HatOcc P u S P' w S' →
    n * b.length < u.length + w.length + 2 * b.length

theorem smallVerdict_of11 (hn : 413 ≤ n) (hm : HatMatched11 m n) : SmallVerdict11 m n := by
  intro s Y H i v ov small σ cfg z d side label
  classical
  have K := ctxR_std s.val (by decide) (by omega)
  have hs := TState.ofWord_invG K.ax H
  have hnd := TState.ofWord_nodup K.ax H
  have hBd := TState.ofWord_bounded K.ax H
  have hi : i ∈ (TState.ofWord (ctxR s.val) 58 Y).labels := ov.mem_labels K.ax H
  obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀, ho₀⟩ := TState.occ_exists hs hi
  obtain ⟨pz, long⟩ := TState.ofWord_occ K.ax H ho₀
  have hv : v = x₀ ++ k₀ ++ y₀ := OccAt.unique ov ⟨P₀, S₀, long, pz⟩
  obtain ⟨-, hb₀, hfb₀, -⟩ := occAux_data _ _ _ ho₀
  have hsm := small b₀ hb₀ (by rw [hv]; exact hfb₀)
  rw [hv] at hsm
  have hS := ctxR_S s.val
  have hτ := ctxR_τ s.val
  have floor : 256 ≤ thr n 11 label := by unfold thr; split <;> omega
  have ceil : thr n 11 label + 252 ≤ 2 * n := by unfold thr; split <;> omega
  have side' : (TState.ofWord (ctxR s.val) 58 Y).Side (ctxR s.val) σ i z d := side
  by_cases bit : i ∈ σ
  · rw [TState.side_of_mem bit] at side'
    obtain ⟨P, x, k, y, S, b, P', S', ho, hH, hB⟩ := side'
    obtain ⟨hbl, hlen, -, -⟩ := TState.occ_run_len K.ax K.S1 K.Sle K.τS hs hnd
      (cfg.1.erase i) (not_mem_erase_self cfg.1 i) ho₀ ho
    obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ ho
    have hA := (TState.invG_run K.ax K.S1 K.Sle K.τS (σ.erase i) _ hs).1
    rw [TState.occ_word ho] at hA
    have hμ := Blk.mu_run K.ax K.S1 K.Sle K.τS hs hnd hBd ho₀ (cfg.1.erase i)
      (not_mem_erase_self cfg.1 i) ho
    have hmat := hm s hA hM hb hfb (by simp only [List.length_append]; omega) hμ hH
    rw [hS, hτ] at hlen
    simp only [decide_eq_true bit, Bool.not_true, Cmp]
    rw [hB]
    rw [hbl] at hmat ⊢
    have c2 := Nat.mul_le_mul_right b₀.length ceil
    nlinarith
  · rw [TState.side_of_not_mem bit] at side'
    obtain ⟨P, x, k, y, S, b, ho, hz, hB⟩ := side'
    obtain ⟨hbl, hlen, -, -⟩ := TState.occ_run_len K.ax K.S1 K.Sle K.τS hs hnd cfg.1 bit ho₀ ho
    simp only [decide_eq_false bit, Bool.not_false, Cmp]
    rw [hB, hbl, hz]
    rw [hS, hτ] at hlen
    have c1 := Nat.mul_le_mul_right b₀.length floor
    nlinarith

end

section
open Sp12V RankCtx RankR Ind S71 S71b S71c GapMid Sp12C Sp12X Sp12Y Sp12R Low
variable {m n : ℕ}

theorem hatMatched11 (odd : n % 2 = 1) (hn : 413 ≤ n) : HatMatched11 m n := by
  intro s P u S P' w S' b hA hmax hb hfb h1 h2 Hh
  classical
  have hT : s.val.toTower.RelSpecUpTo 1 := s.property.1
  have hcan1 : ∀ X, s.val.can 1 X = can1 n X := s.property.2.2 rfl
  have hC : (ctxR s.val).Axioms := (hyps s.val (by omega) (by omega) (by omega)).1
  have hn3 : 3 ≤ n := by omega
  rw [ctxR_τ, ctxR_S, ctxR_n] at h2
  have h1' := h1
  rw [ctxR_τ] at h1
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, y₁, ha, hv, Tt, hLh, hRh, hweq, hMw⟩ := Hh
  have hbl := (hC.root_primitive b hb).length_pos
  have hal : a.length = b.length := hC.root_length_eq hb ha hfb (IsCompl.fracPower hv) h1'
  have hlen := hv.length
  rw [ctxR_n, hal] at hlen
  obtain ⟨hcsD, hcsE, hvsum⟩ := hC.cost_sides ha hv Tt
  rw [ctxR_S, hal] at hcsD hcsE
  have nA : NF n (P ++ u ++ S) := (Rank2.mem_Can_ctxR1 s.val hcan1 odd hn3).mp hA
  have hun : u.length < n * a.length := by rw [hal]; omega
  have hvl : 11 ≤ v.length := by omega
  obtain ⟨L₀, V, S₀, c, c₁, d₁, d, e, f, h, g, hL, hvf, hS, hP₀, hS₀, -, -, hf, hh, -, -, -, -,
    hlenW, -, hres⟩ := Rank2.turn_shape s.val hT hcan1 odd hn3 (by omega) (by omega) ha nA hmax hv
      hun hvl
  have hb' := hC.root_inv a ha
  rw [ctxR_winv] at hb'
  have hline : v ++ FreeGroup.invRev u = (List.replicate n (FreeGroup.invRev a)).flatten := by
    have r := hv.append_winv
    rw [ctxR_winv, ctxR_n, ctxR_winv] at r
    exact r
  have fp : FracPower (FreeGroup.invRev a) v :=
    ⟨n, (show v <+: (List.replicate n (FreeGroup.invRev a)).flatten from ⟨_, hline⟩).isInfix⟩
  have lf := (line_run_lengths11 s hn hb' fp (show List.replicate f c₁ <:+: v by
    rw [hvf, List.append_assoc]; exact List.infix_append_left)).2
  have rf := (line_run_lengths11 s hn hb' fp (show List.replicate h d₁ <:+: v by
    rw [hvf]; exact List.infix_append_right)).2
  rw [FreeGroup.invRev_length] at lf rf
  have hia : (FreeGroup.invRev a).length = a.length := FreeGroup.invRev_length
  have hVlen : v.length = f + V.length + h := by rw [hvf]; simp; omega
  have hvL : ∀ j, j < v.length → v[j]? = pw (FreeGroup.invRev a) j := by
    intro j hj
    have e1 : v[j]? = (v ++ FreeGroup.invRev u)[j]? := (List.getElem?_append_left hj).symm
    rw [e1, hline]
    apply flat_letter
    rw [← hline]; simp only [List.length_append]; omega
  obtain ⟨cL, hcL⟩ : ∃ cL, cL = can1 n (List.replicate e c ++ List.replicate f c₁) := ⟨_, rfl⟩
  obtain ⟨Rest, hRest⟩ : ∃ Rest, Rest = can1 n (List.replicate h d₁ ++ List.replicate g d) ++ S₀ :=
    ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (ctxR s.val).can (P ++ v ++ S) := ⟨_, rfl⟩
  have nL0 : NF n (L₀ ++ List.replicate e c) := by
    rw [← hL]; exact nA.infix (by rw [List.append_assoc]; exact List.infix_append_left)
  have nS0 : NF n (List.replicate g d ++ S₀) := by
    rw [← hS]; exact nA.infix List.infix_append_right
  have hRB : R = (L₀ ++ cL) ++ (V ++ Rest) := by
    have := hres L₀ S₀ nL0 hP₀ nS0 hS₀
    rw [← hL, ← hS] at this
    rw [hR, this, hcL, hRest]; simp [List.append_assoc]
  have hRA : R = P' ++ w ++ S' := by
    rw [hR, Tt.hres, hweq]
    have e1 : L' ++ D₃ ++ v' ++ E₃ ++ R' = (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
      simp [List.append_assoc]
    rw [e1, hLh, hRh]; simp [List.append_assoc]
  have nR : NF n R := by rw [hR]; exact (Rank2.mem_Can_ctxR1 s.val hcan1 odd hn3).mp (hC.can_mem _)
  obtain ⟨j, hjf, hjD, hjmax⟩ : ∃ j, f ≤ j ∧ D₂.length ≤ j ∧ (j = f ∨ j = D₂.length) :=
    ⟨max f D₂.length, le_max_left _ _, le_max_right _ _, by omega⟩
  have hj1 : j ≤ f + V.length := by omega
  have hj2 : j ≤ D₂.length + v'.length := by omega
  have vtA := type2_vertex11 s odd hn Tt hjD hj2
  have vtB : can1 n (P ++ v.take j) = L₀ ++ cL ++ V.take (j - f) := by
    have hvt : v.take j = List.replicate f c₁ ++ V.take (j - f) := by
      rw [hvf, List.append_assoc, List.take_append, List.take_of_length_le (by simp; omega),
        List.take_append_of_le_length (by simp; omega)]
      simp
    apply Rank2.can1_eq_of s.val hT hcan1 odd hn3
    · apply nR.infix
      refine ⟨[], V.drop (j - f) ++ Rest, ?_⟩
      rw [hRB]
      simp only [List.nil_append, List.append_assoc]
      congr 1
      congr 1
      rw [← List.append_assoc, List.take_append_drop]
    · rw [hvt, hL, hcL]
      simp only [Rank2.cl_append, Rank2.cl_can1 s.val hT odd, mul_assoc]
  have hO : L'.length + D₃.length + f = L₀.length + cL.length + D₂.length := by
    have := congrArg List.length (vtA.symm.trans vtB)
    simp only [List.length_append, List.length_take] at this
    omega
  obtain ⟨Lq, hLq⟩ : ∃ Lq, Lq = (L₀ ++ cL).length := ⟨_, rfl⟩
  have hLq' : Lq = L₀.length + cL.length := by rw [hLq, List.length_append]
  have hPx : P'.length + x₁.length = L'.length + D₃.length := by
    have := congrArg List.length hLh
    simp only [List.length_append] at this
    omega
  have hwl : w.length = x₁.length + v'.length + y₁.length := by rw [hweq]; simp; omega
  have hRl : R.length = Lq + V.length + Rest.length := by
    rw [hRB, hLq]; simp only [List.length_append]; omega
  obtain ⟨K₁, hK₁⟩ : ∃ K, K = a.length * Lq := ⟨_, rfl⟩
  have hK₁l : Lq ≤ K₁ := by rw [hK₁]; exact Nat.le_mul_of_pos_left _ (by omega)
  let ℓf : ℕ → Option (Fin m × Bool) := fun p => pw (FreeGroup.invRev a) (f + p + K₁ - Lq)
  have hℓper : ∀ p, ℓf (p + a.length) = ℓf p := by
    intro p
    show pw (FreeGroup.invRev a) (f + (p + a.length) + K₁ - Lq) =
      pw (FreeGroup.invRev a) (f + p + K₁ - Lq)
    rw [show f + (p + a.length) + K₁ - Lq = (f + p + K₁ - Lq) + (FreeGroup.invRev a).length by
      rw [hia]; omega, pw_add_length]
  have hRV : ∀ p, Lq ≤ p → p < Lq + V.length → R[p]? = ℓf p := by
    intro p hp1 hp2
    obtain ⟨t, rfl⟩ : ∃ t, p = Lq + t := ⟨p - Lq, by omega⟩
    rw [hRB, hLq, get_right, List.getElem?_append_left (by omega)]
    have e1 : V[t]? = v[f + t]? := by
      rw [hvf, List.append_assoc]
      have := get_right (List.replicate f c₁) (V ++ List.replicate h d₁) t
      simp only [List.length_replicate] at this
      rw [this, List.getElem?_append_left (by omega)]
    rw [e1, hvL _ (by omega)]
    show pw (FreeGroup.invRev a) (f + t) = pw (FreeGroup.invRev a) (f + ((L₀ ++ cL).length + t) + K₁ - Lq)
    rw [show f + ((L₀ ++ cL).length + t) + K₁ - Lq = (f + t) + (FreeGroup.invRev a).length * Lq by
      rw [hia, ← hK₁, ← hLq]; omega, Sp12V.pw_add_mul]
  obtain ⟨cw, hcw, hcwf⟩ := hMw.1
  have hv'v : v' <:+: v := ⟨D₂, E₁, Tt.hv.symm⟩
  have hfv' : FracPower (FreeGroup.invRev a) v' := S47.frac_sub fp hv'v
  have hcv' : FracPower cw v' := S47.frac_sub hcwf ⟨x₁, y₁, by rw [hweq]⟩
  have hv'big : 12 * a.length < v'.length := by omega
  have hlenc : cw.length = (FreeGroup.invRev a).length :=
    hC.root_length_eq hb' hcw hfv' hcv' (by rw [ctxR_τ, hia]; omega)
  rw [hia] at hlenc
  obtain ⟨r, hr⟩ := hcwf.letters
  obtain ⟨K₂, hK₂⟩ : ∃ K, K = a.length * P'.length := ⟨_, rfl⟩
  have hK₂l : P'.length ≤ K₂ := by rw [hK₂]; exact Nat.le_mul_of_pos_left _ (by omega)
  let hf : ℕ → Option (Fin m × Bool) := fun p => pw cw (r + p + K₂ - P'.length)
  have hfper : ∀ p, hf (p + a.length) = hf p := by
    intro p
    show pw cw (r + (p + a.length) + K₂ - P'.length) = pw cw (r + p + K₂ - P'.length)
    rw [show r + (p + a.length) + K₂ - P'.length = (r + p + K₂ - P'.length) + cw.length by
      rw [hlenc]; omega, pw_add_length]
  have hRw : ∀ p, P'.length ≤ p → p < P'.length + w.length → R[p]? = hf p := by
    intro p hp1 hp2
    obtain ⟨t, rfl⟩ : ∃ t, p = P'.length + t := ⟨p - P'.length, by omega⟩
    rw [hRA, List.append_assoc, get_right, List.getElem?_append_left (by omega), hr t (by omega)]
    show pw cw (r + t) = pw cw (r + (P'.length + t) + K₂ - P'.length)
    rw [show r + (P'.length + t) + K₂ - P'.length = (r + t) + cw.length * P'.length by
      rw [hlenc, ← hK₂]; omega, Sp12V.pw_add_mul]
  have hpos : 0 < a.length := by omega
  have agree : ∀ p, hf p = ℓf p := by
    apply agree_all hfper hℓper hpos (max P'.length Lq)
    intro t ht
    rw [← hRw _ (by omega) (by omega), hRV _ (by omega) (by omega)]
  have hleft : P'.length ≤ Lq := by
    by_contra hgt
    push_neg at hgt
    have hne : P' ≠ [] := by intro e; rw [e] at hgt; simp at hgt
    have hP'd := List.dropLast_append_getLast hne
    have hdl : P'.dropLast.length = P'.length - 1 := by simp
    have hR2 : R = P'.dropLast ++ ([P'.getLast hne] ++ w ++ []) ++ S' := by
      rw [hRA]; conv_lhs => rw [← hP'd]
      simp [List.append_assoc]
    have hfr : (ctxR s.val).IsFrac ([P'.getLast hne] ++ w ++ []) := by
      apply isFrac_of_letters hC hb' (f + (P'.length - 1) + K₁ - Lq)
      intro i hi
      have hRi : R[P'.length - 1 + i]? = ([P'.getLast hne] ++ w ++ [])[i]? := by
        rw [hR2, List.append_assoc, ← hdl, get_right, List.getElem?_append_left hi]
      rw [← hRi]
      have hl : R[P'.length - 1 + i]? = ℓf (P'.length - 1 + i) := by
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact hRV _ (by omega) (by omega)
        · rw [hRw _ (by omega) (by simp at hi; omega), agree]
      rw [hl]
      show pw (FreeGroup.invRev a) (f + (P'.length - 1 + i) + K₁ - Lq) =
        pw (FreeGroup.invRev a) (f + (P'.length - 1) + K₁ - Lq + i)
      congr 1
      omega
    have := (hMw.2 [P'.getLast hne] [] P'.dropLast S' hP'd.symm rfl hfr).1
    simp at this
  have hright : Lq + V.length ≤ P'.length + w.length := by
    by_contra hlt
    push_neg at hlt
    have hne : S' ≠ [] := by
      intro e
      have := congrArg List.length hRA
      rw [e, hRl] at this
      simp only [List.length_append, List.length_nil] at this
      omega
    have hS'd : S' = [S'.head hne] ++ S'.tail := by simp
    have hR2 : R = P' ++ ([] ++ w ++ [S'.head hne]) ++ S'.tail := by
      rw [hRA]; conv_lhs => rw [hS'd]
      simp [List.append_assoc]
    have hfr : (ctxR s.val).IsFrac ([] ++ w ++ [S'.head hne]) := by
      apply isFrac_of_letters hC hb' (f + P'.length + K₁ - Lq)
      intro i hi
      have hRi : R[P'.length + i]? = ([] ++ w ++ [S'.head hne])[i]? := by
        rw [hR2, List.append_assoc, get_right, List.getElem?_append_left hi]
      rw [← hRi]
      have hl : R[P'.length + i]? = ℓf (P'.length + i) := by
        simp only [List.nil_append, List.length_append, List.length_singleton] at hi
        rcases Nat.lt_or_ge i w.length with hi1 | hi1
        · rw [hRw _ (by omega) (by omega), agree]
        · exact hRV _ (by omega) (by omega)
      rw [hl]
      show pw (FreeGroup.invRev a) (f + (P'.length + i) + K₁ - Lq) =
        pw (FreeGroup.invRev a) (f + P'.length + K₁ - Lq + i)
      congr 1
      omega
    have := (hMw.2 [] [S'.head hne] P' S'.tail (by simp) hS'd hfr).2
    simp at this
  rw [hal] at lf rf
  omega

end

theorem rankTwoCover_of_adjacent {m n : ℕ} (odd : n%2=1) (floor : 413≤n)
    (adj : SmallAdjRun11 m n) : AssemblyGeometry.RankTwoCover m n :=
  rankTwoCover_of_strictLarge odd floor (strictLarge_of11 odd floor
    (smallVerdict_of11 floor (hatMatched11 odd floor)) adj)

end BurnsideOdd.LayoutChains
