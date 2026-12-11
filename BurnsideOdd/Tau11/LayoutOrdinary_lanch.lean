import BurnsideOdd.Tau11.LayoutOrdinary_place

namespace BurnsideOdd.LayoutOrdinary
open AssemblyGeometry RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls LayoutCuts

variable {m n k : ℕ}

def WSucc (s : Final5.Stage3 m n 11 (k+1)) (W P : Wd m) (t : ℕ) : Prop :=
  ∀ q, succOf P.length (TState.ofWord (ctxR s.val) 58 W).labels = some q →
    t ≤ q ∧ ∀ Q l j r T c, (TState.ofWord (ctxR s.val) 58 W).Occ (ctxR s.val) q Q l j r T c →
      (l ++ j ++ r).length < ((n+79)/2)*c.length

theorem near_of_pre (T : TowerFull m n 11 0 (k : ℕ∞)) (hn : 413 ≤ n) {N : ℕ}
    {W U F₀ P u S' : Wd m} (pre : U ++ F₀ <+: W)
    (sep : (ctxR T).Sep F₀) (H : (ctxR T).WordHyp 58 W)
    (occ : (ctxR T).LongOcc 58 W P u S') (hu : P.length+u.length ≤ U.length)
    (far : ∀ q, succOf P.length (TState.ofWord (ctxR T) 58 W).labels = some q →
      (U ++ F₀).length ≤ q ∧ ∀ Q l j r T' c, (TState.ofWord (ctxR T) 58 W).Occ (ctxR T) q Q l j r T' c →
        (l ++ j ++ r).length < N*c.length) :
    ∀ q, succOf P.length (TState.ofWord (ctxR T) 58 W).labels = some q →
      ∃ Q l j r T' c M : Wd m, (TState.ofWord (ctxR T) 58 W).Occ (ctxR T) q Q l j r T' c ∧
        (ctxR T).Sep M ∧ S' = M ++ ((l ++ j ++ r) ++ T') ∧ (l ++ j ++ r).length < N*c.length := by
  intro q su
  have K := ctxR_std T (by decide) (by omega)
  obtain ⟨zq, short⟩ := far q su
  obtain ⟨Q,l,j,r,T',c,o⟩ := TState.occ_exists (TState.ofWord_invG K.ax H) (succOf_mem _ su)
  obtain ⟨pz,long⟩ := TState.ofWord_occ K.ax H o
  have wq : W = Q ++ (l ++ j ++ r) ++ T' := long.1
  have wg : W = P ++ u ++ S' := occ.1
  have qZ : U ++ F₀ <+: Q := by
    apply List.prefix_of_prefix_length_le pre
      (⟨(l ++ j ++ r) ++ T', by rw [wq]; simp only [List.append_assoc]⟩ : Q <+: W)
    omega
  have gq : P.length + u.length ≤ Q.length := by
    have : U.length ≤ (U ++ F₀).length := by simp only [List.length_append]; omega
    omega
  refine ⟨Q,l,j,r,T',c,Q.drop (P.length + u.length),o,?_,?_,short Q l j r T' c o⟩
  · apply L510.sep_mono sep
    obtain ⟨t, ht⟩ := qZ
    have hd : Q.drop (P.length + u.length) = (U.drop (P.length + u.length) ++ F₀) ++ t := by
      rw [← ht, List.append_assoc U, List.drop_append_of_le_length hu]
      simp only [List.append_assoc]
    rw [hd]
    exact ⟨U.drop (P.length + u.length), t, by simp only [List.append_assoc]⟩
  · have e1 : S' = W.drop (P.length + u.length) := by
      have hg : P.length + u.length = (P++u).length := by simp
      rw [wg, hg, List.drop_left]
    rw [e1, wq, List.append_assoc, List.drop_append_of_le_length gq]

theorem take_seg' {α : Type*} (W : List α) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ W.length) :
    W.take i ++ seg W i j = W.take j := by
  have e1 := GapMid.split3 W hij hj
  have e2 := (List.take_append_drop j W).symm
  exact List.append_cancel_right (e1.symm.trans e2)

variable {s : Final5.Stage3 m n 11 (k+1)} {w : AssemblyGeometry.Window s} {g : ProductCuts w} {A B : Wd m}

theorem stream_facts (floor : 413 ≤ n) (tight : Tight s.val w.V) {a b : ℕ}
    (lo : g.pp ≤ a) (ab : a ≤ b) (hi : b ≤ g.qq)
    (inWin : w.q ≤ rawCut g a) (stop : rawCut g b ≤ w.q + 11*w.V.length) :
    S47.Short (ctxR s.val) 13 (seg g.X a b) ∧
      (2*w.V.length ≤ b - a → ¬ (ctxR s.val).IsFrac (seg g.X a b)) := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have eq := raw_word g lo ab hi
  have win := (window_word w).1
  have sub : seg g.X a b <:+: GapMid.pw w.V 11 := by
    rw [eq, ← win]; exact seg_sub _ inWin stop
  have fv : FracPower w.V (seg g.X a b) := ⟨11, sub⟩
  refine ⟨?_, ?_⟩
  · have text : FracPower (w.V.rotate 0) (seg g.X a b) := by simpa using fv
    exact LayoutStageNs.stream_shortUpper s.val ax w.pre.2.1.1
      (fun h => w.pre.2.1.2.2.2 ((mem_root s.val).1 h)) tight 0 text
  · rintro two ⟨r, hr, fr⟩
    have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
    have limit := S71b.frac_window_lt_two ax w.pre.2.1.1
      (fun h => w.pre.2.1.2.2.2 ((mem_root s.val).1 h)) pat.root pat.powY hr fv fr
    obtain ⟨_,qX,_,_⟩ := raw_coordinates g
    rw [GapMid.length_seg g.X ab (by omega)] at limit
    omega

theorem left_anchored (odd : n%2=1) (floor : 413 ≤ n) (tight : Tight s.val w.V)
    (c : LayoutCuts.Seam g A B) (pos : c.Positioned) {j : ℕ} (pa : PosAt c j)
    (hraw : g.raw ≤ markStart w j) (flank : w.q < g.s₀)
    (f : FactorTurn s A c.P c.x c.b) {P u S D S' : Wd m}
    (on : Turned s.val (tieCR s.val) g.X P u S) (side : (ctxR s.val).Side D)
    (tail : S = D ++ g.X.drop g.pp) (len : P.length+u.length+D.length = g.pp)
    (occW : (ctxR s.val).LongOcc 58 f.W P u S') (Wb : S47.Bounded (ctxR s.val) ((n:ℚ)-116) f.W)
    (wsucc : WSucc s f.W P (g.pp + (markStart w j - g.raw) + w.mark.length)) :
    EndRest s g.X f.W (commonL c) P u S' := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨lo,hi,start,stop,_,_,_,s2,s3,s4⟩ := pa
  obtain ⟨U,F,d,⟨t,ht⟩,sep,hd,ppU,hU,mF,hZ⟩ := left_separators c floor lo hi stop s2 hraw
  obtain ⟨ld,dp,pe,_⟩ := c.recut_lengths
  obtain ⟨pq,qX,_,_⟩ := raw_coordinates g
  obtain ⟨s0raw,_⟩ := rawEnd_le g
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have fits := pat.w_le
  rw [List.length_rotate] at fits
  change w.mark.length ≤ w.V.length at fits
  have z1 : markStart w (j+1) = markStart w j + w.V.length := by
    simp only [markStart, Nat.add_mul, Nat.one_mul]; omega
  have z3 : markStart w (j+3) = markStart w j + 3*w.V.length := by
    simp only [markStart, Nat.add_mul]; omega
  have z4 : markStart w (j+4) = markStart w j + 4*w.V.length := by
    simp only [markStart, Nat.add_mul]; omega
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = U ++ F ++ GapMid.pw d 11 := ⟨_, rfl⟩
  rw [← hZdef] at ht hZ
  have hp : c.p = c.armL.length + c.sideL.length + c.center.length := rfl
  have hcl0 : (commonL c).length = c.armL.length + c.sideL.length + c.center.length := by
    simp only [commonL, List.length_append]
  have hcl : (commonL c).length = c.p := by omega
  have hXl := congrArg List.length (commonL_X c)
  rw [List.length_append] at hXl
  have Zc : Z.length ≤ c.p := by
    have := congrArg List.length ht; rw [List.length_append, hcl] at this; omega
  have hu : P.length + u.length ≤ U.length := by omega
  obtain ⟨r, hW⟩ := left_common c odd floor tight pos f
  have hX2 : g.X = Z ++ (t ++ (c.sideR ++ c.armR)) := by
    rw [commonL_X c, ← ht, List.append_assoc]
  have hW2 : f.W = Z ++ (t ++ r) := by rw [hW, ← ht, List.append_assoc]
  have HX := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-126+81≤n; linarith) (scanX g)
  have HW := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-116+81≤n; linarith)
    (⟨factor_W_can f floor, Wb⟩ : f.W ∈ S47.SCan (ctxR s.val) ((n:ℚ)-116))
  obtain ⟨E, hE⟩ : ∃ e, e = g.pp + (markStart w (j+3) - g.raw) + w.mark.length := ⟨_, rfl⟩
  have Eqq : E ≤ g.qq := by
    simp only [rawCut] at s4; omega
  have KE : Z.length ≤ E := by omega
  have ppK : g.pp ≤ Z.length := by
    have : U.length ≤ Z.length := by rw [hZdef]; simp only [List.length_append]; omega
    omega
  have rE : rawCut g E = markStart w (j+3) + w.mark.length := by simp only [rawCut]; omega
  have rpp : rawCut g g.pp = g.raw := by simp only [rawCut]; omega
  obtain ⟨shUpper, nfrac⟩ := stream_facts floor tight (le_refl g.pp) (ppK.trans KE) Eqq
    (by rw [rpp]; omega) (by rw [rE]; omega)
  obtain ⟨_, nfrac2⟩ := stream_facts floor tight ppK KE Eqq
    (by simp only [rawCut]; omega) (by rw [rE]; omega)
  have nf : ¬ (ctxR s.val).IsFrac (seg g.X Z.length E) := nfrac2 (by omega)
  have e0 : g.X = (P ++ u ++ D) ++ g.X.drop g.pp := by
    calc g.X = P ++ u ++ S := on.1.1
      _ = _ := by rw [tail]; simp only [List.append_assoc]
  have takepp : g.X.take g.pp = P ++ u ++ D := by
    have h := congrArg (List.take g.pp) e0
    rw [List.take_left' (by simp only [List.length_append]; omega)] at h
    exact h
  have Xl : E ≤ g.X.length := by omega
  have hY : g.X = (P ++ u) ++ D ++ seg g.X g.pp Z.length ++ seg g.X Z.length E ++ g.X.drop E := by
    calc g.X = g.X.take E ++ g.X.drop E := (List.take_append_drop _ _).symm
      _ = (g.X.take g.pp ++ seg g.X g.pp Z.length ++ seg g.X Z.length E) ++ g.X.drop E := by
          rw [take_seg' g.X ppK (by omega), take_seg' g.X KE Xl]
      _ = _ := by rw [takepp]
  have farX := succ_beyond s.val floor hY HX on.1 (S47.side_short ax side)
    (by rw [GapMid.seg_append g.X ppK KE (by omega)]; exact shUpper) nf
  have farX' : ∀ q, succOf P.length (TState.ofWord (ctxR s.val) 58 g.X).labels = some q →
      Z.length ≤ q := by
    intro q su
    have := farX q su
    simp only [List.length_append, GapMid.length_seg g.X ppK (by omega)] at this
    omega
  refine ⟨Wb, Or.inl ⟨?_, iso_of_far s.val floor hX2 hZdef sep hd HX on.1 hu farX', ?_⟩⟩
  · have sh := shared_guard_end11 s.val floor (X := Z) (R := t ++ (c.sideR ++ c.armR))
      (R' := t ++ r) hZdef sep hd (by rw [← hX2]; exact HX) (by rw [← hW2]; exact HW)
      (by rw [← hX2]; exact on.1) hu
    rw [← hX2, ← hW2] at sh
    exact sh
  · have msep : (ctxR s.val).Sep w.mark :=
      ⟨GapMid.pw (w.a₀ ++ w.a₁) 11, w.a₀ ++ w.a₁, pat.root, ⟨11, List.infix_refl _⟩, pat.pow,
        by rw [length_pw]; exact le_rfl⟩
    obtain ⟨t', ht'⟩ := mF
    have pre : U ++ w.mark <+: f.W :=
      ⟨t' ++ GapMid.pw d 11 ++ (t ++ r), by rw [hW2, hZdef, ← ht']; simp only [List.append_assoc]⟩
    exact near_of_pre s.val floor pre msep HW occW hu (fun q su => by
      obtain ⟨h1, h2⟩ := wsucc q su
      exact ⟨by rw [List.length_append]; omega, h2⟩)

end BurnsideOdd.LayoutOrdinary
