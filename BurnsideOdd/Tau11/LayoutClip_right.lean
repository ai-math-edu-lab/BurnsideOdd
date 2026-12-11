import BurnsideOdd.Tau11.LayoutClip_core
import BurnsideOdd.LayLargeF

namespace BurnsideOdd.LayoutClip
open AssemblyGeometry RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls LayoutCuts LayoutOrdinary

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)} {w : AssemblyGeometry.Window s}
  {g : ProductCuts w} {A B : Wd m}

def EntryR (g : ProductCuts w) (j : ℕ) : Prop :=
  ∀ i v, OccAt (ctxR s.val) 58 (inverseWord s g.X) i v →
    i < g.X.length - (g.pp + (w.q + 11*w.V.length - g.raw)) →
    i + v.length < g.X.length - (g.pp + (w.q + 11*w.V.length - g.raw)) + 2*w.V.length →
    i + v.length ≤ g.X.length - (g.pp + (markStart w (j+5) - g.raw) + w.mark.length)

theorem entryR_of_three {j : ℕ} (hraw : g.raw ≤ markStart w (j+5))
    (hs : w.q + 11*w.V.length ≤ g.rawEnd)
    (h7 : markStart w (j+7) + w.mark.length ≤ w.q + 11*w.V.length) : EntryR g j := by
  intro i v _ _ he
  obtain ⟨pq,qX,_,_⟩ := raw_coordinates g
  have hrE : g.rawEnd = g.raw + (g.qq - g.pp) := rfl
  have e : markStart w (j+7) = markStart w (j+5) + 2*w.V.length := by
    simp only [markStart, Nat.add_mul]; omega
  omega

set_option maxHeartbeats 2000000 in
theorem right_clip (odd : n%2=1) (floor : 413 ≤ n) (tight : Tight s.val w.V)
    (c : LayoutCuts.Seam g A B) (pos : c.Positioned) {j : ℕ} (pa : PosAt c j)
    (hraw : g.raw ≤ markStart w j)
    (cr : rawCut g c.e < w.q + 11*w.V.length ∧ w.q + 11*w.V.length < g.rawEnd)
    (m5 : markStart w (j+5) + w.mark.length ≤ w.q + 11*w.V.length)
    (f : FactorTurn s (inverseWord s B) (inverseWord s c.S) (inverseWord s c.y) c.reflectedRoot)
    {P u S : Wd m} (on : Turned s.val (tieCR s.val) g.X P u S) (hqq : g.qq ≤ P.length)
    (entry : EntryR g j) :
    ClipRest s (inverseWord s g.X) f.W (commonR c) (inverseWord s S) := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨lo,hi,start,stop,sp0,sp1,dz2,s2,sp3,sp4⟩ := pa
  obtain ⟨ld,dp,pe,_⟩ := c.recut_lengths
  obtain ⟨pq,qX,_,_⟩ := raw_coordinates g
  have pat := Loc4.patD_rotV s.val ax w.pre.2.1 w.pre.2.2.1
  have fits := pat.w_le
  rw [List.length_rotate] at fits
  change w.mark.length ≤ w.V.length at fits
  have apos := (ax.root_primitive _ pat.root).length_pos
  have z2 : markStart w (j+2) = markStart w j + 2*w.V.length := by
    simp only [markStart, Nat.add_mul]; omega
  have z4 : markStart w (j+4) = markStart w j + 4*w.V.length := by
    simp only [markStart, Nat.add_mul]; omega
  have z5 : markStart w (j+5) = markStart w j + 5*w.V.length := by
    simp only [markStart, Nat.add_mul]; omega
  simp only [rawCut] at sp0 sp1 dz2 s2 sp3 sp4 cr
  have hrE : g.rawEnd = g.raw + (g.qq - g.pp) := rfl
  have hPX := congrArg List.length on.1.1
  simp only [List.length_append] at hPX
  unfold EntryR at entry
  obtain ⟨x4, hx4⟩ : ∃ x, x = g.pp + (markStart w (j+4) - g.raw) := ⟨_, rfl⟩
  obtain ⟨x5, hx5⟩ : ∃ x, x = g.pp + (markStart w (j+5) - g.raw) := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x, x = g.pp + (markStart w (j+2) - g.raw) := ⟨_, rfl⟩
  obtain ⟨x0, hx0⟩ : ∃ x, x = g.pp + (markStart w j - g.raw) := ⟨_, rfl⟩
  obtain ⟨xs, hxs⟩ : ∃ x, x = g.pp + (w.q + 11*w.V.length - g.raw) := ⟨_, rfl⟩
  rw [← hx5, ← hxs] at entry
  have m4 : seg g.X x4 (x4+w.mark.length) = w.mark := by
    rw [raw_word g (by omega) (by omega) (by omega)]
    have e1 : rawCut g x4 = markStart w (j+4) := by simp only [rawCut]; omega
    have e2 : rawCut g (x4+w.mark.length) = markStart w (j+4) + w.mark.length := by
      simp only [rawCut]; omega
    rw [e1, e2]; exact grid_word w (j+4) (by omega)
  have m5w : seg g.X x5 (x5+w.mark.length) = w.mark := by
    rw [raw_word g (by omega) (by omega) (by omega)]
    have e1 : rawCut g x5 = markStart w (j+5) := by simp only [rawCut]; omega
    have e2 : rawCut g (x5+w.mark.length) = markStart w (j+5) + w.mark.length := by
      simp only [rawCut]; omega
    rw [e1, e2]; exact grid_word w (j+5) m5
  obtain ⟨L1,R1,hJ⟩ := pat.pow
  change L1 ++ GapMid.pw (w.a₀ ++ w.a₁) 11 ++ R1 = w.mark at hJ
  have hl : L1.length + (GapMid.pw (w.a₀ ++ w.a₁) 11).length + R1.length = w.mark.length := by
    rw [← hJ]; simp only [List.length_append]
  have hpw : (GapMid.pw (w.a₀ ++ w.a₁) 11).length = 11 * (w.a₀ ++ w.a₁).length := length_pw _ _
  obtain ⟨o4, ho4⟩ : ∃ y, y = x4 + L1.length := ⟨_, rfl⟩
  obtain ⟨e4, he4⟩ : ∃ y, y = o4 + 11*(w.a₀ ++ w.a₁).length := ⟨_, rfl⟩
  have splitJ := GapMid.seg_split g.X L1 (GapMid.pw (w.a₀ ++ w.a₁) 11 ++ R1)
    (show x4 ≤ x4+w.mark.length by omega) (by omega) (by rw [m4, ← hJ, List.append_assoc])
  rw [← ho4] at splitJ
  have splitP := GapMid.seg_split g.X (GapMid.pw (w.a₀ ++ w.a₁) 11) R1
    (show o4 ≤ x4+w.mark.length by omega) (by omega) splitJ.2
  have power : seg g.X o4 e4 = GapMid.pw (w.a₀ ++ w.a₁) 11 := by
    have := splitP.1; rwa [hpw, ← he4] at this
  have N2 : o4 ≤ e4 := by omega
  have N3 : e4 ≤ x5 := by omega
  have N3' : e4 ≤ x5 + w.mark.length := by omega
  have N5 : x5 + w.mark.length ≤ g.qq := by omega
  have N5' : x5 ≤ x5 + w.mark.length := by omega
  have Ne4X : e4 ≤ g.X.length := by omega
  have N5X : x5 + w.mark.length ≤ g.X.length := by omega
  have N8 : c.d ≤ o4 := by omega
  have NdX : c.d ≤ g.X.length := by omega
  have No4X : o4 ≤ g.X.length := by omega
  have Nd2 : c.d ≤ x2 := by omega
  have Npp0 : g.pp ≤ x0 := by omega
  have Nsq : xs ≤ g.qq := by omega
  have NS : S.length < g.X.length - o4 := by omega
  have NZE : g.X.length - o4 + 2*w.V.length ≤ g.X.length - x2 := by omega
  have NQE : g.X.length - xs + 2*w.V.length ≤ g.X.length - x2 := by omega
  have NEE : g.X.length - x2 ≤ g.X.length - x0 := by omega
  have Nr0 : w.q ≤ rawCut g x0 := by simp only [rawCut]; omega
  have Nrs : rawCut g xs ≤ w.q + 11*w.V.length := by simp only [rawCut]; omega
  have Nx0s : x0 ≤ xs := by omega
  have dropo4 : g.X.drop o4 = seg g.X o4 e4 ++ seg g.X e4 (x5 + w.mark.length) ++
      g.X.drop (x5 + w.mark.length) := by
    have t1 := take_seg' g.X N2 Ne4X
    have t2 := take_seg' g.X N3' N5X
    have h := (List.take_append_drop (x5 + w.mark.length) g.X)
    rw [← t2, ← t1] at h
    have h' := (List.take_append_drop o4 g.X).trans h.symm
    simp only [List.append_assoc] at h'
    have := List.append_cancel_left h'
    simpa only [List.append_assoc] using this
  have dropd : g.X.drop c.d = (g.X.take o4).drop c.d ++ g.X.drop o4 := by
    conv_lhs => rw [← List.take_append_drop o4 g.X]
    rw [List.drop_append_of_le_length (by rw [List.length_take]; exact le_min N8 NdX)]
  have seg5 : seg g.X e4 (x5 + w.mark.length) = seg g.X e4 x5 ++ w.mark := by
    rw [← GapMid.seg_append g.X N3 N5' N5X, m5w]
  clear sp0 sp1 dz2 s2 sp3 sp4 z2 z4 z5 hl hpw lo hi start stop ld dp pe hx4 ho4 he4
  have iwl (x : Wd m) : (inverseWord s x).length = x.length := winv_length _ _
  have iwa (x y : Wd m) : inverseWord s (x ++ y) = inverseWord s y ++ inverseWord s x :=
    winv_append _ _ _
  obtain ⟨U, hU⟩ : ∃ U, U = inverseWord s (g.X.drop (x5 + w.mark.length)) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = inverseWord s (seg g.X e4 (x5 + w.mark.length)) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = inverseWord s (w.a₀ ++ w.a₁) := ⟨_, rfl⟩
  have droot : d ∈ (ctxR s.val).Root := by rw [hd]; exact ax.root_inv _ pat.root
  have dpow : GapMid.pw d 11 = inverseWord s (seg g.X o4 e4) := by
    rw [hd, power]; exact (GapMid.winv_pw _ _ _).symm
  have hZ : U ++ F ++ GapMid.pw d 11 = inverseWord s (g.X.drop o4) := by
    rw [dropo4, hU, hF, dpow]; simp only [iwa, List.append_assoc]
  have Zlen : (U ++ F ++ GapMid.pw d 11).length = g.X.length - o4 := by
    rw [hZ, iwl, List.length_drop]
  have Ulen : U.length = g.X.length - (x5 + w.mark.length) := by rw [hU, iwl, List.length_drop]
  have Zc : commonR c = (U ++ F ++ GapMid.pw d 11) ++
      inverseWord s ((g.X.take o4).drop c.d) := by
    rw [commonR_eq c, dropd, hZ]; exact iwa _ _
  have markPow : GapMid.pw d 11 <:+: inverseWord s w.mark := by
    have := S47.winv_infix (ctxR s.val).inv
      (show GapMid.pw (w.a₀ ++ w.a₁) 11 <:+: w.mark from ⟨L1, R1, hJ⟩)
    rw [GapMid.winv_pw] at this
    rw [hd]; exact this
  have sepF : (ctxR s.val).Sep F := by
    refine ⟨GapMid.pw d 11, d, droot, ⟨11, List.infix_refl _⟩, ?_, by rw [length_pw]; exact le_rfl⟩
    rw [hF, seg5, iwa (seg g.X e4 x5) w.mark]
    exact markPow.trans (List.prefix_append _ _).isInfix
  have cRlen : (commonR c).length = g.X.length - c.d := by
    rw [commonR_eq c, iwl, List.length_drop]
  refine ⟨U, F, d, ⟨_, Zc.symm⟩, sepF, droot, ?_, ?_⟩
  · rw [iwl, Zlen]; exact NS
  obtain ⟨r, hW⟩ := right_common c odd floor tight pos f
  have segI : ∀ a b, a ≤ b → b ≤ g.X.length →
      seg (inverseWord s g.X) a b = inverseWord s (seg g.X (g.X.length - b) (g.X.length - a)) := by
    intro a b hab hb
    exact LayLarge.seg_winv _ _ hab hb
  have core := clip_core (C := ctxR s.val) (θ := 58) (by decide) (commonR_X c) hW
    (Q := g.X.length - xs) (E := g.X.length - x0) (E' := g.X.length - x2) (v := w.V.length)
    (U := U) (Z := U ++ F ++ GapMid.pw d 11)
    (by rw [cRlen]; omega) NEE (by rw [Zlen]; exact NZE) NQE
    (fun a b h1 h2 h3 => by
      rw [segI a b h2 (by omega)]
      exact short_winv ax (stream_facts floor tight (by omega) (by omega) (by omega)
        (by simp only [rawCut] at Nr0 ⊢; omega) (by simp only [rawCut] at Nrs ⊢; omega)).1)
    (fun a b h1 h2 h3 => by
      rw [segI a b (by omega) (by omega)]
      exact notFrac_winv ax ((stream_facts floor tight (by omega) (by omega) (by omega)
        (by simp only [rawCut] at Nr0 ⊢; omega) (by simp only [rawCut] at Nrs ⊢; omega)).2
        (by omega)))
    (fun i v o h1 h2 => by rw [Ulen]; exact entry i v o h1 h2)
  exact core

end BurnsideOdd.LayoutClip
