import BurnsideOdd.CoreBroad
import BurnsideOdd.SpBroadD
import BurnsideOdd.New6D

namespace BurnsideOdd.CoreBroad

section Alt
open RankCtx Ind S71 S71b S71c S71d L510 CanAlt GapMid WinLow Align

def AltLeftSides (m n τ : ℕ) : Prop :=
  ∀ {k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool) {W : Wd m},
    (RankR.ctxR T).Axioms → (RankR.ctxR T).WordHyp (5 * τ + 3) W →
    ∃ (q₀ : ℕ) (Bk : ℕ → Blk (Fin m × Bool)),
      RankR.canRw T tieW W = altWord W q₀ Bk
        ((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).length ∧
      (∀ j, j < ((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).length →
        BlkOK (RankR.ctxR T) (5 * τ + 3) W
          (((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).getD j 0) (Bk j)) ∧
      (∀ j, j + 1 < ((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).length →
        ∀ P x k y S b, (TState.ofWord (RankR.ctxR T) (5 * τ + 3) W).Occ (RankR.ctxR T)
          (((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).getD (j + 1) 0)
            P x k y S b →
          (Bk j).q ≤ (P ++ x).length) ∧
      (((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).length = 0 →
        q₀ = W.length) ∧
      (0 < ((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).length →
        (Bk (((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).length - 1)).q =
          W.length ∧
        ∀ P x k y S b, (TState.ofWord (RankR.ctxR T) (5 * τ + 3) W).Occ (RankR.ctxR T)
          (((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).getD 0 0)
            P x k y S b →
          q₀ ≤ (P ++ x).length ∧ ∃ D₁, (RankR.ctxR T).Side D₁ ∧ W.take q₀ ++ D₁ = P) ∧
      (∀ j, j + 1 < ((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).length →
        ∀ P x k y S b, (TState.ofWord (RankR.ctxR T) (5 * τ + 3) W).Occ (RankR.ctxR T)
          (((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW W) W).getD (j + 1) 0)
            P x k y S b →
          (Bk j).p < P.length → (Bk j).q ≤ P.length ∧ SideBit T (S71d.seg W (Bk j).q P.length))

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)
  (dec : Wd m → Wd m → Dec10 m)

end Alt

section Old
open RankCtx RankR Ind S71 S71b S71c L510 GapMid L718 RunCls Loc4 Inert

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

private theorem cBroad_no_later {V Z P u S E : Wd m} {pp cut kr : ℕ}
    (ax : (ctxR T).Axioms) (nr : NonRoot T V) (ht : Tight T V)
    (occ : (ctxR T).LongOcc (5*τ+3) Z P u S)
    (side : (ctxR T).Side E) (old : S71d.seg Z (P.length+u.length) pp = E)
    (pc : pp ≤ Z.length) (period : FracPower (V.rotate kr) (S71d.seg Z pp cut))
    {i : ℕ} {v : Wd m} (vi : OccAt (ctxR T) (5*τ+3) Z i v)
    (pi : P.length < i) (endv : i+v.length ≤ cut) : False := by
  obtain ⟨c,hc,fc,big⟩ := vi.root
  have hi := vi.end_le
  have pocc : OccAt (ctxR T) (5*τ+3) Z P.length u := ⟨_,_,occ,rfl⟩
  obtain ⟨a,ha,fa,_⟩ := pocc.root
  have ov := pocc.overlap ax vi pi ha fa hc fc
  have lim := Nat.mul_le_mul_left (τ+1) (Nat.min_le_right a.length c.length)
  rw [ctxR_τ] at ov
  obtain ⟨Q,R,vq,hq⟩ := vi
  have eq := S71d.seg_eq (L := Z) vq.1 hq.symm (by rw [hq] : i+v.length = Q.length+v.length)
  have sd := CanAlt.frac_in_side ax side hc
    (S71.fracPower_infix fc (eq ▸ S71d.seg_sub Z (Nat.le_max_left i (P.length+u.length))
      (Nat.min_le_right pp (i+v.length))))
    (old ▸ S71d.seg_sub Z (Nat.le_max_right i (P.length+u.length)) (Nat.min_le_left pp (i+v.length)))
  have tailFrac : FracPower c (S71d.seg Z (max i pp) (i+v.length)) := by
    apply S71.fracPower_infix fc
    conv_rhs => rw [← eq]
    exact S71d.seg_sub Z (Nat.le_max_left i pp) le_rfl
  have tail : (S71d.seg Z (max i pp) (i+v.length)).length < (τ+2)*c.length := by
    by_contra! large
    exact not_tight_of_frac T ax nr.1 (fun h => nr.2.2.2 ((mem_root T).1 h)) kr hc
      (S71.fracPower_infix period (S71d.seg_sub Z (Nat.le_max_right i pp) endv))
      tailFrac large ht
  rw [S71d.length_seg _ ((Nat.min_le_left ..).trans pc),ctxR_S] at sd
  rw [S71d.length_seg _ hi] at tail
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at ov lim big tail
  omega

private theorem cBroad_exclude_four (dec : Wd m → Wd m → Dec10 m) (hT : T.toTower.RelSpecUpTo k)
    (hodd : n%2=1) (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {d : ℕ} (hd : 7*τ+4 ≤ d)
    {A Z L V a₀ a₁ G P u S E : Wd m} {kr x pp : ℕ}
    (can : A ∈ (rankData T (tieCR T) dec).Can) (lz : L <+: Z) (la : L <+: A)
    (scan : Z ∈ S47.SCan (ctxR T) ((n : ℚ)-d))
    (nr : NonRoot T V) (ht : Tight T V) (data : R78Data T V a₀ a₁ G kr τ)
    (turn : Turned T (tieCR T) Z P u S) (side : (ctxR T).Side E)
    (old : S71d.seg Z (P.length+u.length) pp = E)
    (pu : P.length+u.length ≤ pp) (px : pp ≤ x)
    (inside : x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length ≤ L.length)
    (spell : S71d.seg Z x (x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length) =
      Pat (V.rotate kr) (w0 a₀ a₁ τ) 3)
    (period : FracPower (V.rotate kr)
      (S71d.seg Z pp (x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length))) : False := by
  let D := Loc4.patD_rotV T (ctxR_std T (by omega) (by omega)).ax nr data
  let Y := V.rotate kr
  let w := w0 a₀ a₁ τ
  let e := x+(Pat Y w 3).length
  have lenZ := lz.length_le
  have lenA := la.length_le
  change e ≤ L.length at inside
  have xe : x < e := by dsimp [e]; rw [length_pat]; have := D.ypos; change 0 < Y.length at this; omega
  have Qz : (Z.take e).length = e := by rw [List.length_take]; omega
  have preX : (Z.take x).length = x := by rw [List.length_take]; omega
  have full := eq_of_seg spell (inside.trans lenZ)
  have word : Z.take e = Z.take x ++ Pat Y w 3 := by
    conv_lhs => rw [full]
    apply List.take_left'; rw [List.length_append,preX]
  have za : Z.take e = A.take e := by
    obtain ⟨Rz,eqz⟩ := lz
    obtain ⟨Ra,eqa⟩ := la
    rw [← eqz,← eqa,List.take_append_of_le_length inside,List.take_append_of_le_length inside]
  have pref : P++u <+: Z.take e := List.prefix_of_prefix_length_le ⟨S,turn.1.1.symm⟩
    (List.take_prefix _ _) (by rw [Qz,List.length_append]; omega)
  obtain ⟨F,eqF⟩ := pref
  have ez : (P++u++F) ++ Z.drop e = Z := by rw [eqF,List.take_append_drop]
  have ea : (P++u++F) ++ A.drop e = A := by rw [eqF,za,List.take_append_drop]
  have es : F++Z.drop e = S := List.append_cancel_left (as := P++u)
    (by simpa only [List.append_assoc] using ez.trans turn.1.1)
  have hκ : ((n : ℚ)-d)+((7*τ+4 : ℕ) : ℚ) ≤ n := by
    have : ((7*τ+4 : ℕ) : ℚ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨HA,fix⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T dec hT hodd hτ hn can
  have key := CoreBroad.compare_fourBroad T hτ hn D (eqF.trans word) (by rw [preX]; omega)
    (ez.symm ▸ GapMid.wordHyp_Z T hτ hκ scan) (ea.symm ▸ HA)
    (by rw [ez,es]; exact turn.1)
    (by
      intro i v vi later ends
      rw [eqF,Qz] at ends
      rw [ez] at vi
      exact cBroad_no_later T (ctxR_std T (by omega) (by omega)).ax nr ht turn.1 side old
        (by omega) period vi later ends.le)
  rw [ez,ea,fix] at key
  exact List.not_mem_nil (key.mp turn.2)

end Old

end BurnsideOdd.CoreBroad
