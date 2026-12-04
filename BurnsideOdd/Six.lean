import BurnsideOdd.Cnt7D

namespace BurnsideOdd.Six

open RankCtx Ind S71 S71b S71c S71d L510 GapMid

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem dead_image_small (hτ : 5 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {E : ℕ ≃ ℕ}
    (H : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {x : ℕ} (hx : CertM.LiveT T X x) (hd : ¬ CertM.LiveAT T X x)
    {w : Wd m} (ow : OccAt (RankR.ctxR T) (5 * τ + 3)
      (RankR.canRw T (RankR.tieCR T) X) (E x) w) :
    ∃ a ∈ (RankR.ctxR T).Root, FracPower a w ∧ w.length < (9 * τ + 5) * a.length := by
  classical
  have hC := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X := TurnProp.runWordHypR_of_scan T (by omega) hn (RankR.tieCR T) hX
  have HX := HR.self
  have hY := HX.sysAx hC
  have hQ := HX.sysQuant hC
  have cfg := SideSys.canCfg_cfg hY (RankR.thr n τ) RankR.mSeq (RankR.tieCR T X)
  have hkeep := (CorrT.liveT_not_liveA T (by omega) hn hX hx hd).1
  obtain ⟨P,S,hl,hP⟩ := ow
  obtain ⟨_,l,kk,r,a,ew,occ⟩ := TState.ofWord_occ_of_long hC HR.canR hl
  obtain ⟨-,ha,hfa,-⟩ := occAux_data _ _ _ occ
  have side : (TState.ofWord (RankR.ctxR T) (5*τ+3) (RankR.canRw T (RankR.tieCR T) X)).Side
      (RankR.ctxR T) [] (E x) w a.length := by
    rw [← hP, TState.side_of_not_mem (by simp)]
    exact ⟨P,l,kk,r,S,a,occ,ew,rfl⟩
  have full := (H.1.side [] List.nodup_nil (by simp) x hx w a.length).mpr (by simpa using side)
  rw [List.take_length, CertM.sdiff_nil_right] at full
  change ¬ (_ ∧ _) at hd
  have fail := not_and.mp hd hx.1
  push Not at fail
  obtain ⟨δ,nd,sub,z,b,hz,hshort⟩ := fail
  have width := hQ.two hx.1 cfg.1 nd cfg.2 (fun i hi => cfg.2 i (sub i hi))
    ⟨fun h => (hkeep h).elim, fun h => (hkeep (sub x h)).elim⟩ full hz
  have eq := (hY.root hx.1 cfg.1 nd full hz).1
  rw [← eq] at hshort
  rw [RankR.ctxR_S, RankR.ctxR_τ] at width
  refine ⟨a, ha, ?_, ?_⟩
  · simpa only [← ew] using hfa
  · nlinarith only [width, hshort]

private theorem cut_depth (hC : (RankR.ctxR T).Axioms) (hτ : 1 ≤ τ)
    {X P s R w₂ w₃ a : Wd m} {c₂ c₃ : ℕ} (split : X = P ++ s ++ R)
    (bit : P719a.SideBitC (RankR.ctxR T) s)
    (o₂ : OccAt (RankR.ctxR T) (5*τ+3) X c₂ w₂)
    (o₃ : OccAt (RankR.ctxR T) (5*τ+3) X c₃ w₃) (lt : c₂ < c₃)
    (covered : P.length ≤ c₂ + w₂.length)
    (ha : a ∈ (RankR.ctxR T).Root) (hf : FracPower a w₃) :
    P.length + s.length < c₃ + (2*τ+1)*a.length := by
  obtain ⟨b,hb,fb,-⟩ := o₂.root
  obtain ⟨a',ha',hf',long⟩ := o₃.root
  have th : ((RankR.ctxR T).τ + 1) * a'.length ≤ w₃.length := by
    rw [RankR.ctxR_τ]
    exact le_trans (Nat.mul_le_mul_right _ (by omega)) long
  rw [← hC.root_length_eq ha' ha hf' hf th] at long
  have ov := o₂.overlap hC o₃ lt hb fb ha hf
  rw [RankR.ctxR_τ] at ov
  have m := Nat.mul_le_mul_left (τ+1) (Nat.min_le_right b.length a.length)
  have d : P.length < c₃ + (τ+1)*a.length := by omega
  have pos := (hC.root_primitive _ ha).length_pos
  have t := Nat.mul_pos hτ pos
  have gap : (2*τ+1)*a.length = (τ+1)*a.length + τ*a.length := by ring
  have big := Nat.mul_le_mul_right a.length (show 2*τ+1 ≤ 5*τ+3 by omega)
  by_contra! far
  rw [gap] at far big
  apply side_piece T hC split bit o₃ ha hf pos hτ (i := max c₃ P.length)
  all_goals omega

private theorem not_near_top (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n)
    (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo k)
    (dec : Wd m → Wd m → Dec10 m)
    {X P s R B w₂ w₃ a : Wd m} {c₂ c₃ : ℕ} (split : X = P ++ s ++ R)
    (bit : P719a.SideBitC (RankR.ctxR T) s)
    (can : B ∈ (RankR.rankData T (RankR.tieCR T) dec).Can) (sub : R <:+: B)
    (o₂ : OccAt (RankR.ctxR T) (5*τ+3) X c₂ w₂)
    (o₃ : OccAt (RankR.ctxR T) (5*τ+3) X c₃ w₃) (lt : c₂ < c₃)
    (covered : P.length ≤ c₂ + w₂.length)
    (ha : a ∈ (RankR.ctxR T).Root) (hf : FracPower a w₃) :
    w₃.length + (13*τ+6)*a.length ≤ n*a.length := by
  have hC := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have depth := cut_depth T hC (by omega) split bit o₂ o₃ lt covered ha hf
  have H := N37.hyp_tieCRB T hτ (by omega) hodd hT
  rw [N37.S.RankR.Can_eq_range T (RankR.tieCR T) dec H] at can
  obtain ⟨Y,rfl⟩ := can
  have canB := H.lem519 _ (H.lam_mu (H.lamForm_spec Y).1)
  by_cases start : c₃ ≤ P.length + s.length
  swap
  · have inside : w₃ <:+: R := by
      have late := TurnProp.win_in (show X = (P ++ s) ++ R ++ [] by simpa using split)
        (i := c₃) (L := w₃.length) (by rw [List.length_append]; omega)
        (by have := congrArg List.length split; have := o₃.end_le
            simp only [List.length_append] at *; omega)
      rwa [o₃.win] at late
    have bound := canB.2 a ha _ (inside.trans sub) hf
    change (w₃.length : ℚ) ≤ ((n : ℚ)/2 + 3*(τ : ℚ)+1)*a.length at bound
    have sz : 2*w₃.length ≤ (n+6*τ+2)*a.length := by
      exact_mod_cast (show (2:ℚ)*w₃.length ≤ ((n:ℚ)+6*τ+2)*a.length by linarith)
    have nbd := Nat.mul_le_mul_right a.length hn
    nlinarith only [sz, nbd]
  let t := P.length + s.length
  let l := c₃ + w₃.length - t
  have stop := o₃.end_le
  have lenX := congrArg List.length split
  simp only [List.length_append] at lenX
  have lbd : t + l ≤ X.length := by dsimp [l,t]; omega
  have ps : (P ++ s).length = t := List.length_append
  have subR : win X t l <:+: R := by
    apply TurnProp.win_in (show X = (P ++ s) ++ R ++ [] by simpa using split)
    · rw [ps]
    · rw [ps]; dsimp [t] at lbd ⊢; omega
  by_cases hit : t ≤ c₃ + w₃.length
  · have subw : win X t l <:+: w₃ := by
      obtain ⟨U,V,hUV,ep⟩ := o₃
      apply TurnProp.win_in hUV.1
      · rwa [ep]
      · rw [ep]; dsimp [l]; omega
    have rb := canB.2 a ha _ (subR.trans sub) (S71.fracPower_infix hf subw)
    rw [win_length lbd] at rb
    change (l : ℚ) ≤ ((n : ℚ)/2 + 3*(τ : ℚ)+1)*a.length at rb
    have hl : w₃.length ≤ l + (2*τ+1)*a.length := by dsimp [l,t]; omega
    have hq : 2*l ≤ (n+6*τ+2)*a.length := by
      exact_mod_cast (show (2:ℚ)*l ≤ ((n:ℚ)+6*τ+2)*a.length by linarith)
    have nbd := Nat.mul_le_mul_right a.length hn
    nlinarith only [hq, hl, nbd]
  · have hl : w₃.length ≤ (2*τ+1)*a.length := by dsimp [t] at hit; omega
    have nbd := Nat.mul_le_mul_right a.length hn
    nlinarith only [hl, nbd]

theorem distinct_images (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) (hodd : n % 2 = 1)
    (hT : T.toTower.RelSpecUpTo k) (dec : Wd m → Wd m → Dec10 m)
    {X P s R B w₂ : Wd m} {c₂ c₃ x : ℕ} (split : X = P ++ s ++ R)
    (bit : P719a.SideBitC (RankR.ctxR T) s)
    (can : B ∈ (RankR.rankData T (RankR.tieCR T) dec).Can) (sub : R <:+: B)
    (o₂ : OccAt (RankR.ctxR T) (5*τ+3) X c₂ w₂)
    (lt : c₂ < c₃)
    (covered : P.length ≤ c₂ + w₂.length)
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {E : ℕ ≃ ℕ}
    (H : CorrT.CorrT (RankR.ctxR T) (5*τ+3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    (turn : c₃ ∈ turnedX T X) (next : succOf c₃ (labsX T X) = some x)
    (hx : CertM.LiveT T X x) (hd : ¬ CertM.LiveAT T X x)
    {u v : Wd m}
    (ou : OccAt (RankR.ctxR T) (5*τ+3) (RankR.canRw T (RankR.tieCR T) X) (E c₃) u)
    (ov : OccAt (RankR.ctxR T) (5*τ+3) (RankR.canRw T (RankR.tieCR T) X) (E x) v) :
    u ≠ v := by
  rintro rfl
  obtain ⟨a,ha,fa,small⟩ := dead_image_small T hτ (by omega) hX H hx hd ov
  obtain ⟨j,hj,eq⟩ := List.getElem_of_mem turn
  have pos : (turnedX T X).getD j 0 = c₃ := (CanAlt.getD_lt _ hj).trans eq
  obtain ⟨q₀,Bk,ad,stage,_⟩ := FloorWide.W.N37.W.CertQ.altRunExistsQ T hτ (by omega) hX
  have hC := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HX := wordHyp_Z T hτ (by push_cast; linarith) hX
  have sorted := TState.ofWord_sorted hC HX
  have tx := CertM.succOf_lt_le _ sorted next
  have live : ∀ z ∈ turnedX T X, CertM.LiveT T X z := fun z hz =>
    CorrT.liveAT_live T hC HX (CorrT.liveAT_turned T (by omega) (by omega) hX hz)
  have keep := (CorrT.liveT_not_liveA T (by omega) (by omega) hX hx hd).1
  have uncut : (Bk j).ℓ = ((Bk j).D ++ (Bk j).v ++ (Bk j).E).length := by
    rcases FloorWide.W.N37.W.GapMid.blk_cut_or_uncut T hτ hn hX ad hj with cut | eq'
    · exfalso
      apply FloorWide.W.N37.W.GapMid.cut_gap_empty T hτ hn hX ad stage H hj cut ov
      · rw [pos]; exact H.1.mono _ _ (live _ turn) hx tx.1
      · intro hj'
        have mem := CertP.getD_mem hj'
        have later := CertP.getD_lt_getD (canCfgW_sorted hC HX _ _ _)
          (Nat.lt_succ_self j) hj'
        rw [pos] at later
        have le := tx.2 _ (turned_mem_labels T mem) later
        exact H.1.mono _ _ hx (live _ mem) (lt_of_le_of_ne le (fun e => keep (e ▸ mem)))
    · exact eq'
  obtain ⟨w,b,ow,hb,fb,top⟩ := FloorWide.W.N37.W.N38.img_small_near_top T hτ hn hX ad stage H hj
    uncut (pos.symm ▸ ou) ha fa small
  rw [pos] at ow
  exact (not_lt_of_ge (not_near_top T hτ hn hodd hT dec split bit can sub o₂ ow lt covered hb fb)) top

end BurnsideOdd.Six
