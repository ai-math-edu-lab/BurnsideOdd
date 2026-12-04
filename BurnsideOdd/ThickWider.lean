import BurnsideOdd.CoreWiderC

namespace BurnsideOdd.ThickWider

open RankCtx S71 S71b S71d

section Pure

variable {α : Type*} {C : RankCtx α}

theorem aligned_pow {M a a₀ : List α} {mm s i l : ℕ} (hil : i + l ≤ mm)
    (hs : seg M s (s + (GapMid.pw a mm ++ a₀).length) = GapMid.pw a mm ++ a₀)
    (hM : s + (GapMid.pw a mm ++ a₀).length ≤ M.length) :
    seg M (s + i * a.length) (s + i * a.length + l * a.length) = GapMid.pw a l := by
  have ew : GapMid.pw a mm ++ a₀ =
      GapMid.pw a i ++ (GapMid.pw a l ++ (GapMid.pw a (mm - i - l) ++ a₀)) := by
    rw [← List.append_assoc, ← List.append_assoc, ← GapMid.pw_add, ← GapMid.pw_add,
      show i + l + (mm - i - l) = mm by omega]
  have hl : (GapMid.pw a mm ++ a₀).length = mm * a.length + a₀.length := by
    rw [List.length_append, GapMid.length_pw]
  have hil' : i * a.length + l * a.length ≤ mm * a.length := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hil
  have es := hs.trans ew
  have s1 := (GapMid.seg_split M _ _ (by omega) hM es).2
  rw [GapMid.length_pw] at s1
  have s2 := (GapMid.seg_split M _ _ (by rw [hl] at hM ⊢; omega) (by omega) s1).1
  rw [GapMid.length_pw] at s2
  exact s2

end Pure

section Mid

open RankR GapMid RunCls

theorem mid_no_two_thick {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))
    (ax : (ctxR T).Axioms) (hτ : 2 ≤ τ) {M V a₀ a₁ G : Wd m} {kr mm : ℕ}
    (form : P719a.MidForm (ctxR T) M) (nr : NonRoot T V)
    (data : R78Data T V a₀ a₁ G kr mm) (thick : 2*τ+1 ≤ mm) :
    ¬ Pat (V.rotate kr) (w0 a₀ a₁ mm) 1 <:+: M := by
  rintro ⟨U,W,eq⟩
  let Y := V.rotate kr
  let w := w0 a₀ a₁ mm
  let a := a₀++a₁
  obtain ⟨A,B,ρ,D,c,word,bd,sA,sB,sD,hc,frac⟩ := form
  have pat : M = U ++ Pat Y w 1 ++ W := eq.symm
  have h := Loc4H.patD1_rotV T ax nr data (by omega)
  have wy : w.length ≤ Y.length := h.base.w_le
  have ap := (ax.root_primitive _ data.1).length_pos
  have wl : w.length = mm * a.length + a₀.length := by
    change (GapMid.pw a mm ++ a₀).length = _
    rw [List.length_append, GapMid.length_pw]
  have yz := congrArg List.length pat
  simp only [List.length_append,length_pat] at yz
  have endR := congrArg List.length word
  simp only [List.length_append] at endR
  have piece0 : seg M U.length (U.length+w.length) = w := by
    have := pat_at h.base.eq (i := 0) (j := 0) (by omega) pat
    simpa only [GapMid.pat_zero, Nat.zero_mul, Nat.add_zero] using this
  have piece1 : seg M (U.length+Y.length) (U.length+Y.length+w.length) = w := by
    have := pat_at h.base.eq (i := 1) (j := 0) (by omega) pat
    simpa only [GapMid.pat_zero, Nat.one_mul] using this
  have pow0 (i l : ℕ) (hil : i + l ≤ mm) :
      seg M (U.length+i*a.length) (U.length+i*a.length+l*a.length) = GapMid.pw a l :=
    aligned_pow hil piece0 (by change U.length + w.length ≤ M.length; omega)
  have pow1 (i l : ℕ) (hil : i + l ≤ mm) :
      seg M (U.length+Y.length+i*a.length) (U.length+Y.length+i*a.length+l*a.length) =
        GapMid.pw a l :=
    aligned_pow hil piece1 (by change U.length + Y.length + w.length ≤ M.length; omega)
  have pwlen : (GapMid.pw a τ).length = τ*a.length := length_pw _ _
  have tpos : 0 < τ*a.length := Nat.mul_pos (by omega) ap
  have cut {F : Wd m} (sf : P719a.SideBitC (ctxR T) F) {p e : ℕ}
      (ef : seg M p e = F) (s : ℕ) (hs : seg M s (s+τ*a.length) = GapMid.pw a τ)
      (lo : p ≤ s) : e < s+τ*a.length := by
    by_contra! hi
    have hit : GapMid.pw a τ <:+: F := ef ▸ hs ▸ seg_sub M lo hi
    rcases sf with rfl | ⟨D',sd,inf⟩
    · have := hit.length_le; simp only [pwlen,List.length_nil] at this
      omega
    · exact side_noPow T ax sd inf data.1 hit
  let l := A.length+B.length
  let r := l+ρ.length
  have eA : seg M 0 A.length = A := by
    simpa using (GapMid.seg_eq (U := []) (M := A) (W := B++ρ++D)
      (by simpa only [List.nil_append,List.append_assoc] using word : M = []++A++(B++ρ++D)))
  have eB : seg M A.length l = B := GapMid.seg_eq (by simpa only [List.append_assoc] using word :
    M = A++B++(ρ++D))
  have eρ : seg M l r = ρ := by
    simpa only [List.length_append,l,r] using (GapMid.seg_eq word : seg M (A++B).length
      ((A++B).length+ρ.length) = ρ)
  have eD : seg M r M.length = D := by
    simpa only [List.length_append,List.length_nil,Nat.add_zero,r,l,endR] using
      (GapMid.seg_eq (W := []) (by simpa using word : M = (A++B++ρ)++D++[]))
  have p00 := pow0 0 τ (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at p00
  have cA := cut sA eA U.length p00 (Nat.zero_le _)
  have e1 : (τ+1)*a.length = τ*a.length + a.length := Nat.succ_mul _ _
  have m2 : 2*(τ*a.length) + a.length ≤ mm*a.length := by
    have := Nat.mul_le_mul_right a.length thick
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at this; exact this
  have bad (p e : ℕ)
      (ll : l ≤ p) (rr : e ≤ r) (pp : U.length ≤ p) (ee : e ≤ U.length+Y.length+w.length)
      (start : p ≤ U.length+Y.length) (stop : U.length+Y.length+(τ+1)*a.length ≤ e)
      (big : Y.length+a.length ≤ e-p) : False := by
    have fr := S71.fracPower_infix frac (eρ ▸ seg_sub M ll rr)
    have fy := S71.fracPower_infix (h.base.frac 1)
      (GapMid.seg_eq pat ▸ seg_sub M pp (by simpa only [length_pat,Nat.add_assoc,Nat.one_mul]
        using ee))
    have p1 := pow1 0 (τ+1) (by omega)
    simp only [Nat.zero_mul, Nat.add_zero] at p1
    have pow : GapMid.pw a (τ+1) <:+: seg M p e := p1 ▸ seg_sub M start stop
    apply Loc4H.no_cross ax (by rw [ctxR_τ]; exact hτ) h.base hc fy fr pow
    rw [S71d.length_seg _ (by omega)]; exact big
  rcases bd with rfl | rfl
  ·
    have i0 : (mm-τ)*a.length + τ*a.length = mm*a.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have i1 : (τ+1)*a.length ≤ (mm-τ)*a.length := Nat.mul_le_mul_right _ (by omega)
    have right : U.length+Y.length+(mm-τ)*a.length < r := by
      by_contra! le
      have p2 := pow1 (mm-τ) τ (by omega)
      have := cut sD eD (U.length+Y.length+(mm-τ)*a.length) p2 le
      omega
    have lA : l = A.length := by simp only [l, List.length_nil, Nat.add_zero]
    apply bad (U.length+τ*a.length) (U.length+Y.length+(mm-τ)*a.length)
      (by omega) right.le (by omega) (by omega) (by omega) (by omega) (by omega)
  ·
    have cB := cut sB eB (U.length+τ*a.length) (pow0 τ τ (by omega)) (by omega)
    have er : r = M.length := by simpa [l,r] using endR.symm
    apply bad (U.length+2*(τ*a.length)) (U.length+Y.length+w.length)
      (by omega) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)

end Mid

end BurnsideOdd.ThickWider
