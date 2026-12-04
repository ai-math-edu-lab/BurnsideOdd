import BurnsideOdd.FinWideD

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.LayLarge

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls

section Words

variable {α : Type*}

theorem seg_winv (inv : α → α) (L : List α) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L.length) :
    S71d.seg (winv inv L) i j = winv inv (S71d.seg L (L.length - j) (L.length - i)) := by
  have e : S71d.seg (winv inv L) i j = (S71d.seg L.reverse i j).map inv := by
    unfold winv S71d.seg; rw [List.map_drop, List.map_take]
  rw [e, S71d.seg_reverse L hij hj]
  rfl

theorem suf_seg {R X : List α} (h : R <:+ X) {k : ℕ} (hk : k ≤ R.length) :
    S71d.seg X (X.length - R.length) (X.length - R.length + k) = R.take k := by
  obtain ⟨X₁, rfl⟩ := h
  apply S71d.seg_eq (P := X₁) (Q := R.drop k)
  · rw [List.append_assoc, List.take_append_drop]
  · simp
  · simp only [List.length_append, List.length_take]; omega

end Words

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem short_winv (hC : (ctxR T).Axioms) {j : ℕ} {p : Wd m} (sp : S47.Short (ctxR T) j p) :
    S47.Short (ctxR T) j (winv (ctxR T).inv p) := by
  intro c hc x hx fx
  have h1 : winv (ctxR T).inv x <:+: p := by
    have := Loc4.winv_inf (ctxR T).inv hx
    rwa [winv_winv hC.inv_inv] at this
  have h2 := sp _ (hC.root_inv c hc) _ h1 (fracPower_winv (ctxR T).inv fx)
  rwa [winv_length, winv_length] at h2

theorem right_exit_false (hC : (ctxR T).Axioms) (hτ : 5 ≤ τ) {Z B B₀ u y S p R P w Q x a z V : Wd m}
    {f xs qq kr : ℕ} (nr : NonRoot T V) (ht : Tight T V)
    (hB : B = B₀ ++ u ++ y ++ S) (hS : S = p ++ R) (hZ : R <:+ Z)
    (sp : S47.Short (ctxR T) τ p)
    (hmax : (ctxR T).MaxOcc P w S) (hw : w = x ++ Q ++ y) (ha : a ∈ (ctxR T).Root)
    (hfw : FracPower a w) (hy : (τ+1) * a.length ≤ y.length)
    (occ : OccAt (ctxR T) (5*τ+3) (winv (ctxR T).inv B) f z)
    (fR : f < R.length) (reach : R.length ≤ f + z.length)
    (per : FracPower (V.rotate kr) (S71d.seg Z xs qq))
    (lo : xs + R.length ≤ Z.length) (hi : Z.length ≤ qq + f) : False := by
  obtain ⟨c, hc, fc, big⟩ := occ.root
  have cpos : 0 < c.length := S47.root_pos hC hc
  have hBl : B.length = B₀.length + u.length + y.length + S.length := by
    rw [hB]; simp only [List.length_append]
  have hSl : S.length = p.length + R.length := by rw [hS, List.length_append]
  have hRZ := hZ.length_le
  have hwB : winv (ctxR T).inv B = winv (ctxR T).inv S ++ winv (ctxR T).inv y ++
      winv (ctxR T).inv u ++ winv (ctxR T).inv B₀ := by
    rw [hB]; simp only [winv_append, List.append_assoc]
  have lwB : (winv (ctxR T).inv B).length = B.length := winv_length _ _
  have before : R.length < f + (τ+2)*c.length := by
    by_contra! hb
    obtain ⟨Pz,Sz,ofr,ef⟩ := occ
    have zseg : S71d.seg (winv (ctxR T).inv B) f (f+z.length) = z :=
      S71d.seg_eq ofr.1 ef.symm (by rw [ef])
    have hq : S71d.seg (winv (ctxR T).inv B) f R.length <:+: z := by
      rw [← zseg]; exact S71d.seg_sub _ le_rfl reach
    have fq : FracPower c (S71d.seg (winv (ctxR T).inv B) f R.length) := S71.fracPower_infix fc hq
    have rB : R <:+ B := ⟨B₀ ++ u ++ y ++ p, by rw [hB, hS]; simp only [List.append_assoc]⟩
    have e1 : S71d.seg (winv (ctxR T).inv B) f R.length =
        winv (ctxR T).inv (S71d.seg B (B.length - R.length) (B.length - f)) := by
      rw [seg_winv _ B fR.le (by omega)]
    have e2 : S71d.seg B (B.length - R.length) (B.length - f) = R.take (R.length - f) := by
      rw [show B.length - f = B.length - R.length + (R.length - f) by omega]
      exact suf_seg rB (by omega)
    have e3 : S71d.seg Z (Z.length - R.length) (Z.length - f) = R.take (R.length - f) := by
      rw [show Z.length - f = Z.length - R.length + (R.length - f) by omega]
      exact suf_seg hZ (by omega)
    rw [e1, e2] at fq
    have fc' := fracPower_winv (ctxR T).inv fq
    rw [winv_winv hC.inv_inv, ← e3] at fc'
    have fY : FracPower (V.rotate kr) (S71d.seg Z (Z.length - R.length) (Z.length - f)) :=
      S71.fracPower_infix per (S71d.seg_sub Z (by omega) (by omega))
    have len : (S71d.seg Z (Z.length - R.length) (Z.length - f)).length = R.length - f :=
      by rw [S71d.length_seg Z (by omega)]; omega
    exact not_tight_of_frac T hC nr.1 (fun h => nr.2.2.2 ((mem_root T).1 h)) kr
      (hC.root_inv c hc) fY fc' (by rw [len, winv_length]; omega) ht
  obtain ⟨w₁, S₂, hA₂, hmax₂⟩ := FinWide.maxOcc_at T hC (A := winv (ctxR T).inv B)
    (A'' := winv (ctxR T).inv S ++ winv (ctxR T).inv y ++ winv (ctxR T).inv u)
    (Ps := winv (ctxR T).inv S) (x := winv (ctxR T).inv y) (t := winv (ctxR T).inv u)
    (w := winv (ctxR T).inv w) (S := winv (ctxR T).inv P)
    (Qy := winv (ctxR T).inv Q ++ winv (ctxR T).inv x)
    (a := winv (ctxR T).inv a)
    ⟨winv (ctxR T).inv B₀, hwB.symm⟩ rfl (hC.maxOcc_winv hmax)
    (by rw [hw]; simp only [winv_append, List.append_assoc])
    (hC.root_inv a ha) (fracPower_winv _ hfw) (by rw [winv_length, winv_length]; exact hy)
  have shp : S47.Short (ctxR T) τ (S71d.seg (winv (ctxR T).inv B) R.length S.length) := by
    rw [seg_winv _ B (by omega) (by omega)]
    have e : S71d.seg B (B.length - S.length) (B.length - R.length) = p := by
      apply S71d.seg_eq (P := B₀ ++ u ++ y) (Q := R)
      · rw [hB, hS]; simp only [List.append_assoc]
      · simp only [List.length_append] at hBl ⊢; omega
      · simp only [List.length_append] at hBl ⊢; omega
    rw [e]; exact short_winv T hC sp
  have she : S47.Short (ctxR T) τ (S71d.seg (winv (ctxR T).inv B) S.length S.length) := by
    intro c' hc' x' hx' _
    have l0 := hx'.length_le
    rw [S71d.length_seg _ (by omega)] at l0
    have : 0 < c'.length := S47.root_pos hC hc'
    have : 0 < τ * c'.length := Nat.mul_pos (by omega) this
    omega
  obtain ⟨yy, -, hyy, lyy⟩ := FinWide.count_mid T hC occ hc fc big before fR (by omega) le_rfl le_rfl
    (by omega) shp she ⟨winv (ctxR T).inv S, w₁, S₂, hA₂, winv_length _ _, hmax₂⟩
  have l0 := hyy.length_le
  rw [S71d.length_seg _ (by omega)] at l0
  have : 0 < τ * c.length := Nat.mul_pos (by omega) cpos
  omega

end BurnsideOdd.LayLarge
