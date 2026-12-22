import BurnsideOdd.Tau10.RowAssembly_row

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind S71 S71b S71c S71d GapMid

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}

variable {W u h v c : Wd m} {z i q : ℕ}

theorem intervening_high (ax : (ctxR T).Axioms)
    (guard : OccAt (ctxR T) 53 W z u) (site : OccAt (ctxR T) 53 W i h)
    (seam : OccAt (ctxR T) 53 W q v) (left : z < i) (right : i < q)
    (disjoint : z+u.length ≤ q)
    (gap : S47.Short (ctxR T) 32 (win W (z+u.length) (q-(z+u.length))))
    (hc : c∈(ctxR T).Root) (fc : FracPower c h) (big : 53*c.length≤h.length) :
    i < z+u.length ∧ q < i+h.length ∧ 31*c.length < q-(z+u.length) ∧ h.length < 54*c.length := by
  obtain ⟨g,hg,fg,_⟩ := guard.root
  obtain ⟨a,ha,fa,_⟩ := seam.root
  have ol := guard.overlap ax site left hg fg hc fc
  have orr := site.overlap ax seam right hc fc ha fa
  rw [ctxR_τ] at ol orr
  have ml := Nat.mul_le_mul_left 11 (Nat.min_le_right g.length c.length)
  have mr := Nat.mul_le_mul_left 11 (Nat.min_le_left c.length a.length)
  have ord := guard.lt_end ax (by change 11≤53; decide) site left
  have endW := seam.end_le
  let b := max i (z+u.length)
  let e := min q (i+h.length)
  have bounds : b≤e ∧ e≤W.length := by dsimp [b,e]; omega
  have ingap := win_sub W (i:=z+u.length) (l:=q-(z+u.length)) (j:=b) (m:=e-b)
    (by dsimp [b]; omega) (by dsimp [b,e]; omega) (by omega)
  have inocc := win_sub W (i:=i) (l:=h.length) (j:=b) (m:=e-b)
    (by dsimp [b]; omega) (by dsimp [b,e]; omega) site.end_le
  rw [site.win] at inocc
  have sh := gap c hc _ ingap (S47.frac_sub fc inocc)
  rw [win_length (by omega)] at sh
  dsimp [b,e] at sh
  omega

theorem intervening_unique (ax : (ctxR T).Axioms)
    (guard : OccAt (ctxR T) 53 W z u) (seam : OccAt (ctxR T) 53 W q v)
    (disjoint : z+u.length ≤ q)
    (gap : S47.Short (ctxR T) 32 (win W (z+u.length) (q-(z+u.length))))
    {i₁ i₂ : ℕ} {h₁ h₂ : Wd m} (s₁ : OccAt (ctxR T) 53 W i₁ h₁)
    (s₂ : OccAt (ctxR T) 53 W i₂ h₂) (l₁ : z < i₁) (r₁ : i₁<q) (l₂ : z < i₂) (r₂ : i₂<q) :
    i₁=i₂ := by
  obtain ⟨c,hc,fc,bc⟩ := s₁.root
  obtain ⟨d,hd,fd,bd⟩ := s₂.root
  have a := intervening_high ax guard s₁ seam l₁ r₁ disjoint gap hc fc bc
  have b := intervening_high ax guard s₂ seam l₂ r₂ disjoint gap hd fd bd
  rcases lt_trichotomy i₁ i₂ with lt|eq|gt
  · have ov := s₁.overlap ax s₂ lt hc fc hd fd
    rw [ctxR_τ] at ov
    have := Nat.mul_le_mul_left 11 (Nat.min_le_right c.length d.length)
    omega
  · exact eq
  · have ov := s₂.overlap ax s₁ gt hd fd hc fc
    rw [ctxR_τ] at ov
    have := Nat.mul_le_mul_left 11 (Nat.min_le_right d.length c.length)
    omega

end BurnsideOdd.TenRows.SlackRows
