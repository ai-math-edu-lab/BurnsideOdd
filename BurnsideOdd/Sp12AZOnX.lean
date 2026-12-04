import BurnsideOdd.Sp12AZOnD

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AZ

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12U Sp12C Sp12D
  Sp12E Sp12P Sp12W Sp12AG

section Window

variable {m n r : ℕ}

theorem rightProt (d : Sp12P.Window m n r) (odd : n % 2 = 1) (hn : 449 ≤ n)
    {P w S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : PrepSlot d.T d.A d.B d.left d.middle d.right d.V d.a₀ d.a₁ d.gap d.L d.R d.kr d.mm
      d.X d.l₀ d.mid d.r₀ d.s₀ d.s₃ d.pp d.qq d.S₀ d.S₁ P w S a v W₁ W₂ W₃ W₄)
    (vm : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀ ∨
      MidFull d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid W₁ W₂ W₃ W₄ d.s₀ d.pp d.qq d.S₀)
    (sh : ShapeA (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄)
    (anc : d.b ≤ d.ev) (vr : VisR d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀) :
    RightReadB d ∧ d.l₀.length + d.mid.length < d.qq ∧
      S47.Short (ctxR d.T) 14 (seg (d.inv d.B) (d.X.length - d.qq) d.r₀.length) := by
  have pq := d.stretch.1.2.2.1
  have qe := d.stretch.1.2.2.2.1
  have k2e : d.k₂ = max (max d.pp (min d.l₀.length d.qq)) (min (d.l₀.length + d.mid.length) d.qq) := rfl
  have key : RightReadB d ∧ d.near ≤ d.l₀.length + d.mid.length ∧ d.l₀.length + d.mid.length < d.qq := by
    by_cases av : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀
    · obtain ⟨A₀, B₀, x, t, y, u, Y, Q, seam⟩ := slot.2.2.2.1
      have lgy := (Sp12Q.seam_longUpper d hn seam av).2
      have nk := Window.near_lt_k2 d (Or.inl av)
      have l0q := l0_lt_qq d av
      obtain ⟨-, h2, h3⟩ := clamp_lt' av.2
      obtain ⟨-, h4, h5⟩ := clamp_lt' av.1
      have k1e : WinLow.cut1 d.l₀ d.pp d.qq = max d.pp (min d.l₀.length d.qq) := rfl
      have k2e' : WinLow.cut2 d.l₀ d.mid d.pp d.qq = d.k₂ := rfl
      rw [k2e'] at h3
      rw [k1e] at h5
      refine ⟨rightReadB_of_shapeA hn seam lgy sh, by omega, by omega⟩
    · have nvl : ¬ VisL d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.s₀ d.pp d.qq d.S₀ :=
        fun hl => av ⟨hl, vr⟩
      have mf := vm.resolve_left av
      obtain ⟨rr, nk, lmq⟩ := rightReadB_one d odd hn slot vr nvl mf anc sh
      exact ⟨rr, nk.le, lmq⟩
  obtain ⟨rr, nk, lmq⟩ := key
  refine ⟨rr, lmq, ?_⟩
  have far : d.far = d.qq := by
    dsimp only [Sp12P.Window.far]; rw [min_eq_right anc]; dsimp [Sp12P.Window.b]; omega
  have live : d.near < d.far := by rw [far]; omega
  have rs := d.raw_short hn live
  rw [far] at rs
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have inst := d.fw.1.1
  have anc' := d.fw.2.2.2.2.2.1
  have hZ := anc'.1
  have Xlen := congrArg List.length hZ
  simp only [List.length_append] at Xlen
  have lz : d.inv d.r₀ <+: d.inv d.X := ⟨_,by rw [hZ];exact (winv_append ..).symm⟩
  obtain ⟨g',hg'⟩ := anc'.2.2.1.trans inst.2.2.2.1
  have la : d.inv d.r₀ <+: d.inv d.B := ⟨d.inv g',by rw [←hg'];exact (winv_append ..).symm⟩
  have rl : (d.inv d.r₀).length = d.r₀.length := winv_length ..
  have sTop : S47.Short (ctxR d.T) 14 (seg (d.inv d.X) (d.X.length-d.qq) (d.X.length-d.near)) := by
    rw [d.flipped_seg (show d.near ≤ d.qq by omega) qe]; exact LayLarge.short_winv d.T ax rs
  have sTop' : S47.Short (ctxR d.T) 14 (seg (d.inv d.X) (d.X.length-d.qq) d.r₀.length) :=
    sTop.infix (seg_sub _ le_rfl (by omega))
  rwa [common_seg lz la (by rw [rl])] at sTop'

end Window

end BurnsideOdd.Sp12AZ
