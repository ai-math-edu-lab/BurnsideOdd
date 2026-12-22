import BurnsideOdd.Tau10.RowConstruction_forwardloss

namespace BurnsideOdd.TenRows.RowConstruction

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} {a : Layout w}

theorem p_factors (floor : 377≤n) (sp : PreparedSpelling a.cuts a.ops a.p false)
    (vis : S47.Short (ctxR s.val) 12 a.p.ordinary) :
    ∀ r, ¬Reader (ctxR s.val) (a.operand r) (armPrefix a r) := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨h,br⟩ := sp
  have go {d e : Wd m} (dl : h.P=a.p.near++d) (er : h.S=e++a.p.far)
      (sd : S47.Short (ctxR s.val) 20 d) (se : S47.Short (ctxR s.val) 20 e)
      (cost : n*h.a.length ≤ h.u.length+53*h.a.length) :
      ∀ r, ¬Reader (ctxR s.val) (a.operand r) (armPrefix a r) := by
    obtain ⟨lx,ly⟩ := ends_eleven floor h cost
    intro r; cases r
    · exact short_left floor h dl sd lx
    · exact short_right floor h er se ly
  rcases br with ⟨_,_,_,_,sp,deep⟩ | ⟨d₁,d₂,d₃,rem,e₁,e₂,e₃,_,_,_,_,ty,mid,_,cut⟩ |
    ⟨pre,d,e,ρ,near,_,cut,_,_,same,long,small,p,flag,rtc,_⟩
  · exact go (d:=[]) (e:=[]) (by simp [sp]) (by simp [sp]) (S47.short_nil ax (by decide)) (S47.short_nil ax (by decide)) (by omega)
  · have sideL : S47.Short (ctxR s.val) 10 d₁ := S47.side_short ax ⟨_,_,_,ty.triD,Or.inl rfl⟩
    have sideR : S47.Short (ctxR s.val) 10 e₂ := S47.side_short ax ⟨_,_,_,ty.triE,Or.inr (Or.inl rfl)⟩
    obtain ⟨lower,b,hb,bl,fr⟩ := low_rem ax h.seam.2.2.2.2.2.2.2.2.1 ty
    have cost (read : rem <:+: a.p.ordinary) : n*h.a.length ≤ h.u.length+53*h.a.length := by
      have := vis b hb rem read fr; rw [bl] at this; omega
    split at cut
    · obtain ⟨D,hd⟩ := P719.lcp_prefix_right d₃ d₁
      obtain ⟨E,he⟩ := P719.dQ_suffix e₃ e₁ e₂
      have l : h.P=a.p.near++D := by rw [cut,ty.hL,List.append_assoc,hd]
      have rr : h.S=E++a.p.far := by
        rw [cut,ty.hR]; change e₂++a.cuts.right=E++(P719.dQ e₃ e₁ e₂++a.cuts.right)
        rw [←List.append_assoc,he]
      have ld : D <:+ d₁ := ⟨_,hd⟩
      have re : E <+: e₂ := ⟨_,he⟩
      exact go l rr ((sideL.infix ld.isInfix).mono (by decide)) ((sideR.infix re.isInfix).mono (by decide))
        (cost (by rw [cut]; exact ⟨_,_,rfl⟩))
    · exact go (d:=d₁) (e:=e₂) (by rw [cut]; exact ty.hL) (by rw [cut]; exact ty.hR)
        (sideL.mono (by decide)) (sideR.mono (by decide)) (cost (by rw [cut]))
  · have nf : ¬(d=[] ∧ ρ=[]) := fun z => by have := flag.mpr z; contradiction
    have l := ends_eleven floor h (by omega)
    exact forward_factor floor h (by rw [cut]; exact near) (by rw [cut]) (by rw [cut]; exact p)
      small same nf rtc l.1 l.2

end BurnsideOdd.TenRows.RowConstruction
