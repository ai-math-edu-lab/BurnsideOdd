import BurnsideOdd.Tau10.RowConstruction_shortloss
import BurnsideOdd.Tau10.RowConstruction_kread

namespace BurnsideOdd.TenRows.RowConstruction

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} {a : Layout w}

theorem long_loss_left (floor : 377≤n) (h : PrepInput a.cuts a.ops) {E₁ E₂ K₁ D₁ D₂ D₃ s' e ρ : Wd m}
    (spell : h.P=a.p.near++(E₁++K₁++D₁)) (td : (ctxR s.val).Tri D₁ D₂ D₃)
    (te : (ctxR s.val).Tri E₁ E₂ e) (suf : s' <:+ h.u)
    (cancel : s' = winv (ctxR s.val).inv (K₁++D₃)++E₂++ρ)
    (short : s'.length < 20*h.a.length) (len : 11*h.a.length≤h.x.length) :
    ¬Reader (ctxR s.val) a.ops.A a.p.near := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨_,_,_,_,_,⟨rest,ae⟩,_,_,_,left,_,_,_,ha,fr,hm,eq,_⟩ := h.seam
  let inv := (ctxR s.val).inv
  have Kw : winv inv (K₁++D₃) <:+: h.u :=
    (show winv inv (K₁++D₃) <+: s' from ⟨E₂++ρ,by rw [cancel]; simp only [inv,List.append_assoc]⟩).isInfix.trans suf.isInfix
  have fK : FracPower (winv inv h.a) (K₁++D₃) := by
    have z := fracPower_winv inv (S47.frac_sub fr Kw); rwa [winv_winv ax.inv_inv] at z
  have fK₁ := S47.frac_sub fK (List.prefix_append K₁ D₃).isInfix
  have sz := congrArg List.length cancel
  simp only [List.length_append,winv_length] at sz
  have maxW : (ctxR s.val).MaxOcc ((a.p.near++E₁)++(K₁++D₁)) h.u h.S := by
    rw [spell] at hm; simpa only [List.append_assoc] using hm
  have red := fun b (hb : b ∈ (ctxR s.val).Root) =>
    L515.PwRed.of_cycRed (RankR.ctxR_root_red s.val (by omega) (by omega) hb)
  have sideD : S47.Short (ctxR s.val) 10 D₁ := S47.side_short ax ⟨_,_,_,td,Or.inl rfl⟩
  have sideE : S47.Short (ctxR s.val) 10 E₁ := S47.side_short ax ⟨_,_,_,te,Or.inl rfl⟩
  have xp : h.x <+: h.u := ⟨h.core++h.y,by rw [eq,List.append_assoc]⟩
  have free := noread_K10 ax rfl red (rest:=h.t++rest) sideD maxW ha fr xp len fK₁ (by omega)
  have A : a.ops.A=a.p.near++E₁++(K₁++(D₁++(h.x++(h.t++rest)))) := by
    rw [←ae,left,spell]; simp only [List.append_assoc]
  exact fun rd => free (reader_tail ax A sideE rd)

theorem forward_factor (floor : 377≤n) (h : PrepInput a.cuts a.ops) {pre d e ρ : Wd m}
    (left : h.P=a.p.near++pre) (far : a.p.far=a.cuts.right)
    (p : PieceT (ctxR s.val) h.a h.u h.S a.p.near d e (ρ++a.cuts.right) pre)
    (small : h.u.length < (n+10)*h.a.length)
    (same : ρ=[] ∨ a.cuts.right=h.S) (regular : ¬(d=[] ∧ ρ=[]))
    (rtc : ρ=[] → d≠[] → CLB3.RTC (ctxR s.val) h.a h.u h.S a.cuts.right)
    (lx : 11*h.a.length≤h.x.length) (ly : 11*h.a.length≤h.y.length) :
    ∀ r, ¬Reader (ctxR s.val) (a.operand r) (armPrefix a r) := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have side {b c e : Wd m} (t : (ctxR s.val).Tri b c e) : S47.Short (ctxR s.val) 10 b :=
    S47.side_short ax ⟨_,_,_,t,Or.inl rfl⟩
  intro r
  cases r
  · change ¬Reader _ a.ops.A a.p.near
    rcases p with ⟨_,_,_,_,_,t,_,_,_⟩ | ⟨nil,e',D₁,D₂,D₃,E₁,E₂,td,te,loss,c⟩
    · exact short_left floor h left ((side t).mono (by decide)) lx
    have sc (cut : e' <+: E₁) : S47.Short (ctxR s.val) 20 pre := by
      rw [loss]; exact ((side te).infix cut.isInfix).append (side td)
    rcases c with cut | ⟨K,s',eq,suf,cn,ss,_⟩
    · exact short_left floor h left (sc cut) lx
    rcases List.append_eq_append_iff.mp eq with ⟨a',le,_⟩ | ⟨K₁,ge,ke⟩
    · exact short_left floor h left (sc ⟨_,le.symm⟩) lx
    have non : ρ≠[] := fun er => regular ⟨nil,er⟩
    have eqR := same.resolve_left non
    have step : s'++h.S = (winv (ctxR s.val).inv (K₁++D₃)++E₂++ρ)++h.S := by
      rw [cn,eqR,←ke]; simp only [List.append_assoc]
    change s'.length+n*h.a.length<h.u.length+10*h.a.length at ss
    rw [Nat.add_mul] at small
    exact long_loss_left floor h (by rw [left,loss,ge]) td te suf (List.append_cancel_right step) (by omega) lx
  · change ¬Reader _ (FreeGroup.invRev a.ops.B) (FreeGroup.invRev a.p.far)
    by_cases nil : ρ=[]
    · have nz : d≠[] := fun ed => regular ⟨ed,nil⟩
      obtain ⟨D₁,D₂,D₃,E₁,E₂,E₃,K,s',td,te,k,_,_⟩ := rtc nil nz
      rename_i eqR _
      obtain ⟨D,loss⟩ := h.seam.2.2.2.2.2.2.2.2.2.2.2.2.1
      have id : s'++D=winv (ctxR s.val).inv K++E₂ := by
        have z : (s'++D)++a.cuts.right=(winv (ctxR s.val).inv K++E₂)++a.cuts.right := by
          simpa only [List.append_assoc,loss] using eqR
        exact List.append_cancel_right z
      have vD : S47.Short (ctxR s.val) 10 D₃ := S47.side_short ax ⟨_,_,_,td,Or.inr (Or.inr rfl)⟩
      have vE : S47.Short (ctxR s.val) 10 E₂ := S47.side_short ax ⟨_,_,_,te,Or.inr (Or.inl rfl)⟩
      have vK := LayLarge.short_winv s.val ax (vD.infix k.isInfix)
      have v : S47.Short (ctxR s.val) 20 (winv (ctxR s.val).inv K++E₂) := vK.append vE
      rw [←id] at v
      exact short_right floor h (by rw [far]; exact loss.symm) (v.infix (List.suffix_append _ _).isInfix) ly
    · exact short_right floor h (D:=[]) (by rw [far,same.resolve_left nil,List.nil_append]) (S47.short_nil ax (by decide)) ly

end BurnsideOdd.TenRows.RowConstruction
