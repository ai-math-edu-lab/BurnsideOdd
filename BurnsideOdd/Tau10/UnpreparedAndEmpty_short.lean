import BurnsideOdd.Tau10.UnpreparedAndEmpty_donor
import BurnsideOdd.Tau10.RowConstruction_udonors
import BurnsideOdd.Tau10.RowConstruction_mixedcaps
import BurnsideOdd.Tau10.UnpreparedAndEmpty_classifier

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem short_losses (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w true) (e : ℕ)
    (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e))
    (h : PrepInput row.a.cuts row.a.ops) (near : n*h.a.length<h.u.length+20*h.a.length)
    {L R : Wd m} (le : h.P=row.a.p.near++L) (re : h.S=R++row.a.p.far)
    (ls : S47.Short (ctxR s.val) 20 L) (rs : S47.Short (ctxR s.val) 20 R) : False := by
  let a := row.a
  let t := row.trims
  have sp := (empty_data row e key).1
  have old := original_p a sp
  have counts := row.counts
  rw [(Prod.mk.inj key).2] at counts
  simp only [Prod.mk.injEq] at counts
  obtain ⟨_,cl,ar,_,_,mk⟩ := counts
  change e=clips a at cl
  have two : arms a=2 := ar.symm
  have ⟨x,y⟩ := ends_eleven floor h (by omega)
  have no (r : Bool) : ¬Reader (ctxR s.val) (a.operand r) (armPrefix a r) := by
    cases r
    · exact short_left floor h le ls x
    · exact short_right floor h re rs y
  have tight := row.hypotheses.1
  have sat : net t false+net t true=2+2*clips a := cl ▸ mk.symm
  by_cases both : ∀ r,a.clipped r
  · have cap := two_clip_four a odd floor tight old both t no
    simp [clips,bit,both] at sat
    omega
  have endcap (r : Bool) : net t r≤2*bit (a.clipped r) := by
    by_cases clip : a.clipped r
    · have other : ¬a.clipped (!r) := by intro opp;apply both;intro i;cases i <;> cases r <;> first | exact clip | exact opp
      by_cases many : 1<net t r
      · simpa [bit,clip] using row.noInner r clip (clip_nil a floor tight old two t r clip other many (no r))
      · simp [bit,clip];omega
    · simp [bit,clip];by_contra! pos
      exact no r (positive_reader a odd floor tight old two t r clip (by omega))
  have l := endcap false
  have r := endcap true
  unfold clips at sat
  omega

theorem short_piece (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w true) (e : ℕ)
    (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e))
    (h : PrepInput row.a.cuts row.a.ops) (near : n*h.a.length<h.u.length+20*h.a.length)
    {ep d₁ d₂ d₃ e₁ e₂ e₃ : Wd m}
    (td : (ctxR s.val).Tri d₁ d₂ d₃) (te : (ctxR s.val).Tri e₁ e₂ e₃)
    (le : h.P=row.a.p.near++(ep++d₁)) (short : ep <+: e₁)
    (right : h.S=e₂++row.a.p.far ∨ ∃ K rem, ep++d₃=e₁++K ∧
      rem++h.S=FreeGroup.invRev K++e₂++row.a.p.far ∧ row.a.p.far <:+ h.S) : False := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have first {u v z : Wd m} (tri : (ctxR s.val).Tri u v z) : S47.Short (ctxR s.val) 10 u :=
    S47.side_short ax ⟨_,_,_,tri,Or.inl rfl⟩
  have east : S47.Short (ctxR s.val) 10 e₂ := S47.side_short ax ⟨_,_,_,te,Or.inr (Or.inl rfl)⟩
  have left := P719a.short_append ((first te).infix short.isInfix) (first td)
  rcases right with re | ⟨K,rem,join,eq,tail⟩
  · exact short_losses odd floor row e key h near le re left (east.mono (by decide))
  obtain ⟨a,ua⟩ := short
  have kd : d₃=a++K := List.append_cancel_left (by simpa only [←ua,List.append_assoc] using join)
  have th : S47.Short (ctxR s.val) 10 d₃ := S47.side_short ax ⟨_,_,_,td,Or.inr (Or.inr rfl)⟩
  have ks := th.infix (show K <:+: d₃ by rw [kd];exact (List.suffix_append _ _).isInfix)
  have inv : S47.Short (ctxR s.val) 10 (FreeGroup.invRev K) := by
    simpa only [ctxR_winv] using LayLarge.short_winv s.val ax ks
  obtain ⟨D,rd⟩ := tail
  have trim : rem++D=FreeGroup.invRev K++e₂ := List.append_cancel_right
    (bs:=row.a.p.far) (by simpa only [←rd,List.append_assoc] using eq)
  have ds : D <:+: FreeGroup.invRev K++e₂ := by rw [←trim];exact (List.suffix_append _ _).isInfix
  exact short_losses odd floor row e key h near le rd.symm left ((P719a.short_append inv east).infix ds)

end BurnsideOdd.TenRows.UnpreparedAndEmpty
