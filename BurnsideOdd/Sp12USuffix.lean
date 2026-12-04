import BurnsideOdd.Sp12UClip

namespace BurnsideOdd.Sp12U

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Loc4 Sp12X

variable {α : Type*}
variable {m n k : ℕ} {T : TowerFull m n 12 0 (k : ℕ∞)}

def ReadsInto (C : RankCtx α) (U tail : List α) : Prop :=
  ∃ c ∈ C.Root, ∃ z Q j, U=Q++[z] ∧ j≤tail.length ∧ 37*c.length<j ∧
    FracPower c ([z]++tail.take j)

theorem entry_read {W U tail v : Wd m} {b : ℕ} (spell : W=U++tail)
    (occ : OccAt (ctxR T) 63 W b v) (before : b<U.length)
    (short : S47.Short (ctxR T) 26 (seg W b U.length)) : ReadsInto (ctxR T) U tail := by
  obtain ⟨c,hc,fc,big⟩ := occ.root
  have ew := occ.end_le
  have size : W.length=U.length+tail.length := by rw [spell,List.length_append]
  let stop := min U.length (b+v.length)
  have cut := win_sub W (i:=b) (l:=v.length) (j:=b) (m:=stop-b) le_rfl (by dsimp [stop];omega) ew
  rw [occ.win] at cut
  have sub : win W b (stop-b) <:+: seg W b U.length := by
    rw [L718.seg_eq_win];exact win_sub W le_rfl (by dsimp [stop];omega) (by omega)
  have bound := short c hc _ sub (S47.frac_sub fc cut)
  rw [win_length (by dsimp [stop];omega)] at bound
  dsimp [stop] at bound
  have ne : U≠[] := by rintro rfl;simp at before
  let z := U.getLast ne
  have uz : U=U.dropLast++[z] := (List.dropLast_append_getLast ne).symm
  have ul := congrArg List.length uz
  simp only [List.length_append,List.length_singleton] at ul
  let j := b+v.length-U.length
  have jp : 37*c.length < j := by dsimp [j];omega
  have jl : j≤tail.length := by dsimp [j];omega
  refine ⟨c,hc,z,U.dropLast,j,uz,jl,jp,?_⟩
  have w : W=U.dropLast++([z]++tail.take j)++tail.drop j := by
    rw [spell];conv_lhs => rw [uz]
    simp only [List.append_assoc,List.take_append_drop]
  apply S47.frac_sub fc
  rw [← win_of_eq w,← occ.win]
  exact win_sub W (by omega) (by simp only [List.length_append,List.length_singleton,List.length_take];dsimp [j];omega) ew

theorem common_read_letter {C : RankCtx α} (ax : C.Axioms) (tau : C.τ=12)
    {U V tail : List α} (left : ReadsInto C U tail) (right : ReadsInto C V tail) :
    ∃ z P Q, U=P++[z] ∧ V=Q++[z] := by
  obtain ⟨c,hc,z,P,h,up,hl,big,fc⟩ := left
  obtain ⟨d,hd,z',Q,j,vq,jl,large,fd⟩ := right
  let l := min h j
  have sub (s : ℕ) (le : l≤s) : tail.take l <+: tail.take s := List.take_prefix_take_left le
  have ff {a : List α} {x : α} {s : ℕ} (f : FracPower a ([x]++tail.take s)) (le : l≤s) :
      FracPower a ([x]++tail.take l) :=
    S47.frac_sub f ((List.prefix_append_right_inj [x]).mpr (sub s le)).isInfix
  have ff₁ := ff fc (Nat.min_le_left h j)
  have ff₂ := ff fd (Nat.min_le_right h j)
  have c₁ := S47.frac_sub ff₁ (List.suffix_append _ _).isInfix
  have c₂ := S47.frac_sub ff₂ (List.suffix_append _ _).isInfix
  have tlen : (tail.take l).length=l := by rw [List.length_take];dsimp [l];omega
  have eq : c.length=d.length := by
    by_cases le : h≤j
    · exact (ax.root_length_eq hc hd c₁ c₂ (by rw [tau,tlen];dsimp [l];omega)).symm
    · exact ax.root_length_eq hd hc c₂ c₁ (by rw [tau,tlen];dsimp [l];omega)
  have suf := TurnProp.period_suffix ff₁ ff₂ eq (ax.root_primitive c hc).length_pos
    (by rw [tlen];dsimp [l];omega) le_rfl
  have same : z=z' := by simpa using suf.eq_of_length rfl
  exact ⟨z,P,Q,up,same ▸ vq⟩

theorem free_cancel_excludes {U V tail : Wd m} (ax : (ctxR T).Axioms)
    (red : FreeGroup.IsReduced (U++FreeGroup.invRev V))
    (left : ReadsInto (ctxR T) U tail) (right : ReadsInto (ctxR T) V tail) : False := by
  obtain ⟨z,P,Q,up,vq⟩ := common_read_letter ax rfl left right
  rw [up,vq,FreeGroup.invRev_append] at red
  exact Tower.not_isReduced_cancel (c:=z) (x:=P) (y:=FreeGroup.invRev Q)
    (by simpa only [List.append_assoc] using red)

theorem selected_suffix {L E R : Wd m} (hn : 449≤n) (prod : ProdInst T (T.dec k) L E R) :
    ∃ A B D F tail : Wd m, A ∈ (rankData T (tieCR T) (T.dec k)).Can ∧
      B ∈ (rankData T (tieCR T) (T.dec k)).Can ∧ A=L++D++tail ∧
      winv (ctxR T).inv B=winv (ctxR T).inv R++F++tail ∧
      S47.Short (ctxR T) 12 D ∧ S47.Short (ctxR T) 12 F ∧
      (¬ ReadsInto (ctxR T) (L++D) tail ∨ ¬ ReadsInto (ctxR T) (winv (ctxR T).inv R++F) tail) := by
  classical
  obtain ⟨A,B,ca,cb,hL,hE,hR⟩ := prod
  let d := T.dec k A B
  have comp := Final.comp_ih2 T (T.dec k) (by decide) (by omega)
  obtain ⟨tri,ea,eb,rd,_⟩ := T.ih10 k le_rfl A B (comp ca) (comp cb)
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  change (T.toTower.Tri k d.D₁ d.D₂ d.D₃) at tri
  have tri' : (ctxR T).Tri d.D₁ d.D₂ d.D₃ := by rwa [ctxR_Tri]
  have sh (s : Wd m) (hs : (ctxR T).Side s) : S47.Short (ctxR T) 12 s :=
    FinWide.sideBit_short ax (by change 1≤12;decide) le_rfl (Or.inr ⟨_,hs,List.infix_refl _⟩)
  change d.A'=L at hL
  change d.B'=R at hR
  change A=d.A'++d.D₁++d.X at ea
  change B=FreeGroup.invRev d.X++d.D₂++d.B' at eb
  change FreeGroup.reduce (A++B)=(d.A'++d.D₁)++(d.D₂++d.B') at rd
  rw [hL] at ea rd
  rw [hR] at eb rd
  refine ⟨A,B,d.D₁,winv (ctxR T).inv d.D₂,d.X,ca,cb,ea,?_,sh _ ⟨_,_,_,tri',Or.inl rfl⟩,
    LayLarge.short_winv T ax (sh _ ⟨_,_,_,tri',Or.inr (Or.inl rfl)⟩),?_⟩
  · rw [eb];simp only [ctxR_winv,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
  by_cases l : ReadsInto (ctxR T) (L++d.D₁) d.X
  · right;intro h
    apply free_cancel_excludes ax _ l h
    simp only [ctxR_winv,FreeGroup.invRev_append,FreeGroup.invRev_invRev,← rd]
    exact FreeGroup.isReduced_iff_reduce_eq.mpr FreeGroup.reduce.idem
  · exact Or.inl l

end BurnsideOdd.Sp12U
