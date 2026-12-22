import BurnsideOdd.Tau10.RowConstruction_remcost

namespace BurnsideOdd.TenRows.RowConstruction

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} (a : Layout w)

theorem f_factors (floor : 377≤n) (tight : Tight s.val w.V) (hard : HardF a)
    (sp : PreparedSpelling a.cuts a.ops a.p false) : ∀ r, ¬Reader (ctxR s.val) (a.operand r) (armPrefix a r) := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have positive : 0<periodic a ∧ 0<sides a := by rcases hard with h|h <;> omega
  have saved := sp
  obtain ⟨h,br⟩ := saved
  rcases br with ⟨_,l,r,_,cut,deep⟩ | ⟨d₁,d₂,d₃,rem,e₁,e₂,e₃,_,_,_,_,ty,mid,_,cut⟩ |
    ⟨pre,d,e,ρ,near,_,cut,_,_,same,long,small,p,flag,rtc,_⟩
  · have s1 := slot_dead a 1 (by simp [Spelling.words]) (by simp [cut,Spelling.words])
    have s3 := slot_dead a 3 (by simp [Spelling.words]) (by simp [cut,Spelling.words])
    unfold sides at positive;omega
  · split at cut
    next orig =>
      have origL := orig.1
      have origR := orig.2
      have raw := a.cuts.win.1.2.2.2.1.1.2.2.2.2.2.1.1
      have X : a.cuts.X=a.cuts.left++a.cuts.middle++a.cuts.right := raw
      have sz := congrArg List.length X
      have spell := congrArg List.length a.spell
      simp only [Spelling.words,List.flatten_cons,List.flatten_nil,List.append_nil,List.length_append] at sz spell
      have mono : Monotone (fun x => visible w (project a.cuts x)) := by
        intro x y xy;dsimp only;unfold visible project;omega
      have b1 : a.bd 1=project a.cuts a.p.near.length := by simp [Layout.bd,Spelling.words]
      have b5 : a.bd 5=project a.cuts (a.cuts.X.length-a.p.far.length) := by
        unfold Layout.bd;congr 1;simp [Spelling.words];omega
      obtain ⟨b0,b6⟩ := bd_ends a
      have live (r : Bool) : (a.arm r).lo<(a.arm r).hi := by
        cases r
        · change visible w (a.bd 0)<visible w (a.bd 1);rw [b0,b1]
          exact origL.trans_le (mono (by rw [cut];simp))
        · change visible w (a.bd 5)<visible w (a.bd 6);rw [b5,b6]
          apply lt_of_le_of_lt (mono _) origR
          simp only [cut,List.length_append];omega
      exact p_factors floor sp (ordinary_visible floor tight live)
    next =>
      obtain ⟨lower,b,hb,bl,fr⟩ := low_rem ax h.seam.2.2.2.2.2.2.2.2.1 ty
      have nil := slot_dead a 4 (by simp [Spelling.words]) (by simp [cut,Spelling.words])
      have live : (a.slot 2).lo<(a.slot 2).hi := by unfold periodic at positive;rw [nil,Nat.add_zero] at positive;unfold Span.live bit at positive;split_ifs at positive <;> omega
      have re : a.p.ordinary=rem := by rw [cut]
      have bound := hard_slot_price a floor tight hard live hb (re ▸ fr)
      rw [re,bl] at bound
      obtain ⟨lx,ly⟩ := ends_eleven floor h (by omega)
      intro r;cases r
      · exact short_left floor h (by rw [cut];exact ty.hL) ((S47.side_short ax ⟨_,_,_,ty.triD,Or.inl rfl⟩).mono (by rw [ctxR_S];decide)) lx
      · exact short_right floor h (by rw [cut];exact ty.hR) ((S47.side_short ax ⟨_,_,_,ty.triE,Or.inr (Or.inl rfl)⟩).mono (by rw [ctxR_S];decide)) ly
  · apply p_factors floor sp
    rw [cut];exact S47.short_nil ax (by decide)

end BurnsideOdd.TenRows.RowConstruction
