import BurnsideOdd.Tau10.UnpreparedAndEmpty_cliphat

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem outer_before (a : Layout w) (r : Bool) (clip : a.clipped r) :
    outsideCut a r≤a.armOrigin r := by
  obtain ⟨bd,ed⟩ := bd_ends a
  have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
  have qe := a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
  have endp : a.cuts.rawEnd=a.cuts.raw+(a.cuts.qq-a.cuts.pp) := rfl
  cases r
  · change a.cuts.pp≤a.cuts.pp+_;omega
  · change _ ∧ stop w<a.cuts.rawEnd at clip
    change a.cuts.X.length-a.cuts.qq≤a.cuts.X.length-(a.cuts.pp+(visible w (a.bd 6)-a.cuts.raw))
    rw [ed];unfold visible stop at *;omega

def SameHat (a : Layout w) (o : Bool) (L z S : Wd m) : Prop :=
  ∃ SF P₀ P₁ g S₀ S₁, a.operand o=L++z++SF ∧
    (ctxR s.val).HatOcc L z S P₀ g S₀ ∧ (ctxR s.val).HatOcc L z SF P₁ g S₁

theorem clipped_singletons (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w false)
    (test : USite .marked row ∨ USite .twoClips row) :
    ∃ d, UDonor row.a d ∧ row.a.clipped (!d) ∧ ∃ i∈(row.a.arm (!d)).marks w,
      untouched row.a (!d) i ∧
      (∃ L z S D, Turned s.val (tieCR s.val) (row.a.rawWord (!d)) L z S ∧
        (row.a.rawWord (!d)).take (outsideCut row.a (!d))=L++z++D ∧ SameHat row.a (!d) L z S) ∧
      ∀ L z S, (ctxR s.val).LongOcc 53 (row.a.rawWord (!d)) L z S →
        L.length<(readerMark row.a (!d) i).hi → SameHat row.a (!d) L z S := by
  obtain ⟨d,site,recv⟩ := donor_receiver row
  have cl := congrArg (fun q : Tuple => q.2.1) row.counts
  change row.b.clips=bit (row.a.clipped false)+bit (row.a.clipped true) at cl
  rcases recv with ⟨anchor,empty⟩ | ⟨clip,i,mi,_,unt⟩
  · exfalso
    rcases test with ⟨_,one,z,un,mark⟩ | ⟨_,two⟩
    · have ne : z≠(!d) := by rintro rfl;rw [empty] at mark;exact Finset.not_nonempty_empty mark
      cases d <;> cases z <;> simp_all [bit]
    · cases d <;> simp only [Bool.not_false,Bool.not_true] at anchor <;>
        unfold bit at cl <;> split_ifs at cl <;> first | contradiction | omega
  have all (L z S : Wd m) (oc : (ctxR s.val).LongOcc 53 (row.a.rawWord (!d)) L z S)
      (early : L.length<(readerMark row.a (!d) i).hi) : SameHat row.a (!d) L z S := by
    have hit := unt false L z S oc
    exact clip_hats odd floor row d site mi oc (hit.resolve_right early.not_ge)
  have old := original_u row.a (unprepared_data row).2
  have ar := congrArg (fun q : Tuple => q.2.2.1) row.counts
  have live := live_pair row.a (ar.symm.trans (unprepared_tally row).2.1)
  obtain ⟨L,z,S,D,tr,cut,_,_⟩ := facing_at_cut row.a floor old (!d) (live _)
  have length := congrArg List.length cut
  simp only [List.length_take,List.length_append] at length
  have bounds := outer_before row.a (!d) clip
  have ci := mark_coords row.a (!d) mi
  have pos := mark_pos w
  exact ⟨d,site,clip,i,mi,unt,⟨L,z,S,D,tr,cut,all L z S tr.1 (by omega)⟩,all⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
