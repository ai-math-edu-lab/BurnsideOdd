import BurnsideOdd.Tau10.UnpreparedAndEmpty_anchor_site
import BurnsideOdd.Tau10.UnpreparedAndEmpty_shared

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RankCtx RankR Ind S71 S71c S71d GapMid RowConstruction WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem visible_shared (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w false)
    (r : Bool) (site : UDonor row.a r) (anch : ¬row.a.clipped (!r))
    (pos : (!r)=true → row.a.cuts.qq≤(labels row.a.cuts).getD row.a.edits.gap 0) :
    ∃ P z S, Turned s.val (tieCR s.val) (row.a.rawWord (!r)) P z S ∧
      P.length+z.length≤outsideCut row.a (!r) ∧
      S47.Short (ctxR s.val) 10 (seg (row.a.rawWord (!r)) (P.length+z.length) (outsideCut row.a (!r))) ∧
      SharedGuard row.a (!r) P.length := by
  obtain ⟨i,gi,sp,c,hc,l,d,U,v,pre,h,post,b,back,J,tail,rest,many,word,turn,ret,bl,low,high,raw,stored,ind⟩ :=
    protected_mark odd floor row r site
  let o := !r
  let C := ctxR s.val
  let M := if o then FreeGroup.invRev w.mark else w.mark
  change row.a.rawWord o=J++M++tail at raw
  change pre=J++M++rest at stored
  obtain ⟨endH,pr,P,z,a,vz,N,t,Z,B,L,g,V,ht,ha,cv,tr,one,des,spell,before,atH,bf,short⟩ :=
    anchor_site floor row o anch gi (by cases r <;> exact sp) pos
  let H := GapMid.pw t 10
  have oh : (P++z++N)++H <+: row.a.rawWord o := ⟨Z,by simpa only [H,List.append_assoc] using tr.1.1.symm⟩
  have length : (readerMark row.a o i).hi≤J.length+M.length := by
    rw [ind];cases r <;> simp [o,M,readerMark] <;> omega
  have sub : (P++z++N)++H <+: J++M := List.prefix_of_prefix_length_le oh (raw ▸ List.prefix_append _ _)
    (by rw [atH,List.length_append];exact pr.trans length)
  obtain ⟨Y,spellJ⟩ := sub
  let G := Y++rest
  have rpre : pre=P++z++N++H++G := by rw [stored,←spellJ];simp only [G,List.append_assoc]
  have spU := (unprepared_data row).2
  have ar := congrArg (fun q : Tuple => q.2.2.1) row.counts
  have live := live_pair row.a (ar.symm.trans (unprepared_tally row).2.1)
  have op := original_positive row.a (original_u row.a spU) o (live _)
  have slots := spU.1
  have join := spU.2.1
  simp only [Prod.mk.injEq] at join
  have eq := row.a.spell
  rw [slots] at eq
  simp only [Spelling.words,List.flatten_cons,List.flatten_nil,List.nil_append,List.append_nil] at eq
  have sz := congrArg List.length eq
  simp only [List.length_append,join.1,join.2.1] at sz
  have qe := row.a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
  have inside : P.length+z.length<(armPrefix row.a o).length := by
    cases r <;> simp only [o,outsideCut,armPrefix,slots,Bool.not_false,Bool.not_true,ite_true,ite_false,
      Bool.false_eq_true,FreeGroup.invRev_length,join.1,join.2.1] at op bf ⊢ <;> omega
  obtain ⟨Jh,rp,hp,gh,sr,sh,front,wHat,hHat⟩ := common_guard odd floor row o hc many word tr.1 inside
  have left : L++g <+: B := List.prefix_of_prefix_length_le
    (spell ▸ List.prefix_append _ V) ((List.prefix_append B H).trans (List.prefix_append _ Z))
    (by rw [List.length_append];exact before.le)
  obtain ⟨R,eqB⟩ := left
  have nz : R≠[] := by rintro rfl;simp only [List.append_nil] at eqB;rw [←eqB,List.length_append] at before;omega
  have suffix : V=R++H++Z := List.append_cancel_left (as:=L++g) (by
    rw [←spell,←eqB];simp only [H,List.append_assoc])
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have canX := EqualityRows.scanX row.a.cuts
  have scan : row.a.rawWord o ∈ S47.SCan C ((n:ℚ)-115) := by
    cases r
    · simpa only [o,Bool.not_false,Layout.rawWord,ite_true,ctxR_winv] using
        GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) canX
    · exact canX
  obtain ⟨a₀,ha₀,f,big⟩ := tr.1.2.2
  have lim := scan.2 a₀ ha₀ z ⟨P,_,tr.1.1.symm⟩ f
  have reserve : z.length+31*a₀.length≤n*a₀.length := by
    exact_mod_cast (by nlinarith [Nat.cast_nonneg (α:=ℚ) a₀.length] : (z.length:ℚ)+31*a₀.length≤(n:ℚ)*a₀.length)
  have ret' := ret
  rw [ret.hA,rpre] at ret'
  let tailH := Jh++(GapMid.pw c 80++d)++U
  have hh : beforeTail row.a o++(GapMid.pw c 80++d)++U=P++z++tailH := by
    rw [front];simp only [tailH,List.append_assoc]
  obtain ⟨_,same⟩ := square_hats ax rfl rfl floor ht ret' hh
    (by change (n-101)*b.length<h.length;rwa [bl]) (by change h.length<(n-60)*b.length;rwa [bl])
    ha₀ f (by omega) reserve des hHat suffix nz
  refine ⟨P,z,_,tr,bf,short,physical_shared odd floor row.a o tr.1 inside ⟨_,L,rp,g,V,sr,?_,des,same.symm ▸ wHat⟩⟩
  rw [word,front];simp only [List.append_assoc]

end BurnsideOdd.TenRows.UnpreparedAndEmpty
