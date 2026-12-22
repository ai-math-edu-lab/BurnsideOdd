import BurnsideOdd.Tau10.UnpreparedAndEmpty_eshared

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RowConstruction WindowBranches L510 S47h

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem prepared_entrant (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w true) (e : ℕ)
    (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e)) {e₁ e₂ : Wd m}
    (slots : row.a.p=⟨row.a.cuts.left,[],[],row.a.cuts.middle,[],row.a.cuts.right⟩) (tri : (ctxR s.val).Tri e₁ e₂ row.a.cuts.middle) {r : Bool}
    (prot : ProtectedE row.a r (prepFront row.a.cuts e₁ e₂ (!r))) (anch : ¬row.a.clipped (!r)) (gv : VisibleGuard row.a r) :
    let C := ctxR s.val
    let W := row.a.operand (!r)
    ∃ P z S T q u, Turned s.val (tieCR s.val) (row.a.rawWord (!r)) P z S ∧
      C.LongOcc 53 W P z T ∧ P.length+z.length≤outsideCut row.a (!r) ∧
      S47.Short C 10 (seg (row.a.rawWord (!r)) (P.length+z.length) (outsideCut row.a (!r))) ∧
      succOf P.length (TState.ofWord C 53 W).labels=some q ∧
      OccAt C 53 W q u ∧ q<row.a.armOrigin (!r) := by
  let o := !r
  let C := ctxR s.val
  let W := row.a.operand o
  let A := prepFront row.a.cuts e₁ e₂ o
  let K := ctxR_std s.val (by decide) (by omega)
  obtain ⟨P,z,S,T,q,l,l',B,D,tr,oz,bf,sh,su,on,off,shorter⟩ := prepared_successor odd floor row e key anch gv
  have can : W∈(rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can := by
    cases r
    · exact inverse_fixed row.a odd floor
    · exact row.a.ops.fixedA
  obtain ⟨H,_⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val _ s.property.1 odd (by decide) floor can
  obtain ⟨u,Q,U,ou,idx⟩ := OccAt.of_label K.ax H (succOf_mem _ su)
  refine ⟨P,z,S,T,q,u,tr,oz,bf,sh,su,⟨Q,U,ou,idx⟩,?_⟩
  by_contra! after
  have dis (display : A.length∈(TState.ofWord C 53 W).labels) (eq : q=A.length) : False := by
    obtain ⟨i,gi,sp,c,hc,m,d,U₀,v,pre,h,post,b,back,J,t,rest,many,_,_,word,turn,ret,hat,_,_,_,raw,stored,ind⟩ :=
      prot true (fun _ => display)
    let M := if o then FreeGroup.invRev w.mark else w.mark
    change row.a.rawWord o=J++M++t at raw
    change pre=J++M++rest at stored
    have pq := row.a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
    have qe := row.a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
    have rawE : row.a.cuts.rawEnd=row.a.cuts.raw+(row.a.cuts.qq-row.a.cuts.pp) := rfl
    obtain ⟨li,lg,ti,tg,lt,⟨la,lb⟩,⟨ta,tb⟩,rl,rr,_,_⟩ := empty_central row e key slots
    have order := mark_spacing w lt
    have mp := mark_pos w
    have good : P.length+z.length<(J++M).length := by
      rw [List.length_append,ind]
      cases r
      · have e := split_unique sp (And.intro ta tb)
        subst i
        simp only [M,o,readerMark,outsideCut,Bool.not_false,ite_true,FreeGroup.invRev_length] at bf ⊢
        omega
      · have e := split_unique sp (And.intro la lb)
        subst i
        simp only [M,o,readerMark,outsideCut,Bool.not_true,Bool.false_eq_true,ite_false] at bf ⊢
        omega
    have pref : J++M <+: C.can (A++v++U₀) := by
      refine ⟨rest++h++post,?_⟩;rw [ret.hA,stored];simp only [List.append_assoc]
    have ⟨V,bare,mz⟩ := maxOcc_prefix_transfer (raw ▸ List.prefix_append _ t) pref tr.1.1 tr.1.2.1 good
    let u₀ := GapMid.pw c m++d
    change W=A++u₀++U₀ at word
    change TurnG C (A++u₀++U₀) (C.can (A++v++U₀)) A u₀ U₀ c v at turn
    obtain ⟨_,eqU,eqT⟩ := C.maxOcc_eq_of_start ou.1 word ou.2.1 turn.max (idx.trans eq)
    obtain ⟨_,x,k₀,y,a,zw,og⟩ := TState.ofWord_occ_of_long K.ax H oz
    obtain ⟨_,x',k',y',a',uw,oq⟩ := TState.ofWord_occ_of_long K.ax H ou
    have hs := TState.ofWord_invG K.ax H
    have nd := TState.ofWord_nodup K.ax H
    have eqQ : Q=A := (C.maxOcc_eq_of_start ou.1 word ou.2.1 turn.max (idx.trans eq)).1
    subst Q U u
    have comp := turn.compl.resolve_right (fun bad => by
      obtain ⟨rt,hr,fr,big⟩ := ou.2.2
      have eqr := K.ax.root_length_eq hr hc fr bad.fracPower (by change 11*_≤_;omega)
      have bd := H.semi _ _ _ rt ou.1 ou.2.1 hr fr big
      have le := bad.length
      change u₀.length+74*rt.length≤n*rt.length at bd
      change u₀.length=n*c.length+v.length at le
      rw [←eqr] at bd
      have pos := (K.ax.root_primitive _ hc).length_pos
      omega)
    have moved := TState.step_word_of_occ K.ax K.S1 K.Sle K.τS _ hs oq hc (uw ▸ comp)
    rw [←eq] at moved oq
    obtain ⟨yy,ss,rr',og',_⟩ := TC.occ_step_keep_left K hs nd (before_of_succOf _ su) og
    have same := (C.maxOcc_eq_of_start (TState.occ_word og') (moved.trans bare) (occAux_data _ _ _ og').1 mz rfl).2.1
    have ndQ := succOf_ne _ nd su
    have st0 : (TState.ofWord C 53 W).Side C [] P.length z a.length :=
      (TState.side_of_not_mem (by simp)).mpr ⟨P,x,k₀,y,T,a,og,zw,rfl⟩
    have st1 : (TState.ofWord C 53 W).Side C [q] P.length z rr'.length :=
      (TState.side_of_not_mem (by simp [ndQ])).mpr ⟨P,x,k₀,yy,ss,rr',og',same.symm,rfl⟩
    have bd := TState.ofWord_bounded K.ax H
    have pi := succOf_mem_self _ su
    exact shorter.ne (((Seam5.side_unique K hs nd bd (List.nodup_singleton _) pi on st1).1.trans
      (Seam5.side_unique K hs nd bd .nil pi off st0).1.symm) ▸ rfl)
  obtain ⟨_,_,_,c₁,h₁,m₁,d₁,U₁,_,_,_,_,_,_,_,_,_,many₁,pd,mx,form,_⟩ := prot false (by simp)
  have alive := ((congrArg (fun q : Tuple => q.2.2.1) row.counts).symm.trans (congrArg (fun q : Key => q.2.2.2.1) key))
  have alt := prepared_starts floor row o alive slots tri h₁ many₁ pd form mx ou (idx ▸ after)
  rw [idx] at alt
  rcases alt with eq|late
  · exact dis (by rw [←eq];exact succOf_mem _ su) eq
  have aend : P.length+z.length≤A.length := by
    have part : A=armPrefix row.a o++prepSide e₁ e₂ o := by cases r <;> simp [A,o,prepFront,armPrefix,prepSide,slots,FreeGroup.invRev_append]
    have live := live_pair row.a alive
    have cut := (frame_cut row.a o anch (live _)).2
    have edge := arm_edge row.a live o
    rw [part,List.length_append];change _≤outsideCut row.a o at bf;omega
  have pow : GapMid.pw c₁ m₁=GapMid.pw c₁ 10++GapMid.pw c₁ (m₁-10) := by
    rw [←GapMid.pw_add,show 10+(m₁-10)=m₁ by omega]
  have wform : W=A++GapMid.pw c₁ 10++(GapMid.pw c₁ (m₁-10)++d₁++U₁) := by
    rw [pow] at form;simpa only [List.append_assoc] using form
  have sep : C.Sep (win W (P.length+z.length) (q-(P.length+z.length))) := by
    rw [←L718.seg_eq_win]
    refine ⟨GapMid.pw c₁ 10,c₁,h₁,⟨10,List.infix_refl _⟩,?_,by rw [GapMid.length_pw];rfl⟩
    rw [←GapMid.seg_eq wform]
    exact seg_sub W aend (by rw [GapMid.length_pw];change A.length+20*c₁.length<q at late;omega)
  obtain ⟨_,x,k₀,y,a,zw,og⟩ := TState.ofWord_occ_of_long K.ax H oz
  obtain ⟨_,xx,kk,yy,b,uw,oq⟩ := TState.ofWord_occ_of_long K.ax H ou
  rw [idx] at oq
  have gap := h71_gap_split K.ax H og oq (by rw [←zw];change A.length+20*c₁.length<q at late;omega)
  have keep := (TState.sep_inert_kept K.ax K.S1 K.Sle K.τS (TState.ofWord_invG K.ax H)
    (TState.ofWord_nodup K.ax H) su og oq (zw ▸ sep) gap).1
  exact shorter.ne (keep [] _ _ _ _ .nil (by simp) off (by simpa [toggle] using on)).symm

end BurnsideOdd.TenRows.UnpreparedAndEmpty
