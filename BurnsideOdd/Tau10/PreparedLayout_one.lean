import BurnsideOdd.Tau10.PreparedLayout_facing

namespace BurnsideOdd.PreparedLayout

open RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C RunCls L510 Thin Sp12U

open Sp12X (CellCap)

open WindowBranches

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

theorem cannot_end_in_band {Z P u S D W J v : Wd m} {b : ℕ}
    (ax : (ctxR T).Axioms) (guard : (ctxR T).LongOcc 53 Z P u S)
    (word : Z=P++u++D++W++J) (side : S47.Short (ctxR T) 10 D)
    (stream : S47.Short (ctxR T) 32 W) (occ : OccAt (ctxR T) 53 Z b v) (later : P.length<b)
    (ends : b+v.length ≤ (P++u++D++W).length) : False := by
  obtain ⟨c,hc,fc,big⟩ := occ.root
  have eq : Z=(P++u)++(D++W)++J := by simpa only [List.append_assoc] using word
  have segw := win_of_eq eq
  rw [List.length_append] at segw
  have len : (P++u++D++W).length-(P.length+u.length)=(D++W).length := by simp only [List.length_append];omega
  have bd := guard_entry_bound T ax ⟨P,S,guard,rfl⟩ occ later hc fc (K:=(P++u++D++W).length)
    (t:=42) (by rw [len,segw];exact side.append stream) ends (by rw [word];simp)
  omega

private theorem cannot_cross_cell {Z E Y F v : Wd m} {b : ℕ}
    (word : Z=E++Y++F) (pass : Passes (ctxR T) Y)
    (hi : OccAt (ctxR T) 53 Z b v) (le : b≤E.length) (stop : E.length+Y.length≤b+v.length) : False := by
  obtain ⟨c,hc,fc,_⟩ := hi.root
  have sub := win_sub Z le stop hi.end_le
  rw [win_of_eq word,hi.win] at sub
  exact pass.2 c hc (S47.frac_sub fc sub)

open private pair_across from BurnsideOdd.Sp12XTwoSep in
theorem fixed_one {Z A G raw P u S D E Y B U F d : Wd m}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377≤n)
    (scan : Z∈S47.SCan (ctxR T) ((n:ℚ)-115)) (can : A∈(rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (gg : G=P++u++D)
    (ref : Sp12AO.SpellRef2 (ctxR T) u S D.length (D.length+raw.length))
    (inY : ∃ a ∈ (ctxR T).Root, GapMid.pw a 10 <:+: Y)
    (zx : G++E++Y <+: Z) (aa : G++E++Y <+: A) (len : E.length+Y.length ≤ raw.length)
    (zb : B <+: Z) (two : B=U++F++d) (fsep : (ctxR T).Sep F) (dsep : (ctxR T).Sep d)
    (before : P.length+u.length ≤ U.length)
    (direct : ∀ b v, OccAt (ctxR T) 53 Z b v → P.length<b → B.length ≤ b)
    (factor : ∀ b v, OccAt (ctxR T) 53 A b v → P.length<b → (G++E++Y).length ≤ b) : False := by
  classical
  let := fbOrd m
  let C := ctxR T
  have K := ctxR_std T (by decide) (by omega)
  have H := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-115+74 ≤n;linarith) scan
  obtain ⟨HA,fixed⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T (T.dec k) spec odd (by decide) hn can
  obtain ⟨a,ha,l,r,eq⟩ := inY
  let C₀ := G++(E++l)++GapMid.pw a 10
  have cp : C₀ <+: G++E++Y := ⟨r,by rw [←eq];simp only [C₀,List.append_assoc]⟩
  obtain ⟨J,ez⟩ := cp.trans zx
  obtain ⟨J',ea⟩ := cp.trans aa
  have hu : P.length+u.length ≤ G.length := by rw [gg];simp
  have xlen : P.length+u.length < C₀.length := by
    have pos := (K.ax.root_primitive a ha).length_pos
    simp only [C₀,List.length_append,length_pw];omega
  have hl : C.LongOcc 53 (C₀++J) P u S := ez.symm ▸ turn.1
  obtain ⟨S',hA⟩ := L519.longOcc_common_prefix (R':=J') hl xlen
  rw [ea] at hA
  have suffixEq : S=(G.drop (P.length+u.length)++(E++l))++GapMid.pw a 10++J := by
    have hd := congrArg (List.drop (P.length+u.length)) hl.1
    rw [List.drop_left' (by simp : (P++u).length=P.length+u.length)] at hd
    rw [←hd];simp only [C₀,List.append_assoc,List.drop_append_of_le_length hu]
  have gl : G.length-(P.length+u.length)=D.length := by rw [gg];simp only [List.length_append];omega
  have yl := congrArg List.length eq
  simp only [List.length_append,length_pw] at yl
  obtain ⟨I,J₁,J₂,shared⟩ := shared_one2 T hn (X:=C₀) (U:=G) (F:=E++l) (R:=J) (R':=J') rfl ha
    (ez.symm ▸ H) (ea.symm ▸ HA) hl hu (by rw [←suffixEq,gl];exact ref)
    (by rw [gl,List.length_append];omega)
  rw [ez,ea] at shared
  apply one_sided_decision K.ax H HA (thr_ok (by decide : 4≤10) (by omega : 32*10+14≤n)).1
    turn.1 hA shared _ _ fixed turn.2
  · intro q succ
    obtain ⟨v,oc⟩ := OccAt.of_label K.ax H (succOf_mem _ succ)
    obtain ⟨Jb,eb⟩ := zb
    exact pair_across K (by change 4*10+10+2≤53;decide) (ctxR_can_winv T) (ctxR_tri_winv T)
      eb.symm two fsep dsep H ⟨P,S,turn.1,rfl⟩ oc before
      (direct _ _ oc (ofWord_succOf_lt _ (TState.ofWord_sorted K.ax H) succ)) succ
  · intro q succ
    obtain ⟨v,ov⟩ := OccAt.of_label K.ax HA (succOf_mem _ succ)
    have far := factor q v ov (ofWord_succOf_lt _ (TState.ofWord_sorted K.ax HA) succ)
    obtain ⟨tail,word⟩ := aa
    have sub : Y <:+: seg A (P.length+u.length) q := by
      have eqseg := GapMid.seg_eq (U:=G++E) word.symm
      have incl := seg_sub A (i:=P.length+u.length) (i':=(G++E).length) (j:=q)
        (j':=(G++E).length+Y.length) (by simp only [List.length_append];omega)
        (by simpa only [List.length_append] using far)
      rwa [eqseg] at incl
    have sep' : C.Sep (seg A (P.length+u.length) q) :=
      sep_mono (show C.Sep Y from ⟨_,a,ha,⟨10,List.infix_refl _⟩,⟨l,r,eq⟩,by rw [length_pw];exact le_rfl⟩) sub
    obtain ⟨Q,Sq,oq,rfl⟩ := ov
    obtain ⟨_,x,k₀,y₀,b,eu,ou⟩ := TState.ofWord_occ_of_long K.ax HA hA
    obtain ⟨_,x',k',y',b',ev,ov⟩ := TState.ofWord_occ_of_long K.ax HA oq
    rw [eu,L718.seg_eq_win] at sep'
    exact (TState.sep_inert_kept K.ax K.S1 K.Sle K.τS (TState.ofWord_invG K.ax HA)
      (TState.ofWord_nodup K.ax HA) succ ou ov sep' (h71_gap_split K.ax HA ou ov
        (by rw [←eu];simp only [List.length_append] at far;omega))).1

theorem facing_short {Z A G W raw Y : Wd m}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377≤n)
    (pass : Passes (ctxR T) Y) (scan : Z∈S47.SCan (ctxR T) ((n:ℚ)-115))
    (can : A∈(rankData T (tieCR T) (T.dec k)).Can) (facing : Facing T Z G raw)
    (rz : G++raw <+: Z) (zw : G++W <+: Z) (aw : G++W <+: A) (wl : W.length≤raw.length)
    (sh : S47.Short (ctxR T) 32 raw) (sw : S47.Short (ctxR T) 32 W)
    (three : GapMid.pw Y 3 <:+: raw)
    (hit : Y <:+: W) (safe : GapMid.pw Y 2 <:+: W ∨ NoEntry T A G W) : False := by
  obtain ⟨P,u,S,D,tr,gg,ds,ref⟩ := facing
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨e,f,threeEq⟩ := three
  have rr : raw=e++Y++Y++Y++f := by simpa [GapMid.pw,List.append_assoc] using threeEq.symm
  obtain ⟨J,ez⟩ := rz
  let U := G++e
  let B := U++Y++Y
  have eqZ : Z=B++Y++(f++J) := by
    calc Z = (G++raw)++J := ez.symm
         _ = _ := by rw [rr];simp only [B,U,List.append_assoc]
  have rawEnd : Z=P++u++D++raw++J := by simpa only [gg,List.append_assoc] using ez.symm
  have zl : (G++raw).length = G.length+e.length+3*Y.length+f.length := by
    rw [rr];simp only [List.length_append];omega
  have bl : B.length=G.length+e.length+2*Y.length := by simp only [B,U,List.length_append];omega
  have direct (b v) (oc : OccAt (ctxR T) 53 Z b v) (lt : P.length<b) : B.length≤b := by
    by_contra! starts
    by_cases ends : b+v.length ≤ (G++raw).length
    · exact cannot_end_in_band T ax tr.1 rawEnd ds sh oc lt (gg ▸ ends)
    · exact cannot_cross_cell T eqZ pass oc starts.le (by omega)
  obtain ⟨l,r,ww,escape⟩ : ∃ l r, W=l++Y++r ∧
      ((Y <+: r) ∨ NoEntry T A G W) := by
    rcases safe with ⟨p,t,eq⟩ | safe
    · exact ⟨p,Y++t,by simpa [GapMid.pw,List.append_assoc] using eq.symm,Or.inl (List.prefix_append _ _)⟩
    · obtain ⟨p,t,eq⟩ := hit
      exact ⟨p,t,eq.symm,Or.inr safe⟩
  have pre : G++l++Y <+: G++W := ⟨r,by rw [ww];simp only [List.append_assoc]⟩
  have wlen := congrArg List.length ww
  simp only [List.length_append] at wlen
  have sep : (ctxR T).Sep Y := by
    obtain ⟨a,ha,inY⟩ := pass.1
    exact ⟨_,a,ha,⟨10,List.infix_refl _⟩,inY,by rw [length_pw];exact le_rfl⟩
  apply fixed_one T spec odd hn scan can tr gg ref pass.1 (pre.trans zw) (pre.trans aw)
    (by omega) (show B <+: Z from ⟨Y++(f++J),by simpa only [List.append_assoc] using eqZ.symm⟩)
    (show B=U++Y++Y from rfl) sep sep (by simp [U,gg,Nat.add_assoc]) direct
  intro b v oc lt
  by_contra! starts
  obtain ⟨JJ,ea⟩ := aw
  have endA : A=P++u++D++W++JJ := by simpa only [gg,List.append_assoc] using ea.symm
  obtain ⟨JZ,full⟩ := pre.trans zw
  obtain ⟨S',guard⟩ := L519.longOcc_common_prefix (R':=r++JJ) (X:=G++l++Y)
    (R:=JZ) (P:=P) (u:=u) (S:=S) (C:=ctxR T) (θ:=53)
    (full.symm ▸ tr.1)
    (by have hp : 0<Y.length := by
          obtain ⟨a,ha,h⟩ := pass.1
          have sz := h.length_le
          rw [length_pw] at sz
          have := (ax.root_primitive a ha).length_pos
          omega
        rw [gg];simp only [List.length_append];omega)
  have ae : A=(G++l++Y)++(r++JJ) := by
    calc A = (G++W)++JJ := ea.symm
         _ = _ := by rw [ww];simp only [List.append_assoc]
  rw [←ae] at guard
  by_cases ends : b+v.length≤(G++W).length
  · exact cannot_end_in_band T ax guard endA ds sw oc lt (gg ▸ ends)
  · rcases escape with ⟨t,rt⟩ | free
    · have eq : A=(G++l++Y)++Y++(t++JJ) := by rw [ae,←rt];simp only [List.append_assoc]
      have sz := congrArg List.length rt
      simp only [List.length_append] at sz starts ends ⊢
      exact cannot_cross_cell T eq pass oc (by simp only [List.length_append];omega)
        (by simp only [List.length_append];omega)
    · by_cases ge : G.length≤b
      · exact free b v ge (by simp only [List.length_append] at starts;omega) oc
      have eq : A=(G++l)++Y++(r++JJ) := ae
      exact cannot_cross_cell T eq pass oc (by simp;omega) (by simp only [List.length_append] at ends ⊢;omega)

end BurnsideOdd.PreparedLayout
