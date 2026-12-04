import BurnsideOdd.Sp12USuffix

namespace BurnsideOdd.Sp12U

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X

variable {α : Type*}

theorem common_seg {L Z A : List α} (lz : L <+: Z) (la : L <+: A) {b e : ℕ} (he : e≤L.length) :
    seg Z b e=seg A b e := by
  obtain ⟨s,hs⟩ := lz
  obtain ⟨t,ht⟩ := la
  simp only [←hs,←ht,seg,List.take_append_of_le_length he]

theorem occ_segment {C : RankCtx α} {W v c : List α} {θ b i e : ℕ}
    (occ : OccAt C θ W b v) (frac : FracPower c v) (lo : b≤ i) (hi : e≤b+v.length) (ord : i≤e) :
    FracPower c (seg W i e) := by
  rw [L718.seg_eq_win]
  apply S47.frac_sub frac
  rw [←occ.win]
  exact win_sub W lo (by omega) occ.end_le

theorem arm_test {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449≤n)
    {Z A L D tail Y w G a P u S : Wd m} {p raw near far K j : ℕ}
    (pat : PatD (ctxR T) Y w G a) (span : seg Z p (p+(Pat Y w K).length)=Pat Y w K)
    (lz : L <+: Z) (wa : A=L++D++tail)
    (room : p+(Pat Y w K).length≤L.length) (endRaw : p+(Pat Y w K).length≤far)
    (np : near≤p) (rn : raw≤near) (fz : far≤Z.length)
    (sh : S47.Short (ctxR T) 14 (seg Z near far))
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-137)) (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S)
    (guard : P.length+u.length ≤ raw)
    (side : S47.Short (ctxR T) 12 (seg Z (P.length+u.length) raw))
    (pair : j+1≤K) (outer : 2≤j ∨ near=raw ∨
      (1≤j ∧ ∀ c ∈ (ctxR T).Root, ¬ FracPower c (seg Z near (p+w.length))))
    (inner : j+3≤K ∨ (L.length≤far ∧ (∀ c ∈ (ctxR T).Root, ¬ FracPower c (seg Z L.length far)) ∧
      S47.Short (ctxR T) 12 D ∧ ¬ ReadsInto (ctxR T) (L++D) tail)) : False := by
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have la : L <+: A := ⟨D++tail,by rw [wa,List.append_assoc]⟩
  obtain ⟨pz,pa⟩ := shared_span lz la room span
  have ts : (Z.take p).length=p := by rw [List.length_take];omega
  obtain ⟨W,hW,b,v,oc,bl,eh⟩ := pair_hit T spec odd hn pat pair pz pa scan can turn (by rw [ts];omega)
  rw [ts,Nat.succ_mul] at bl
  rw [ts] at eh
  obtain ⟨lw,pre⟩ : L <+: W ∧ Z.take p ++ Pat Y w K <+: W := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hW
    rcases hW with rfl|rfl
    · exact ⟨lz,pz⟩
    · exact ⟨la,pa⟩
  obtain ⟨rest,word⟩ := pre
  have lim := length_pat Y w K
  have innerStart := Nat.mul_le_mul_right Y.length pair
  rw [Nat.succ_mul] at innerStart
  have wy := pat.w_le
  have wl := pat.t_le
  have yp := pat.ypos
  have common {i e : ℕ} (le : e≤L.length) := common_seg lz lw (b:=i) le
  have shortSeg {i e : ℕ} (l : near≤ i) (h : e≤far) (ll : e≤L.length) :
      S47.Short (ctxR T) 14 (seg W i e) := common ll ▸ sh.infix (seg_sub _ l h)
  obtain ⟨c,hc,fc,big⟩ := oc.root
  have contained (hs : near≤b) (hf : b+v.length≤far) (hl : b+v.length≤L.length) : False := by
    have ss := shortSeg hs hf hl
    rw [L718.seg_eq_win,Nat.add_sub_cancel_left,oc.win] at ss
    have := ss c hc v (List.infix_refl _) fc
    omega
  have earlyEnd (bef : b≤p) : b+v.length < p+Y.length+(ctxR T).τ*a.length := by
    have h := Loc4.occ_leftK ax pat (by omega : 1≤K) word.symm oc (by rwa [ts])
    rwa [ts] at h
  by_cases early : b<near
  · have stop := earlyEnd (by omega)
    have few := Nat.le_mul_of_pos_left Y.length (show 0<K by omega)
    rcases outer with two|anch|⟨one,unmarked⟩
    · have := Nat.mul_le_mul_right Y.length two
      omega
    · have endp : b+v.length ≤ p+(Pat Y w K).length := by omega
      have emin : P.length+u.length < L.length := by omega
      have ⟨S',ocW⟩ : ∃ S', (ctxR T).LongOcc 63 W P u S' := by
        obtain ⟨r,rr⟩ := lz
        obtain ⟨t,tt⟩ := lw
        have o := turn.1
        rw [←rr] at o
        rw [←tt];exact L519.longOcc_common_prefix o emin
      have g : OccAt (ctxR T) 63 W P.length u := ⟨P,S',ocW,rfl⟩
      by_cases bf : b < P.length
      · have := oc.lt_end ax (by change 13≤63;decide) g bf; omega
      by_cases same : b=P.length
      · subst b;have eq := oc.unique g;rw [eq] at eh;omega
      let e := p+(Pat Y w K).length
      have wshort : S47.Short (ctxR T) (12+14) (seg W (P.length+u.length) e) := by
        rw [←common room,←GapMid.seg_append Z guard (by omega) (by omega)]
        exact side.append (sh.infix (seg_sub _ anch.le endRaw))
      rw [L718.seg_eq_win] at wshort
      have := guard_entry_bound T ax g oc (by omega) hc fc wshort endp (room.trans lw.length_le)
      omega
    · have := Nat.le_mul_of_pos_left Y.length one
      apply unmarked c hc
      rw [common (by omega)]
      exact occ_segment oc fc (by omega) (by omega) (by omega)
  rcases inner with two|⟨lcut,block,loss,noRead⟩
  · by_cases endp : b+v.length≤p+(Pat Y w K).length
    · exact contained (by omega) (by omega) (by omega)
    by_cases bp : b≤p
    · have := earlyEnd bp
      have := Nat.le_mul_of_pos_left Y.length (show 0<K by omega)
      omega
    have h := Inert.occ_rightK ax pat word.symm oc (by rw [ts];omega) (by rw [ts];omega)
    rw [ts] at h
    have mult := Nat.mul_le_mul_right Y.length two
    rw [Nat.add_mul] at mult
    omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hW
    rcases hW with heq|heq <;> rw [heq] at oc
    · by_cases stop : b+v.length≤far
      · have drop := sh.infix (seg_sub Z (by omega : near≤b) stop)
        rw [L718.seg_eq_win,Nat.add_sub_cancel_left,oc.win] at drop
        have := drop c hc v (List.infix_refl _) fc;omega
      exact block c hc (occ_segment oc fc (by omega) (by omega) lcut)
    · apply noRead
      apply entry_read wa oc (by rw [List.length_append];omega)
      have shL := shortSeg (i:=b) (by omega) lcut le_rfl
      rw [heq] at shL
      have ds : seg A L.length (L++D).length=D := by
        simpa only [List.length_append] using (GapMid.seg_eq wa)
      rw [←GapMid.seg_append A (by omega : b≤L.length) (by simp : L.length≤(L++D).length)
        (by rw [wa];simp),ds]
      exact shL.append loss

end BurnsideOdd.Sp12U
