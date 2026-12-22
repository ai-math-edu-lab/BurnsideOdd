import BurnsideOdd.Tau10.PreparedLayout_rows

namespace BurnsideOdd.PreparedLayout

open RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C RunCls

open WindowBranches

open Sp12X (seg_concat CellCap midSlice window_eq leftWing rightWing)

variable {α : Type*}

theorem passing_not_in' {C : RankCtx α} {Y W : List α}
    (p : Passes C Y) (t : PS C W) : ¬ Y <:+: W := by
  intro hit
  rcases t with ⟨b,hb,hf⟩ | free
  · exact p.2 b hb (S47.frac_sub hf hit)
  · obtain ⟨b,hb,sub⟩ := p.1
    exact free b hb (sub.trans hit)

variable {C : RankCtx α}

private theorem restrict_row' {V L R A B : List α} (front mid back : List (List α)) {i j : ℕ}
    (lt : i ≤ j) (word : GapMid.pw V 10 = seg (front.flatten ++ A ++ mid.flatten ++ B ++ back.flatten) i j)
    (ha : A <:+: L) (hb : B <:+: R) (f : ∀ w ∈ front, PS C w) (m : ∀ w ∈ mid, PS C w)
    (b : ∀ w ∈ back, PS C w) :
    let u := front.flatten.length
    let w := u+A.length+mid.flatten.length
    ∃ g : GridRow C V L R, g.before = cutSlots front i j ∧ g.between.length=mid.length ∧
      g.afterArm=cutSlots back (i-(w+B.length)) (j-(w+B.length)) ∧
      g.leftArm=seg A (i-u) (j-u) ∧ g.rightArm=seg B (i-w) (j-w) ∧
      g.between=cutSlots mid (i-(u+A.length)) (j-(u+A.length)) := by
  let u := front.flatten.length
  let v := u+A.length
  let w := v+mid.flatten.length
  let z := w+B.length
  let g : GridRow C V L R := {
    before := cutSlots front i j
    leftArm := seg A (i-u) (j-u)
    between := cutSlots mid (i-v) (j-v)
    rightArm := seg B (i-w) (j-w)
    afterArm := cutSlots back (i-z) (j-z)
    inLeft := (seg_infix ..).trans ha
    inRight := (seg_infix ..).trans hb
    word := by
      simp only [cutSlots_eq _ lt,cutSlots_eq _ (Nat.sub_le_sub_right lt _)]
      simpa only [seg_concat _ _ lt,List.length_append,u,v,w,z,Nat.add_assoc] using word
    other := by
      intro a h
      rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact cutSlots_good f _ _ a h
        · exact cutSlots_good m _ _ a h
      · exact cutSlots_good b _ _ a h }
  exact ⟨g,rfl,cutSlots_len ..,rfl,rfl,rfl,rfl⟩

theorem seam_left {L M A l mid : List α} {i j p q u : ℕ}
    (al : A = seg L p q)
    (left : l = seg A (i-u) (j-u))
    (md : mid = seg (midSlice L M p q) (i-(u+A.length)) (j-(u+A.length)))
    (ne : l ≠ []) (ne' : mid ≠ []) :
    L = (L.take p ++ A.take (i-u)) ++ l ∧ mid <+: M ∧
      (L.take p ++ A.take (i-u)).length = p + (i-u) ∧ p < L.length ∧ p < q ∧ i-u < A.length := by
  have pl := List.length_pos_of_ne_nil ne
  have pm := List.length_pos_of_ne_nil ne'
  rw [left, seg, List.length_drop, List.length_take] at pl
  rw [md, seg, List.length_drop, List.length_take] at pm
  have lenA : A.length = min q L.length - p := by rw [al, seg, List.length_drop, List.length_take]
  have lenN : (midSlice L M p q).length = min (q - L.length) M.length - (p - L.length) := by
    rw [midSlice, seg, List.length_drop, List.length_take]
  rw [lenN] at pm
  have qL : L.length ≤ q := by omega
  have pL : p < L.length := by omega
  have hA : A = L.drop p := by rw [al, seg, List.take_of_length_le qL]
  have hl : l = A.drop (i-u) := by rw [left, seg, List.take_of_length_le (by omega)]
  refine ⟨?_, ?_, ?_, pL, by omega, by omega⟩
  · rw [hl, List.append_assoc, List.take_append_drop, hA, List.take_append_drop]
  · rw [md, seg, show i-(u+A.length) = 0 by omega, List.drop_zero]
    refine (List.take_prefix _ _).trans ?_
    rw [midSlice, seg, show p - L.length = 0 by omega, List.drop_zero]
    exact List.take_prefix _ _
  · rw [List.length_append, List.length_take, List.length_take]; omega

theorem seam_right {L M R B r mid : List α} {i j p q v : ℕ}
    (br : B = seg R (p-(L.length+M.length)) (q-(L.length+M.length)))
    (right : r = seg B (i-(v+(midSlice L M p q).length)) (j-(v+(midSlice L M p q).length)))
    (md : mid = seg (midSlice L M p q) (i-v) (j-v))
    (ne : r ≠ []) (ne' : mid ≠ []) :
    R = r ++ (B.drop (j-(v+(midSlice L M p q).length)) ++ R.drop (q-(L.length+M.length))) ∧
      mid <:+ M ∧ L.length+M.length < q ∧ p < q ∧
      R.length - (q-(L.length+M.length)) ≤
        (B.drop (j-(v+(midSlice L M p q).length)) ++ R.drop (q-(L.length+M.length))).length ∧
      (B.length ≤ j-(v+(midSlice L M p q).length) →
        (B.drop (j-(v+(midSlice L M p q).length)) ++ R.drop (q-(L.length+M.length))).length =
          R.length - (q-(L.length+M.length))) := by
  obtain ⟨N, hN⟩ : ∃ N, N = midSlice L M p q := ⟨_, rfl⟩
  rw [← hN] at right md ⊢
  have pr := List.length_pos_of_ne_nil ne
  have pm := List.length_pos_of_ne_nil ne'
  rw [right, seg, List.length_drop, List.length_take] at pr
  rw [md, seg, List.length_drop, List.length_take] at pm
  have lenB : B.length = min (q-(L.length+M.length)) R.length - (p-(L.length+M.length)) := by
    rw [br, seg, List.length_drop, List.length_take]
  have lenN : N.length = min (q - L.length) M.length - (p - L.length) := by
    rw [hN, midSlice, seg, List.length_drop, List.length_take]
  have hq : L.length+M.length < q := by omega
  have hp : p < L.length+M.length := by omega
  have hB : B = R.take (q-(L.length+M.length)) := by
    rw [br, seg, show p-(L.length+M.length) = 0 by omega, List.drop_zero]
  have hr : r = B.take (j-(v+N.length)) := by
    rw [right, seg, show i-(v+N.length) = 0 by omega, List.drop_zero]
  refine ⟨?_, ?_, hq, by omega, ?_, ?_⟩
  · rw [← List.append_assoc, hr, List.take_append_drop, hB, List.take_append_drop]
  · have hm : mid = N.drop (i-v) := by rw [md, seg, List.take_of_length_le (by omega)]
    rw [hm]
    refine (List.drop_suffix _ _).trans ?_
    rw [hN, midSlice, seg, List.take_of_length_le (by omega)]
    exact List.drop_suffix _ _
  · rw [List.length_append, List.length_drop, List.length_drop]; omega
  · intro hb
    rw [List.length_append, List.length_drop, List.length_drop]; omega

section Compression

variable {V L R : List α}

private noncomputable def omitVacant' (ss : List (List α)) : List (List α) := by
  classical
  exact if ss.flatten=[] then [] else ss

private theorem omit_flat' (ss : List (List α)) : (omitVacant' ss).flatten=ss.flatten := by
  classical
  unfold omitVacant'
  split <;> simp_all <;> assumption

private theorem omit_sub' (ss : List (List α)) : ∀ w ∈ omitVacant' ss, w∈ss := by
  classical
  unfold omitVacant'
  split <;> simp_all <;> assumption

private noncomputable def compact' (g : GridRow C V L R) : GridRow C V L R :=
  {g with
    before := omitVacant' g.before
    afterArm := omitVacant' g.afterArm
    word := by rw [omit_flat',omit_flat'];exact g.word
    other := by
      intro a ha
      apply g.other
      simp only [List.mem_append] at ha ⊢
      rcases ha with (h|h)|h
      · exact Or.inl (Or.inl (omit_sub' _ _ h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr (omit_sub' _ _ h)}

private theorem end_price' {ss : List (List α)} (len : ss.length=2) :
    (omitVacant' ss).length + 2*(if ss.flatten.isEmpty then 1 else 0) ≤ 2 := by
  classical
  by_cases h : ss.flatten=[]
  · simp [omitVacant',h]
  · simpa [omitVacant',h,List.isEmpty_iff] using len.le

end Compression

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

private theorem sidePS' (ax : (ctxR T).Axioms) {S : Wd m} (h : P719a.SideBitC (ctxR T) S) :
    PS (ctxR T) S := by
  right
  intro a ha
  rcases h with rfl | ⟨d,hd,sub⟩
  · exact pw_nil_free (List.ne_nil_of_length_pos (ax.root_primitive a ha).length_pos) (by decide)
  · exact side_noPow T ax hd sub ha

def LeftView {A' E B' V X L M R : Wd m} {q : ℕ} (g : PricedRow T A' E B' V X L M R q) : Prop :=
  g.eL = 0 → ∃ raw', raw' <+: seg X g.pp g.qq ∧ FracPower V raw' ∧ g.row.leftArm <+: raw' ∧
    ∀ i, Passes (ctxR T) (V.rotate i) → GapMid.pw (V.rotate i) 3 <:+: raw'

def RightView {A' E B' V X L M R : Wd m} {q : ℕ} (g : PricedRow T A' E B' V X L M R q) : Prop :=
  g.eR = 0 → ∃ raw', raw' <:+ seg X g.pp g.qq ∧ FracPower V raw' ∧ g.row.rightArm <:+ raw' ∧
    ∀ i, Passes (ctxR T) (V.rotate i) → GapMid.pw (V.rotate i) 3 <:+: raw'

def RowShape {A' E B' V X L M R : Wd m} {q : ℕ} (g : PricedRow T A' E B' V X L M R q) : Prop :=
  g.row.before.length + 2*g.eL ≤ 2 ∧ g.row.afterArm.length + 2*g.eR ≤ 2 ∧
  g.row.between.length ≤ 1 + g.gL + g.gR ∧
  (g.row.leftArm ≠ [] → g.row.between.flatten ≠ [] →
    ∃ GL, L = GL ++ g.row.leftArm ∧ g.row.between.flatten <+: M ∧
      g.pp ≤ GL.length ∧ g.pp < L.length ∧ g.pp < g.qq ∧ (g.eL = 0 → GL.length = g.pp)) ∧
  (g.row.rightArm ≠ [] → g.row.between.flatten ≠ [] →
    ∃ GR, R = g.row.rightArm ++ GR ∧ g.row.between.flatten <:+ M ∧
      X.length - g.qq ≤ GR.length ∧ L.length+M.length < g.qq ∧ g.pp < g.qq ∧
      (g.eR = 0 → GR.length = X.length - g.qq))

theorem priced_row2 {A B A' E B' V a₀ a₁ G pre suf X L M R : Wd m} {kr mm}
    (hk : 1 ≤ k) (hn : 377 ≤ n)
    (h : Pre T (tieCR T) (T.dec k) A B A' E B' V a₀ a₁ G kr mm 10 pre suf)
    (anchor : Anchor11 T A' E B' X L M R) :
    ∃ g : PricedRow T A' E B' V X L M R (q0 T (T.dec k) A' E B' pre),
      LeftView T g ∧ RightView T g ∧ RowShape T g := by
  classical
  let C := Cw T (T.dec k) A' E B'
  let q := q0 T (T.dec k) A' E B' pre
  let t := q+10*V.length
  obtain ⟨win,len⟩ := pre_window T h
  obtain ⟨s,e,_,_,pp,qq,D,F,_,_,_,_,_,rf,_,lf,guards,st,_,_,_,_,editL,editR⟩ :=
    Sp12AO.cWiderS2_stretchBounds_holds T (tieCR T) (T.dec k) (Sp12AO.altLeftSides2 m n 10)
      (κ := (n:ℚ)-115) (by decide) (by omega) (by norm_num)
      A B A' E B' V a₀ a₁ G kr mm 10 pre suf X L M R h.1 h.2.1 h.2.2.1 h.2.2.2.1 (by decide)
      anchor.1 anchor.2.2.1 anchor.2.2.2.1 anchor.2.2.2.2.1 anchor.2.1
      (noRemHitW_of_noLong T (tieCR T) h.2.2.2.2)
  obtain ⟨se,ec,pq,qx,spell,hd,hf,_⟩ := st.1
  obtain ⟨ws,gL,gR,middle,mps,gl,gr,mp,sav⟩ := middle_price T hk hn h.1 anchor
  let f₀ := seg C (min q s) s
  let f₁ := seg C e (max t e)
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have empty : PS (ctxR T) [] := sidePS' T ax (Or.inl rfl)
  have ps₀ : PS (ctxR T) f₀ := by
    by_cases l : q<s
    · unfold f₀; rw [min_eq_left l.le]; exact Or.inl (lf l)
    · simpa [f₀,min_eq_right (by omega : s ≤ q),seg_empty C le_rfl] using empty
  have ps₁ : PS (ctxR T) f₁ := by
    by_cases l : e≤t
    · unfold f₁; rw [max_eq_left l]; exact Or.inl (rf l)
    · simpa [f₁,max_eq_right (by omega : t ≤ e),seg_empty C le_rfl] using empty
  let ms := cutSlots ws (pp-L.length) (qq-L.length)
  have mse : midSlice L M pp qq = ms.flatten := by
    rw [midSlice,middle,cutSlots_eq ws (Nat.sub_le_sub_right pq _)]
  have w := window_eq win (by omega) len se ec pq spell anchor.2.2.1
  rw [mse] at w
  let A₀ := seg L pp qq
  let B₀ := seg R (pp-(L.length+M.length)) (qq-(L.length+M.length))
  have word : GapMid.pw V 10 = seg ([f₀,D].flatten ++ A₀ ++ ms.flatten ++ B₀ ++ [F,f₁].flatten)
      (q-min q s) (t-min q s) := by
    simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,leftWing,rightWing,List.append_assoc] using w
  obtain ⟨g,front,med,back,la,ra,bt⟩ := restrict_row' (L:=L) (R:=R) [f₀,D] ms [F,f₁] (show q-min q s ≤ t-min q s by dsimp [t]; omega)
    word (seg_infix ..) (seg_infix ..)
    (by simpa using And.intro ps₀ (sidePS' T ax hd))
    (cutSlots_good mps _ _) (by simpa using And.intro (sidePS' T ax hf) ps₁)
  have f2 : g.before.length=2 := by rw [front,cutSlots_len];rfl
  have b2 : g.afterArm.length=2 := by rw [back,cutSlots_len];rfl
  let eL := if g.before.flatten.isEmpty then 1 else 0
  let eR := if g.afterArm.flatten.isEmpty then 1 else 0
  have fc := end_price' f2
  have bc := end_price' b2
  change (omitVacant' g.before).length+2*eL≤2 at fc
  change (omitVacant' g.afterArm).length+2*eR≤2 at bc
  have ml : g.between.length=ws.length := med.trans (cutSlots_len ..)
  let U := [f₀,D].flatten
  let J := [F,f₁].flatten
  let raw := seg X pp qq
  have rawEq : raw=A₀++ms.flatten++B₀ := by
    dsimp only [raw,A₀,B₀]
    rw [anchor.2.2.1,seg_concat (L++M) R pq,seg_concat L M pq,List.length_append,←mse]
    rfl
  have rawWord : GapMid.pw V 10=seg (U++raw++J) (q-min q s) (t-min q s) := by
    simpa only [U,J,rawEq,List.append_assoc] using word
  have lenF : [f₀,D].flatten.length=(f₀++D).length := by simp
  have midlen : (midSlice L M pp qq).length=ms.flatten.length := congrArg List.length mse
  have qt : q-min q s ≤ t-min q s := Nat.sub_le_sub_right (by dsimp [t];omega) _

  have hU : U.length=(f₀++D).length := by simp only [U]; simp
  have hR : raw.length=A₀.length+ms.flatten.length+B₀.length := by
    rw [rawEq];simp only [List.length_append]
  have dec : GapMid.pw V 10 = seg U (q-min q s) (t-min q s) ++
      seg raw (q-min q s-U.length) (t-min q s-U.length) ++
      seg J (q-min q s-(U.length+raw.length)) (t-min q s-(U.length+raw.length)) := by
    rw [rawWord,seg_concat _ _ qt,seg_concat _ _ qt,List.length_append]
  obtain ⟨raw',hr⟩ : ∃ r, r = seg raw (q-min q s-U.length) (t-min q s-U.length) := ⟨_,rfl⟩
  rw [← hr] at dec
  have fr : FracPower V raw' := ⟨10,by show raw' <:+: GapMid.pw V 10; rw [dec]; exact List.infix_append _ _ _⟩
  have cells (i : ℕ) (pass : Passes (ctxR T) (V.rotate i)) :
      GapMid.pw (V.rotate i) 3 <:+: raw' := by
    by_contra! no
    change CellCap (V.rotate i) raw' 2 at no
    have fU : ∀ x ∈ cutSlots [f₀,D] (q-min q s) (t-min q s), ¬ V.rotate i <:+: x := fun x hx =>
      passing_not_in' pass (cutSlots_good (by simpa using And.intro ps₀ (sidePS' T ax hd)) _ _ x hx)
    have fJ : ∀ x ∈ cutSlots [F,f₁] (q-min q s-(U.length+raw.length)) (t-min q s-(U.length+raw.length)),
        ¬ V.rotate i <:+: x := fun x hx =>
      passing_not_in' pass (cutSlots_good (by simpa using And.intro (sidePS' T ax hf) ps₁) _ _ x hx)
    have left := cap_left _ fU no
    have both := cap_right _ fJ left
    rw [cutSlots_eq _ qt,cutSlots_eq _ (Nat.sub_le_sub_right qt _),cutSlots_len,cutSlots_len] at both
    have inWin : GapMid.pw (V.rotate i) 9 <:+: GapMid.pw V 10 := ⟨_,_,(GapMid.pw_rotate V i 9).symm⟩
    rw [dec] at inWin
    exact both ((TowerFull.pow_prefix_le (a:=V.rotate i) (by simp : [f₀,D].length+2+[F,f₁].length+1≤9)).isInfix.trans inWin)
  have lv : eL=0 → q-min q s ≤ (f₀++D).length := by
    intro e0
    by_contra! clip
    have ff : g.before.flatten=[] := by
      rw [front,cutSlots_eq _ qt,seg,List.drop_eq_nil_of_le]
      rw [List.length_take,lenF]
      omega
    simp [eL,ff] at e0
  have rv : eR=0 → (f₀++D).length+raw.length ≤ t-min q s := by
    intro e0
    by_contra! clip
    have no : (t-min q s)-([f₀,D].flatten.length+A₀.length+ms.flatten.length+B₀.length)=0 := by
      rw [lenF]
      apply Nat.sub_eq_zero_of_le
      rw [hR] at clip
      omega
    have bf : g.afterArm.flatten=[] := by
      rw [back,cutSlots_eq _ (Nat.sub_le_sub_right (Nat.sub_le_sub_right (by dsimp [t]; omega : q ≤ t) (min q s)) _),no]
      simp [seg]
    simp [eR,bf] at e0
  refine ⟨⟨compact' g,s,e,pp,qq,D,F,st,guards,editL,editR,eL,eR,gL,gR,by dsimp [eL];split <;> decide,
    by dsimp [eR];split <;> decide,gl,gr,?_,?_,?_,sav,?_⟩,?_,?_,?_⟩
  · change (omitVacant' g.before).length+g.between.length+(omitVacant' g.afterArm).length+1+2*eL+2*eR≤6+gL+gR
    omega
  · intro l r
    have start : q-min q s ≤ U.length := by
      by_contra! lt
      have f : g.before.flatten=[] := by
        rw [front,cutSlots_eq _ qt,seg,List.drop_eq_nil_of_le]
        rw [List.length_take]
        exact (Nat.min_le_right _ _).trans lt.le
      simp [eL,f] at l
    have stop : U.length+raw.length ≤ t-min q s := by
      by_contra! lt
      have cut : t-min q s-(U.length+A₀.length+ms.flatten.length+B₀.length)=0 := by
        rw [rawEq,List.length_append,List.length_append] at lt;omega
      have f : g.afterArm.flatten=[] := by
        rw [back,cutSlots_eq _ (Nat.sub_le_sub_right qt _),cut];simp [seg]
      simp [eR,f] at r
    refine ⟨10,?_⟩
    have sub := seg_sub (U++raw++J) start stop
    rw [←rawWord,GapMid.seg_eq (show U++raw++J=U++raw++J from rfl)] at sub
    exact sub
  · intro i pass
    by_contra! cap
    change CellCap (V.rotate i) raw 2 at cap
    have left := cap_left [f₀,D] (fun w hw => passing_not_in' pass
      (by simpa using (show ∀ t∈[f₀,D], PS (ctxR T) t by simpa using And.intro ps₀ (sidePS' T ax hd)) w hw)) cap
    have both := cap_right [F,f₁] (fun w hw => passing_not_in' pass
      ((show ∀ t∈[F,f₁], PS (ctxR T) t by simpa using And.intro (sidePS' T ax hf) ps₁) w hw)) left
    have inWin : GapMid.pw (V.rotate i) 9 <:+: GapMid.pw V 10 := ⟨_,_,(GapMid.pw_rotate V i 9).symm⟩
    exact both ((TowerFull.pow_prefix_le (by simp : [f₀,D].length+2+[F,f₁].length+1≤9)).isInfix.trans
      (inWin.trans (rawWord ▸ seg_infix ..)))
  · dsimp only
    refine ⟨by simpa only [compact',lenF] using la,by simpa only [compact',lenF,midlen] using ra,?_,?_⟩
    · intro clip
      have ff : g.before.flatten=[] := by
        rw [front,cutSlots_eq _ (by dsimp [t];omega),seg,List.drop_eq_nil_of_le]
        rw [List.length_take,lenF]
        change (f₀++D).length<q-min q s at clip
        omega
      simp [eL,ff]
    · intro clip
      have no : (t-min q s)-([f₀,D].flatten.length+A₀.length+ms.flatten.length+B₀.length)=0 := by
        rw [lenF,← midlen]
        exact Nat.sub_eq_zero_of_le (Nat.le_of_lt clip)
      have bf : g.afterArm.flatten=[] := by
        rw [back,cutSlots_eq _ (Nat.sub_le_sub_right (Nat.sub_le_sub_right (by dsimp [t]; omega : q ≤ t) (min q s)) _),no]
        simp [seg]
      simp [eR,bf]
  ·
    unfold LeftView
    intro e0
    have i0 := lv e0
    have z : q-min q s-U.length=0 := by omega
    have rp : raw' <+: raw := by
      rw [hr,z,seg,List.drop_zero]
      exact List.take_prefix _ _
    have la2 : g.leftArm = seg A₀ (q-min q s-(f₀++D).length) (t-min q s-(f₀++D).length) := by
      simpa only [lenF] using la
    have armEq : g.leftArm = A₀.take (t-min q s-(f₀++D).length) := by
      rw [la2,show q-min q s-(f₀++D).length=0 by omega,seg,List.drop_zero]
    have ap : A₀ <+: raw := ⟨ms.flatten++B₀,by rw [rawEq,List.append_assoc]⟩
    refine ⟨raw',rp,fr,?_,cells⟩
    show g.leftArm <+: raw'
    rw [armEq]
    apply List.prefix_of_prefix_length_le ((List.take_prefix _ _).trans ap) rp
    have rl : raw'.length=min (t-min q s-U.length) raw.length := by
      rw [hr,z,seg,List.drop_zero,List.length_take]
    rw [List.length_take,rl,hR]
    omega
  ·
    unfold RightView
    intro e0
    have j0 := rv e0
    have big : raw.length ≤ t-min q s-U.length := by omega
    have req : raw' = raw.drop (q-min q s-U.length) := by
      rw [hr,seg,List.take_of_length_le big]
    have rs : raw' <:+ raw := by rw [req];exact List.drop_suffix _ _
    have ra2 : g.rightArm = seg B₀ (q-min q s-((f₀++D).length+A₀.length+ms.flatten.length))
        (t-min q s-((f₀++D).length+A₀.length+ms.flatten.length)) := by
      simpa only [lenF] using ra
    have armEq : g.rightArm = B₀.drop (q-min q s-((f₀++D).length+A₀.length+ms.flatten.length)) := by
      rw [ra2,seg,List.take_of_length_le (by omega)]
    have bs : B₀ <:+ raw := ⟨A₀++ms.flatten,by rw [rawEq]⟩
    refine ⟨raw',rs,fr,?_,cells⟩
    show g.rightArm <:+ raw'
    rw [armEq]
    apply List.suffix_of_suffix_length_le ((List.drop_suffix _ _).trans bs) rs
    rw [List.length_drop,req,List.length_drop,hR]
    omega
  ·
    have btf : g.between.flatten = seg (midSlice L M pp qq)
        (q-min q s-((f₀++D).length+A₀.length)) (t-min q s-((f₀++D).length+A₀.length)) := by
      rw [bt, cutSlots_eq _ (Nat.sub_le_sub_right qt _), ← mse, lenF]
    refine ⟨fc, bc, by change g.between.length ≤ 1+gL+gR; omega, ?_, ?_⟩
    · intro ne ne'
      change g.leftArm ≠ [] at ne
      change g.between.flatten ≠ [] at ne'
      have la2 : g.leftArm = seg A₀ (q-min q s-(f₀++D).length) (t-min q s-(f₀++D).length) := by
        simpa only [lenF] using la
      obtain ⟨e1,e2,e3,e4,e5,e6⟩ := seam_left (L:=L) (M:=M) (A:=A₀) rfl la2 btf ne ne'
      refine ⟨_, e1, e2, by dsimp only; rw [e3]; omega, e4, e5, ?_⟩
      intro e0
      dsimp only at e0 ⊢
      have i0 := lv e0
      rw [e3]
      omega
    · intro ne ne'
      change g.rightArm ≠ [] at ne
      change g.between.flatten ≠ [] at ne'
      have ra2 : g.rightArm = seg B₀
          (q-min q s-((f₀++D).length+A₀.length+(midSlice L M pp qq).length))
          (t-min q s-((f₀++D).length+A₀.length+(midSlice L M pp qq).length)) := by
        simpa only [lenF, ← midlen] using ra
      obtain ⟨e1,e2,e3,e4,e5,e6⟩ := seam_right (L:=L) (M:=M) (R:=R) (B:=B₀)
        (v := (f₀++D).length+A₀.length) rfl ra2 btf ne ne'
      have xl : X.length = L.length+M.length+R.length := by
        rw [anchor.2.2.1]; simp only [List.length_append]
      have qxl : qq ≤ X.length := qx
      refine ⟨_, e1, e2, by dsimp only; omega, e3, e4, ?_⟩
      intro e0
      dsimp only at e0 ⊢
      have j0 := rv e0
      have bl : B₀.length ≤ t-min q s-((f₀++D).length+A₀.length+(midSlice L M pp qq).length) := by
        omega
      rw [e6 bl]
      omega

end BurnsideOdd.PreparedLayout
