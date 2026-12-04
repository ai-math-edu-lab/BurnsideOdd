import BurnsideOdd.Sp12YPrice

namespace BurnsideOdd.Sp12Y

open RankCtx RankR Ind S71 S71d GapMid Sp12C RunCls Sp12X

variable {α : Type*} {C : RankCtx α}

private theorem subPS {A B : List α} (h : PS C B) (s : A <:+: B) : PS C A := by
  rcases h with ⟨c,hc,f⟩ | free
  · exact Or.inl ⟨c,hc,S47.frac_sub f s⟩
  · exact Or.inr (fun c hc sub => free c hc (sub.trans s))

private def cutSlots : List (List α) → ℕ → ℕ → List (List α)
  | [],_,_ => []
  | a::as,i,j => seg a i j :: cutSlots as (i-a.length) (j-a.length)

private theorem cutSlots_eq (as : List (List α)) {i j : ℕ} (le : i ≤ j) :
    (cutSlots as i j).flatten = seg as.flatten i j := by
  induction as generalizing i j with
  | nil => simp [cutSlots,seg]
  | cons a as ih =>
    simp only [cutSlots,List.flatten_cons,seg_concat _ _ le,ih (Nat.sub_le_sub_right le _)]

private theorem cutSlots_good {as : List (List α)} (h : ∀ a ∈ as, PS C a) (i j : ℕ) :
    ∀ a ∈ cutSlots as i j, PS C a := by
  induction as generalizing i j with
  | nil => simp [cutSlots]
  | cons a as ih =>
    intro w hw
    rcases List.mem_cons.mp hw with eq | mem
    · exact eq ▸ subPS (h a (by simp)) (seg_infix a i j)
    · exact ih (fun a mem => h a (by simp [mem])) _ _ w mem

private theorem cutSlots_len (as : List (List α)) (i j : ℕ) : (cutSlots as i j).length=as.length := by
  induction as generalizing i j with
  | nil => rfl
  | cons a as ih => simp [cutSlots,ih]

private theorem restrict_row {V L R A B : List α} (front mid back : List (List α)) {i j : ℕ}
    (lt : i ≤ j) (word : GapMid.pw V 12 = seg (front.flatten ++ A ++ mid.flatten ++ B ++ back.flatten) i j)
    (ha : A <:+: L) (hb : B <:+: R) (f : ∀ w ∈ front, PS C w) (m : ∀ w ∈ mid, PS C w)
    (b : ∀ w ∈ back, PS C w) :
    let u := front.flatten.length
    let w := u+A.length+mid.flatten.length
    ∃ g : GridRow C V L R, g.before = cutSlots front i j ∧ g.between.length=mid.length ∧
      g.afterArm=cutSlots back (i-(w+B.length)) (j-(w+B.length)) ∧
      g.leftArm=seg A (i-u) (j-u) ∧ g.rightArm=seg B (i-w) (j-w) := by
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
  exact ⟨g,rfl,cutSlots_len ..,rfl,rfl,rfl⟩

variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))

private theorem sidePS (ax : (ctxR T).Axioms) {S : Wd m} (h : P719a.SideBitC (ctxR T) S) :
    PS (ctxR T) S := by
  right
  intro a ha
  rcases h with rfl | ⟨d,hd,sub⟩
  · exact pw_nil_free (List.ne_nil_of_length_pos (ax.root_primitive a ha).length_pos) (by decide)
  · exact side_noPow T ax hd sub ha

section Compression

variable {V L R : List α}

private noncomputable def omitVacant (ss : List (List α)) : List (List α) := by
  classical
  exact if ss.flatten=[] then [] else ss

private theorem omit_flat (ss : List (List α)) : (omitVacant ss).flatten=ss.flatten := by
  classical
  unfold omitVacant
  split <;> simp_all <;> assumption

private theorem omit_sub (ss : List (List α)) : ∀ w ∈ omitVacant ss, w∈ss := by
  classical
  unfold omitVacant
  split <;> simp_all <;> assumption

private noncomputable def compact (g : GridRow C V L R) : GridRow C V L R :=
  {g with
    before := omitVacant g.before
    afterArm := omitVacant g.afterArm
    word := by rw [omit_flat,omit_flat];exact g.word
    other := by
      intro a ha
      apply g.other
      simp only [List.mem_append] at ha ⊢
      rcases ha with (h|h)|h
      · exact Or.inl (Or.inl (omit_sub _ _ h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr (omit_sub _ _ h)}

private theorem end_price {ss : List (List α)} (len : ss.length=2) :
    (omitVacant ss).length + (if ss.flatten.isEmpty then 1 else 0) ≤ 2 := by
  classical
  by_cases h : ss.flatten=[]
  · simp [omitVacant,h]
  · simpa [omitVacant,h,List.isEmpty_iff] using len.le

end Compression

structure PricedRow (A' E B' V X L M R : Wd m) (q : ℕ) where
  row : GridRow (ctxR T) V L R
  s : ℕ
  e : ℕ
  pp : ℕ
  qq : ℕ
  D : Wd m
  F : Wd m
  stretch : Align.StretchE T (tieCR T) X L M (Cw T (T.dec k) A' E B') s e pp qq D F
  guard : CoreWide.RightS T X L M pp qq
  eL : ℕ
  eR : ℕ
  gL : ℕ
  gR : ℕ
  leftFlag : eL≤1
  rightFlag : eR≤1
  leftGain : gL≤1
  rightGain : gR≤1
  price : row.boundaries+eL+eR ≤ 6+gL+gR
  savings : SeamSavings T A' B' X L M R gL gR
  placed :
    let C := Cw T (T.dec k) A' E B'
    let i := q-min q s
    let j := q+12*V.length-min q s
    let u := (seg C (min q s) s ++ D).length
    let A := seg L pp qq
    let w := u+A.length+(midSlice L M pp qq).length
    let B := seg R (pp-(L.length+M.length)) (qq-(L.length+M.length))
    row.leftArm=seg A (i-u) (j-u) ∧ row.rightArm=seg B (i-w) (j-w) ∧
      (u < i → eL=1) ∧ (j < w+B.length → eR=1)

theorem priced_row {A B A' E B' V a₀ a₁ G pre suf X L M R : Wd m} {kr mm}
    (hk : 1 ≤ k) (hn : 449 ≤ n)
    (h : Pre T (tieCR T) (T.dec k) A B A' E B' V a₀ a₁ G kr mm 12 pre suf)
    (anchor : Anchor12 T A' E B' X L M R) :
    Nonempty (PricedRow T A' E B' V X L M R (q0 T (T.dec k) A' E B' pre)) := by
  classical
  let C := Cw T (T.dec k) A' E B'
  let q := q0 T (T.dec k) A' E B' pre
  let t := q+12*V.length
  obtain ⟨win,len⟩ := pre_window T h
  obtain ⟨s,e,_,_,pp,qq,D,F,_,_,_,_,_,rf,_,lf,guards,st⟩ :=
    CoreWider.cWider_stretchBounds_holds T (tieCR T) (T.dec k) (CoreBroad.altLeftSides m n 12)
      (κ := (n:ℚ)-137) (by decide) (by omega) (by norm_num)
      A B A' E B' V a₀ a₁ G kr mm 12 pre suf X L M R h.1 h.2.1 h.2.2.1 h.2.2.2.1 (by decide)
      anchor.1 anchor.2.2.1 anchor.2.2.2.1 anchor.2.2.2.2.1 anchor.2.1
      (noRemHitW_of_noLong T (tieCR T) h.2.2.2.2)
  obtain ⟨se,ec,pq,_,spell,hd,hf,_⟩ := st.1
  obtain ⟨ws,gL,gR,middle,mps,gl,gr,mp,sav⟩ := middle_price T hk hn h.1 anchor
  let f₀ := seg C (min q s) s
  let f₁ := seg C e (max t e)
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have empty : PS (ctxR T) [] := sidePS T ax (Or.inl rfl)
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
  have word : GapMid.pw V 12 = seg ([f₀,D].flatten ++ A₀ ++ ms.flatten ++ B₀ ++ [F,f₁].flatten)
      (q-min q s) (t-min q s) := by
    simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,leftWing,rightWing,List.append_assoc] using w
  obtain ⟨g,front,med,back,la,ra⟩ := restrict_row (L:=L) (R:=R) [f₀,D] ms [F,f₁] (show q-min q s ≤ t-min q s by dsimp [t]; omega)
    word (seg_infix ..) (seg_infix ..)
    (by simpa using And.intro ps₀ (sidePS T ax hd))
    (cutSlots_good mps _ _) (by simpa using And.intro (sidePS T ax hf) ps₁)
  have f2 : g.before.length=2 := by rw [front,cutSlots_len];rfl
  have b2 : g.afterArm.length=2 := by rw [back,cutSlots_len];rfl
  let eL := if g.before.flatten.isEmpty then 1 else 0
  let eR := if g.afterArm.flatten.isEmpty then 1 else 0
  have fc := end_price f2
  have bc := end_price b2
  change (omitVacant g.before).length+eL≤2 at fc
  change (omitVacant g.afterArm).length+eR≤2 at bc
  have ml : g.between.length=ws.length := med.trans (cutSlots_len ..)
  refine ⟨⟨compact g,s,e,pp,qq,D,F,st,guards,eL,eR,gL,gR,by dsimp [eL];split <;> decide,
    by dsimp [eR];split <;> decide,gl,gr,?_,sav,?_⟩⟩
  · change (omitVacant g.before).length+g.between.length+(omitVacant g.afterArm).length+1+eL+eR≤6+gL+gR
    omega
  · dsimp only
    have lenF : [f₀,D].flatten.length=(f₀++D).length := by simp
    have midlen : (midSlice L M pp qq).length=ms.flatten.length := congrArg List.length mse
    refine ⟨by simpa only [compact,lenF] using la,by simpa only [compact,lenF,midlen] using ra,?_,?_⟩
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

end BurnsideOdd.Sp12Y
