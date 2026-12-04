import BurnsideOdd.Sp12XCells

namespace BurnsideOdd.Sp12X

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls

theorem stream_short {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞)) (hn : 449 ≤ n)
    {A B A' E B' V a₀ a₁ G pre suf : Wd m} {kr mm}
    (h : Pre T (tieCR T) (T.dec k) A B A' E B' V a₀ a₁ G kr mm 12 pre suf) :
    ∀ W, FracPower V W → S47.Short (ctxR T) 63 W := by
  let C := Cw T (T.dec k) A' E B'
  let q := q0 T (T.dec k) A' E B' pre
  let a := a₀++a₁
  have nr := h.2.1
  have mark := h.2.2.1
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have vr : V ∉ (ctxR T).Root := fun r => nr.2.2.2 ((mem_root T).1 r)
  have vp := nr.1.length_pos
  have pref : GapMid.pw a 12 <:+: V.rotate kr := by
    rw [mark.2.2.2.1]
    exact (GapMid.pw_infix_of_le a mark.2.2.1 a₀).trans (List.prefix_append _ _).isInfix
  have size := pref.length_le
  rw [length_pw,List.length_rotate] at size
  obtain ⟨word,len⟩ := pre_window T h
  change seg C q (q+12*V.length)=GapMid.pw V 12 at word
  change q+12*V.length ≤ C.length at len
  intro W f c hc z sub fc
  have fz := S47.frac_sub f sub
  have small := frac_window_lt_two ax nr.1 vr mark.1 pref hc fz fc
  obtain ⟨r,letters⟩ := fz.letters
  have pos := Nat.mod_lt r vp
  have middle : z <:+: GapMid.pw V 3 := by
    apply infix_of_getElem (o:=r%V.length) (by rw [length_pw];omega)
    intro j hj
    rw [letters j hj,S71.getElem?_pow (by omega : r%V.length+j < 3*V.length)]
    apply pw_congr
    simp [Nat.add_mod]
  obtain ⟨L,R,eq⟩ := middle
  have full := GapMid.split3 C (i:=q) (j:=q+12*V.length) (by omega) len
  rw [word] at full
  let U := C.take q ++ GapMid.pw V 4 ++ L
  let F := R ++ GapMid.pw V 5 ++ C.drop (q+12*V.length)
  have cz : C=U++z++F := by
    conv_lhs => rw [full]
    rw [show GapMid.pw V 12=GapMid.pw V 4 ++ GapMid.pw V 3 ++ GapMid.pw V 5 by
      rw [← GapMid.pw_add,← GapMid.pw_add]]
    rw [← eq]
    simp only [U,F,List.append_assoc]
  have left : U.length=q+4*V.length+L.length := by
    simp only [U,List.length_append,length_pw,List.length_take,Nat.min_eq_left (by omega : q≤C.length)]
  have lr := congrArg List.length eq
  simp only [List.length_append,length_pw] at lr
  have ee : U.length+z.length ≤ C.length := by rw [cz];simp
  by_contra! big
  have hit := GapMid.flank T ax nr.1 vr mark.1 pref (N:=12) (by decide) size word len h.2.2.2.2
    hc (s:=U.length) (e:=U.length+z.length) (by omega) ee
    (by rwa [GapMid.seg_eq cz]) (by omega) (by omega) (by omega)
  dsimp only [a] at size
  rcases hit with ⟨lt,_⟩ | ⟨lt,_⟩ <;> omega

theorem run_one_short {m n : ℕ} (T : TowerFull m n 12 0 (1 : ℕ∞)) (hn : 449 ≤ n)
    {D : Wd m} (run : P719a.Lr D) : S47.Short (ctxR T) 1 D := by
  intro c hc w sub fc
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨r,h⟩ := fc.letters
  by_contra! bound
  have pos := (ax.root_primitive c hc).length_pos
  have hit : c.rotate r <:+: w := by
    apply infix_of_getElem (o:=0) (by simp;omega)
    intro i hi
    rw [Nat.zero_add, h i (by rw [List.length_rotate] at hi;omega),
      ← pw_of_lt hi,pw_rotate pos]
  have hr := ax.root_rotate c hc r
  have len := Low.root_len_two T (by omega) hr
  have prim := ax.root_primitive _ hr
  rcases P719a.lr_eq_rep (P719a.lr_infix run (hit.trans sub)) with e | ⟨d,e⟩
  · rw [e] at len;simp at len
  · have := prim [d] (c.rotate r).length (by rwa [List.flatten_replicate_singleton])
    omega

theorem rankTwo_small_entrant {m n : ℕ} (T : TowerFull m n 12 0 (1 : ℕ∞)) (hn : 449 ≤ n)
    {A B A' E B' V a₀ a₁ G pre suf : Wd m} {kr mm}
    (h : Pre T (tieCR T) (T.dec 1) A B A' E B' V a₀ a₁ G kr mm 12 pre suf)
    {W P u D F R c v : Wd m} {b : ℕ} (spell : W=P++u++D++F++R)
    (guard : OccAt (ctxR T) 63 W P.length u) (high : OccAt (ctxR T) 63 W b v)
    (run : P719a.Lr D) (stream : FracPower V F) (afterGuard : P.length < b)
    (ends : b+v.length≤(P++u++D++F).length) (hc : c ∈ (ctxR T).Root) (fc : FracPower c v) :
    v.length < 77*c.length := by
  have sh := (run_one_short T hn run).append (stream_short T hn h F stream)
  have weq : W=(P++u)++(D++F)++R := by simp only [spell,List.append_assoc]
  have winEq := win_of_eq weq
  rw [List.length_append] at winEq
  have len : (P++u++D++F).length-(P.length+u.length)=(D++F).length := by
    simp only [List.length_append];omega
  apply guard_entry_bound T (hyps T (by omega) (by decide) (by omega)).1 guard high afterGuard hc fc
    (K:=(P++u++D++F).length) (t:=64) _ ends (by rw [spell];simp)
  rwa [len,winEq]

theorem seamInput_witnesses {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞)) (hn : 449 ≤ n)
    {A' E B' X P w S a v Y x Q y : Wd m} (prod : Sp12C.ProdInst T (T.dec k) A' E B')
    (d : SeamInput T A' B' X P w S a v Y x Q y) :
    ∃ A ∈ (rankData T (tieCR T) (T.dec k)).Can, ∃ B ∈ (rankData T (tieCR T) (T.dec k)).Can,
      (T.dec k A B).A'=A' ∧ (T.dec k A B).D₃=E ∧ (T.dec k A B).B'=B' ∧
      SeamInput T A B X P w S a v Y x Q y := by
  obtain ⟨A,B,hA,hB,rfl,rfl,rfl⟩ := prod
  have comp := Final.comp_ih2 T (T.dec k) (by decide) (by omega)
  obtain ⟨_,ea,eb,_,_⟩ := T.ih10 k le_rfl A B (comp hA) (comp hB)
  have la : (T.dec k A B).A' <+: A := ⟨_,by conv_rhs => rw [ea];simp only [List.append_assoc]⟩
  have rb : (T.dec k A B).B' <:+ B := ⟨_,eb.symm⟩
  exact ⟨A,hA,B,hB,rfl,rfl,rfl,{d with left := d.left.trans la, right := d.right.trans rb}⟩

end BurnsideOdd.Sp12X
