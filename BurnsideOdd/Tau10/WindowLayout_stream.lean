import BurnsideOdd.Sp12XStream

namespace BurnsideOdd.WindowStream

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls

theorem pre_window {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))
    {A B A' E B' V a₀ a₁ G L R : Wd m} {kr mm}
    (h : Pre T (tieCR T) (T.dec k) A B A' E B' V a₀ a₁ G kr mm 10 L R) :
    let C := Cw T (T.dec k) A' E B'
    let q := q0 T (T.dec k) A' E B' L
    seg C q (q+10*V.length)=GapMid.pw V 10 ∧ q+10*V.length ≤ C.length := by
  let C := Cw T (T.dec k) A' E B'
  have eq := P719.decomp C A' B'
  have mid : P719.dM C A' B' = L ++ GapMid.pw V 10 ++ R := h.2.2.2.1
  rw [mid] at eq
  have word : C = (P719.lcp C A' ++ L) ++ GapMid.pw V 10 ++ (R ++ P719.dQ C A' B') := by
    conv_lhs => rw [eq]
    simp only [List.append_assoc]
  have segw := GapMid.seg_eq word
  have size := congrArg List.length word
  change seg C ((P719.lcp C A').length+L.length) _ = _ ∧ _ ≤ C.length
  simp only [List.length_append,length_pw] at segw size
  exact ⟨segw, by change (P719.lcp C A').length+L.length+10*V.length ≤ C.length; omega⟩

theorem stream_short {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 377 ≤ n)
    {A B A' E B' V a₀ a₁ G pre suf : Wd m} {kr mm}
    (h : Pre T (tieCR T) (T.dec k) A B A' E B' V a₀ a₁ G kr mm 10 pre suf) :
    ∀ W, FracPower V W → S47.Short (ctxR T) 53 W := by
  let C := Cw T (T.dec k) A' E B'
  let q := q0 T (T.dec k) A' E B' pre
  let a := a₀++a₁
  have nr := h.2.1
  have mark := h.2.2.1
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have vr : V ∉ (ctxR T).Root := fun r => nr.2.2.2 ((mem_root T).1 r)
  have vp := nr.1.length_pos
  have pref : GapMid.pw a 10 <:+: V.rotate kr := by
    rw [mark.2.2.2.1]
    exact (GapMid.pw_infix_of_le a mark.2.2.1 a₀).trans (List.prefix_append _ _).isInfix
  have size := pref.length_le
  rw [length_pw,List.length_rotate] at size
  obtain ⟨word,len⟩ := pre_window T h
  change seg C q (q+10*V.length)=GapMid.pw V 10 at word
  change q+10*V.length ≤ C.length at len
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
  have full := GapMid.split3 C (i:=q) (j:=q+10*V.length) (by omega) len
  rw [word] at full
  let U := C.take q ++ GapMid.pw V 4 ++ L
  let F := R ++ GapMid.pw V 3 ++ C.drop (q+10*V.length)
  have cz : C=U++z++F := by
    conv_lhs => rw [full]
    rw [show GapMid.pw V 10=GapMid.pw V 4 ++ GapMid.pw V 3 ++ GapMid.pw V 3 by
      rw [← GapMid.pw_add,← GapMid.pw_add]]
    nth_rw 1 [← eq]
    simp only [U,F,List.append_assoc]
  have left : U.length=q+4*V.length+L.length := by
    simp only [U,List.length_append,length_pw,List.length_take,Nat.min_eq_left (by omega : q≤C.length)]
  have lr := congrArg List.length eq
  simp only [List.length_append,length_pw] at lr
  have ee : U.length+z.length ≤ C.length := by rw [cz];simp
  by_contra! big
  have hit := GapMid.flank T ax nr.1 vr mark.1 pref (N:=10) (by decide) size word len h.2.2.2.2
    hc (s:=U.length) (e:=U.length+z.length) (by omega) ee
    (by rwa [GapMid.seg_eq cz]) (by omega) (by omega) (by omega)
  dsimp only [a] at size
  rcases hit with ⟨lt,_⟩ | ⟨lt,_⟩ <;> omega

end BurnsideOdd.WindowStream
