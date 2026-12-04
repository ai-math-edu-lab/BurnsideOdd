import BurnsideOdd.ThickWider

namespace BurnsideOdd.CoreWide

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

open private cBroad_exclude_four from BurnsideOdd.CoreBroadB in
theorem left_at (hT : T.toTower.RelSpecUpTo k)
    (hodd : n%2=1) (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {d : ℕ} (hd : 7*τ+4 ≤ d)
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R S₀ S₁ : Wd m}
    {kr N s₀ s₁ s₃ pp qq j : ℕ} (ht : Tight T V)
    (fw : FreeWin T dec d A B A' E B' V a₀ a₁ G kr τ N L₁ R₁ Z L M R)
    (stE : Align.StretchE T (tieCR T) Z L M (Cw T dec A' E B') s₀ s₃ pp qq S₀ S₁)
    (cut₁ : s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)))
    (spell : S71d.seg (Cw T dec A' E B') j (j+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length) =
      Pat (V.rotate kr) (w0 a₀ a₁ τ) 3)
    (late : q0 T dec A' E B' L₁ ≤ s₀+S₀.length)
    (start : s₀+S₀.length ≤ j)
    (cutL : j+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length ≤ s₁)
    (inWin : j+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length ≤ q0 T dec A' E B' L₁+N*V.length) :
    False := by
  obtain ⟨st,side⟩ := stE
  let Y := V.rotate kr
  let w := w0 a₀ a₁ τ
  let q := q0 T dec A' E B' L₁
  let v := N * V.length
  obtain ⟨inst,nr,data,window,scan,anc,can,noLong⟩ := fw
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have D : Loc4.PatD (ctxR T) Y w G (a₀ ++ a₁) := Loc4.patD_rotV T hC nr data
  have yp : 0 < Y.length := D.ypos
  have wp : 0 < w.length :=
    (Nat.mul_pos (show 0 < (ctxR T).τ by rw [ctxR_τ]; omega)
      (hC.root_primitive _ D.root).length_pos).trans_le D.t_le
  obtain ⟨hs03,hs3C,hpq,hqZ,stretch,side0,side1,turnL,turnR⟩ := st
  let C := Cw T dec A' E B'
  change s₃ ≤ C.length at hs3C
  have size := length_pat Y w 3
  change j + (Pat Y w 3).length ≤ s₁ at cutL
  change j + (Pat Y w 3).length ≤ q + v at inWin
  let c := s₀ + S₀.length
  let b := c + (qq-pp)
  have parts : S71d.seg C s₀ s₃ = S₀ ++ (S71d.seg Z pp qq ++ S₁) := by
    simpa only [List.append_assoc] using stretch
  obtain ⟨first,rest⟩ := GapMid.seg_split C S₀ _ hs03 hs3C parts
  have oldLen := GapMid.length_seg Z hpq hqZ
  have stretchLen := GapMid.length_seg C hs03 hs3C
  rw [parts, List.length_append, List.length_append, oldLen] at stretchLen
  have cs : c ≤ s₃ := by dsimp [c]; omega
  obtain ⟨old,last⟩ := GapMid.seg_split C (S71d.seg Z pp qq) S₁ cs hs3C rest
  rw [oldLen] at old last
  change S71d.seg C c b = S71d.seg Z pp qq at old
  have bs : b ≤ s₃ := by dsimp [b,c]; omega
  have cb : c ≤ b := by dsimp [b]; omega
  have eqEnd : pp + (b-c) = qq := by dsimp [b]; omega
  have align {j l : ℕ} (lo : c ≤ j) (hi : j+l ≤ b) :=
    seg_aligned (W := C) (Z := Z) (g := pp) (bs.trans hs3C) cb (by rw [eqEnd]; exact hqZ)
      (by rw [eqEnd]; exact old) lo hi
  have cut := cut₁
  change s₁ = s₀ + (S₀.length + (max pp (min L.length qq) - pp)) at cut
  have cc : c = s₀ + S₀.length := rfl
  change c ≤ j at start
  have ppL : pp < L.length := by omega
  have ppq : pp < qq := by omega
  have s1b : s₁ ≤ b := by dsimp [b]; omega
  obtain ⟨P,u,S,E₂,tr,sideE,sideWord⟩ := side ppL ppq
  have su := congrArg List.length tr.1.1
  rw [sideWord] at su
  simp only [List.length_append,List.length_drop] at su
  have sideEnd : P.length+u.length+E₂.length = pp := by omega
  have sE : S71d.seg Z (P.length+u.length) pp = E₂ := by
    apply S71d.seg_eq (P := P++u) (Q := Z.drop pp)
    · simpa only [List.append_assoc,sideWord] using tr.1.1
    · rw [List.length_append]
    · rw [List.length_append,sideEnd]
  let x := pp+(j-c)
  have ax : x+c = pp+j := by dsimp [x]; omega
  have sy : j+(Pat Y w 3).length ≤ b := by omega
  have text := (align start sy).symm.trans spell
  have toL : x+(Pat Y w 3).length ≤ L.length := by dsimp [x]; omega
  have lz : L <+: Z := ⟨M++R,by rw [anc.1,List.append_assoc]⟩
  apply cBroad_exclude_four T dec hT hodd hτ hn hd inst.1.1 lz (anc.2.1.trans inst.1.2.2.1)
    scan nr ht data tr sideE sE (by omega) (by dsimp [x]; omega) toL text
  let e := x+(Pat Y w 3).length
  have pe : pp ≤ e := by dsimp [e,x]; omega
  have same := align (le_refl c) (show c+(e-pp) ≤ b by dsimp [e,x]; omega)
  rw [Nat.sub_self,Nat.add_zero,Nat.add_sub_of_le pe] at same
  change FracPower Y (S71d.seg Z pp e)
  rw [← same]
  have decomp := P719.decomp C A' B'
  change P719.dM C A' B' = _ at window
  rw [window] at decomp
  have whole : C = (P719.lcp C A' ++ L₁) ++ GapMid.pw V N ++ (R₁ ++ P719.dQ C A' B') := by
    simpa only [List.append_assoc] using decomp
  have winSpell : S71d.seg C q (q+v) = GapMid.pw V N := by
    apply S71d.seg_eq whole <;> simp [q,q0,off,v,C]
  apply S71b.fracPower_rotate nr.1.length_pos _ kr
  apply S71.fracPower_infix (show FracPower V (GapMid.pw V N) from ⟨N,List.infix_refl _⟩)
  rw [← winSpell]
  apply S71d.seg_sub C
  · change q ≤ s₀+S₀.length; exact late
  · dsimp [e,x] at *; omega

theorem right_at (hT : T.toTower.RelSpecUpTo k)
    (hodd : n%2=1) (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {d : ℕ} (hd : 7*τ+4 ≤ d)
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R S₀ S₁ : Wd m}
    {kr N s₀ s₁ s₂ s₃ pp qq j : ℕ} (ht : Tight T V)
    (fw : FreeWin T dec d A B A' E B' V a₀ a₁ G kr τ N L₁ R₁ Z L M R)
    (stE : Align.StretchE T (tieCR T) Z L M (Cw T dec A' E B') s₀ s₃ pp qq S₀ S₁)
    (rightS : (∃ P u S, Turned T (tieCR T) Z P u S ∧
          (pp < P.length → qq ≤ P.length ∧ SideBit T (S71d.seg Z qq P.length)) ∧
          (qq ≤ P.length ∨ (P.length ≤ qq ∧ qq ≤ P.length + u.length ∧
            ∃ c ∈ (ctxR T).Root, FracPower c (S71d.seg Z P.length qq)))) ∨
        pp = qq ∨ qq ≤ L.length + M.length)
    (cut₁ : s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)))
    (cut₂ : s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq))
    (spell : S71d.seg (Cw T dec A' E B') j (j+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length) =
      Pat (V.rotate kr) (w0 a₀ a₁ τ) 3)
    (qj : q0 T dec A' E B' L₁ ≤ j)
    (right : s₂ ≤ j)
    (oldEnd : j+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length ≤ s₀ + S₀.length + (qq - pp))
    (inOld : s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + N*V.length) : False := by
  obtain ⟨st,_⟩ := stE
  let Y := V.rotate kr
  let w := w0 a₀ a₁ τ
  let q := q0 T dec A' E B' L₁
  let v := N * V.length
  obtain ⟨inst,nr,data,window,scan,anc,can,noLong⟩ := fw
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have D : Loc4.PatD (ctxR T) Y w G (a₀ ++ a₁) := Loc4.patD_rotV T hC nr data
  have yp : 0 < Y.length := D.ypos
  have wp : 0 < w.length :=
    (Nat.mul_pos (show 0 < (ctxR T).τ by rw [ctxR_τ]; omega)
      (hC.root_primitive _ D.root).length_pos).trans_le D.t_le
  have wy : w.length ≤ Y.length := D.w_le
  have tw : τ*(a₀++a₁).length ≤ w.length := by
    have := D.t_le; rw [ctxR_τ] at this; exact this
  obtain ⟨hs03,hs3C,hpq,hqZ,stretch,side0,side1,turnL,turnR⟩ := st
  change q ≤ j at qj
  change s₀ + S₀.length + (qq - pp) ≤ q + v at inOld
  let C := Cw T dec A' E B'
  change s₃ ≤ C.length at hs3C
  have size3 := length_pat Y w 3
  change j + (Pat Y w 3).length ≤ s₀ + S₀.length + (qq - pp) at oldEnd
  let c := s₀ + S₀.length
  let b := c + (qq-pp)
  have hc : c = s₀ + S₀.length := rfl
  have hb : b = c + (qq-pp) := rfl
  have parts : S71d.seg C s₀ s₃ = S₀ ++ (S71d.seg Z pp qq ++ S₁) := by
    simpa only [List.append_assoc] using stretch
  obtain ⟨first,rest⟩ := GapMid.seg_split C S₀ _ hs03 hs3C parts
  have oldLen := GapMid.length_seg Z hpq hqZ
  have stretchLen := GapMid.length_seg C hs03 hs3C
  rw [parts, List.length_append, List.length_append, oldLen] at stretchLen
  have cs : c ≤ s₃ := by omega
  obtain ⟨old,last⟩ := GapMid.seg_split C (S71d.seg Z pp qq) S₁ cs hs3C rest
  rw [oldLen] at old last
  change S71d.seg C c b = S71d.seg Z pp qq at old
  change j + (Pat Y w 3).length ≤ b at oldEnd
  change b ≤ q + v at inOld
  clear_value b c
  have bs : b ≤ s₃ := by omega
  have cb : c ≤ b := by omega
  have eqEnd : pp + (b-c) = qq := by omega
  have align {j l : ℕ} (lo : c ≤ j) (hi : j+l ≤ b) :=
    seg_aligned (W := C) (Z := Z) (g := pp) (bs.trans hs3C) cb (by rw [eqEnd]; exact hqZ)
      (by rw [eqEnd]; exact old) lo hi
  have decomp := P719.decomp C A' B'
  change P719.dM C A' B' = _ at window
  rw [window] at decomp
  have whole : C = (P719.lcp C A' ++ L₁) ++ GapMid.pw V N ++ (R₁ ++ P719.dQ C A' B') := by
    simpa only [List.append_assoc] using decomp
  have winSpell : S71d.seg C q (q+v) = GapMid.pw V N := by
    apply S71d.seg_eq whole <;> simp [q,q0,off,v,C]
  have winFrac {i j : ℕ} (hi : q ≤ i) (hj : j ≤ q+v) : FracPower Y (S71d.seg C i j) := by
    apply S71b.fracPower_rotate nr.1.length_pos _ kr
    apply S71.fracPower_infix (show FracPower V (GapMid.pw V N) from ⟨N,List.infix_refl _⟩)
    rw [← winSpell]
    exact S71d.seg_sub C hi hj
  have c1 : pp ≤ WinLow.cut1 L pp qq := by unfold WinLow.cut1; omega
  have c2 : WinLow.cut1 L pp qq ≤ WinLow.cut2 L M pp qq := by unfold WinLow.cut2; omega
  have c1q : WinLow.cut1 L pp qq ≤ qq := by unfold WinLow.cut1; omega
  have LMof : WinLow.cut2 L M pp qq < qq → L.length + M.length ≤ WinLow.cut2 L M pp qq := by
    intro hlt
    clear * - hlt
    unfold WinLow.cut2 at hlt ⊢; omega
  generalize hk1 : WinLow.cut1 L pp qq = k1 at *
  generalize hk2 : WinLow.cut2 L M pp qq = k2 at *
  have s2eq : s₂ + pp = s₀ + S₀.length + k2 := by
    clear * - cut₁ cut₂ c1 c2; omega
  have cj : c ≤ j := by clear * - s2eq right hc c2 c1; omega
  have cut2lt : k2 < qq := by
    clear * - s2eq right oldEnd hc hb hpq size3 yp wp; omega
  have LM : L.length + M.length ≤ k2 := LMof cut2lt
  obtain ⟨P₀,u₀,S₂,tr,hqP,sideR⟩ : ∃ P u S, Turned T (tieCR T) Z P u S ∧ qq ≤ P.length ∧
      SideBit T (S71d.seg Z qq P.length) := by
    rcases rightS with ⟨P,u,S,tr,hs,hpos⟩ | hh | hh
    · have hpP : pp < P.length := by
        rcases hpos with hle | ⟨h1,h2,cc,hcc,fcc⟩
        · omega
        · by_contra! hP
          obtain ⟨m0, hm0⟩ : ∃ m0, m0 = max c q := ⟨_, rfl⟩
          have sub : S71d.seg Z (pp + (m0 - c)) qq <:+: S71d.seg Z P.length qq :=
            S71d.seg_sub Z (by omega) le_rfl
          have fc : FracPower cc (S71d.seg Z (pp + (m0 - c)) qq) := S71.fracPower_infix fcc sub
          have al := align (j := m0) (l := b - m0) (by omega) (by omega)
          have e2 : pp + (m0 - c) + (b - m0) = qq := by omega
          rw [e2] at al
          have fy : FracPower Y (S71d.seg Z (pp + (m0 - c)) qq) := by
            rw [← al]; exact winFrac (by omega) (by omega)
          have lt := S71b.frac_window_lt hC D.prim D.notRoot D.root (k := 0)
            (by rw [List.rotate_zero, D.eq]; exact D.pow.trans (List.prefix_append _ _).isInfix)
            hcc fy fc
          rw [GapMid.length_seg Z (by omega) hqZ, ctxR_τ] at lt
          have yl : Y.length = V.length := List.length_rotate _ _
          clear * - lt yl hm0 cj qj oldEnd size3 wy tw e2 hb yp
          omega
      obtain ⟨g1,g2⟩ := hs hpP
      exact ⟨P,u,S,tr,g1,g2⟩
    · omega
    · omega
  obtain ⟨x, hx⟩ : ∃ x, x = pp + (j - c) := ⟨_, rfl⟩
  have text : S71d.seg Z x (x+(Pat Y w 3).length) = Pat Y w 3 := by
    rw [hx]; exact (align cj oldEnd).symm.trans spell
  have per : S71d.seg C j (j + (b - j)) = S71d.seg Z x (x + (b - j)) := by
    rw [hx]; exact align cj (by omega)
  have xq : x + (b - j) = qq := by omega
  rw [xq] at per
  have period : FracPower Y (S71d.seg Z x qq) := by
    rw [← per]; exact winFrac (by omega) (by omega)
  have lz := anc.1
  have lenZ : Z.length = L.length + M.length + R.length := by
    rw [lz]; simp only [List.length_append]
  exact CoreBroad.exclude_four_right T dec hT hodd hτ hn hd (e := qq)
    (E := S71d.seg Z qq P₀.length) inst.1.2.1 ⟨L ++ M, lz.symm⟩
    (anc.2.2.1.trans inst.1.2.2.2.1) scan nr ht data tr sideR rfl hqP (by omega)
    (show x + (Pat Y w 3).length ≤ qq by omega)
    text period

theorem aligned_left (hT : T.toTower.RelSpecUpTo k)
    (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {d : ℕ} (hd : 7 * τ + 4 ≤ d)
    {A B A' E B' V a₀ a₁ G : Wd m} {kr N : ℕ} {L₁ R₁ Z L M R : Wd m}
    {s₀ s₁ s₃ pp qq j : ℕ} {S₀ S₁ : Wd m} (ht : Tight T V)
    (fw : FreeWin T dec d A B A' E B' V a₀ a₁ G kr τ N L₁ R₁ Z L M R)
    (stE : Align.StretchE T (tieCR T) Z L M (Cw T dec A' E B') s₀ s₃ pp qq S₀ S₁)
    (cut₁ : s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)))
    (spell : S71d.seg (Cw T dec A' E B') j (j+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 8).length) =
      Pat (V.rotate kr) (w0 a₀ a₁ τ) 8)
    (aligned : s₀ + S₀.length ≤ j)
    (oldEnd : j+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 8).length ≤ s₀ + S₀.length + (qq - pp))
    (cut5 : j+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 5).length ≤ s₁) : False := by
  let Y := V.rotate kr
  let w := w0 a₀ a₁ τ
  obtain ⟨st,side⟩ := stE
  obtain ⟨inst,nr,data,_,scan,anc,can,noLong⟩ := fw
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have D : Loc4.PatD (ctxR T) Y w G (a₀ ++ a₁) := Loc4.patD_rotV T hC nr data
  have hY : Y = w ++ G := D.eq
  have yp : 0 < Y.length := D.ypos
  have wp : 0 < w.length :=
    (Nat.mul_pos (show 0 < (ctxR T).τ by rw [ctxR_τ]; omega)
      (hC.root_primitive _ D.root).length_pos).trans_le D.t_le
  have wy : w.length ≤ Y.length := D.w_le
  obtain ⟨hs03,hs3C,hpq,hqZ,stretch,side0,side1,turnL,turnR⟩ := st
  let C := Cw T dec A' E B'
  change s₃ ≤ C.length at hs3C
  have len (j : ℕ) := length_pat Y w j
  have l8 := len 8
  have l5 := len 5
  change j + (Pat Y w 8).length ≤ s₀ + S₀.length + (qq - pp) at oldEnd
  change j + (Pat Y w 5).length ≤ s₁ at cut5
  let c := s₀ + S₀.length
  let b := c + (qq-pp)
  have parts : S71d.seg C s₀ s₃ = S₀ ++ (S71d.seg Z pp qq ++ S₁) := by
    simpa only [List.append_assoc] using stretch
  obtain ⟨first,rest⟩ := GapMid.seg_split C S₀ _ hs03 hs3C parts
  have oldLen := GapMid.length_seg Z hpq hqZ
  have stretchLen := GapMid.length_seg C hs03 hs3C
  rw [parts, List.length_append, List.length_append, oldLen] at stretchLen
  have cs : c ≤ s₃ := by dsimp [c]; omega
  obtain ⟨old,last⟩ := GapMid.seg_split C (S71d.seg Z pp qq) S₁ cs hs3C rest
  rw [oldLen] at old last
  change S71d.seg C c b = S71d.seg Z pp qq at old
  have bs : b ≤ s₃ := by dsimp [b,c]; omega
  have cb : c ≤ b := by dsimp [b]; omega
  have eqEnd : pp + (b-c) = qq := by dsimp [b]; omega
  have align {j l : ℕ} (lo : c ≤ j) (hi : j+l ≤ b) :=
    seg_aligned (W := C) (Z := Z) (g := pp) (bs.trans hs3C) cb (by rw [eqEnd]; exact hqZ)
      (by rw [eqEnd]; exact old) lo hi
  have cut := cut₁
  change s₁ = s₀ + (S₀.length + (max pp (min L.length qq) - pp)) at cut
  have cc : c = s₀ + S₀.length := rfl
  change c ≤ j at aligned
  have ppL : pp < L.length := by omega
  obtain ⟨P,u,S,E₂,tr,sideE,sideWord⟩ := side ppL (by omega)
  have su := congrArg List.length tr.1.1
  rw [sideWord] at su
  simp only [List.length_append,List.length_drop] at su
  have sideEnd : P.length+u.length+E₂.length = pp := by omega
  let x := pp+(j-c)
  have ax : x+c = pp+j := by dsimp [x]; omega
  have sy : j+(Pat Y w 8).length ≤ b := oldEnd
  have z8 : S71d.seg Z x (x+(Pat Y w 8).length) = Pat Y w 8 := (align aligned sy).symm.trans spell
  have zlen : x+(Pat Y w 8).length ≤ Z.length := by dsimp [x]; omega
  have px4 : x+(Pat Y w 4).length ≤ L.length := by rw [len]; dsimp [x]; omega
  obtain ⟨kind,seq,σ,i,vi,ci,f,z,_,_,_,_,_,hiZ,_,pi,ix,ent,fin,hci,fc,big,_,far,_,f0,f1,reach,_⟩ :=
    Sp718.Floor.Sp718.failed_in_prefix T dec hT hodd hτ hn hd anc.1 inst.1.1 (anc.2.1.trans inst.1.2.2.1)
      scan nr ht data tr (by dsimp [x]; omega) px4 zlen z8
  change i+vi.length < x+Y.length+τ*(a₀++a₁).length at fin
  change x+Y.length < i+vi.length at ent
  change f < x+3*Y.length+w.length at f1
  have tlen : τ*(a₀++a₁).length ≤ w.length := D.t_le
  have five := pat_at hY (i := 0) (j := 5) (by decide : 0+5 ≤ 8) (eq_of_seg z8 zlen)
  have tx : (Z.take x).length = x := by rw [List.length_take]; omega
  simp only [tx,Nat.zero_mul,Nat.add_zero] at five
  have preL := anc.2.1.trans inst.1.2.2.1
  have lz : L <+: Z := ⟨M++R,by rw [anc.1,List.append_assoc]⟩
  have cut5' : x+(Pat Y w 5).length ≤ L.length := by rw [len]; dsimp [x]; omega
  have inA := (seg_pre_eq preL lz cut5').trans five
  have frame := eq_of_seg inA (cut5'.trans preL.length_le)
  have atx : (A.take x).length = x := by rw [List.length_take]; have := preL.length_le; omega
  have ov := Inert.occ_rightK hC D frame far (by rw [atx]; omega)
    (by rw [atx]; have := len 5; omega)
  rw [atx,ctxR_τ] at ov
  omega

end BurnsideOdd.CoreWide
