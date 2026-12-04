import BurnsideOdd.CoreWide

namespace BurnsideOdd.CoreWide

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls

section Words

variable {α : Type*}

theorem pat_of_frame {C U W Y w G : List α} {K N : ℕ}
    (frame : C = U++GapMid.pw Y N++W) (rot : Y=w++G) (room : K+1 ≤ N) :
    ∃ S, C = U++Pat Y w K++S := by
  obtain ⟨tail,e⟩ := S41.pow_prefix_pow Y room
  have eq : Pat Y w K ++ G = GapMid.pw Y (K+1) := by
    change (GapMid.pw Y K ++ w) ++ G = GapMid.pw Y (K+1)
    rw [List.append_assoc,← rot,GapMid.pw_add]; simp [GapMid.pw]
  change GapMid.pw Y (K+1) ++ tail = GapMid.pw Y N at e
  exact ⟨G++tail++W,by rw [frame,← e,← eq]; simp only [List.append_assoc]⟩

theorem frame_shift {C U W Y : List α} {j N : ℕ} (frame : C = U++GapMid.pw Y (j+N)++W) :
    C = (U++GapMid.pw Y j)++GapMid.pw Y N++W := by
  rw [frame, GapMid.pw_add]; simp only [List.append_assoc]

theorem mid_excl {M C U W Y w G : List α} {K b i s₁ s₂ : ℕ}
    (noB : ¬ Pat Y w b <:+: M) (inM : S71d.seg C s₁ s₂ <:+: M) (hY : Y = w ++ G)
    (word : C = U ++ Pat Y w K ++ W) (hi : i + b ≤ K)
    (lo : s₁ ≤ U.length + i*Y.length) (up : U.length + i*Y.length + (Pat Y w b).length ≤ s₂) :
    False := by
  apply noB
  rw [← pat_at hY (i := i) (j := b) hi word]
  exact (S71d.seg_sub C lo up).trans inM

end Words

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def RightS (Z L M : Wd m) (pp qq : ℕ) : Prop :=
  (∃ P u S, Turned T (tieCR T) Z P u S ∧
      (pp < P.length → qq ≤ P.length ∧ SideBit T (S71d.seg Z qq P.length)) ∧
      (qq ≤ P.length ∨ (P.length ≤ qq ∧ qq ≤ P.length + u.length ∧
        ∃ c ∈ (ctxR T).Root, FracPower c (S71d.seg Z P.length qq)))) ∨
    pp = qq ∨ qq ≤ L.length + M.length

theorem core_len (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {d : ℕ}
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm N : ℕ}
    (fw : FreeWin T dec d A B A' E B' V a₀ a₁ G kr mm N L₁ R₁ Z L M R) :
    0 < (w0 a₀ a₁ mm).length ∧ (w0 a₀ a₁ mm).length ≤ V.length ∧ 0 < V.length := by
  obtain ⟨_,nr,data,_⟩ := fw
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have D := Loc4.patD_rotV T hC nr data
  refine ⟨(Nat.mul_pos (show 0 < (ctxR T).τ by rw [ctxR_τ]; omega)
      (hC.root_primitive _ D.root).length_pos).trans_le D.t_le, ?_, nr.1.length_pos⟩
  have := D.w_le
  rwa [List.length_rotate] at this

theorem old_bounds (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {d : ℕ}
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R S₀ S₁ U W : Wd m} {kr mm N s₀ s₃ pp qq K : ℕ}
    (fw : FreeWin T dec d A B A' E B' V a₀ a₁ G kr mm N L₁ R₁ Z L M R)
    (st : WinLow.Stretch T (tieCR T) Z L M (Cw T dec A' E B') s₀ s₃ pp qq S₀ S₁)
    (word : Cw T dec A' E B' = U ++ Pat (V.rotate kr) (w0 a₀ a₁ mm) K ++ W)
    (lo : s₀ ≤ U.length) (hi : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ mm) K).length ≤ s₃) :
    s₀ + S₀.length < U.length + (w0 a₀ a₁ mm).length ∧
      U.length + K*V.length < s₀ + S₀.length + (qq - pp) := by
  obtain ⟨inst,nr,data,_,_,_,_,_⟩ := fw
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have D := Loc4.patD_rotV T hC nr data
  have hY : V.rotate kr = w0 a₀ a₁ mm ++ G := D.eq
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have wp : 0 < (w0 a₀ a₁ mm).length :=
    (Nat.mul_pos (show 0 < (ctxR T).τ by rw [ctxR_τ]; omega)
      (hC.root_primitive _ D.root).length_pos).trans_le D.t_le
  have sideFree (S : Wd m) (hs : SideBit T S) : ¬ w0 a₀ a₁ mm <:+: S := by
    intro hit
    have pow := (pw_infix_of_le (a₀ ++ a₁) data.2.2.1 a₀).trans hit
    rcases hs with rfl | ⟨F,hF,hs⟩
    · simpa using hit.length_le.trans_lt
        (by simpa using wp : ([] : Wd m).length < (w0 a₀ a₁ mm).length)
    · exact side_noPow T hC hF hs data.1 pow
  obtain ⟨hs03,hs3C,hpq,hqZ,stretch,side0,side1,_,_⟩ := st
  let C := Cw T dec A' E B'
  change s₃ ≤ C.length at hs3C
  have startCore (i : ℕ) (hi : i ≤ K) :
      S71d.seg C (U.length + i*(V.rotate kr).length)
        (U.length + i*(V.rotate kr).length + (w0 a₀ a₁ mm).length) = w0 a₀ a₁ mm := by
    simpa only [GapMid.pat_zero] using pat_at hY (i := i) (j := 0) (by omega) word
  have lK := length_pat (V.rotate kr) (w0 a₀ a₁ mm) K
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
  change S71d.seg C b s₃ = S₁ at last
  refine ⟨?_, ?_⟩
  · by_contra! bad
    apply sideFree S₀ side0
    have a := startCore 0 (Nat.zero_le _)
    simp only [Nat.zero_mul,Nat.add_zero] at a
    rw [← first, ← a]
    exact S71d.seg_sub C lo bad
  · by_contra! bad
    apply sideFree S₁ side1
    rw [← last, ← startCore K le_rfl]
    rw [yl] at lK ⊢
    exact S71d.seg_sub C bad (by omega)

theorem mid_data {d : ℕ} {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R S₀ S₁ : Wd m}
    {kr mm N s₀ s₁ s₂ s₃ pp qq : ℕ}
    (hP : A' ++ E ++ B' ∉ S47.SCan (ctxR T) ((n : ℚ) - d))
    (fw : FreeWin T dec d A B A' E B' V a₀ a₁ G kr mm N L₁ R₁ Z L M R)
    (st : WinLow.Stretch T (tieCR T) Z L M (Cw T dec A' E B') s₀ s₃ pp qq S₀ S₁)
    (cut₁ : s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)))
    (cut₂ : s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq)) :
    P719a.MidForm (ctxR T) M ∧ S71d.seg (Cw T dec A' E B') s₁ s₂ <:+: M := by
  obtain ⟨_,_,_,_,_,anc,_,_⟩ := fw
  refine ⟨?_, ?_⟩
  · rcases anc.2.2.2 with ⟨h,_⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩
    · exact (hP h).elim
    · exact h
  · obtain ⟨_,_,_,_,_,_,_,_,inM,_⟩ := WinLow.assembleSpace3 T (tieCR T) anc.1 st.1 st.2.1
      st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.2 cut₁ cut₂
    exact inM

end BurnsideOdd.CoreWide
