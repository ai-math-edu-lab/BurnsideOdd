import BurnsideOdd.Tau10.EqualityRows_shorter

namespace BurnsideOdd.TenRows.EqualityRows

open WindowBranches RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {A B : Wd m}

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid Sp12X

theorem shared_guard_end10 (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 377 ≤ n)
    {X U F d R R' P u S : Wd m} (eq : X=U++F++GapMid.pw d 10)
    (sep : (ctxR T).Sep F) (hd : d ∈ (ctxR T).Root)
    (H : (ctxR T).WordHyp 53 (X++R)) (H' : (ctxR T).WordHyp 53 (X++R'))
    (hl : (ctxR T).LongOcc 53 (X++R) P u S) (hu : P.length+u.length ≤ U.length) :
    ∃ W J J', Sp12U.SharedEnd ((TState.ofWord (ctxR T) 53 (X++R)).sys (ctxR T))
      ((TState.ofWord (ctxR T) 53 (X++R')).sys (ctxR T)) W J J' P.length := by
  classical
  let C := ctxR T
  have K := ctxR_std T (by decide) (by omega)
  have fl : U.length<X.length := by
    have pos := (K.ax.root_primitive d hd).length_pos
    rw [eq]; simp only [List.length_append,length_pw]; omega
  let z := P.length
  have hguard : OccAt C 53 (X++R) z u := ⟨P,S,hl,rfl⟩
  have zm := hguard.mem_labels K.ax H
  have ez : EndIn C 53 (X++R) X z := by
    refine ⟨u,S,?_,lt_of_le_of_lt hu fl⟩
    have e : (X++R).take z=P := by rw [hl.1,List.append_assoc,List.take_left]
    rwa [e]
  obtain ⟨V,A,B,l₁,l₂,inV⟩ := longStarts_split (R':=R') ez
  let W := V++[z]
  have e₁ : (TState.ofWord C 53 (X++R)).labels=W++A := by
    rw [TState.ofWord_labels K.ax H,l₁]; simp [W]
  have e₂ : (TState.ofWord C 53 (X++R')).labels=W++B := by
    rw [TState.ofWord_labels K.ax H',l₂]; simp [W]
  have zW : z ∈ W := by simp [W]
  have bounds (i) (hi : i ∈ W) : i ≤ z ∧ EndIn C 53 (X++R) X i ∧ EndIn C 53 (X++R') X i := by
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨lt,a,b⟩ := inV _ hi; exact ⟨lt.le,a,b⟩
    · obtain rfl := List.mem_singleton.mp hi; exact ⟨le_rfl,ez,ez.transfer⟩
  have ord₁ := TState.ofWord_sorted K.ax H
  have ord₂ := TState.ofWord_sorted K.ax H'
  have side : SideEqOn ((TState.ofWord C 53 (X++R)).sys C) ((TState.ofWord C 53 (X++R')).sys C) (· ∈ W) := by
    have sim := psim_ofWord K.ax H H'
    have sim' := psim_ofWord K.ax H' H
    have D₁ (i) (hi : i ∈ W) := inX_of_endIn K.ax H (bounds _ hi).2.1
    have D₂ (i) (hi : i ∈ W) := inX_of_endIn K.ax H' (bounds _ hi).2.2
    obtain ⟨P₀,x,k₀,y,S₀,b₀,o⟩ := TState.occ_exists (TState.ofWord_invG K.ax H) zm
    obtain ⟨_,x',k',y',S₁,b',o',eu⟩ := sim.occ z (D₁ _ zW) P₀ x k₀ y S₀ b₀ o
    obtain ⟨pz,long⟩ := TState.ofWord_occ K.ax H o
    obtain ⟨_,long'⟩ := TState.ofWord_occ K.ax H' o'
    have ov : OccAt C 53 (X++R) z (x++k₀++y) := ⟨P₀,S₀,long,pz⟩
    have hle : z+(x++k₀++y).length ≤ U.length := by rw [ov.unique hguard];exact hu
    let endz := z+(x++k₀++y).length
    let N := U.drop endz ++ F
    have sf : C.Sep N := sep_mono sep (List.suffix_append _ _).isInfix
    have rest (J : Wd m) : (X++J).drop endz=(N++[])++GapMid.pw d 10++J := by
      rw [eq]; simp only [List.append_assoc,List.append_nil,N]
      rw [List.drop_append_of_le_length (show endz ≤ U.length from hle)]
    have ss {J S₂ t : Wd m} (hw : X++J=P₀++t++S₂) (et : t=x++k₀++y) :
        S₂=(N++[])++GapMid.pw d 10++J := by
      have e : (P₀++t).length=endz := by simp [endz,et,pz]
      have := rest J; rwa [hw,← e,List.drop_left] at this
    have sb₁ := ss long.1 rfl
    have sb₂ := ss long'.1 eu.symm
    have bef {J : Wd m} {tail : List ℕ} (ord : (TState.ofWord C 53 (X++J)).labels.Pairwise (· < ·))
        (l : (TState.ofWord C 53 (X++J)).labels=W++tail) (i) (hi : i∈W) (ne : i≠z) :
        Before i z (TState.ofWord C 53 (X++J)).labels :=
      (before_iff_lt _ ord (l ▸ List.mem_append_left _ hi) (l ▸ List.mem_append_left _ zW)).mpr
        (lt_of_le_of_ne (bounds _ hi).1 ne)
    intro ρ nd sub i hi v₀ b
    constructor
    · exact side_dir K le_rfl (TState.ofWord_invG K.ax H) (TState.ofWord_nodup K.ax H)
        (TState.ofWord_invG K.ax H') (TState.ofWord_nodup K.ax H') (TState.ofWord_bounded K.ax H)
        (TState.ofWord_bounded K.ax H') sim D₁ zW (bef ord₁ e₁) o o' hd sf sb₁ sb₂ nd sub hi
    · exact side_dir K le_rfl (TState.ofWord_invG K.ax H') (TState.ofWord_nodup K.ax H')
        (TState.ofWord_invG K.ax H) (TState.ofWord_nodup K.ax H) (TState.ofWord_bounded K.ax H')
        (TState.ofWord_bounded K.ax H) sim' D₂ zW (bef ord₂ e₂) o' o hd sf sb₂ sb₁ nd sub hi
  refine ⟨W,A,B,H.sysAx K.ax,H'.sysAx K.ax,e₁,e₂,side,zW,?_⟩
  cases hs : succOf z W with
  | none => rfl
  | some q =>
    rw [e₁] at ord₁
    have lt := ofWord_succOf_lt _ (List.pairwise_append.mp ord₁).1 hs
    have le := (bounds q (succOf_mem _ hs)).1
    omega

open private pair_across from BurnsideOdd.Sp12XTwoSep in
theorem iso_of_far (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 377 ≤ n)
    {Xo Z U F d R P u S : Wd m} (hX : Xo = Z ++ R) (eq : Z = U++F++GapMid.pw d 10)
    (sep : (ctxR T).Sep F) (hd : d ∈ (ctxR T).Root) (H : (ctxR T).WordHyp 53 Xo)
    (occ : (ctxR T).LongOcc 53 Xo P u S) (hu : P.length+u.length ≤ U.length)
    (far : ∀ q, succOf P.length (TState.ofWord (ctxR T) 53 Xo).labels = some q → Z.length ≤ q) :
    ∀ q, succOf P.length (TState.ofWord (ctxR T) 53 Xo).labels = some q →
      ¬ (TState.ofWord (ctxR T) 53 Xo).EssNonIso (ctxR T) P.length q := by
  intro q su
  have K := ctxR_std T (by decide) (by omega)
  have hsep : (ctxR T).Sep (GapMid.pw d 10) :=
    ⟨_,d,hd,⟨10,List.infix_refl _⟩,List.infix_refl _,by rw [length_pw]; exact le_rfl⟩
  obtain ⟨v,ov⟩ := OccAt.of_label K.ax H (succOf_mem _ su)
  exact pair_across K (by change 4*10+10+2 ≤ 53; decide) (ctxR_can_winv T) (ctxR_tri_winv T)
    hX eq sep hsep H ⟨P,S,occ,rfl⟩ ov hu (far q su) su

theorem succ_beyond (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 377 ≤ n)
    {Y P u S T₁ T₂ N Rest : Wd m} (hY : Y = (P ++ u) ++ T₁ ++ T₂ ++ N ++ Rest)
    (H : (ctxR T).WordHyp 53 Y) (guard : (ctxR T).LongOcc 53 Y P u S)
    (sh1 : S47.Short (ctxR T) 10 T₁) (sh2 : S47.Short (ctxR T) 12 (T₂ ++ N))
    (nf : ¬ (ctxR T).IsFrac N) :
    ∀ q, succOf P.length (TState.ofWord (ctxR T) 53 Y).labels = some q →
      ((P ++ u) ++ T₁ ++ T₂).length ≤ q := by
  intro q su
  have K := ctxR_std T (by decide) (by omega)
  have lt := ofWord_succOf_lt _ (TState.ofWord_sorted K.ax H) su
  obtain ⟨v, ov⟩ := OccAt.of_label K.ax H (succOf_mem _ su)
  have ov' := ov
  obtain ⟨P', S', lv, hq⟩ := ov'
  obtain ⟨c, hc, fc, bigc⟩ := lv.2.2
  obtain ⟨a, ha, fa, _⟩ := guard.2.2
  have og : OccAt (ctxR T) 53 Y P.length u := ⟨P, S, guard, rfl⟩
  have over := og.overlap K.ax ov lt ha fa hc fc
  have mn : min a.length c.length ≤ c.length := Nat.min_le_right _ _
  have tau : (ctxR T).τ = 10 := rfl
  rw [tau] at over
  have cp := (K.ax.root_primitive _ hc).length_pos
  by_contra! early

  have lens := congrArg List.length hY
  simp only [List.length_append] at lens early
  have lv1 := congrArg List.length lv.1
  simp only [List.length_append] at lv1
  have vseg : seg Y q (q + v.length) = v := by
    have := GapMid.seg_eq lv.1; rwa [hq] at this
  let g0 := P.length + u.length
  let e := g0 + T₁.length + T₂.length + N.length
  let kk := g0 + T₁.length + T₂.length
  have nseg : seg Y kk e = N := by
    have h' : Y = ((P ++ u) ++ T₁ ++ T₂) ++ N ++ Rest := hY
    have := GapMid.seg_eq h'
    simpa only [List.length_append, kk, e, g0, Nat.add_assoc] using this
  have rseg : seg Y g0 e = T₁ ++ T₂ ++ N := by
    have h' : Y = (P ++ u) ++ (T₁ ++ T₂ ++ N) ++ Rest := by rw [hY]; simp only [List.append_assoc]
    have := GapMid.seg_eq h'
    simpa only [List.length_append, e, g0, Nat.add_assoc] using this
  have short : S47.Short (ctxR T) 22 (T₁ ++ T₂ ++ N) := by
    have := sh1.append sh2
    simpa only [List.append_assoc] using this
  by_cases far : e < q + v.length
  · apply nf
    refine ⟨c, hc, ?_⟩
    rw [← nseg]
    have sub : seg Y kk e <:+: seg Y q (q + v.length) := seg_sub _ (by omega) (by omega)
    rw [vseg] at sub
    exact S47.frac_sub fc sub
  · by_cases mid : g0 ≤ q + v.length
    · let s1 := max q g0
      have piece : (seg Y s1 (q + v.length)).length < 22 * c.length := by
        apply short c hc
        · rw [← rseg]; exact seg_sub _ (by omega) (by omega)
        · have sub : seg Y s1 (q + v.length) <:+: seg Y q (q + v.length) :=
            seg_sub _ (by omega) le_rfl
          rw [vseg] at sub
          exact S47.frac_sub fc sub
      rw [GapMid.length_seg _ (by omega) (by omega)] at piece
      have : 11 * min a.length c.length ≤ 11 * c.length := Nat.mul_le_mul_left _ mn
      omega
    · have : 11 * min a.length c.length ≤ 11 * c.length := Nat.mul_le_mul_left _ mn
      omega

end BurnsideOdd.TenRows.EqualityRows
