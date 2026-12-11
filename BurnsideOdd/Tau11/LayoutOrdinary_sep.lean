import BurnsideOdd.Tau11.LayoutOrdinary_reduce
import BurnsideOdd.Sp12UShared

namespace BurnsideOdd.LayoutOrdinary
open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid Sp12X

variable {m n k : ℕ}

theorem shared_guard_end11 (T : TowerFull m n 11 0 (k : ℕ∞)) (hn : 413 ≤ n)
    {X U F d R R' P u S : Wd m} (eq : X=U++F++GapMid.pw d 11)
    (sep : (ctxR T).Sep F) (hd : d ∈ (ctxR T).Root)
    (H : (ctxR T).WordHyp 58 (X++R)) (H' : (ctxR T).WordHyp 58 (X++R'))
    (hl : (ctxR T).LongOcc 58 (X++R) P u S) (hu : P.length+u.length ≤ U.length) :
    ∃ W J J', Sp12U.SharedEnd ((TState.ofWord (ctxR T) 58 (X++R)).sys (ctxR T))
      ((TState.ofWord (ctxR T) 58 (X++R')).sys (ctxR T)) W J J' P.length := by
  classical
  let C := ctxR T
  have K := ctxR_std T (by decide) (by omega)
  have fl : U.length<X.length := by
    have pos := (K.ax.root_primitive d hd).length_pos
    rw [eq]; simp only [List.length_append,length_pw]; omega
  let z := P.length
  have hguard : OccAt C 58 (X++R) z u := ⟨P,S,hl,rfl⟩
  have zm := hguard.mem_labels K.ax H
  have ez : EndIn C 58 (X++R) X z := by
    refine ⟨u,S,?_,lt_of_le_of_lt hu fl⟩
    have e : (X++R).take z=P := by rw [hl.1,List.append_assoc,List.take_left]
    rwa [e]
  obtain ⟨V,A,B,l₁,l₂,inV⟩ := longStarts_split (R':=R') ez
  let W := V++[z]
  have e₁ : (TState.ofWord C 58 (X++R)).labels=W++A := by
    rw [TState.ofWord_labels K.ax H,l₁]; simp [W]
  have e₂ : (TState.ofWord C 58 (X++R')).labels=W++B := by
    rw [TState.ofWord_labels K.ax H',l₂]; simp [W]
  have zW : z ∈ W := by simp [W]
  have bounds (i) (hi : i ∈ W) : i ≤ z ∧ EndIn C 58 (X++R) X i ∧ EndIn C 58 (X++R') X i := by
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨lt,a,b⟩ := inV _ hi; exact ⟨lt.le,a,b⟩
    · obtain rfl := List.mem_singleton.mp hi; exact ⟨le_rfl,ez,ez.transfer⟩
  have ord₁ := TState.ofWord_sorted K.ax H
  have ord₂ := TState.ofWord_sorted K.ax H'
  have side : SideEqOn ((TState.ofWord C 58 (X++R)).sys C) ((TState.ofWord C 58 (X++R')).sys C) (· ∈ W) := by
    have sim := psim_ofWord K.ax H H'
    have sim' := psim_ofWord K.ax H' H
    have D₁ (i) (hi : i ∈ W) := inX_of_endIn K.ax H (bounds _ hi).2.1
    have D₂ (i) (hi : i ∈ W) := inX_of_endIn K.ax H' (bounds _ hi).2.2
    obtain ⟨P₀,x,k₀,y,S₀,b₀,o⟩ := TState.occ_exists (TState.ofWord_invG K.ax H) zm
    obtain ⟨_,x',k',y',S₁,b',o',eu⟩ := sim.occ z (D₁ _ zW) P₀ x k₀ y S₀ b₀ o
    obtain ⟨pz,long⟩ := TState.ofWord_occ K.ax H o
    obtain ⟨_,long'⟩ := TState.ofWord_occ K.ax H' o'
    have ov : OccAt C 58 (X++R) z (x++k₀++y) := ⟨P₀,S₀,long,pz⟩
    have hle : z+(x++k₀++y).length ≤ U.length := by rw [ov.unique hguard];exact hu
    let endz := z+(x++k₀++y).length
    let N := U.drop endz ++ F
    have sf : C.Sep N := sep_mono sep (List.suffix_append _ _).isInfix
    have rest (J : Wd m) : (X++J).drop endz=(N++[])++GapMid.pw d 11++J := by
      rw [eq]; simp only [List.append_assoc,List.append_nil,N]
      rw [List.drop_append_of_le_length (show endz ≤ U.length from hle)]
    have ss {J S₂ t : Wd m} (hw : X++J=P₀++t++S₂) (et : t=x++k₀++y) :
        S₂=(N++[])++GapMid.pw d 11++J := by
      have e : (P₀++t).length=endz := by simp [endz,et,pz]
      have := rest J; rwa [hw,← e,List.drop_left] at this
    have sb₁ := ss long.1 rfl
    have sb₂ := ss long'.1 eu.symm
    have bef {J : Wd m} {tail : List ℕ} (ord : (TState.ofWord C 58 (X++J)).labels.Pairwise (· < ·))
        (l : (TState.ofWord C 58 (X++J)).labels=W++tail) (i) (hi : i∈W) (ne : i≠z) :
        Before i z (TState.ofWord C 58 (X++J)).labels :=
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
theorem iso_of_far (T : TowerFull m n 11 0 (k : ℕ∞)) (hn : 413 ≤ n)
    {Xo Z U F d R P u S : Wd m} (hX : Xo = Z ++ R) (eq : Z = U++F++GapMid.pw d 11)
    (sep : (ctxR T).Sep F) (hd : d ∈ (ctxR T).Root) (H : (ctxR T).WordHyp 58 Xo)
    (occ : (ctxR T).LongOcc 58 Xo P u S) (hu : P.length+u.length ≤ U.length)
    (far : ∀ q, succOf P.length (TState.ofWord (ctxR T) 58 Xo).labels = some q → Z.length ≤ q) :
    ∀ q, succOf P.length (TState.ofWord (ctxR T) 58 Xo).labels = some q →
      ¬ (TState.ofWord (ctxR T) 58 Xo).EssNonIso (ctxR T) P.length q := by
  intro q su
  have K := ctxR_std T (by decide) (by omega)
  have hsep : (ctxR T).Sep (GapMid.pw d 11) :=
    ⟨_,d,hd,⟨11,List.infix_refl _⟩,List.infix_refl _,by rw [length_pw]; exact le_rfl⟩
  obtain ⟨v,ov⟩ := OccAt.of_label K.ax H (succOf_mem _ su)
  exact pair_across K (by change 4*11+11+2 ≤ 58; decide) (ctxR_can_winv T) (ctxR_tri_winv T)
    hX eq sep hsep H ⟨P,S,occ,rfl⟩ ov hu (far q su) su

end BurnsideOdd.LayoutOrdinary
