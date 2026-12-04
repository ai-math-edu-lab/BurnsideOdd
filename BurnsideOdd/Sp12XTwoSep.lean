import BurnsideOdd.Sp12XTransfer

namespace BurnsideOdd.Sp12X

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid

variable {α : Type*} {C : RankCtx α} {θ : ℕ}

private theorem at_endIn {A X u : List α} {i : ℕ} (o : OccAt C θ A i u)
    (lt : i+u.length < X.length) : EndIn C θ A X i := by
  obtain ⟨P,S,h,rfl⟩ := o
  refine ⟨u,S,?_,lt⟩
  have eq : A.take P.length=P := by rw [h.1,List.append_assoc,List.take_left]
  rwa [eq]

private theorem pair_across (K : TC.Std C) (hi : 4*C.S+C.τ+2 ≤ θ)
    (inv : ∀ W, C.can (winv C.inv W)=winv C.inv (C.can W))
    (tri : ∀ d e f, C.Tri d e f → C.Tri (winv C.inv e) (winv C.inv d) (winv C.inv f))
    {A X U F D R : List α} (Aeq : A=X++R) (eq : X=U++F++D) (f : C.Sep F) (d : C.Sep D)
    (H : C.WordHyp θ A) {i j : ℕ} {u v : List α} (oi : OccAt C θ A i u) (oj : OccAt C θ A j v)
    (li : i+u.length ≤ U.length) (rj : X.length ≤ j)
    (succ : succOf i (TState.ofWord C θ A).labels = some j) : ¬ (TState.ofWord C θ A).EssNonIso C i j := by
  obtain ⟨P,S,hu,rfl⟩ := oi
  obtain ⟨Q,S',hv,rfl⟩ := oj
  let a := P.length+u.length
  let b := U.length+F.length
  have bc : b ≤ X.length := by rw [eq]; simp [b]
  have lQ : Q.length ≤ A.length := by rw [hv.1]; simp
  have ab : a ≤ b := by dsimp [a,b]; omega
  have xc : X.length ≤ A.length := by rw [Aeq]; simp
  have full : A = U ++ F ++ (D++R) := by rw [Aeq,eq]; simp [List.append_assoc]
  have sF : seg A U.length b = F := S71d.seg_eq full rfl rfl
  have sD : seg A b X.length = D := S71d.seg_eq (P:=U++F) (Q:=R)
    (by rw [Aeq,eq]) (by simp [b]) (by simp [eq,Nat.add_assoc])
  have c1 : C.Sep (seg A a b) := sep_mono f (sF ▸ seg_sub A li le_rfl)
  have c2 : C.Sep (seg A b Q.length) := sep_mono d (sD ▸ seg_sub A le_rfl rj)
  apply RightX.isolated_pair K hi inv tri H hu hv succ c1 c2
  rw [seg_append A ab (by omega) lQ]
  have drop₁ : A.drop a=S := by dsimp [a]; rw [hu.1,← List.length_append,List.drop_left]
  have drop₂ : A.drop Q.length=v++S' := by rw [hv.1,List.append_assoc,List.drop_left]
  have spl := GapMid.split3 A (i:=a) (j:=Q.length) (by omega) lQ
  have len : (A.take a).length=a := by rw [List.length_take]; omega
  have drop := congrArg (List.drop a) spl
  rwa [List.append_assoc,List.drop_left' len,drop₁,drop₂] at drop

theorem two_separator_decision {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞)) (hn : 449 ≤ n)
    {X U F d R R' P u S : Wd m} (eq : X=U++F++GapMid.pw d 12)
    (sep : (ctxR T).Sep F) (hd : d ∈ (ctxR T).Root)
    (H : (ctxR T).WordHyp 63 (X++R)) (H' : (ctxR T).WordHyp 63 (X++R'))
    (hl : (ctxR T).LongOcc 63 (X++R) P u S) (before : P.length < X.length)
    (clear₁ : ∀ i v, OccAt (ctxR T) 63 (X++R) i v → i<X.length → i+v.length ≤ U.length)
    (clear₂ : ∀ i v, OccAt (ctxR T) 63 (X++R') i v → i<X.length → i+v.length ≤ U.length) :
    P.length ∈ (ctxR T).canCfgW 63 (thr n 12) mSeq (tieCR T (X++R)) (X++R) ↔
    P.length ∈ (ctxR T).canCfgW 63 (thr n 12) mSeq (tieCR T (X++R')) (X++R') := by
  classical
  let := fbOrd m
  let C := ctxR T
  have K := ctxR_std T (by decide) (by omega)
  have fl : U.length<X.length := by
    have pos := (K.ax.root_primitive d hd).length_pos
    rw [eq]; simp only [List.length_append,length_pw]; omega
  have hsep : C.Sep (GapMid.pw d 12) :=
    ⟨_,d,hd,⟨12,List.infix_refl _⟩,List.infix_refl _,by rw [length_pw]; exact le_rfl⟩
  have hguard : OccAt C 63 (X++R) P.length u := ⟨P,S,hl,rfl⟩
  have hu := clear₁ _ _ hguard before
  obtain ⟨S',hl'⟩ := L519.longOcc_common_prefix (R':=R') hl (by omega)
  let z := Nat.findGreatest (fun i => i ∈ (TState.ofWord C 63 (X++R)).labels) (X.length-1)
  have az : P.length ≤ z := Nat.le_findGreatest (by omega) (hguard.mem_labels K.ax H)
  have zm : z ∈ (TState.ofWord C 63 (X++R)).labels :=
    Nat.findGreatest_spec (by omega : P.length ≤ X.length-1) (hguard.mem_labels K.ax H)
  have zx : z<X.length := by have := Nat.findGreatest_le (P:=fun i => i ∈ (TState.ofWord C 63 (X++R)).labels) (n:=X.length-1); dsimp [z]; omega
  obtain ⟨v,ov⟩ := OccAt.of_label K.ax H zm
  have ez := at_endIn ov (lt_of_le_of_lt (clear₁ _ _ ov zx) fl)
  obtain ⟨V,A,B,l₁,l₂,inV⟩ := longStarts_split (R':=R') ez
  let W := V++[z]
  have e₁ : (TState.ofWord C 63 (X++R)).labels=W++A := by
    rw [TState.ofWord_labels K.ax H,l₁]; simp [W]
  have e₂ : (TState.ofWord C 63 (X++R')).labels=W++B := by
    rw [TState.ofWord_labels K.ax H',l₂]; simp [W]
  have zW : z ∈ W := by simp [W]
  have bounds (i) (hi : i ∈ W) : i ≤ z ∧ EndIn C 63 (X++R) X i ∧ EndIn C 63 (X++R') X i := by
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨lt,a,b⟩ := inV _ hi; exact ⟨lt.le,a,b⟩
    · obtain rfl := List.mem_singleton.mp hi; exact ⟨le_rfl,ez,ez.transfer⟩
  have far {tail : List ℕ} {J : Wd m} (ord : (TState.ofWord C 63 (X++J)).labels.Pairwise (· < ·))
      (l : (TState.ofWord C 63 (X++J)).labels=W++tail)
      (cl : ∀ i v, OccAt C 63 (X++J) i v → i<X.length → i+v.length ≤ U.length)
      {i v} (o : OccAt C 63 (X++J) i v) (hi : i<X.length) (HJ : C.WordHyp 63 (X++J)) : i ∈ W := by
    have ei := at_endIn o (lt_of_le_of_lt (cl _ _ o hi) fl)
    have ei' : EndIn C 63 (X++R) X i := ei.transfer
    have im : i ∈ (TState.ofWord C 63 (X++R)).labels := by rw [TState.ofWord_labels K.ax H]; exact ei'.mem
    have iz : i ≤ z := Nat.le_findGreatest (by omega) im
    have inL := o.mem_labels K.ax HJ
    rw [l] at inL ord
    rcases List.mem_append.mp inL with h | h
    · exact h
    · have := (List.pairwise_append.mp ord).2.2 _ zW _ h; omega
  have ord₁ := TState.ofWord_sorted K.ax H
  have ord₂ := TState.ofWord_sorted K.ax H'
  have isolation {J : Wd m} {tail} (HJ : C.WordHyp 63 (X++J))
      (l : (TState.ofWord C 63 (X++J)).labels=W++tail)
      (cl : ∀ i v, OccAt C 63 (X++J) i v → i<X.length → i+v.length ≤ U.length)
      (a) (aw : a ∈ W) (b) (bw : b ∉ W) (su : succOf a (TState.ofWord C 63 (X++J)).labels=some b) :
      ¬ (TState.ofWord C 63 (X++J)).EssNonIso C a b := by
    obtain ⟨w,ow⟩ := OccAt.of_label K.ax HJ (succOf_mem_self _ su)
    obtain ⟨v',ov'⟩ := OccAt.of_label K.ax HJ (succOf_mem _ su)
    have bx : X.length ≤ b := by by_contra! lt; exact bw (far (TState.ofWord_sorted K.ax HJ) l cl ov' lt HJ)
    exact pair_across K (by change 4*12+12+2 ≤ 63; decide) (ctxR_can_winv T) (ctxR_tri_winv T) rfl eq sep hsep HJ ow ov'
      (cl _ _ ow (lt_of_le_of_lt (bounds _ aw).1 zx)) bx su
  have aw := far ord₁ e₁ clear₁ hguard before H
  have side : SideEqOn ((TState.ofWord C 63 (X++R)).sys C) ((TState.ofWord C 63 (X++R')).sys C) (· ∈ W) := by
    have sim := psim_ofWord K.ax H H'
    have sim' := psim_ofWord K.ax H' H
    have D₁ (i) (hi : i ∈ W) := inX_of_endIn K.ax H (bounds _ hi).2.1
    have D₂ (i) (hi : i ∈ W) := inX_of_endIn K.ax H' (bounds _ hi).2.2
    obtain ⟨P₀,x,k₀,y,S₀,b₀,o⟩ := TState.occ_exists (TState.ofWord_invG K.ax H) zm
    obtain ⟨_,x',k',y',S₁,b',o',eu⟩ := sim.occ z (D₁ _ zW) P₀ x k₀ y S₀ b₀ o
    obtain ⟨pz,long⟩ := TState.ofWord_occ K.ax H o
    obtain ⟨_,long'⟩ := TState.ofWord_occ K.ax H' o'
    have hle := clear₁ z _ ⟨P₀,S₀,long,pz⟩ zx
    let endz := z+(x++k₀++y).length
    let N := U.drop endz ++ F
    have sf : C.Sep N := sep_mono sep (List.suffix_append _ _).isInfix
    have rest (J : Wd m) : (X++J).drop endz=(N++[])++GapMid.pw d 12++J := by
      rw [eq]; simp only [List.append_assoc,List.append_nil,N]
      rw [List.drop_append_of_le_length (show endz ≤ U.length from hle)]
    have ss {J S₂ t : Wd m} (hw : X++J=P₀++t++S₂) (et : t=x++k₀++y) :
        S₂=(N++[])++GapMid.pw d 12++J := by
      have e : (P₀++t).length=endz := by simp [endz,et,pz]
      have := rest J; rwa [hw,← e,List.drop_left] at this
    have sb₁ := ss long.1 rfl
    have sb₂ := ss long'.1 eu.symm
    have bef {J : Wd m} {tail : List ℕ} (ord : (TState.ofWord C 63 (X++J)).labels.Pairwise (· < ·))
        (l : (TState.ofWord C 63 (X++J)).labels=W++tail) (i) (hi : i∈W) (ne : i≠z) :
        Before i z (TState.ofWord C 63 (X++J)).labels :=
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
  obtain ⟨hlam,_,_⟩ := thr_ok (by decide : 4 ≤ 12) (by omega : 32*12+14 ≤ n)
  exact marked_prefix K.ax hlam H H' hl hl' e₁ e₂ aw side (isolation H e₁ clear₁) (isolation H' e₂ clear₂)

theorem two_separator_guard {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449 ≤ n)
    {X U F d R R' P u S : Wd m} (eq : X=U++F++GapMid.pw d 12)
    (sep : (ctxR T).Sep F) (hd : d ∈ (ctxR T).Root)
    (scan : X++R ∈ S47.SCan (ctxR T) ((n:ℚ)-137))
    (can : X++R' ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) (X++R) P u S) (before : P.length < X.length)
    (clear₁ : ∀ i v, OccAt (ctxR T) 63 (X++R) i v → i<X.length → i+v.length ≤ U.length)
    (clear₂ : ∀ i v, OccAt (ctxR T) 63 (X++R') i v → i<X.length → i+v.length ≤ U.length) : False := by
  have H := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-137+88 ≤ n; linarith) scan
  obtain ⟨H',fixed⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T (T.dec k) spec odd (by decide) hn can
  have decision := two_separator_decision T hn eq sep hd H H' turn.1 before clear₁ clear₂
  have win := decision.mp turn.2
  rw [fixed] at win
  exact List.not_mem_nil win

end BurnsideOdd.Sp12X
