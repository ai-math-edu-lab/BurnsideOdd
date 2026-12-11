import BurnsideOdd.Tau11.LayoutKernel_decide
import BurnsideOdd.Sp12AOFinal
import BurnsideOdd.Sp12AZBridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLK7

open RankCtx Blk L510 Thin Sp12AO
open RankR Ind S71 S71b S71c S71d Sp12X Sp12U

section Tower1

theorem shared_one11 {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞)) (hn : 413 ≤ n)
    {X U F d R R' P u S : Wd m} (eq : X=U++F++GapMid.pw d 11)
    (hd : d ∈ (ctxR T).Root)
    (H : (ctxR T).WordHyp 58 (X++R)) (H' : (ctxR T).WordHyp 58 (X++R'))
    (hl : (ctxR T).LongOcc 58 (X++R) P u S) (hu : P.length+u.length ≤ U.length)
    (spell : SpellRef (ctxR T) u ((U.drop (P.length+u.length) ++ F) ++ GapMid.pw d 11 ++ R)
      (U.length-(P.length+u.length))) :
    ∃ W J J', SharedEnd ((TState.ofWord (ctxR T) 58 (X++R)).sys (ctxR T))
      ((TState.ofWord (ctxR T) 58 (X++R')).sys (ctxR T)) W J J' P.length := by
  classical
  let C := ctxR T
  have K := ctxR_std T (by decide) (by omega)
  have fl : U.length<X.length := by
    have pos := (K.ax.root_primitive d hd).length_pos
    rw [eq]; simp only [List.length_append,GapMid.length_pw]; omega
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
    have uu : x++k₀++y = u := ov.unique hguard
    have hle : z+(x++k₀++y).length ≤ U.length := by rw [uu];exact hu
    let endz := z+(x++k₀++y).length
    have endz_eq : endz = P.length+u.length := by simp only [endz, z, uu]
    let N := U.drop endz ++ F
    have rest (J : Wd m) : (X++J).drop endz=(N++[])++GapMid.pw d 11++J := by
      rw [eq]; simp only [List.append_assoc,List.append_nil,N]
      rw [List.drop_append_of_le_length (show endz ≤ U.length from hle)]
    have ss {J S₂ t : Wd m} (hw : X++J=P₀++t++S₂) (et : t=x++k₀++y) :
        S₂=N++(List.replicate C.τ d).flatten++J := by
      have e : (P₀++t).length=endz := by simp [endz,et,pz]
      have := rest J; rw [hw,← e,List.drop_left] at this
      rw [this, List.append_nil]; rfl
    have sb₁ := ss long.1 rfl
    have sb₂ := ss long'.1 eu.symm
    obtain ⟨hM₀,hcr₀,hfc₀,hkc₀⟩ := occAux_data _ _ _ o
    have spell' : SpellRef C u (N++(List.replicate C.τ d).flatten++R) (U.length-endz) := by
      rw [show N = U.drop (P.length+u.length) ++ F by simp only [N, endz_eq], endz_eq]; exact spell
    have hlim : U.length-endz ≤ N.length := by
      simp only [N,List.length_append,List.length_drop]; omega
    obtain ⟨Kc,hKc,hKl,ref⟩ := refAt_of_spell K.ax spell' hlim uu.symm hcr₀ (uu ▸ hfc₀) hkc₀
    obtain ⟨hM₁,hcr₁,hfc₁,hkc₁⟩ := occAux_data _ _ _ o'
    obtain ⟨Kc',hKc',hKl',ref'⟩ := refAt_of_spell K.ax spell' hlim (uu.symm.trans eu) hcr₁ ((uu.symm.trans eu) ▸ hfc₁) hkc₁
    have bef {J : Wd m} {tail : List ℕ} (ord : (TState.ofWord C 58 (X++J)).labels.Pairwise (· < ·))
        (l : (TState.ofWord C 58 (X++J)).labels=W++tail) (i) (hi : i∈W) (ne : i≠z) :
        Before i z (TState.ofWord C 58 (X++J)).labels :=
      (before_iff_lt _ ord (l ▸ List.mem_append_left _ hi) (l ▸ List.mem_append_left _ zW)).mpr
        (lt_of_le_of_ne (bounds _ hi).1 ne)
    intro ρ nd sub i hi v₀ b
    constructor
    · exact side_dir_mixed K rfl (TState.ofWord_invG K.ax H) (TState.ofWord_nodup K.ax H)
        (TState.ofWord_invG K.ax H') (TState.ofWord_nodup K.ax H') (TState.ofWord_bounded K.ax H)
        (TState.ofWord_bounded K.ax H') sim D₁ zW (bef ord₁ e₁) o o' hd sb₁ sb₂ hKc hKl ref
        nd sub hi
    · exact side_dir_mixed K rfl (TState.ofWord_invG K.ax H') (TState.ofWord_nodup K.ax H')
        (TState.ofWord_invG K.ax H) (TState.ofWord_nodup K.ax H) (TState.ofWord_bounded K.ax H')
        (TState.ofWord_bounded K.ax H) sim' D₂ zW (bef ord₂ e₂) o' o hd sb₂ sb₁ hKc' hKl' ref'
        nd sub hi
  refine ⟨W,A,B,H.sysAx K.ax,H'.sysAx K.ax,e₁,e₂,side,zW,?_⟩
  cases hs : succOf z W with
  | none => rfl
  | some q =>
    rw [e₁] at ord₁
    have lt := ofWord_succOf_lt _ (List.pairwise_append.mp ord₁).1 hs
    have le := (bounds q (succOf_mem _ hs)).1
    omega

end Tower1

section Tower2

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12U

variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))

theorem shared_spell11 (hn : 413≤n) {Z A L Y w G a P u S : Wd m} {p : ℕ}
    (D : PatD (ctxR T) Y w G a) (sp : seg Z p (p+w.length)=w)
    (lz : L <+: Z) (la : L <+: A) (room : p+w.length ≤ L.length)
    (H : (ctxR T).WordHyp 58 Z) (H' : (ctxR T).WordHyp 58 A)
    (hl : (ctxR T).LongOcc 58 Z P u S) (bf : P.length+u.length ≤ p)
    (spell : SpellRef (ctxR T) u S (p-(P.length+u.length))) :
    ∃ W J J', SharedEnd ((TState.ofWord (ctxR T) 58 Z).sys (ctxR T))
      ((TState.ofWord (ctxR T) 58 A).sys (ctxR T)) W J J' P.length := by
  obtain ⟨pz,pa⟩ := shared_span lz la room sp
  have ts : (Z.take p).length=p := by
    have := room.trans lz.length_le
    rw [List.length_take]; omega
  obtain ⟨l,s,hw⟩ := D.pow
  let Pre := Z.take p
  let Xc := Pre++l++GapMid.pw a 11
  have xpre : Xc <+: Pre++w := ⟨s, by rw [← hw]; simp only [Xc, GapMid.pw, List.append_assoc, ctxR_τ]⟩
  obtain ⟨R,ez⟩ := xpre.trans pz
  obtain ⟨R',ea⟩ := xpre.trans pa
  have hl' : (ctxR T).LongOcc 58 (Xc++R) P u S := by rw [ez]; exact hl
  have hu : P.length+u.length ≤ Pre.length := by rw [ts]; exact bf
  have hS : S = (Pre.drop (P.length+u.length) ++ l) ++ GapMid.pw a 11 ++ R := by
    have e2 := congrArg (List.drop (P.length+u.length)) hl'.1
    rw [List.drop_left' (by simp : (P ++ u).length = P.length+u.length)] at e2
    rw [← e2]; simp only [Xc, List.append_assoc]; rw [List.drop_append_of_le_length hu]
  have spell' : SpellRef (ctxR T) u ((Pre.drop (P.length+u.length) ++ l) ++ GapMid.pw a 11 ++ R)
      (Pre.length-(P.length+u.length)) := by rw [← hS, ts]; exact spell
  obtain ⟨W,J,J',h⟩ := shared_one11 T hn (X:=Xc) (U:=Pre) (F:=l) (R:=R) (R':=R') rfl D.root
    (by rw [ez]; exact H) (by rw [ea]; exact H') hl' hu spell'
  rw [ez,ea] at h
  exact ⟨W,J,J',h⟩

end Tower2

section Tower3

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12U CanAlt

variable {m n k : ℕ}

theorem leftSp_edit11 (T : TowerFull m n 11 0 (k : ℕ∞)) (hn : 413 ≤ n) {X : Wd m}
    (H : (ctxR T).WordHyp (5 * 11 + 3) X) {lbl : ℕ} {b : Blk (Fin m × Bool)}
    (hlab : lbl ∈ (ctxR T).canCfgW (5 * 11 + 3) (thr n 11) mSeq (tieCR T X) X)
    (hb : BlkOK (ctxR T) (5 * 11 + 3) X lbl b) {pp : ℕ} (hp : b.p = pp) :
    ∃ P u S, Turned T (tieCR T) X P u S ∧ P.length + u.length ≤ pp ∧ pp ≤ X.length ∧
      (ctxR T).Side (seg X (P.length + u.length) pp) ∧
      S = seg X (P.length + u.length) pp ++ X.drop pp ∧ GuardEdit (ctxR T) X P u S pp := by
  have hC := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨a, P0, x0, k, y, S, b0, P, x, vv, L', D₁, D₂, E₁, E₂, R', h0, ha, hab, hv, hτ, hlt, T2,
    n1, n2, hD, hE, hf, -, -, -, hpR, -, -⟩ := hb
  obtain ⟨tr, -⟩ := GapMid.turned_of_occ T (tieCR T) hC H hlab h0
  have hw := TState.occ_word h0
  rw [TState.ofWord_word] at hw
  have hSX : S <:+ X := ⟨P0 ++ (x0 ++ k ++ y), hw.symm⟩
  have hRd : X.drop pp = R' := by
    rw [← hp, ← hpR]; exact drop_of_suffix (List.IsSuffix.trans (⟨E₂, T2.hR.symm⟩ : R' <:+ S) hSX)
  have hppX : pp ≤ X.length := by rw [← hp, ← hpR]; omega
  have hS : S = E₂ ++ X.drop pp := by rw [hRd]; exact T2.hR
  have hX : X = (P0 ++ (x0 ++ k ++ y)) ++ E₂ ++ X.drop pp := by
    have hw' := hw
    rw [hS] at hw'
    simpa only [List.append_assoc] using hw'
  have hl := congrArg List.length hX
  simp only [List.length_append, List.length_drop] at hl
  have hseg : seg X (P0.length + (x0 ++ k ++ y).length) pp = E₂ := by
    have := GapMid.seg_eq hX
    simp only [List.length_append] at this ⊢
    rw [show P0.length + (x0.length + k.length + y.length) + E₂.length = pp by omega] at this
    exact this
  obtain ⟨-, hb0, hfb, hkc⟩ := occAux_data _ _ _ h0
  have hbd := TState.ofWord_bounded hC H lbl (occAux_mem _ _ _ h0) P0 x0 k y S b0 h0
  have hdrop : (x0 ++ k ++ y).drop x0.length = k ++ y := by
    rw [List.append_assoc, List.drop_left]
  refine ⟨P0, x0 ++ k ++ y, S, tr, by simp only [List.length_append]; omega, hppX,
    by rw [hseg]; exact ⟨E₁, E₂, b.E, T2.triE, Or.inr (Or.inl rfl)⟩, by rw [hseg]; exact hS,
    x0.length, x, a, vv, P, L', D₁, D₂, b.D, b.v, E₁, E₂, b.E, ha, ?_, ?_, ?_, ?_, ?_, hseg.symm⟩
  · rw [hdrop, hab]; simp only [List.length_append]; omega
  · rw [hdrop, ← List.append_assoc]; exact hv
  · exact n1
  · rw [hab]; exact hbd
  · rw [hRd]; exact T2

end Tower3

section Tower4

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12U

variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))

theorem guard_unique11 (hn : 413 ≤ n) {W P u S P' u' S' : Wd m}
    (o₁ : (ctxR T).LongOcc 58 W P u S) (o₂ : (ctxR T).LongOcc 58 W P' u' S') {pp : ℕ}
    (e₁ : P.length + u.length ≤ pp) (e₂ : P'.length + u'.length ≤ pp)
    (s₁ : S47.Short (ctxR T) 11 (seg W (P.length + u.length) pp))
    (s₂ : S47.Short (ctxR T) 11 (seg W (P'.length + u'.length) pp)) : P = P' ∧ u = u' := by
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have oc₁ : OccAt (ctxR T) 58 W P.length u := ⟨P, S, o₁, rfl⟩
  have oc₂ : OccAt (ctxR T) 58 W P'.length u' := ⟨P', S', o₂, rfl⟩
  obtain ⟨c₁, hc₁, fc₁, big₁⟩ := oc₁.root
  obtain ⟨c₂, hc₂, fc₂, big₂⟩ := oc₂.root
  have p₁ := (ax.root_primitive c₁ hc₁).length_pos
  have p₂ := (ax.root_primitive c₂ hc₂).length_pos
  have w₁ := oc₁.win
  have w₂ := oc₂.win
  have l₁ := oc₁.end_le
  have l₂ := oc₂.end_le
  have key : ∀ {i i' : ℕ} {v v' c' : Wd m}, OccAt (ctxR T) 58 W i v → OccAt (ctxR T) 58 W i' v' →
      i < i' → c' ∈ (ctxR T).Root → FracPower c' v' → 58 * c'.length ≤ v'.length →
      i' + v'.length ≤ pp → S47.Short (ctxR T) 11 (seg W (i + v.length) pp) → False := by
    intro i i' v v' c' oi oi' lt hc' fc' bg' en sh
    obtain ⟨c, hc, fc, -⟩ := oi.root
    have ov := oi.overlap ax oi' lt hc fc hc' fc'
    rw [ctxR_τ] at ov
    have mn := Nat.mul_le_mul_left 12 (Nat.min_le_right c.length c'.length)
    have le' := oi'.end_le
    let j := max i' (i + v.length)
    have sub : seg W j (i' + v'.length) <:+: v' := by
      have := seg_sub W (show i' ≤ j from le_max_left _ _) (le_refl (i' + v'.length))
      rwa [L718.seg_eq_win W i' (i' + v'.length), show i' + v'.length - i' = v'.length by omega,
        oi'.win] at this
    have b := sh c' hc' _ (seg_sub W (le_max_right _ _) en) (S47.frac_sub fc' sub)
    rw [GapMid.length_seg W (by omega) (by omega)] at b
    omega
  rcases Nat.lt_trichotomy P.length P'.length with h | h | h
  · exact (key oc₁ oc₂ h hc₂ fc₂ big₂ e₂ s₁).elim
  · have eu := oc₁.unique (h ▸ oc₂)
    have hP : P = P' := by
      have a1 : W.take P.length = P := by rw [o₁.1, List.append_assoc, List.take_left]
      have a2 : W.take P'.length = P' := by rw [o₂.1, List.append_assoc, List.take_left]
      rw [← a1, ← a2, h]
    exact ⟨hP, eu⟩
  · exact (key oc₂ oc₁ h hc₁ fc₁ big₁ e₁ s₂).elim

end Tower4

end BurnsideOdd.CLK7
