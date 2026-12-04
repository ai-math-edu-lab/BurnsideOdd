import BurnsideOdd.Sp12AOFinal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AO

open RankCtx Blk L510 Thin

section Spell2

variable {α : Type*} {C : RankCtx α}

def SpellRef2 (C : RankCtx α) (u S : List α) (lim cm : ℕ) : Prop :=
  ∃ (j : ℕ) (x₀ a₀ vv L₀ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R Sr : List α), a₀ ∈ C.Root ∧
    (C.τ + 1) * a₀.length ≤ (u.drop j).length ∧ C.IsCompl a₀ (x₀ ++ u.drop j) vv ∧
    (x₀ ++ u.drop j).length + (2 * C.S + C.τ + 1) * a₀.length ≤ C.n * a₀.length ∧
    C.Type2 L₀ Sr vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ R ∧ E₂.length ≤ lim ∧
    cm ≤ Sr.length ∧ Sr.take cm = S.take cm

theorem refAt_of_spell2 (hC : C.Axioms) {u Q e W x k y b : List α} {lim cm : ℕ}
    (sp : SpellRef2 C u (Q ++ (List.replicate C.τ e).flatten ++ W) lim cm) (hlim : lim ≤ Q.length)
    (hcm : Q.length + C.τ * e.length ≤ cm)
    (hu : u = x ++ k ++ y) (hb : b ∈ C.Root) (hfb : FracPower b u)
    (hk : (C.τ + 1) * b.length ≤ k.length) :
    ∃ Kc, Kc <:+ k ++ y ∧ (C.τ + 1) * b.length ≤ Kc.length ∧ RefAt C Kc Q e b.length := by
  obtain ⟨j, x₀, a₀, vv, L₀, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R, Sr, ha₀, hl, hvv, h2, T, hE, hc1,
    hc2⟩ := sp
  have hQl : (Q ++ (List.replicate C.τ e).flatten).length ≤ cm := by
    rw [List.length_append, length_flatten_replicate]; exact hcm
  have h1 : Q ++ (List.replicate C.τ e).flatten <+:
      (Q ++ (List.replicate C.τ e).flatten ++ W).take cm := by
    rw [List.take_append, List.take_of_length_le hQl]
    exact List.prefix_append _ _
  rw [← hc2] at h1
  obtain ⟨W₀, hW₀⟩ := h1.trans (List.take_prefix _ _)
  rw [← hW₀] at T
  exact refAt_of_spell hC (W := W₀)
    ⟨j, x₀, a₀, vv, L₀, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R, ha₀, hl, hvv, h2, T, hE⟩ hlim hu hb hfb hk

theorem spell2_of_right (hC : C.Axioms)
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    {X P u S A a vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α} {e qq lim cm : ℕ}
    (hX : X = P ++ u ++ S) (ha : a ∈ C.Root) (hv : C.IsCompl a u vv)
    (T : C.Type2 (A ++ S71d.seg X e P.length) S vv L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hD : D₁ = S71d.seg X qq P.length) (he : e ≤ P.length) (hqq : qq ≤ P.length)
    (hk : (C.τ + 1) * a.length ≤ u.length)
    (hbd : u.length + (2 * C.S + C.τ + 1) * a.length ≤ C.n * a.length)
    (hlim : P.length - qq ≤ lim) (hcm : cm ≤ P.length - e) :
    SpellRef2 C (winv C.inv u) (winv C.inv P) lim cm := by
  have hal := (hC.root_primitive a ha).length_pos
  obtain ⟨w₀, -, hwv⟩ := RankCtx.IsCompl.rotate_pow hv hal
  have T' := RankCtx.Type2.winv' hcan htri T
  have hPX : P.length ≤ X.length := by rw [hX]; simp only [List.length_append]; omega
  have hsegP : S71d.seg X e P.length = P.drop e := by
    unfold S71d.seg
    rw [hX, List.append_assoc, List.take_left' rfl]
  have hPs : P = P.take e ++ S71d.seg X e P.length := by rw [hsegP, List.take_append_drop]
  have hl : (winv C.inv (S71d.seg X e P.length)).length = P.length - e := by
    rw [winv_length, S71d.length_seg X hPX]
  refine ⟨0, [], winv C.inv (a.rotate u.length), winv C.inv vv, winv C.inv S, winv C.inv R',
    winv C.inv E₂, winv C.inv E₁, winv C.inv E₃, winv C.inv v', winv C.inv D₂, winv C.inv D₁,
    winv C.inv D₃, winv C.inv L', winv C.inv (A ++ S71d.seg X e P.length),
    hC.root_inv _ (hC.root_rotate a ha _), ?_, ⟨vv, by simpa using hwv, rfl⟩, ?_, T', ?_, ?_, ?_⟩
  · simp only [List.drop_zero, winv_length, List.length_rotate]; exact hk
  · simp only [List.drop_zero, List.nil_append, winv_length, List.length_rotate]; exact hbd
  · rw [winv_length, hD, S71d.length_seg X hPX]; omega
  · rw [winv_append, List.length_append, hl]; omega
  · conv_rhs => rw [hPs]
    rw [winv_append, winv_append, List.take_append_of_le_length (by omega),
      List.take_append_of_le_length (by omega)]

end Spell2

section Tower

open RankR Ind S71 S71b S71c S71d Sp12X Sp12U

theorem shared_one2 {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞)) (hn : 449 ≤ n)
    {X U F d R R' P u S : Wd m} (eq : X=U++F++GapMid.pw d 12)
    (hd : d ∈ (ctxR T).Root)
    (H : (ctxR T).WordHyp 63 (X++R)) (H' : (ctxR T).WordHyp 63 (X++R'))
    (hl : (ctxR T).LongOcc 63 (X++R) P u S) (hu : P.length+u.length ≤ U.length)
    {cm : ℕ} (spell : SpellRef2 (ctxR T) u ((U.drop (P.length+u.length) ++ F) ++ GapMid.pw d 12 ++ R)
      (U.length-(P.length+u.length)) cm)
    (hcm : U.length-(P.length+u.length) + F.length + 12 * d.length ≤ cm) :
    ∃ W J J', SharedEnd ((TState.ofWord (ctxR T) 63 (X++R)).sys (ctxR T))
      ((TState.ofWord (ctxR T) 63 (X++R')).sys (ctxR T)) W J J' P.length := by
  classical
  let C := ctxR T
  have K := ctxR_std T (by decide) (by omega)
  have fl : U.length<X.length := by
    have pos := (K.ax.root_primitive d hd).length_pos
    rw [eq]; simp only [List.length_append,GapMid.length_pw]; omega
  let z := P.length
  have hguard : OccAt C 63 (X++R) z u := ⟨P,S,hl,rfl⟩
  have zm := hguard.mem_labels K.ax H
  have ez : EndIn C 63 (X++R) X z := by
    refine ⟨u,S,?_,lt_of_le_of_lt hu fl⟩
    have e : (X++R).take z=P := by rw [hl.1,List.append_assoc,List.take_left]
    rwa [e]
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
  have ord₁ := TState.ofWord_sorted K.ax H
  have ord₂ := TState.ofWord_sorted K.ax H'
  have side : SideEqOn ((TState.ofWord C 63 (X++R)).sys C) ((TState.ofWord C 63 (X++R')).sys C) (· ∈ W) := by
    have sim := psim_ofWord K.ax H H'
    have sim' := psim_ofWord K.ax H' H
    have D₁ (i) (hi : i ∈ W) := inX_of_endIn K.ax H (bounds _ hi).2.1
    have D₂ (i) (hi : i ∈ W) := inX_of_endIn K.ax H' (bounds _ hi).2.2
    obtain ⟨P₀,x,k₀,y,S₀,b₀,o⟩ := TState.occ_exists (TState.ofWord_invG K.ax H) zm
    obtain ⟨_,x',k',y',S₁,b',o',eu⟩ := sim.occ z (D₁ _ zW) P₀ x k₀ y S₀ b₀ o
    obtain ⟨pz,long⟩ := TState.ofWord_occ K.ax H o
    obtain ⟨_,long'⟩ := TState.ofWord_occ K.ax H' o'
    have ov : OccAt C 63 (X++R) z (x++k₀++y) := ⟨P₀,S₀,long,pz⟩
    have uu : x++k₀++y = u := ov.unique hguard
    have hle : z+(x++k₀++y).length ≤ U.length := by rw [uu];exact hu
    let endz := z+(x++k₀++y).length
    have endz_eq : endz = P.length+u.length := by simp only [endz, z, uu]
    let N := U.drop endz ++ F
    have rest (J : Wd m) : (X++J).drop endz=(N++[])++GapMid.pw d 12++J := by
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
    have spell' : SpellRef2 C u (N++(List.replicate C.τ d).flatten++R) (U.length-endz) cm := by
      rw [show N = U.drop (P.length+u.length) ++ F by simp only [N, endz_eq], endz_eq]; exact spell
    have hlim : U.length-endz ≤ N.length := by
      simp only [N,List.length_append,List.length_drop]; omega
    have hcm' : N.length + C.τ * d.length ≤ cm := by
      simp only [N,List.length_append,List.length_drop]; rw [ctxR_τ]; omega
    obtain ⟨Kc,hKc,hKl,ref⟩ := refAt_of_spell2 K.ax spell' hlim hcm' uu.symm hcr₀ (uu ▸ hfc₀) hkc₀
    obtain ⟨hM₁,hcr₁,hfc₁,hkc₁⟩ := occAux_data _ _ _ o'
    obtain ⟨Kc',hKc',hKl',ref'⟩ := refAt_of_spell2 K.ax spell' hlim hcm' (uu.symm.trans eu) hcr₁ ((uu.symm.trans eu) ▸ hfc₁) hkc₁
    have bef {J : Wd m} {tail : List ℕ} (ord : (TState.ofWord C 63 (X++J)).labels.Pairwise (· < ·))
        (l : (TState.ofWord C 63 (X++J)).labels=W++tail) (i) (hi : i∈W) (ne : i≠z) :
        Before i z (TState.ofWord C 63 (X++J)).labels :=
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

end Tower

section Words

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12U

variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))

theorem shared_spell2 (hn : 449≤n) {Z A L Y w G a P u S : Wd m} {p : ℕ}
    (D : PatD (ctxR T) Y w G a) (sp : seg Z p (p+w.length)=w)
    (lz : L <+: Z) (la : L <+: A) (room : p+w.length ≤ L.length)
    (H : (ctxR T).WordHyp 63 Z) (H' : (ctxR T).WordHyp 63 A)
    (hl : (ctxR T).LongOcc 63 Z P u S) (bf : P.length+u.length ≤ p)
    (spell : SpellRef2 (ctxR T) u S (p-(P.length+u.length)) (p+w.length-(P.length+u.length))) :
    ∃ W J J', SharedEnd ((TState.ofWord (ctxR T) 63 Z).sys (ctxR T))
      ((TState.ofWord (ctxR T) 63 A).sys (ctxR T)) W J J' P.length := by
  obtain ⟨pz,pa⟩ := shared_span lz la room sp
  have ts : (Z.take p).length=p := by
    have := room.trans lz.length_le
    rw [List.length_take]; omega
  obtain ⟨l,s,hw⟩ := D.pow
  let Pre := Z.take p
  let Xc := Pre++l++GapMid.pw a 12
  have xpre : Xc <+: Pre++w := ⟨s, by rw [← hw]; simp only [Xc, GapMid.pw, List.append_assoc, ctxR_τ]⟩
  obtain ⟨R,ez⟩ := xpre.trans pz
  obtain ⟨R',ea⟩ := xpre.trans pa
  have hl' : (ctxR T).LongOcc 63 (Xc++R) P u S := by rw [ez]; exact hl
  have hu : P.length+u.length ≤ Pre.length := by rw [ts]; exact bf
  have hS : S = (Pre.drop (P.length+u.length) ++ l) ++ GapMid.pw a 12 ++ R := by
    have e2 := congrArg (List.drop (P.length+u.length)) hl'.1
    rw [List.drop_left' (by simp : (P ++ u).length = P.length+u.length)] at e2
    rw [← e2]; simp only [Xc, List.append_assoc]; rw [List.drop_append_of_le_length hu]
  have spell' : SpellRef2 (ctxR T) u ((Pre.drop (P.length+u.length) ++ l) ++ GapMid.pw a 12 ++ R)
      (Pre.length-(P.length+u.length)) (p+w.length-(P.length+u.length)) := by rw [← hS, ts]; exact spell
  have wl := congrArg List.length hw
  simp only [List.length_append, length_flatten_replicate, ctxR_τ] at wl
  obtain ⟨W,J,J',h⟩ := shared_one2 T hn (X:=Xc) (U:=Pre) (F:=l) (R:=R) (R':=R') rfl D.root
    (by rw [ez]; exact H) (by rw [ea]; exact H') hl' hu spell' (by rw [ts]; omega)
  rw [ez,ea] at h
  exact ⟨W,J,J',h⟩

end Words

namespace Window

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12U
open Sp12C Sp12D Sp12E Sp12P Sp12P.Window

variable {m n r : ℕ} (d : Sp12P.Window m n r)

theorem right_one2 (odd : n%2=1) (hn : 449≤n) (hr : 0<d.nr) {P u S : Wd m}
    (tr : Turned d.T (tieCR d.T) (d.inv d.X) P u S) (bf : P.length+u.length ≤ d.X.length-d.qq)
    (spell : ∀ p₀ : ℕ, d.X.length-d.qq ≤ p₀ → p₀+d.w.length ≤ d.X.length-d.pp →
      seg (d.inv d.X) p₀ (p₀+d.w.length) = d.inv d.w →
      SpellRef2 (ctxR d.T) u S (p₀-(P.length+u.length)) (p₀+d.w.length-(P.length+u.length))) :
    ∃ W J J', SharedEnd ((TState.ofWord (ctxR d.T) 63 (d.inv d.X)).sys (ctxR d.T))
      ((TState.ofWord (ctxR d.T) 63 (d.inv d.B)).sys (ctxR d.T)) W J J' P.length := by
  obtain ⟨p,lo,hi,spl⟩ := d.right_span hn (K:=0) hr
  have e0 : Pat d.Y d.w 0 = d.w := by
    simp only [GapMid.Pat, GapMid.pw, List.replicate_zero, List.flatten_nil, List.nil_append]
  rw [e0] at hi spl
  have D := d.patData hn
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have qe := d.bounds.2.2
  let N := d.X.length
  have wl : (d.inv d.w).length = d.w.length := winv_length ..
  let p₀ := N-(p+d.w.length)
  have ee : p₀+(d.inv d.w).length=N-p := by rw [wl];dsimp [N,p₀];omega
  have s' : seg (d.inv d.X) p₀ (p₀+d.w.length)=d.inv d.w := by
    rw [← wl,ee,d.flipped_seg (by omega) (by omega),spl]
  have s2 : seg (d.inv d.X) p₀ (p₀+(d.inv d.w).length)=d.inv d.w := by rw [wl]; exact s'
  have anc := d.fw.2.2.2.2.2.1
  have inst := d.fw.1.1
  have hZ := anc.1
  have Xlen := congrArg List.length hZ
  simp only [List.length_append] at Xlen
  have lz : d.inv d.r₀ <+: d.inv d.X := ⟨_,by rw [hZ];exact (winv_append ..).symm⟩
  obtain ⟨g',hg'⟩ := anc.2.2.1.trans inst.2.2.2.1
  have la : d.inv d.r₀ <+: d.inv d.B := ⟨d.inv g',by rw [←hg'];exact (winv_append ..).symm⟩
  have rl : (d.inv d.r₀).length=d.r₀.length := winv_length ..
  have sc' := GapMid.scan_winv_ctxR d.T (by omega) (by decide) (by omega) d.fw.2.2.2.2.1
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-137+88≤n;linarith) sc'
  obtain ⟨H',-⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data d.T d.dec d.stage.property.1 odd (by decide) hn
    (inverse_can d.stage.property.1 odd hn inst.2.1)
  have lo' : d.X.length-d.qq ≤ p₀ := by dsimp [p₀,N];omega
  have hi' : p₀+d.w.length ≤ d.X.length-d.pp := by dsimp [p₀,N];omega
  exact shared_spell2 d.T hn (patD_inv d.T ax D) s2 lz la (by rw [ee,rl];dsimp [N];omega) H H' tr.1
    (by omega) (by rw [wl]; exact spell p₀ lo' hi' s')

end Window

end BurnsideOdd.Sp12AO
