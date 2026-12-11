import BurnsideOdd.Tau11.LayoutKernel_onecore
import BurnsideOdd.Sp12AORight

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLK7

open RankCtx Blk L510 Thin Sp12AO

section Tower1
open RankR Ind S71 S71b S71c S71d Sp12X Sp12U

theorem shared_one2_11 {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞)) (hn : 413 ≤ n)
    {X U F d R R' P u S : Wd m} (eq : X=U++F++GapMid.pw d 11)
    (hd : d ∈ (ctxR T).Root)
    (H : (ctxR T).WordHyp 58 (X++R)) (H' : (ctxR T).WordHyp 58 (X++R'))
    (hl : (ctxR T).LongOcc 58 (X++R) P u S) (hu : P.length+u.length ≤ U.length)
    {cm : ℕ} (spell : SpellRef2 (ctxR T) u ((U.drop (P.length+u.length) ++ F) ++ GapMid.pw d 11 ++ R)
      (U.length-(P.length+u.length)) cm)
    (hcm : U.length-(P.length+u.length) + F.length + 11 * d.length ≤ cm) :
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
    have spell' : SpellRef2 C u (N++(List.replicate C.τ d).flatten++R) (U.length-endz) cm := by
      rw [show N = U.drop (P.length+u.length) ++ F by simp only [N, endz_eq], endz_eq]; exact spell
    have hlim : U.length-endz ≤ N.length := by
      simp only [N,List.length_append,List.length_drop]; omega
    have hcm' : N.length + C.τ * d.length ≤ cm := by
      simp only [N,List.length_append,List.length_drop]; rw [ctxR_τ]; omega
    obtain ⟨Kc,hKc,hKl,ref⟩ := refAt_of_spell2 K.ax spell' hlim hcm' uu.symm hcr₀ (uu ▸ hfc₀) hkc₀
    obtain ⟨hM₁,hcr₁,hfc₁,hkc₁⟩ := occAux_data _ _ _ o'
    obtain ⟨Kc',hKc',hKl',ref'⟩ := refAt_of_spell2 K.ax spell' hlim hcm' (uu.symm.trans eu) hcr₁ ((uu.symm.trans eu) ▸ hfc₁) hkc₁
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

section Words
open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12U
variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))

theorem shared_spell2_11 (hn : 413≤n) {Z A L Y w G a P u S : Wd m} {p : ℕ}
    (D : PatD (ctxR T) Y w G a) (sp : seg Z p (p+w.length)=w)
    (lz : L <+: Z) (la : L <+: A) (room : p+w.length ≤ L.length)
    (H : (ctxR T).WordHyp 58 Z) (H' : (ctxR T).WordHyp 58 A)
    (hl : (ctxR T).LongOcc 58 Z P u S) (bf : P.length+u.length ≤ p)
    (spell : SpellRef2 (ctxR T) u S (p-(P.length+u.length)) (p+w.length-(P.length+u.length))) :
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
  have spell' : SpellRef2 (ctxR T) u ((Pre.drop (P.length+u.length) ++ l) ++ GapMid.pw a 11 ++ R)
      (Pre.length-(P.length+u.length)) (p+w.length-(P.length+u.length)) := by rw [← hS, ts]; exact spell
  have wl := congrArg List.length hw
  simp only [List.length_append, length_flatten_replicate, ctxR_τ] at wl
  obtain ⟨W,J,J',h⟩ := shared_one2_11 T hn (X:=Xc) (U:=Pre) (F:=l) (R:=R) (R':=R') rfl D.root
    (by rw [ez]; exact H) (by rw [ea]; exact H') hl' hu spell' (by rw [ts]; omega)
  rw [ez,ea] at h
  exact ⟨W,J,J',h⟩

end Words

section Win

open L510 RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X Sp12U
open CLPREP.Sp11 (PWin)
open CLPREP.Sp11.PWin

variable {m n r : ℕ}

def CoreR (d : PWin m n r) : Prop :=
  ∃ p, max d.pp (d.l₀.length+d.mid.length) ≤ p ∧ p+d.w.length ≤ d.qq ∧ seg d.X p (p+d.w.length)=d.w

theorem coreR_of_nr (d : PWin m n r) (hn : 413 ≤ n) (hr : 0 < d.nr) : CoreR d := by
  obtain ⟨p,lo,hi,spl⟩ := d.right_span hn (K:=0) hr
  have e0 : Pat d.Y d.w 0 = d.w := by
    simp only [GapMid.Pat, GapMid.pw, List.replicate_zero, List.flatten_nil, List.nil_append]
  rw [e0] at hi spl
  exact ⟨p,lo,hi,spl⟩

theorem right_guardS11 (d : PWin m n r) (hn : 413 ≤ n) (hr : CoreR d) {P u : Wd m}
    (hpos : d.qq ≤ P.length ∨ (P.length ≤ d.qq ∧ d.qq ≤ P.length + u.length ∧
      ∃ c ∈ (RankR.ctxR d.T).Root, FracPower c (seg d.X P.length d.qq))) : d.pp < P.length := by
  obtain ⟨p₀,lo₀,hi₀,sp₀⟩ := hr
  obtain ⟨g,hg,gl,gr⟩ := d.raw_four hn
  have pl := d.grid_place hn (j:=g) (K:=3) (by omega) gl gr
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have pos := w_pos d hn
  have len := length_pat d.Y d.w 0
  have lo' := pl.near_le
  have hi' := pl.le_far
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  rcases hpos with h|⟨_,_,c,hc,fc⟩
  · have pq := d.stretch.1.2.2.1
    omega
  · by_contra! bad
    apply CLPREP.Sp11.not_fraction ax (d.patData hn) (by decide : 1 ≤ 3) hc
    rw [← pl.spell]
    exact S47.frac_sub fc (seg_sub _ (by omega) (by omega))

theorem right_one2_11 (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) (hr : CoreR d)
    {B : Wd m} (can : B ∈ (rankData d.T (tieCR d.T) d.dec).Can) (rb : d.r₀ <:+ B) {P u S : Wd m}
    (tr : Turned d.T (tieCR d.T) (d.inv d.X) P u S) (bf : P.length+u.length ≤ d.X.length-d.qq)
    (spell : ∀ p₀ : ℕ, d.X.length-d.qq ≤ p₀ → p₀+d.w.length ≤ d.X.length-d.pp →
      seg (d.inv d.X) p₀ (p₀+d.w.length) = d.inv d.w →
      SpellRef2 (ctxR d.T) u S (p₀-(P.length+u.length)) (p₀+d.w.length-(P.length+u.length))) :
    ∃ W J J', SharedEnd ((TState.ofWord (ctxR d.T) 58 (d.inv d.X)).sys (ctxR d.T))
      ((TState.ofWord (ctxR d.T) 58 (d.inv B)).sys (ctxR d.T)) W J J' P.length := by
  obtain ⟨p,lo,hi,spl⟩ := hr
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
  have hZ := anc.1
  have Xlen := congrArg List.length hZ
  simp only [List.length_append] at Xlen
  have lz : d.inv d.r₀ <+: d.inv d.X := ⟨_,by rw [hZ];exact (winv_append ..).symm⟩
  obtain ⟨g',hg'⟩ := rb
  have la : d.inv d.r₀ <+: d.inv B := ⟨d.inv g',by rw [←hg'];exact (winv_append ..).symm⟩
  have rl : (d.inv d.r₀).length=d.r₀.length := winv_length ..
  have sc' := GapMid.scan_winv_ctxR d.T (by omega) (by decide) (by omega) d.fw.2.2.2.2.1
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-126+81≤n;linarith) sc'
  obtain ⟨H',-⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data d.T d.dec d.stage.property.1 odd (by decide) hn
    (CLUnprep.inverse_can d.stage.property.1 odd hn can)
  have lo' : d.X.length-d.qq ≤ p₀ := by dsimp [p₀,N];omega
  have hi' : p₀+d.w.length ≤ d.X.length-d.pp := by dsimp [p₀,N];omega
  exact shared_spell2_11 d.T hn (patD_inv d.T ax D) s2 lz la (by rw [ee,rl];dsimp [N];omega) H H' tr.1
    (by omega) (by rw [wl]; exact spell p₀ lo' hi' s')

theorem right_one11 (d : PWin m n r) (odd : n%2=1) (hn : 413≤n) (hr : CoreR d)
    (guards : Sp12AO.GuardsS2 d.T d.dec d.left d.middle d.right d.V d.L d.X d.l₀ d.mid
      d.s₀ d.s₃ d.pp d.qq) :
    ∃ Pg ug Sg : Wd m, Turned d.T (tieCR d.T) (d.inv d.X) Pg ug Sg ∧
      Pg.length+ug.length ≤ d.X.length-d.qq ∧
      S47.Short (ctxR d.T) 11 (seg (d.inv d.X) (Pg.length+ug.length) (d.X.length-d.qq)) ∧
      ∀ B : Wd m, B ∈ (rankData d.T (tieCR d.T) d.dec).Can → d.r₀ <:+ B →
        ∃ W J J', SharedEnd ((TState.ofWord (ctxR d.T) 58 (d.inv d.X)).sys (ctxR d.T))
          ((TState.ofWord (ctxR d.T) 58 (d.inv B)).sys (ctxR d.T)) W J J' Pg.length := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-126+81≤n;linarith) d.fw.2.2.2.2.1
  obtain ⟨p₁,lo₁,hi₁,sp₁⟩ := id hr
  have wp := w_pos d hn
  have len0 := length_pat d.Y d.w 0
  have pq := d.stretch.1.2.2.1
  have qe := d.stretch.1.2.2.2.1
  rcases guards.2 with ⟨Pg, ug, Sg, tr, side, hpos, spellR⟩ | empty | early
  · have bfP : d.pp < Pg.length := right_guardS11 d hn hr hpos
    obtain ⟨after, sdb⟩ := side bfP
    obtain ⟨e, A', a', vv, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', he, ha', hv, T2, hD⟩ := spellR bfP
    have hD' : D₁ = seg d.X d.qq Pg.length := by
      rcases hD with h | h
      · exact h
      · exfalso; omega
    have hX := tr.1.1
    have Xlen := congrArg List.length hX
    simp only [List.length_append] at Xlen
    obtain ⟨-, hM, b₁, hb₁, hfb₁, hθ⟩ := tr.1
    have e1 : a'.length = b₁.length := ax.root_length_eq hb₁ ha' hfb₁ (IsCompl.fracPower hv)
      (by rw [ctxR_τ]; omega)
    have hsemi := H.semi' Pg ug Sg b₁ hX hM hb₁ hfb₁ hθ
    rw [ctxR_S, ctxR_τ] at hsemi
    have hk : ((ctxR d.T).τ + 1) * a'.length ≤ ug.length := by rw [ctxR_τ, e1]; omega
    have hbd : ug.length + (2 * (ctxR d.T).S + (ctxR d.T).τ + 1) * a'.length ≤ (ctxR d.T).n * a'.length := by
      rw [ctxR_S, ctxR_τ, e1]
      omega
    have tr' : Turned d.T (tieCR d.T) (d.inv d.X) (d.inv Sg) (d.inv ug) (d.inv Pg) :=
      ⟨longOcc_winv ax tr.1,by rw [winv_length];exact (GapMid.turned_winv d.T (by decide) (by omega) H tr.1).mp tr.2⟩
    let N := d.X.length
    have endS : (d.inv Sg).length+(d.inv ug).length=N-Pg.length := by
      simp only [PWin.inv,winv_length];dsimp [N];omega
    have bf' : (d.inv Sg).length+(d.inv ug).length ≤ d.X.length-d.qq := by rw [endS];omega
    have sd' : S47.Short (ctxR d.T) 11 (seg (d.inv d.X) ((d.inv Sg).length+(d.inv ug).length) (d.X.length-d.qq)) := by
      rw [endS,d.flipped_seg after (by omega)]
      exact LayLarge.short_winv d.T ax (FinWide.sideBit_short ax (by change 1≤11;decide) le_rfl sdb)
    refine ⟨d.inv Sg, d.inv ug, d.inv Pg, tr', bf', sd', fun B can rb => ?_⟩
    exact right_one2_11 d odd hn hr can rb tr' bf' (fun p₀ lo' hi' _ => by
      rw [endS]
      exact spell2_of_right ax (RankR.ctxR_can_winv d.T) (RankR.ctxR_tri_winv d.T) hX ha' hv T2
        hD' (by omega) after hk hbd (by omega) (by omega))
  · exfalso; omega
  · exfalso; omega

end Win

end BurnsideOdd.CLK7
