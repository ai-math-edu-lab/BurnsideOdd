import BurnsideOdd.Tau11.LayoutUnprepared_kernel_spell
import BurnsideOdd.Tau11.LayoutUnprepared_final
import BurnsideOdd.Tau11.LayoutPrepared_sp11_window

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLUnprep

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12C Sp12D

section Tow
variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))

theorem succAlt_of_spell11 (hn : 413 ≤ n) {A L D tail Pre Y w G a P u S' : Wd m} {cut : ℕ}
    (D' : PatD (ctxR T) Y w G a) (H : (ctxR T).WordHyp 58 A)
    (og : (ctxR T).LongOcc 58 A P u S') (sp : GuardSpell11 T A P.length cut)
    (hA : A = L ++ D ++ tail) (frame : Pre ++ w <+: A) (bf : P.length + u.length ≤ Pre.length)
    (wL : Pre.length + w.length ≤ L.length) (cutL : cut ≤ L.length)
    (sh : S47.Short (ctxR T) 24 (seg A (P.length+u.length) L.length))
    (shUpper : S47.Short (ctxR T) 13 (seg A cut L.length))
    (sD : S47.Short (ctxR T) 11 D) (nr : ¬ Reads34 (ctxR T) (L++D) tail) :
    CLK7.SuccAlt11 (ctxR T) A P.length := by
  intro q succ
  have K := ctxR_std T (by decide) (by omega)
  by_cases after : Pre.length + w.length ≤ q
  · exact Or.inl (keep_after_core11 T hn D' H frame og bf succ after)
  right
  obtain ⟨v,ov⟩ := OccAt.of_label K.ax H (succOf_mem _ succ)
  have lt : P.length < q := ofWord_succOf_lt _ (TState.ofWord_sorted K.ax H) succ
  have og' : OccAt (ctxR T) 58 A P.length u := ⟨P,S',og,rfl⟩
  have Al : A.length = L.length + D.length + tail.length := by
    rw [hA]; simp only [List.length_append]
  by_cases inside : q + v.length ≤ L.length
  · exact (too_short11 T hn og ov lt sh inside (by omega)).elim
  have off := offC_of11 T hn H og' lt hA (by omega) (by omega) sh sD nr
  refine ⟨off, onC_of_spell11 T hn H succ sp off ?_, ?_⟩
  · intro hq ohq b hb fb
    exact retained_len11 T hn ohq hb fb hA (by omega) cutL shUpper sD nr
  · intro f hf u₁ u₂ B B' s₀ s₁
    have := Sp12AZ.far_corner K.ax K.S1 K.Sle K.τS (TState.ofWord_invG K.ax H)
      (TState.ofWord_nodup K.ax H) succ hf s₀ s₁
    rw [ctxR_S, ctxR_τ] at this
    exact this

theorem sharedEnd_one11 (hn : 413 ≤ n) {X A G raw P u S D E Y : Wd m}
    (H : (ctxR T).WordHyp 58 X) (HA : (ctxR T).WordHyp 58 A)
    (turn : Turned T (tieCR T) X P u S) (gg : G=P++u++D)
    (ref : Sp12AO.SpellRef2 (ctxR T) u S D.length (D.length+raw.length))
    (inY : ∃ a ∈ (ctxR T).Root, GapMid.pw a 11 <:+: Y)
    (zx : G++E++Y <+: X) (aa : G++E++Y <+: A) (len : E.length+Y.length ≤ raw.length) :
    ∃ S', (ctxR T).LongOcc 58 A P u S' ∧
      ∃ W U V, Sp12U.SharedEnd ((TState.ofWord (ctxR T) 58 X).sys (ctxR T))
        ((TState.ofWord (ctxR T) 58 A).sys (ctxR T)) W U V P.length := by
  classical
  let C := ctxR T
  have K := ctxR_std T (by decide) (by omega)
  obtain ⟨a,ha,l,r,eq⟩ := inY
  let C₀ := G++(E++l)++GapMid.pw a 11
  have cp : C₀ <+: G++E++Y := ⟨r,by rw [←eq];simp only [C₀,List.append_assoc]⟩
  obtain ⟨J,ez⟩ := cp.trans zx
  obtain ⟨J',ea⟩ := cp.trans aa
  have hu : P.length+u.length ≤ G.length := by rw [gg];simp
  have xlen : P.length+u.length < C₀.length := by
    have pos := (K.ax.root_primitive a ha).length_pos
    simp only [C₀,List.length_append,length_pw];omega
  have hl : C.LongOcc 58 (C₀++J) P u S := ez.symm ▸ turn.1
  obtain ⟨S',hA⟩ := L519.longOcc_common_prefix (R':=J') hl xlen
  rw [ea] at hA
  have suffixEq : S=(G.drop (P.length+u.length)++(E++l))++GapMid.pw a 11++J := by
    have hd := congrArg (List.drop (P.length+u.length)) hl.1
    rw [List.drop_left' (by simp : (P++u).length=P.length+u.length)] at hd
    rw [←hd];simp only [C₀,List.append_assoc,List.drop_append_of_le_length hu]
  have gl : G.length-(P.length+u.length)=D.length := by rw [gg];simp only [List.length_append];omega
  have yl := congrArg List.length eq
  simp only [List.length_append,length_pw] at yl
  obtain ⟨I,J₁,J₂,shared⟩ := LayoutAnchors.shared_one2 T hn (X:=C₀) (U:=G) (F:=E++l) (R:=J) (R':=J') rfl ha
    (ez.symm ▸ H) (ea.symm ▸ HA) hl hu (by rw [←suffixEq,gl];exact ref)
    (by rw [gl,List.length_append];omega)
  rw [ez,ea] at shared
  exact ⟨S',hA,I,J₁,J₂,shared⟩

end Tow

namespace UWin
variable {m n r : ℕ} (d : UWin m n r)

abbrev pwin : CLPREP.Sp11.PWin m n r :=
  ⟨d.stage, d.A, d.B, d.left, d.middle, d.right, d.V, d.a₀, d.a₁, d.gap, d.L, d.R, d.X, d.l₀,
    d.mid, d.r₀, d.S₀, d.S₁, d.kr, d.mm, d.s₀, d.s₃, d.pp, d.qq, d.valid, d.tight⟩

theorem anch_one_left (odd : n%2=1) (hn : 413≤n) {A₁ B₁ : Wd m} (sel : d.Selected A₁ B₁)
    (anch : ¬ d.c<d.q) (one : 1 ≤ d.nl) (vis : 1 ≤ d.nr) : d.readL A₁ B₁ := by
  by_contra noRead
  obtain ⟨ca,cb,hL,hE,hR⟩ := sel
  obtain ⟨ea,eb,ds,fs⟩ := selected_spell d.T hn ca cb hL hR
  obtain ⟨l0,_,r0⟩ := d.anchor
  rw [← l0] at ea
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have K := ctxR_std d.T (by decide) (by omega)
  have Dp := d.patData hn
  have wp : 0 < d.w.length := by
    have := Dp.t_le; have := (ax.root_primitive _ Dp.root).length_pos; rw [ctxR_τ] at *; omega
  obtain ⟨p,pl,room⟩ := d.left_place hn (K:=0) (by omega)
  obtain ⟨t,other,after⟩ := d.right_place hn (K:=0) vis
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have nearpp : d.near = d.pp := by dsimp [near]; omega
  have len0 := length_pat d.Y d.w 0
  have p0 : Pat d.Y d.w 0 = d.w := by simp [GapMid.Pat, GapMid.pw]
  have lo0 := pl.near_le
  have lo : d.pp ≤ p := by omega
  have en := pl.le_far
  have ot := other.le_far
  have spw : seg d.X p (p+d.w.length) = d.w := by
    have := pl.spell; rw [p0] at this; exact this
  have reach : d.l₀.length ≤ d.far := by omega
  have sc := d.fw.2.2.2.2.1
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-126+81≤n;linarith) sc
  obtain ⟨HA, -⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data d.T d.dec d.stage.property.1 odd (by decide) hn ca
  have lx : d.l₀ <+: d.X := ⟨_,by rw [d.fw.2.2.2.2.2.1.1,List.append_assoc]⟩
  have la : d.l₀ <+: A₁ := by
    rw [ea]; exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  have fac := d.left_facing_at hn anch pl room (e:=d.l₀.length) (by omega) (by omega)
  obtain ⟨P,u,S,Dg,tr,gg,dsg,ref⟩ := fac
  have gl : (d.X.take d.pp).length = d.pp := by rw [List.length_take]; omega
  have gl' := congrArg List.length gg
  simp only [List.length_append] at gl'
  have band := d.raw_short hn (by omega)
  rw [nearpp] at band
  have dseg : seg d.X (P.length+u.length) d.pp = Dg := by
    show (d.X.take d.pp).drop (P.length+u.length) = Dg
    rw [gg]; exact List.drop_left' (by simp)
  have bf : P.length+u.length ≤ d.pp := by omega
  have sd : S47.Short (ctxR d.T) 11 (seg d.X (P.length+u.length) d.pp) := by rw [dseg]; exact dsg
  have hz : d.X.take d.pp ++ seg d.X d.pp p ++ d.w = d.X.take (p+d.w.length) := by
    rw [take_seg d.X lo (by omega)]
    conv_lhs => rw [← spw]
    exact take_seg d.X (by omega) (by omega)
  have zx : d.X.take d.pp ++ seg d.X d.pp p ++ d.w <+: d.X := by rw [hz]; exact List.take_prefix _ _
  have aa : d.X.take d.pp ++ seg d.X d.pp p ++ d.w <+: A₁ := by
    rw [hz, take_common lx la (by omega)]; exact List.take_prefix _ _
  obtain ⟨-,-,inY⟩ := sep_mark d.T ax Dp
  obtain ⟨S',og,W,U,V,shared⟩ := sharedEnd_one11 d.T hn H HA tr gg ref inY zx aa
    (by rw [GapMid.length_seg _ lo (by omega), GapMid.length_seg _ (by omega) (by omega)]; omega)
  have spl := guardSpell_word11 d.T odd hn d.stage.property.1 sc ca d.guards.1.2 Dp lx la
    lo (by omega) spw tr bf sd og
  have tw : d.X.take p ++ d.w = d.X.take (p+d.w.length) := by
    conv_lhs => rw [← spw]
    exact take_seg d.X (by omega) (by omega)
  have frame : d.X.take p ++ d.w <+: A₁ := by
    rw [tw, take_common lx la (by omega)]; exact List.take_prefix _ _
  have tpl : (d.X.take p).length = p := by rw [List.length_take]; omega
  have bandA : S47.Short (ctxR d.T) 13 (seg A₁ d.pp d.l₀.length) := by
    rw [← common_seg lx la le_rfl]; exact band.infix (seg_sub _ le_rfl reach)
  have sh24 : S47.Short (ctxR d.T) 24 (seg A₁ (P.length+u.length) d.l₀.length) := by
    rw [← common_seg lx la le_rfl, ← GapMid.seg_append d.X bf (by omega) (by omega)]
    exact sd.append (band.infix (seg_sub _ le_rfl reach))
  have alt := succAlt_of_spell11 d.T hn Dp HA og spl ea frame (by omega) (by omega) (by omega)
    sh24 bandA ds (by rw [l0]; exact noRead)
  obtain ⟨g4,hg,g1,g2⟩ := d.pwin.raw_four hn
  have pl4 := d.pwin.grid_place hn (j:=g4) (K:=3) (by omega) g1 g2
  have low := pl4.near_le
  have high := pl4.le_far
  change d.near ≤ _ at low
  change _ ≤ d.far at high
  rw [nearpp] at low
  exact CLK7.oriented_zero11 d.T d.stage.property.1 odd hn Dp pl4.spell low high (fe.trans qe) sc ca
    tr bf sd band og ⟨W,U,V,shared,alt⟩

end UWin
end BurnsideOdd.CLUnprep
