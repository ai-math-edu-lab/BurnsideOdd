import BurnsideOdd.Sp12UWindow

namespace BurnsideOdd.Sp12U

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Loc4 Sp12X

variable {m n k : ℕ} {T : TowerFull m n 12 0 (k : ℕ∞)}

theorem not_fraction {Y w G a c : Wd m} (ax : (ctxR T).Axioms)
    (D : PatD (ctxR T) Y w G a) {K : ℕ} (one : 1≤K) (hc : c ∈ (ctxR T).Root) :
    ¬ FracPower c (Pat Y w K) := by
  intro fc
  have h := frac_window_lt ax D.prim D.notRoot D.root (k:=0) (by rw [List.rotate_zero];exact D.powY)
    hc (D.frac K) fc
  rw [length_pat] at h
  have := D.t_le
  have := Nat.le_mul_of_pos_left Y.length one
  omega

theorem shared_span {Z A L W : Wd m} {p : ℕ} (lz : L <+: Z) (la : L <+: A)
    (room : p+W.length ≤ L.length) (sp : seg Z p (p+W.length)=W) :
    Z.take p ++ W <+: Z ∧ Z.take p ++ W <+: A := by
  have e := L718.eq_of_seg sp (room.trans lz.length_le)
  have pre : Z.take p ++ W <+: Z := ⟨_,e.symm⟩
  exact ⟨pre,(List.prefix_of_prefix_length_le pre lz (by rw [List.length_append,List.length_take];omega)).trans la⟩

theorem inverse_can (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449 ≤ n)
    {A : Wd m} (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can) :
    winv (ctxR T).inv A ∈ (rankData T (tieCR T) (T.dec k)).Can := by
  obtain ⟨B,rfl⟩ := can
  rw [ctxR_winv]
  exact ⟨FreeGroup.invRev B,R557.Floor.N37.W.N37.S.Final.comp_ih7 T (T.dec k) (by decide) (by omega) odd spec B⟩

namespace Window
variable {r : ℕ} (d : Window m n r)
noncomputable abbrev inv := winv (ctxR d.T).inv

theorem short_pat (hn : 449 ≤ n) (K : ℕ) : S47.Short (ctxR d.T) 63 (Pat d.Y d.w K) := by
  apply stream_short d.T hn d.valid.1
  obtain ⟨j,hj⟩ := GapMid.rot_back d.V d.kr
  have h := S71b.fracPower_rotate (d.patData hn).ypos ((d.patData hn).frac K) j
  rwa [hj] at h

theorem left_guard {K p : ℕ} (hn : 449 ≤ n) (one : 1 ≤ K) (lo : d.pp≤p)
    (hi : p+(Pat d.Y d.w K).length ≤ min d.qq d.l₀.length) :
    ∃ P u S, Turned d.T (tieCR d.T) d.X P u S ∧ P.length+u.length ≤ d.pp ∧
      S47.Short (ctxR d.T) 12 (seg d.X (P.length+u.length) d.pp) := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have len := length_pat d.Y d.w K
  have pos := Nat.mul_pos (by omega : 0<K) (d.patData hn).ypos
  obtain ⟨P,u,S,D,tr,side,eq⟩ := d.stretch.2 (by omega) (by omega)
  have h := congrArg List.length tr.1.1
  rw [eq] at h
  simp only [List.length_append,List.length_drop] at h
  have qe := d.stretch.1.2.2.2.1
  have pq := d.stretch.1.2.2.1
  have stop : P.length+u.length+D.length=d.pp := by omega
  have old : seg d.X (P.length+u.length) d.pp=D := by
    apply S71d.seg_eq (P:=P++u) (Q:=d.X.drop d.pp)
    · simpa only [List.append_assoc,eq] using tr.1.1
    · exact List.length_append.symm
    · simpa only [List.length_append] using stop.symm
  exact ⟨P,u,S,tr,by omega,old ▸ FinWide.sideBit_short ax (by change 1≤12;decide) le_rfl (Or.inr ⟨D,side,List.infix_refl _⟩)⟩

theorem right_guard {K p : ℕ} (hn : 449 ≤ n) (one : 1 ≤ K) (lo : max d.pp (d.l₀.length+d.mid.length)≤p)
    (hi : p+(Pat d.Y d.w K).length ≤ d.qq) (sp : seg d.X p (p+(Pat d.Y d.w K).length)=Pat d.Y d.w K) :
    ∃ P u S, Turned d.T (tieCR d.T) d.X P u S ∧ d.qq ≤ P.length ∧
      S47.Short (ctxR d.T) 12 (seg d.X d.qq P.length) := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have pos := Nat.mul_pos (by omega : 0<K) (d.patData hn).ypos
  have len := length_pat d.Y d.w K
  rcases d.valid.2.2.2.1.2.2.1 with ⟨P,u,S,tr,side,hpos⟩|empty|early
  · have bf : d.pp < P.length := by
      rcases hpos with h|⟨_,_,c,hc,fc⟩
      · omega
      · by_contra! bad
        apply not_fraction ax (d.patData hn) one hc
        rw [← sp]
        exact S47.frac_sub fc (seg_sub _ (by omega) hi)
    obtain ⟨after,sd⟩ := side bf
    exact ⟨P,u,S,tr,after,FinWide.sideBit_short ax (by change 1≤12;decide) le_rfl sd⟩
  all_goals omega

theorem clip_bounds (odd : n%2=1) (hn : 449 ≤ n) : d.nl≤5 ∧ d.nr≤5 := by
  have D := d.patData hn
  have sh := d.short_pat hn 5
  have spec := d.stage.property.1
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have anc := d.fw.2.2.2.2.2.1
  have inst := d.fw.1.1
  have sc := d.fw.2.2.2.2.1
  have hZ : d.X=d.l₀++d.mid++d.r₀ := anc.1
  have Xlen := congrArg List.length hZ
  simp only [List.length_append] at Xlen
  constructor
  · by_contra! many
    obtain ⟨p,lo,hi,sp⟩ := d.left_span hn many
    obtain ⟨P,u,S,tr,bf,_⟩ := d.left_guard hn (by decide : 1≤5) lo hi
    have lz : d.l₀ <+: d.X := ⟨_,by rw [hZ,List.append_assoc]⟩
    obtain ⟨pz,pa⟩ := shared_span lz (anc.2.1.trans inst.2.2.1) (hi.trans (min_le_right ..)) sp
    exact six_marks d.T spec odd hn D sh pz pa sc inst.1 tr (by rw [List.length_take];omega)
  · by_contra! many
    obtain ⟨p,lo,hi,sp⟩ := d.right_span hn many
    obtain ⟨P,u,S,tr,after,_⟩ := d.right_guard hn (by decide : 1≤5) lo hi sp
    have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-137+88≤n;linarith) sc
    have tr' : Turned d.T (tieCR d.T) (d.inv d.X) (d.inv S) (d.inv u) (d.inv P) :=
      ⟨longOcc_winv ax tr.1, by rw [winv_length];exact (GapMid.turned_winv d.T (by decide) (by omega) H tr.1).mp tr.2⟩
    let Y' := d.inv (d.gap++d.w)
    let w' := d.inv d.w
    have Di := patD_inv d.T ax D
    have flip : d.inv (Pat d.Y d.w 5) = Pat Y' w' 5 := by
      have h := Loc4.winv_pat (ctxR d.T).inv ax.inv_inv d.w d.gap 5
      rw [← D.eq] at h
      rw [← h];exact winv_winv ax.inv_inv _
    have sl := congrArg List.length flip
    rw [winv_length] at sl
    let p' := d.X.length-(p+(Pat d.Y d.w 5).length)
    have qe := d.stretch.1.2.2.2.1
    have ee : p'+(Pat Y' w' 5).length=d.X.length-p := by dsimp [p'];omega
    have s' : seg (d.inv d.X) p' (p'+(Pat Y' w' 5).length)=Pat Y' w' 5 := by
      rw [ee,LayLarge.seg_winv _ _ (by dsimp [p'];omega) (by omega),
        show d.X.length-(d.X.length-p)=p by omega,
        show d.X.length-p'=p+(Pat d.Y d.w 5).length by dsimp [p'];omega,sp];exact flip
    have lz : d.inv d.r₀ <+: d.inv d.X := ⟨_,by rw [hZ];exact (winv_append ..).symm⟩
    obtain ⟨g,hg⟩ := anc.2.2.1.trans inst.2.2.2.1
    have la : d.inv d.r₀ <+: d.inv d.B := ⟨d.inv g,by rw [← hg];exact (winv_append ..).symm⟩
    obtain ⟨pz,pa⟩ := shared_span lz la (by rw [ee,winv_length];omega) s'
    have sc' := GapMid.scan_winv_ctxR d.T (by omega) (by decide) (by omega) sc
    have hl := congrArg List.length tr.1.1
    simp only [List.length_append] at hl
    exact six_marks d.T spec odd hn Di (flip ▸ LayLarge.short_winv d.T ax sh) pz pa sc'
      (inverse_can spec odd hn inst.2.1) tr' (by rw [winv_length,List.length_take,winv_length]; dsimp [p']; omega)

end Window

theorem clipCap {m n : ℕ} (odd : n%2=1) (hn : 449 ≤ n) : ClipCap m n 12 := by
  intro r s A B left mid right V a₀ a₁ G L R kr mm X l₀ M r₀ s₀ s₃ pp qq S₀ S₁ pw ht hp
  let d : Window m n r := ⟨s,A,B,left,mid,right,V,a₀,a₁,G,L,R,X,l₀,M,r₀,S₀,S₁,kr,mm,s₀,s₃,pp,qq,pw,ht,hp⟩
  exact ⟨fun _ => (d.clip_bounds odd hn).1,fun _ => (d.clip_bounds odd hn).2⟩

end BurnsideOdd.Sp12U
