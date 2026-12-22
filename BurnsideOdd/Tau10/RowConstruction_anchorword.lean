import BurnsideOdd.Tau10.RowConstruction_atmark
import BurnsideOdd.Tau10.RowConstruction_mixedspell

namespace BurnsideOdd.TenRows.RowConstruction

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12C Sp12D Sp12U Sp12AZ

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

theorem anchor_word (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (floor : 377≤n)
    {Z A L G E Y M gap root raw : Wd m} {p far : ℕ} (D : PatD (ctxR T) Y M gap root)
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-115)) (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (facing : ExactFacing T Z G raw)
    (mkZ : G++E++M <+: Z) (mkA : G++E++M <+: A) (room : E.length+M.length≤raw.length)
    (inL : (G++E++M).length ≤ L.length) (lA : L.length≤A.length)
    (bandA : S47.Short (ctxR T) 12 (seg A G.length L.length))
    (four : seg Z p (p+(Pat Y M 3).length)=Pat Y M 3) (gp : G.length≤p)
    (fp : p+(Pat Y M 3).length≤far) (bound : far≤Z.length) (bandZ : S47.Short (ctxR T) 12 (seg Z G.length far)) :
    ∃ q v b, OccAt (ctxR T) 53 A q v ∧ q<(G++E++M).length ∧ L.length<q+v.length ∧
      b ∈ (ctxR T).Root ∧ FracPower b v ∧ 53*b.length≤q+v.length-max q G.length := by
  classical
  have K := ctxR_std T (by decide) (by omega)
  obtain ⟨P,u,S,D₀,tr,gg,side,ref⟩ := facing
  have H := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-115+74≤n; linarith) scan
  obtain ⟨HA,_⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T (T.dec k) spec odd (by decide) floor can
  have hu : P.length+u.length≤G.length := by rw [gg]; simp
  have gl : G.length=P.length+u.length+D₀.length := by rw [gg]; simp only [List.length_append]
  have segD (W : Wd m) (pre : G<+:W) : seg W (P.length+u.length) G.length=D₀ := by
    obtain ⟨R,eq⟩ := pre
    have h : W=(P++u)++D₀++R := by rw [←eq,gg]
    simpa only [List.length_append,←gl] using GapMid.seg_eq h
  have gz (W : Wd m) (m : G++E++M <+: W) : G <+: W :=
    (List.prefix_append G E).trans ((List.prefix_append _ _).trans m)
  obtain ⟨l,suf,mark⟩ := D.pow
  have markLen := congrArg List.length mark
  simp only [List.length_append,length_flatten_replicate,ctxR_τ] at markLen
  let F := E++l
  let C₀ := G++F++GapMid.pw root 10
  have cp : C₀ <+: G++E++M := by
    refine ⟨suf,?_⟩
    rw [←mark]; simp only [C₀,F,List.append_assoc,GapMid.pw,ctxR_τ]
  obtain ⟨J,ez⟩ := cp.trans mkZ
  obtain ⟨J',ea⟩ := cp.trans mkA
  have xlen : P.length+u.length < C₀.length := by
    have pos := (K.ax.root_primitive _ D.root).length_pos
    simp only [C₀,List.length_append,length_pw]; omega
  have hl : (ctxR T).LongOcc 53 (C₀++J) P u S := ez.symm ▸ tr.1
  obtain ⟨Sa,hlA⟩ := L519.longOcc_common_prefix (R':=J') hl xlen
  rw [ea] at hlA
  let Q := G.drop (P.length+u.length)++F
  have suffixEq (W R S' : Wd m) (lo : (ctxR T).LongOcc 53 W P u S') (eq : C₀++R=W) :
      S'=Q++GapMid.pw root 10++R := by
    have hd := congrArg (List.drop (P.length+u.length)) lo.1
    rw [List.drop_left' (by simp : (P++u).length=P.length+u.length)] at hd
    rw [←hd,←eq]; simp only [C₀,Q,List.append_assoc,List.drop_append_of_le_length hu]
  have z := suffixEq Z J S tr.1 ez
  have a := suffixEq A J' Sa hlA ea
  have qsize : Q.length=D₀.length+F.length := by simp only [Q,List.length_append,List.length_drop]; omega
  have mpos := (K.ax.root_primitive _ D.root).length_pos
  have lim : Q.length+10*root.length≤D₀.length+raw.length := by rw [qsize]; dsimp only [F]; simp only [List.length_append]; omega
  have gs := mixed_guard T floor HA hlA ref (by rw [qsize]; omega) D.root z a lim
  rw [←gl] at gs
  have ref' := ref.spell
  have sub : G.length-(P.length+u.length)=D₀.length := by omega
  rw [z] at ref'
  obtain ⟨I,I₁,I₂,shared⟩ := PreparedLayout.shared_one2 T floor (X:=C₀) (U:=G) (F:=F) rfl D.root
    (ez.symm ▸ H) (ea.symm ▸ HA) hl hu (sub.symm ▸ ref') (by rw [sub]; rw [qsize] at lim; exact lim)
  rw [ez,ea] at shared
  by_contra miss
  have alt := succAlt_at T floor D HA hlA gs lA mkA
    (show P.length+u.length≤(G++E).length by simp only [List.length_append]; omega)
    (by simpa only [List.length_append] using inL) hu
    (by simp only [List.length_append] at inL; omega)
    (segD A (gz _ mkA) ▸ side) bandA (by
      intro q succ hit v oc cross b hb fr
      by_contra! big
      exact miss ⟨q,v,b,oc,by simpa only [List.length_append] using hit,cross,hb,fr,big⟩)
  exact oriented_zero10 T spec odd floor D four gp fp bound scan can tr hu (segD Z (gz _ mkZ) ▸ side)
    bandZ hlA ⟨I,I₁,I₂,shared,alt⟩

end BurnsideOdd.TenRows.RowConstruction
