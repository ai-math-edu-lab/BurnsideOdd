import BurnsideOdd.Tau10.SlackRows_designated
import BurnsideOdd.Tau10.SlackRows_housed_frame

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind GapMid WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def VacantSite (r : RealizedRow w true) : Prop :=
  ∃ L q R d back, (∀ Z : Wd m, Z <+: r.a.cuts.X → Z <+: r.a.p.near++r.a.p.side₁ →
      (∃ i, r.a.firstSplit i=some (visible w (r.a.bd 1)) ∧ Z.length≤EqualityRows.rawPos r.a (start w i+w.mark.length)) → Z <+: L) ∧
    L++q++R∈S47.SCan (ctxR s.val) ((n:ℚ)-85) ∧ (ctxR s.val).MaxOcc L q R ∧
    d∈(ctxR s.val).Root ∧ (ctxR s.val).IsCompl d q back ∧ 10*d.length≤q.length ∧
    q.length+2*(10*d.length)≤n*d.length ∧ (ctxR s.val).can (L++back++R)=r.a.ops.A

open private retain_before_power from BurnsideOdd.Tau10.SlackRows_square in
theorem vacant_guard_hats (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (vac : r.a.middleHousing=0) (anch : ¬r.a.clipped false) (site : VacantSite r) :
    ∃ P u S J K B hat V V₁ V₂ G q R d back,
      Turned s.val (tieCR s.val) r.a.cuts.X P u S ∧
      r.a.ops.A=P++u++J ∧ P++u++K=G++q++R ∧
      (ctxR s.val).MaxOcc P u J ∧ (ctxR s.val).MaxOcc P u K ∧
      (ctxR s.val).MaxOcc G q R ∧ d∈(ctxR s.val).Root ∧ (ctxR s.val).IsCompl d q back ∧
      (ctxR s.val).can (G++back++R)=r.a.ops.A ∧
      (ctxR s.val).HatOcc P u S B hat V ∧
      (ctxR s.val).HatOcc P u K B hat V₁ ∧ (ctxR s.val).HatOcc P u J B hat V₂ ∧
      P.length+u.length≤r.a.cuts.pp ∧ S47.Short (ctxR s.val) 10 (S71d.seg r.a.cuts.X (P.length+u.length) r.a.cuts.pp) ∧
      ∃ Z, Z <+: r.a.cuts.X ∧ Z <+: r.a.ops.A ∧ P.length+u.length<Z.length := by
  let C := ctxR s.val
  let H := GapMid.pw (w.a₀++w.a₁) 10
  let ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨P,u,a,v,N,T,M,B,hat,V,tr,ha,comp,arm,common,single,oldHat,shape,edge,bf,sh,idx⟩ :=
    anchor_input_index r key floor vac anch
  obtain ⟨L,q,R,d,back,pre,scan,mx,hd,cb,deep,room,ret⟩ := site
  obtain ⟨G,eL⟩ := pre _ (show (P++u++N)++H <+: r.a.cuts.X from ⟨T,by simpa only [List.append_assoc] using tr.1.1.symm⟩) common idx
  obtain ⟨J,eJ⟩ := arm
  let Y := P++u++N
  let K := N++H++(G++q++R)
  have gl : L=Y++H++G := eL.symm
  have wEq : L++q++R=P++u++K := by rw [gl];simp only [K,Y,List.append_assoc]
  have wCan := scan.1
  obtain ⟨L',D₁,D₂,D₃,rem,E₁,E₂,E₃,R',inv⟩ := ax.lemma_4_25 d hd L q R back wCan mx cb deep room
  have inv' := gl ▸ inv
  have retained : Y.length<L'.length := retain_before_power ax w.pre.2.2.1.1 inv'
  have ip : L' <+: L := ⟨D₁,inv.hL.symm⟩
  have restored : L' <+: r.a.ops.A := by rw [←ret,inv.hres];exact ⟨D₃++rem++E₃++R',by simp only [List.append_assoc]⟩
  have hp : 0<H.length := by
    have := (ax.root_primitive _ w.pre.2.2.1.1).length_pos
    change 0<(GapMid.pw _ 10).length;rw [length_pw];omega
  let shared := Y++H.take 1
  have first : shared <+: Y++H := (List.prefix_append_right_inj Y).mpr (List.take_prefix ..)
  have pw : shared <+: L := gl ▸ first.trans (List.prefix_append _ _)
  have sp : shared <+: r.a.ops.A := (List.prefix_of_prefix_length_le pw ip
    (by simp only [shared,List.length_append,List.length_take];omega)).trans restored
  have sx : shared <+: r.a.cuts.X := first.trans (by exact ⟨T,by simpa only [Y,H,List.append_assoc] using tr.1.1.symm⟩)
  have lt : P.length+u.length<shared.length := by simp only [shared,Y,List.length_append,List.length_take];omega
  obtain ⟨J',eqA,mA⟩ := L510.maxOcc_prefix_transfer sx sp tr.1.1 tr.1.2.1 lt
  have jj : J'=J := List.append_cancel_left (eqA.symm.trans eJ.symm)
  subst J'
  obtain ⟨K',eqW,mW⟩ := L510.maxOcc_prefix_transfer sx (pw.trans (List.prefix_append L (q++R))) tr.1.1 tr.1.2.1 lt
  have kk : K'=K := List.append_cancel_left (as:=P++u) (by simpa only [List.append_assoc] using eqW.symm.trans (by simpa only [List.append_assoc] using wEq))
  subst K'
  obtain ⟨b,hb,fb,long⟩ := tr.1.2.2
  have al : b.length=a.length := (ax.root_length_eq hb ha fb comp.fracPower (by change 11*b.length≤u.length;change 53*b.length≤u.length at long;omega)).symm
  have len : 11*a.length≤u.length := by change 53*b.length≤u.length at long;omega
  have z := (EqualityRows.scanX r.a.cuts).2 _ ha _ (show u <:+: r.a.cuts.X from ⟨P,_,tr.1.1.symm⟩) comp.fracPower
  have budget : u.length+31*a.length≤n*a.length := by
    exact_mod_cast (show (u.length:ℚ)+31*a.length≤(n:ℚ)*a.length by nlinarith)
  have old : Y++H++(G++q++R) ∈ C.Can := by simpa only [gl,List.append_assoc] using wCan
  have invRaw := ret.trans eJ.symm
  rw [gl] at invRaw
  have mhat := oldHat
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,mh⟩ := mhat
  obtain ⟨_,_,image,_,_,V₁,V₂,word₁,word₂,h₁,h₂⟩ :=
    anchor_square (s:=s) floor w.pre.2.2.1.1 hd single old (gl ▸ mx) cb deep room invRaw shape mh edge.le
  have outA : C.can (P++v++J)=B++hat++V₂ := image.symm.trans word₂
  have canA := (EqualityRows.ordinary_factor_scan odd floor r.a.ops.fixedA).1
  exact ⟨P,u,_,J,K,B,hat,V,V₁,V₂,L,q,R,d,back,tr,eJ.symm,wEq.symm,mA,mW,mx,hd,cb,ret,oldHat,
    designated_hat floor ha comp len budget (wEq ▸ wCan) mW oldHat word₁ h₁,
    designated_hat floor ha comp len budget (eJ.symm ▸ canA) mA oldHat outA h₂,bf,sh,shared,sx,sp,lt⟩

theorem forward_site_data (r : RealizedRow w true) (odd : n%2=1) (floor : 377≤n)
    (h : PrepInput r.a.cuts r.a.ops) (fw : Forward r h) : VacantSite r := by
  obtain ⟨L,q,R,d,v,pre,rest⟩ := forward_inverse r h odd floor fw
  exact ⟨L,q,R,d,v,fun _ _ common _ => common.trans pre,rest⟩

end BurnsideOdd.TenRows.SlackRows
