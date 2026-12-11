import BurnsideOdd.Tau11.CountEleven_count
import BurnsideOdd.Tau11.CountEleven_mixed

namespace BurnsideOdd.CountEleven
open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls Shifts12 LemH12X
variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))
local notation "C" => RankR.ctxR T
local notation "outW" X => RankR.canRw T (RankR.tieCR T) X

private def slot (p r v i : ℕ) := parityPick p r i + (i/2)*v

private theorem slot_strict {p r v : ℕ} (pr : p<r) (rp : r<p+v) : StrictMono (slot p r v) := by
  apply strictMono_nat_of_lt_succ
  intro i
  by_cases hd : i%2=0
  · have z : (i+1)%2≠0 := by omega
    simp only [slot,parityPick,hd,z,↓reduceIte,show (i+1)/2=i/2 by omega]; omega
  · have z : (i+1)%2=0 := by omega
    simp only [slot,parityPick,hd,z,↓reduceIte,show (i+1)/2=i/2+1 by omega,Nat.add_mul,Nat.one_mul]; omega

private theorem slot_of_mod {q p r v d : ℕ} (qp : q<p) (pv : p ≤ q+v) (qr : q<r) (rv : r≤q+v)
    (qd : q<d) (hm : d%v=p%v ∨ d%v=r%v) : ∃ i, d=slot p r v i := by
  have key (x) (qx : q<x) (xv : x≤q+v) (md : d%v=x%v) : ∃ j, d=x+j*v := by
    have le : x ≤ d := by
      by_contra! h
      have e := (Nat.modEq_iff_dvd' h.le).mp (show Nat.ModEq v d x from md)
      have := Nat.le_of_dvd (by omega) e
      omega
    obtain ⟨j,eq⟩ := (Nat.modEq_iff_dvd' le).mp (show Nat.ModEq v x d from md.symm)
    exact ⟨j,by rw [Nat.mul_comm]; omega⟩
  rcases hm with md | md
  · obtain ⟨j,rfl⟩ := key p qp pv md
    exact ⟨2*j,by simp [slot,parityPick]⟩
  · obtain ⟨j,rfl⟩ := key r qr rv md
    exact ⟨2*j+1,by simp [slot,parityPick,show (2*j+1)%2=1 by omega,show (2*j+1)/2=j by omega]⟩

private theorem mixed_cut (hn : 413 ≤ n) {W L V R u w : Wd m} {p d e : ℕ}
    (hw : W=L++GapMid.pw V 11++R) (prim : Primitive V) (nr : V ∉ (C).Root)
    (start : L.length<p) (endp : p+9*V.length+u.length < L.length+11*V.length)
    (occ : ∀ j, j<10 → OccAt C 58 W (p+j*V.length) u)
    (off : OccAt C 58 W d w) (inside : p<d ∧ d<p+V.length)
    (zone : p+3*V.length ≤ e → ZoneSide T W L.length e) : e<p+3*V.length := by
  by_contra! fourth
  obtain ⟨z,cap,idx,ex⟩ := zone_side T (by omega) (by decide) (by omega) (by omega) hw prim nr
    (M := 10) (by decide) start endp occ (e := e) (fun _ _ => zone fourth)
  have := idx 3 (by decide) fourth
  exact (ex (by omega)).2.2.1 d w off inside

private theorem mirror_ten (ax : (C).Axioms) {W u V : Wd m} {p : ℕ}
    (occ : ∀ j, j<10 → OccAt C 58 W (p+j*V.length) u) :
    ∀ j, j<10 → OccAt C 58 (winv (C).inv W)
      (W.length-(p+9*V.length+u.length)+j*(winv (C).inv V).length) (winv (C).inv u) := by
  intro j hj
  have endp := (occ 9 (by decide)).end_le
  have e : 9*V.length = (9-j)*V.length+j*V.length := by rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have o := occAt_winv T ax (occ (9-j) (by omega))
  rw [winv_length]
  convert o using 1; omega

private theorem cuts_for_pairs (hn : 413 ≤ n) {W A V B u w : Wd m} {p r e f : ℕ}
    (hw : W=A++GapMid.pw V 11++B) (prim : Primitive V) (nr : V ∉ (C).Root)
    (qp : A.length<p) (rp : r≤A.length+V.length) (pr : p<r)
    (endp : p+9*V.length+u.length<A.length+11*V.length)
    (endr : r+9*V.length+w.length<A.length+11*V.length)
    (oc : ∀ j, j<10 → OccAt C 58 W (p+j*V.length) u)
    (od : ∀ j, j<10 → OccAt C 58 W (r+j*V.length) w)
    (zl : p≤e → ZoneSide T W A.length e)
    (zr : W.length-(p+9*V.length+u.length) ≤ f →
      ZoneSide T (winv (C).inv W) (W.length-(A.length+11*V.length)) f) :
    let J := if p≤e then 3 else 1
    let H := if W.length-(p+9*V.length+u.length)≤f then 7 else 9
    ∀ i, 2*J ≤ i → i < 2*H →
      e < slot p r V.length i ∧
      slot p r V.length i + (parityPick u w i).length < W.length-f := by
  let v := V.length
  let pi := W.length-(p+9*v+u.length)
  let ri := W.length-(r+9*v+w.length)
  have ax := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have hv := prim.length_pos
  have wlen : W.length=A.length+11*v+B.length := by rw [hw,List.length_append,List.length_append,length_pw]
  have ht : (C).τ+1≤58 := by change 12≤58; decide
  have a₀ := oc 0 (by decide)
  have b₀ := od 0 (by decide)
  have a₁ := oc 1 (by decide)
  simp only [Nat.zero_mul,Nat.add_zero,Nat.one_mul] at a₀ b₀ a₁
  have pa : e<p+3*v := mixed_cut T hn hw prim nr qp endp oc b₀ ⟨pr,by omega⟩
    (fun h => zl (by omega))
  have ra : e<r+3*v := mixed_cut T hn hw prim nr (by omega) endr od a₁ ⟨by omega,by omega⟩
    (fun h => zl (by omega))
  have ep := a₀.lt_end ax ht b₀ pr
  have er := b₀.lt_end ax ht a₁ (by omega)
  have ihw := mirror_window T hw
  have iv := primitive_winv ax.inv_inv prim
  have ir := notRoot_winv T ax nr
  have ii : (winv (C).inv V).length=v := winv_length _ _
  have iA : (winv (C).inv B).length=B.length := winv_length _ _
  have iu : (winv (C).inv u).length=u.length := winv_length _ _
  have iw : (winv (C).inv w).length=w.length := winv_length _ _
  have bnd : B.length<ri ∧ ri<pi ∧ pi<ri+v := by dsimp [pi,ri,v] at *; omega
  have ip : ∀ j, j<10 → OccAt C 58 (winv (C).inv W) (pi+j*(winv (C).inv V).length)
    (winv (C).inv u) := mirror_ten T ax oc
  have iq : ∀ j, j<10 → OccAt C 58 (winv (C).inv W) (ri+j*(winv (C).inv V).length)
    (winv (C).inv w) := mirror_ten T ax od
  have p₀ := ip 0 (by decide)
  have r₁ := iq 1 (by decide)
  simp only [Nat.zero_mul,Nat.add_zero,Nat.one_mul] at p₀ r₁
  have iz (h : pi≤f) : ZoneSide T (winv (C).inv W) (winv (C).inv B).length f := by
    rw [iA,show B.length=W.length-(A.length+11*V.length) by omega]; exact zr h
  have boundR := mixed_cut T hn ihw iv ir (p := ri) (e := f) (by omega)
    (by rw [iA,ii,iw]; dsimp [ri]; omega) iq p₀ (by omega) (fun h => iz (by omega))
  have boundP := mixed_cut T hn ihw iv ir (p := pi) (e := f) (by omega)
    (by rw [iA,ii,iu]; dsimp [pi]; omega) ip r₁ (by omega) (fun h => iz (by omega))
  rw [ii] at boundR boundP
  dsimp only
  intro i lo hi
  have left (x) (eq : x=p ∨ x=r) : e<x+(i/2)*v := by
    by_cases active : p≤e
    · simp only [active,↓reduceIte] at lo
      have le := Nat.mul_le_mul_right v (show 3 ≤ i/2 by omega)
      rcases eq with rfl | rfl <;> omega
    · rcases eq with rfl | rfl <;> have := Nat.zero_le (i/2*v) <;> omega
  have right (x h) (eq : (x=p ∧ h=u.length) ∨ (x=r ∧ h=w.length)) : x+(i/2)*v+h < W.length-f := by
    change i<2*(if pi≤f then 7 else 9) at hi
    by_cases active : pi≤f
    · simp only [active,↓reduceIte] at hi
      have le := Nat.mul_le_mul_right v (show i/2 ≤ 6 by omega)
      dsimp [ri,pi] at boundR boundP
      rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
    · simp only [active,↓reduceIte] at hi
      have le := Nat.mul_le_mul_right v (show i/2 ≤ 8 by omega)
      dsimp [pi] at active
      rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  by_cases even : i%2=0
  · simpa only [slot,parityPick,even,↓reduceIte] using And.intro (left p (Or.inl rfl)) (right p u.length (Or.inl ⟨rfl,rfl⟩))
  · simpa only [slot,parityPick,even,↓reduceIte] using And.intro (left r (Or.inr rfl)) (right r w.length (Or.inr ⟨rfl,rfl⟩))

section Stage
variable (dec : Wd m → Wd m → Dec10 m) {A B A'' E B'' V L R : Wd m}
local notation "W" => cZ T (RankR.tieCR T) dec A'' E B''
local notation "q" => off T (RankR.tieCR T) dec A'' E B'' + L.length
local notation "v" => V.length

set_option maxHeartbeats 1300000 in
private theorem ordered_pair_impossible (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k)
    (odd : n%2=1) (hn : 413 ≤ n) (hi : Inst T (RankR.tieCR T) dec A B A'' E B'')
    (hV : NonRoot T V) (h78 : R78 C V)
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L ++ GapMid.pw V 11 ++ R)
    {p r : ℕ} {u w : Wd m} (qp : q<p) (rv : r≤q+v) (pr : p<r)
    (ep : p+9*v+u.length<q+11*v) (er : r+9*v+w.length<q+11*v)
    (oc : ∀ j, j<10 → OccAt C 58 W (p+j*v) u) (od : ∀ j, j<10 → OccAt C 58 W (r+j*v) w)
    (all : ∀ d z, OccAt C 58 W d z → q<d → d+z.length<q+11*v → d%v=p%v ∨ d%v=r%v) : False := by
  classical
  obtain ⟨Pre,Post,eW,cut⟩ := window_split T dec hw
  have F : Fam T W q (q+11*v) v p 10 u := ⟨qp,ep,oc⟩
  obtain ⟨X,L₀,Mm,R₀,_,_,_,_,hX,hanc,_,hcZ,_⟩ := Sh719.longWin_of T dec hT odd (by decide) hn
    (d := 127) (by decide) (by omega) hi hV h78 hw (Sh719.longIn_of_fam T (by decide) F)
  obtain ⟨E₀,e,f,ht,zl,zr,q6,qs,_,_,q4⟩ := Cnt3.zoneImgF2_holds T dec hk hT odd (by decide) hn
    (d := 127) (by decide) (by omega) A B A'' E B'' hi V hV 11 L R hw X L₀ Mm R₀ hX hanc hcZ p 10 u F
  dsimp only [Cw] at hcZ
  rw [hcZ] at oc od eW all zl zr q4
  rw [← cut] at qp rv ep er zl zr
  have nr : V ∉ (C).Root := fun h => hV.2.2.2 ((RankR.mem_root T).1 h)
  have bound := cuts_for_pairs T hn eW hV.1 nr qp rv pr ep er oc od zl zr
  let act := (outW X).length-(p+9*v+u.length)≤f
  let J := if p≤e then 3 else 1
  let H := if act then 7 else 9
  let D := if p≤e ∧ act then 4 else 6
  let c := slot p r v
  have JH : J≤H := by dsimp [J,H]; split <;> split <;> omega
  have Kh : J+(H-J)=H := by omega
  have dom (i) (lo : 2*J ≤ i) (up : i<2*(J+(H-J))) :=
    bound i lo (by rwa [Kh] at up)
  have ax := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have mono : StrictMono c := slot_strict pr (by omega)
  have occ i (le : i<20) : OccAt C 58 (outW X) (c i) (parityPick u w i) := by
    by_cases h : i%2=0
    · simpa only [c,slot,parityPick,h,↓reduceIte] using oc (i/2) (by omega)
    · simpa only [c,slot,parityPick,h,↓reduceIte] using od (i/2) (by omega)
  have bounds i (le : i<20) : q<c i ∧ c i+(parityPick u w i).length<q+11*v := by
    have leBase := Nat.mul_le_mul_right v (show i/2≤9 by omega)
    by_cases even : i%2=0 <;> simp only [c,slot,parityPick,even,↓reduceIte] <;> omega
  have hd : ∀ i, i+1<20 → Adj T (outW X) (c i) (c (i+1)) := by
    intro i le
    refine ⟨mono (by omega),⟨_,occ i (by omega)⟩,⟨_,occ _ le⟩,?_⟩
    intro d z dz lr
    have ends := dz.lt_end ax (show (C).τ+1≤58 by change 12≤58; decide) (occ _ le) lr.2
    have qd := (bounds i (by omega)).1.trans lr.1
    have mod := all d z dz qd (ends.trans (bounds _ le).2)
    obtain ⟨j,eq⟩ := slot_of_mod (cut ▸ qp) (by omega) (by omega) (cut ▸ rv) qd mod
    change d=c j at eq
    rw [eq] at lr
    have := mono.lt_iff_lt.mp lr.1
    have := mono.lt_iff_lt.mp lr.2
    omega
  have lift (S : Finset ℕ) (h : ∀ i ∈ S, 2*J ≤ i ∧ i<2*(J+(H-J)) ∧
      ∃ x, CertM.LiveT T X x ∧ E₀ x=c i) :
      ∀ x ∈ S.image (fun i => E₀.symm (c i)), CertM.LiveT T X x ∧ e<E₀ x ∧
        ∃ z, OccAt C 58 (outW X) (E₀ x) z ∧ E₀ x+z.length < (outW X).length-f := by
    intro x mem
    obtain ⟨i,im,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨lo,up,y,ly,ey⟩ := h i im
    obtain ⟨lt,rt⟩ := dom i lo up
    have hH : H≤9 := by dsimp [H]; split <;> omega
    simp only [Equiv.apply_symm_apply]
    exact ⟨by rwa [← ey,Equiv.symm_apply_apply],lt,_,occ i (by omega),rt⟩
  have inj : Function.Injective (fun i => E₀.symm (c i)) := E₀.symm.injective.comp mono.injective
  obtain ⟨a,ha,fa,_⟩ := (oc 0 (by decide)).root
  obtain ⟨b,hb,fb,_⟩ := (od 0 (by decide)).root
  apply bridge_inconsistent T hn hX ht c occ ha hb fa fb hd (J := J) (K := H-J) (D := D)
  · dsimp [J]; split <;> decide
  · rw [Kh]; dsimp [H]; split <;> decide
  · dsimp [J,H,D]; by_cases l : p≤e <;> by_cases r : act <;> simp [l,r]
  · intro S hs
    have prop := lift S hs
    by_cases both : p≤e ∧ act
    · have size := (q4 both.1 both.2).1 _ prop
      rw [Finset.card_image_of_injective _ inj] at size
      simpa [D,both] using size
    · have size := q6 _ prop
      rw [Finset.card_image_of_injective _ inj] at size
      simpa [D,both] using size
  · intro S j hs
    have prop := lift S (fun i im => ⟨(hs i im).1,(hs i im).2.1,(hs i im).2.2.2⟩)
    have res : Seam3.ResW T (outW X) E₀ q (q+11*v) v (S.image (fun i => E₀.symm (c i))) := by
      refine ⟨parityPick u w j,parityPick p r j,?_⟩
      intro x xm z oz _ _
      obtain ⟨i,im,rfl⟩ := Finset.mem_image.mp xm
      simp only [Equiv.apply_symm_apply] at oz ⊢
      obtain ⟨_,up,par,_⟩ := hs i im
      have hH : H≤9 := by dsimp [H]; split <;> omega
      refine ⟨(oz.unique (occ i (by omega))).trans (by simp only [parityPick,par]),?_⟩
      simp only [c,slot,Nat.add_mul_mod_self_right,parityPick,par]
    obtain ⟨base,_,_,two⟩ := qs _ prop res
    by_cases both : p≤e ∧ act
    · obtain ⟨_,left,right⟩ := q4 both.1 both.2
      have bound := two left right
      rw [Finset.card_image_of_injective _ inj] at bound
      rw [show D=4 by simp [D,both]]; omega
    · rw [Finset.card_image_of_injective _ inj] at base
      rw [show D=6 by simp [D,both]]; omega

theorem all_congruent11 (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k)
    (odd : n%2=1) (hn : 413 ≤ n) (hi : Inst T (RankR.tieCR T) dec A B A'' E B'')
    (hV : NonRoot T V) (h78 : R78 C V)
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L ++ GapMid.pw V 11 ++ R)
    {c d : ℕ} {u w : Wd m} (oc : OccAt C 58 W c u) (lc : q<c) (ec : c+u.length<q+11*v)
    (od : OccAt C 58 W d w) (ld : q<d) (ed : d+w.length<q+11*v) : d%v=c%v := by
  by_contra ne
  obtain ⟨p,pc,qp,pv,_,_,ep,_,op⟩ := ten_at_cut T dec hk hT odd hn hi hV h78 hw oc lc ec od ld ed ne
  obtain ⟨r,rd,qr,rv,_,_,er,_,or'⟩ := ten_at_cut T dec hk hT odd hn hi hV h78 hw od ld ed oc lc ec (Ne.symm ne)
  have hall := fun j z (o : OccAt C 58 W j z) hj ej =>
    two_residues T dec hk hT odd hn hi hV h78 hw oc lc ec od ld ed ne o hj ej
  have neq : p≠r := by rintro rfl; exact ne (rd.symm.trans pc)
  rcases Nat.lt_or_gt_of_ne neq with h | h
  · exact ordered_pair_impossible T dec hk hT odd hn hi hV h78 hw qp rv h ep er op or' (fun j z o l e => by
      rw [pc,rd]; exact hall j z o l e)
  · exact ordered_pair_impossible T dec hk hT odd hn hi hV h78 hw qr pv h er ep or' op (fun j z o l e => by
      rw [pc,rd]; exact (hall j z o l e).symm)

end Stage
end BurnsideOdd.CountEleven
