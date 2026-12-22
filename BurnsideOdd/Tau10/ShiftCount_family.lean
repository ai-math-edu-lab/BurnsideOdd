import BurnsideOdd.Tau10.ShiftCount_triple
import BurnsideOdd.Tau10.ShiftCount_zimg

namespace BurnsideOdd.ShiftCount

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls Shifts12 LemF12

section Zone

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

local notation "C" => RankR.ctxR T

theorem first_reserve10 (hk : 1 ≤ k) (hn : 377 ≤ n) {W Pre V Post u a : Wd m} {N p M e : ℕ}
    (hW : W = Pre ++ GapMid.pw V N ++ Post) (hV : Primitive V) (hVR : V ∉ (C).Root)
    (scan : W ∈ S47.SCan C ((n : ℚ)/2+31))
    (hp : Pre.length < p) (hend : p+(M-1)*V.length+u.length < Pre.length+N*V.length)
    (hm : 3 ≤ M) (oc : ∀ j, j < M → OccAt C 53 W (p+j*V.length) u)
    (ha : a ∈ (C).Root) (hf : FracPower a u) (hall : AllSh T W Pre.length N V.length p M)
    (zone : ZoneSide T W Pre.length e) (ge : p+2*V.length ≤ e) :
    74*a.length < u.length ∧
      ∀ γ, (sysW T W).Cfg γ → 73*a.length < (sysW T W).slen (p+V.length) γ := by
  have hC := (RankR.hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨G,D,Rest,kind,seq,σ,eqW,hD,hG,H,hc,hf0,last⟩ := zone
  have sorted := TState.ofWord_sorted hC H
  have sub := hc.common.consecutive
  have ss := sorted.sublist sub.sublist
  have hlen := hc.common.two
  obtain ⟨w,ow⟩ := OccAt.of_label hC H (sub.subset (pt_mem (l := seq) (i := 0) (by omega)))
  have o0 : OccAt C 53 W p u := by simpa using oc 0 (by omega)
  have o1 : OccAt C 53 W (p+V.length) u := by simpa using oc 1 (by omega)
  have o2 := oc 2 (by omega)
  have first := first_le_shift T hC eqW hD (by omega) hf0 o0 ow
  have hv := hV.length_pos
  obtain ⟨i,hi,ei⟩ := exists_pt_of_between sub sorted (by omega) (o0.mem_labels hC H) first (by omega)
  obtain ⟨j,hj,ej⟩ := exists_pt_of_between sub sorted (by omega) (o2.mem_labels hC H) (by omega) (by omega)
  have ij : i < j := lt_of_pt_lt ss hi (by omega)
  have a0 : Adj T W p (p+V.length) := by
    simpa using adj_of_allSh T hC (by decide) hv oc hp hend hall (i := 0) (by omega)
  have a1 : Adj T W (p+V.length) (p+2*V.length) := by
    simpa using adj_of_allSh T hC (by decide) hv oc hp hend hall (i := 1) (by omega)
  have b0 := LemH12X.succ_adj T hC H (succ_cand hC H hc (j := i) (by omega))
  rw [ei] at b0
  have ei1 := Adj.right_unique T b0 a0
  have ij1 : i+1 < j := lt_of_pt_lt ss (by omega) (by omega)
  have b1 := LemH12X.succ_adj T hC H (succ_cand hC H hc (j := i+1) (by omega))
  rw [ei1] at b1
  have ei2 := Adj.right_unique T b1 a1
  have vm : 2*V.length ≤ (M-1)*V.length := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨on,big,weak⟩ := triple_measure10 T hk hn hW hV hVR scan H hc hp (by omega) o0 o1 o2 ha hf
    ((get_pt hi).trans (congrArg some ei)) ((get_pt (by omega)).trans (congrArg some ei1))
    ((get_pt (by omega)).trans (congrArg some ei2))
  have s0 := succ_cand hC H hc (j := i) (by omega)
  have s1 := succ_cand hC H hc (j := i+1) (by omega)
  rw [ei,ei1] at s0
  rw [ei1,ei2] at s1
  let Y := sysW T W
  have cfg : Y.Cfg σ := ⟨hc.common.nodup,fun t ht => sub.subset (hc.common.sub t ht)⟩
  exact ⟨big, triple_reserve10 T hn H scan s0 s1 o0 o1 o2 ha hf cfg on weak⟩

theorem propagate_reserve10 {W Pre V Post u : Wd m} {N p M K : ℕ}
    (ax : (C).Axioms) (H : (C).WordHyp 53 W) (prim : Primitive V)
    (hw : W=Pre++GapMid.pw V N++Post) (hp : Pre.length<p)
    (endp : p+(M-1)*V.length+u.length<Pre.length+N*V.length)
    (oc : ∀ j, j<M → OccAt C 53 W (p+j*V.length) u)
    (all : AllSh T W Pre.length N V.length p M)
    (zero : ∀ γ, (sysW T W).Cfg γ → K < (sysW T W).slen (p+V.length) γ) :
    ∀ j, 1 ≤ j → j+1 < M → ∀ γ, (sysW T W).Cfg γ → K < (sysW T W).slen (p+j*V.length) γ := by
  classical
  let Y := sysW T W
  let f (j : ℕ) := p+j*V.length
  have add (i : ℕ) : f i+V.length=f (i+1) := by dsimp [f]; ring
  have hv := prim.length_pos
  have ord : StrictMono f := fun _ _ lt => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt hv) p
  have lbl (i) (h : i<M) : f i ∈ Y.labels := (oc i h).mem_labels ax H
  have su (i) (h : i+1<M) : succOf (f i) Y.labels=some (f (i+1)) := by
    have ad := adj_of_allSh T ax (by decide) hv oc hp endp all (i := i) h
    obtain ⟨y,sy,le⟩ := LemFR.succ_le_of_lt (TState.ofWord_sorted ax H) (lbl i (by omega)) (lbl _ h) (ord (by omega : i < i+1))
    have as := LemH12X.succ_adj T ax H sy
    rwa [Adj.right_unique T as ad] at sy
  intro j lo
  induction j,lo using Nat.le_induction with
  | base => simpa using fun (_ : 1+1<M) => zero
  | succ j lo ih =>
    intro fits γ cfg
    let l := f (j-1)
    let g := f j
    let r := f (j+1)
    have lg : l<g := ord (by omega)
    have gr : g<r := ord (by omega)
    let tri := [l,g,r]
    let δ := tri.filter (fun x => x+V.length ∈ γ)
    have dcfg : Y.Cfg δ := by
      refine ⟨List.Nodup.filter _ (show tri.Nodup by simp [tri]; omega),?_⟩
      intro x hx
      have ht := (List.mem_filter.mp hx).1
      simp [tri] at ht
      rcases ht with rfl | rfl | rfl
      · exact lbl _ (by omega)
      · exact lbl _ (by omega)
      · exact lbl _ (by omega)
    have bits (x) (hm : x ∈ tri) : x ∈ δ ↔ x+V.length ∈ γ := by simp [δ,hm]
    have l' : l+V.length=g := by rw [add]; congr 1; omega
    have g' : g+V.length=r := add j
    have r' : r+V.length=f (j+1+1) := add _
    have suL : succOf l Y.labels=some g := by simpa [l,g,show j-1+1=j by omega] using su (j-1) (by omega)
    have oL := oc (j-1) (by omega)
    have oG := oc j (by omega)
    have oR := oc (j+1) (by omega)
    have oS := oc (j+1+1) fits
    have hYax : Y.Ax := H.sysAx ax
    obtain ⟨z,B,hz⟩ := hYax.exists_side (lbl j (by omega)) dcfg.1
    obtain ⟨z',B',hz'⟩ := hYax.exists_side (lbl (j+1) (by omega)) cfg.1
    have hlim := Nat.mul_le_mul_right V.length (show j+1+1 ≤ M-1 by omega)
    have eq := sideShift2_holds ax H (show (C).S ≤ (C).τ from le_rfl)
      (Pre := Pre) (X := V) (N := N) ⟨Post,hw⟩ δ γ dcfg.1 cfg.1 dcfg.2 cfg.2 l g r u u u
      suL (su j (by omega)) (by rw [l',g']; exact su j (by omega)) (by rw [g',r']; exact su _ fits)
      oL oG oR (l' ▸ oG) (g' ▸ oR) (r' ▸ oS)
      (by dsimp [l,f]; omega) (by rw [r']; dsimp [f]; omega)
      (bits l (by simp [tri])) (bits g (by simp [tri])) (bits r (by simp [tri]))
      z z' B B' hz (g' ▸ hz')
    have rb := ih (by omega) δ dcfg
    rw [SideSys.slen_eq hYax (lbl j (by omega)) dcfg hz] at rb
    rw [SideSys.slen_eq hYax (lbl (j+1) (by omega)) cfg hz']
    omega

theorem mirror_reserve10 (hn : 377≤n) {W u : Wd m} {p K : ℕ} (ax : (C).Axioms)
    (H : (C).WordHyp 53 W) (o : OccAt C 53 W p u)
    (rev : ∀ γ, (sysW T (winv (C).inv W)).Cfg γ → K <
      (sysW T (winv (C).inv W)).slen (W.length-(p+u.length)) γ) :
    ∀ γ, (sysW T W).Cfg γ → K < (sysW T W).slen p γ := by
  intro γ cfg
  have HW := L510.wordHyp_winv ax (RankR.ctxR_can_winv T) H
  have xy : (sysW T W).Ax := H.sysAx ax
  have wy : (sysW T (winv (C).inv W)).Ax := HW.sysAx ax
  have lbl := o.mem_labels ax H
  have lab' := CertM.mirLab_mem ax H HW lbl
  have cfg' : (sysW T (winv (C).inv W)).Cfg (γ.map (RankR.mirLab C 53 W)) := by
    refine ⟨cfg.1.map_on (fun a ha c hc eq => ?_),?_⟩
    · rw [← CertM.mirLab_inv ax H (cfg.2 a ha),← CertM.mirLab_inv ax H (cfg.2 c hc),eq]
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
      exact CertM.mirLab_mem ax H HW (cfg.2 i hi)
  obtain ⟨z,B,hz⟩ := xy.exists_side lbl cfg.1
  have hs := (CertM.side_mirror T (by decide) (by omega) H cfg.2 lbl (winv (C).inv z) B).mpr ⟨z,hz,rfl⟩
  obtain ⟨P,S,oc,hp⟩ := o
  have eq : RankR.mirLab C 53 W p=W.length-(p+u.length) := by
    rw [← hp,RankR.mirLab_eq oc,oc.1]; simp; omega
  have v := rev _ cfg'
  rw [←eq,SideSys.slen_eq wy lab' cfg' hs,winv_length] at v
  rwa [SideSys.slen_eq xy lbl cfg hz]

end Zone

section Stage

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

variable {A B A'' E B'' V L R : Wd m}

local notation "C" => RankR.ctxR T

local notation "W" => cZ T (RankR.tieCR T) dec A'' E B''

local notation "q" => off T (RankR.tieCR T) dec A'' E B'' + L.length

local notation "v" => V.length

set_option maxHeartbeats 3200000 in
theorem family_reserve10 (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (odd : n % 2 = 1)
    (hn : 377 ≤ n) (hi : Inst T (RankR.tieCR T) dec A B A'' E B'')
    (hV : NonRoot T V) (h78 : R78 C V)
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L ++ GapMid.pw V 10 ++ R)
    {p M : ℕ} {u a : Wd m} (hM : 1≤M) (hp : q<p) (hpv : p≤q+v)
    (hend : p+(M-1)*v+u.length<q+10*v) (hex : q+10*v≤p+M*v+u.length)
    (hocc : ∀ j, j<M → OccAt C 53 W (p+j*v) u)
    (ha : a ∈ (C).Root) (hf : FracPower a u)
    (hall : ∀ d w, OccAt C 53 W d w → q < d → d+w.length < q+10*v → d%v=p%v) :
    74*a.length < u.length ∧
      ∀ j, 1≤j → j+1<M → ∀ γ, (sysW T W).Cfg γ → 73*a.length < (sysW T W).slen (p+j*v) γ := by
  classical
  have hC := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have hv := hV.1.length_pos
  have hVR : V ∉ (C).Root := fun h => hV.2.2.2 ((RankR.mem_root T).1 h)
  obtain ⟨Pre,Post,hW,hq⟩ := window_split T dec hw
  have F : Fam T W q (q+10*v) v p M u := ⟨hp,hend,hocc⟩
  rw [← hq] at hp hpv hend hex
  have hn' : 36*10+17 ≤ n := hn
  obtain ⟨X,L₀,Mm,R₀,_,_,_,_,hX,hanc,_,hcZ,_⟩ :=
    Sh719.longWin_of T dec hT odd (by decide) hn' (d := 116) (by decide) (by omega)
      hi hV h78 hw (Sh719.longIn_of_fam T hM F)
  obtain ⟨Ef,eA,eB,hE,hZA,hZB,_,hres,_,_,_,lf,rf⟩ := ShiftZone.zoneImgF3_holds T dec hk hT odd (by decide) hn'
    (d := 116) (by decide) (by omega) A B A'' E B'' hi V hV 10 L R hw X L₀ Mm R₀ hX hanc hcZ p M u F
  rw [← hq] at hZA hZB hall
  have o0 : OccAt C 53 W p u := by simpa using hocc 0 hM
  have hu := Cnt11.win_short T (by omega) (by decide) (by omega) hV h78 hW o0 hp
    (by have := Nat.zero_le ((M-1)*v); omega)
  have nine := strict_count hv hM hpv hu hex
  obtain ⟨all,word⟩ := allSh_of_mod T hC hW hv hp hpv hex o0 hall
  have can : W ∈ (RankR.rankData T (RankR.tieCR T) dec).Can := ⟨_,rfl⟩
  have scan := N37.S.P719.Can_sub_lam_H T (RankR.tieCR T) dec
    (N37.hyp_tieCRB T (by omega) (by omega) odd hT) can
  have sc : W ∈ S47.SCan C ((n:ℚ)/2+31) := by convert scan using 2; ring
  have len : (W).length = Pre.length+10*v+Post.length := by rw [hW]; simp only [List.length_append, length_pw]
  let p' := (W).length-(p+(M-1)*v+u.length)
  have hP : (winv (C).inv Post).length = Post.length := winv_length _ _
  have hY : (winv (C).inv V).length = v := winv_length _ _
  have hU : (winv (C).inv u).length = u.length := winv_length _ _
  have hA : (winv (C).inv a).length = a.length := winv_length _ _
  have H := wordHyp_Z T (by decide) (show ((n:ℚ)/2+31)+((7*10+4:ℕ):ℚ) ≤ n by
    have nn : (377:ℚ) ≤ n := by exact_mod_cast hn
    push_cast; linarith) sc
  have splitM (j : ℕ) (hj : j<M) : (M-1)*v = (M-1-j)*v + j*v := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have occInv : ∀ j, j<M → OccAt C 53 (winv (C).inv W) (p'+j*(winv (C).inv V).length) (winv (C).inv u) := by
    intro j hj
    have z := occAt_winv T hC (hocc (M-1-j) (by omega))
    rw [hY]
    have := splitM j hj
    have eq : p'+j*v = (W).length-(p+(M-1-j)*v)-u.length := by dsimp [p']; omega
    rwa [eq]
  have allInv : AllSh T (winv (C).inv W) (winv (C).inv Post).length 10 (winv (C).inv V).length p' M := by
    intro d w od hd ed
    rw [hP] at hd
    rw [hP,hY] at ed
    have om := mirror_occ T hC od
    have fits := od.end_le
    rw [winv_length] at fits
    have wl : (winv (C).inv w).length = w.length := winv_length _ _
    obtain ⟨j,hj,ej⟩ := all _ _ om (by omega) (by rw [wl]; omega)
    have eql := congrArg List.length (word _ _ om (by omega) (by rw [wl]; omega))
    rw [wl] at eql
    have := splitM j hj
    refine ⟨M-1-j,by omega,?_⟩
    rw [hY]
    dsimp [p']; omega

  by_cases hl : p+2*v ≤ eA
  · obtain ⟨big,res⟩ := first_reserve10 T hk hn hW hV.1 hVR sc hp hend (by omega) hocc ha hf all
      (hZA (by omega)) hl
    exact ⟨big,fun t t1 tM γ cfg => propagate_reserve10 T hC H hV.1 hW hp hend hocc all res t t1 tM γ cfg⟩
  push Not at hl

  have sc' := GapMid.scan_winv_ctxR T (by omega) (by decide) (by omega) scan
  have hsc' : winv (C).inv W ∈ S47.SCan C ((n:ℚ)/2+31) := by convert sc' using 2; ring
  by_cases hr : p'+2*v ≤ eB
  · have z := hZB (show p' ≤ eB by omega)
    rw [show (W).length-(Pre.length+10*v)=(winv (C).inv Post).length by omega] at z
    have rr := first_reserve10 T hk hn (mirror_window T hW) (primitive_winv hC.inv_inv hV.1)
      (notRoot_winv T hC hVR) hsc' (p := p') (by dsimp [p']; omega)
      (by rw [hU,hY,hP]; dsimp [p']; omega) (by omega) occInv (hC.root_inv a ha)
      (fracPower_winv _ hf) allInv z (by rwa [hY])
    rw [hU,hA] at rr
    refine ⟨rr.1,fun t t1 tM γ cfg => ?_⟩
    have HW := L510.wordHyp_winv hC (RankR.ctxR_can_winv T) H
    have pz := propagate_reserve10 T hC HW (primitive_winv hC.inv_inv hV.1) (mirror_window T hW)
      (p := p') (by dsimp [p']; omega) (by rw [hU,hY,hP]; dsimp [p']; omega) occInv allInv rr.2
      (M-1-t) (by omega) (by omega)
    have ord := splitM t (by omega)
    have bound := Nat.mul_le_mul_right v (show t≤M-1 by omega)
    have eql : p'+(M-1-t)*(winv (C).inv V).length=(W).length-(p+t*v+u.length) := by
      rw [hY]; dsimp [p']; omega
    rw [eql] at pz
    exact mirror_reserve10 T hn hC H (hocc t (by omega)) pz γ cfg
  push Not at hr

  exfalso
  dsimp only [Cw] at hcZ
  rw [hcZ] at hocc all
  have liveAt : ∀ i, 1 ≤ i → i+1 < M → CertM.LiveT T X (Ef.symm (p+i*v)) := by
    intro i i1 iM
    obtain ⟨x,lx,ex⟩ := LemH12X.interior_live T (by decide) hn' hX hE hv hocc hp
      hend all (j := i) i1 iM
    rw [← ex, Equiv.symm_apply_apply]; exact lx
  let lo := if p ≤ eA then 2 else 1
  let hi := if p' ≤ eB then M-2 else M-1
  let f (i : ℕ) := p+i*v
  have fo : StrictMono f := fun _ _ h => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h hv) _
  have p'e : p'+(p+(M-1)*v+u.length)=(W).length := by dsimp [p']; omega
  let s := (Finset.Ico lo hi).image (fun i => Ef.symm (f i))
  have inj : Function.Injective (fun i => Ef.symm (f i)) := Ef.symm.injective.comp fo.injective
  have card : s.card = hi - lo := by rw [Finset.card_image_of_injective _ inj, Nat.card_Ico]
  have wlen : (RankR.canRw T (RankR.tieCR T) X).length = (W).length := by rw [hcZ]
  have props : ∀ x ∈ s, CertM.LiveT T X x ∧ eA < Ef x ∧
      ∃ w, OccAt C (5*10+3) (RankR.canRw T (RankR.tieCR T) X) (Ef x) w ∧
        Ef x + w.length < (RankR.canRw T (RankR.tieCR T) X).length - eB := by
    intro x hx
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨il,ih⟩ := Finset.mem_Ico.mp hi'
    have lo1 : 1 ≤ lo := by dsimp [lo]; split <;> omega
    have hiM : hi ≤ M-1 := by dsimp [hi]; split <;> omega
    simp only [Equiv.apply_symm_apply]
    refine ⟨liveAt i (by omega) (by omega),?_,u,hocc i (by omega),?_⟩
    · by_cases a1 : p ≤ eA
      · have : 2 ≤ i := by simp only [lo,a1,↓reduceIte] at il; exact il
        have := Nat.mul_le_mul_right v this
        dsimp [f]; omega
      · have := Nat.zero_le (i*v); dsimp [f]; omega
    · rw [wlen]
      have sp := Nat.mul_le_mul_right v (show i ≤ M-1 by omega)
      by_cases b1 : p' ≤ eB
      · have : i ≤ M-3 := by simp only [hi,b1,↓reduceIte] at ih; omega
        have := Nat.mul_le_mul_right v (show i+2 ≤ M-1 by omega)
        rw [Nat.add_mul] at this
        dsimp only [f]; omega
      · dsimp only [f]; omega
  have rw' : Seam3.ResW T (RankR.canRw T (RankR.tieCR T) X) Ef q (q+10*v) v s := by
    refine ⟨u,p,fun x hx z oz _ _ => ?_⟩
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨il,ih⟩ := Finset.mem_Ico.mp hi'
    have hiM : hi ≤ M-1 := by dsimp [hi]; split <;> omega
    simp only [Equiv.apply_symm_apply] at oz ⊢
    exact ⟨oz.unique (hocc i (by omega)),by dsimp [f]; simp [Nat.add_mul_mod_self_right]⟩
  obtain ⟨c5,c4L,c4R,c3⟩ := hres s props rw'
  have M8 : 8 ≤ M := by omega
  by_cases a1 : p ≤ eA
  · by_cases b1 : p' ≤ eB
    · have := c3 (lf a1) (rf (by dsimp [p'] at b1; exact b1))
      simp only [lo,hi,a1,b1,↓reduceIte] at card
      omega
    · have := c4L (lf a1)
      simp only [lo,hi,a1,b1,↓reduceIte] at card
      omega
  · by_cases b1 : p' ≤ eB
    · have := c4R (rf (by dsimp [p'] at b1; exact b1))
      simp only [lo,hi,a1,b1,↓reduceIte] at card
      omega
    · simp only [lo,hi,a1,b1,↓reduceIte] at card
      omega

end Stage

end BurnsideOdd.ShiftCount
