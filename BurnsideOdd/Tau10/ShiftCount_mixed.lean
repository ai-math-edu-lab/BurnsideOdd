import BurnsideOdd.Tau10.ShiftCount_family
import BurnsideOdd.Tau10.ShiftCount_shift
import BurnsideOdd.Tau10.ShiftCount_sources

namespace BurnsideOdd.ShiftCount

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls Shifts12 LemH12X LemF12

section Window

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

local notation "C" => RankR.ctxR T

local notation "outW" X => RankR.canRw T (RankR.tieCR T) X

theorem nine_or_ten {W Pre V Post u w : Wd m} {c d : ℕ}
    (ax : (C).Axioms) (hW : W = Pre ++ GapMid.pw V 10 ++ Post) (hv : 0 < V.length)
    (h2v : ∀ b z, OccAt C 53 W b z → Pre.length < b → b+z.length < Pre.length+10*V.length →
      z.length < 2*V.length)
    (oc : OccAt C 53 W c u) (hc : Pre.length < c) (ec : c+u.length < Pre.length+10*V.length)
    (od : OccAt C 53 W d w) (hd : Pre.length < d) (ed : d+w.length < Pre.length+10*V.length)
    (ne : d % V.length ≠ c % V.length) :
    ∃ p M, Pre.length < p ∧ p ≤ Pre.length+V.length ∧ p % V.length = c % V.length ∧ 9 ≤ M ∧
      M ≤ 10 ∧ p+(M-1)*V.length+u.length < Pre.length+10*V.length ∧
      Pre.length+10*V.length ≤ p+M*V.length+u.length ∧
      (∀ j, j < M → OccAt C 53 W (p+j*V.length) u) ∧ u.length < V.length := by
  obtain ⟨p,M,hp,hpv,_,hmod,hM,hend,hex,hocc⟩ := family_exact T hW hv oc hc ec
  have o0 : OccAt C 53 W p u := by simpa using hocc 0 hM
  have hu := h2v p u o0 hp (by have := Nat.zero_le ((M-1)*V.length); omega)
  have eight := strict_count hv hM hpv hu hex
  have hm3 : 3*V.length ≤ (M-1)*V.length := Nat.mul_le_mul_right _ (by omega)
  have o1 : OccAt C 53 W (p+V.length) u := by simpa using hocc 1 (by omega)
  have short : u.length < V.length := by
    by_contra! h
    exact ne ((span_all T ax (by decide) hW hv hp (by omega) o0 o1 h h2v d w od hd ed).trans hmod)
  have lower := strict_count_short hv hM hpv short hex
  have upper := strict_count_le hv hM hp hend
  exact ⟨p,M,hp,hpv,hmod,by omega,by omega,hend,hex,hocc,short⟩

theorem mixed_cut10 (hn : 377 ≤ n) {W L V R u w : Wd m} {p M d e : ℕ}
    (hw : W=L++GapMid.pw V 10++R) (prim : Primitive V) (nr : V ∉ (C).Root)
    (hM : 4 ≤ M) (start : L.length<p)
    (endp : p+(M-1)*V.length+u.length < L.length+10*V.length)
    (occ : ∀ j, j<M → OccAt C 53 W (p+j*V.length) u)
    (off : OccAt C 53 W d w) (inside : p<d ∧ d<p+V.length)
    (zone : p+3*V.length ≤ e → ZoneSide T W L.length e) : e<p+3*V.length := by
  by_contra! fourth
  obtain ⟨z,cap,idx,ex⟩ := zone_side T (by omega) (by decide) (by omega) (by omega) hw prim nr
    (M := M) (by omega) start endp occ (e := e) (fun _ _ => zone fourth)
  have := idx 3 (by omega) fourth
  exact (ex (by omega)).2.2.1 d w off inside

theorem live_of_reserve (hn : 377 ≤ n) {X w b : Wd m} {E : ℕ ≃ ℕ}
    (scan : X ∈ S47.SCan C ((n:ℚ)-116)) (hE : PosCorr T X E) {c : ℕ}
    (o : OccAt C 53 (outW X) c w) (hb : b ∈ (C).Root) (hf : FracPower b w)
    (reserve : ∀ γ, (sysW T (outW X)).Cfg γ → 53*b.length < (sysW T (outW X)).slen c γ) :
    ∃ x, CertM.LiveT T X x ∧ E x = c := by
  have ax := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have HR : CertM.RunWordHyp C 53 (RankR.thr n 10) RankR.mSeq (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by decide) (by omega) (RankR.tieCR T) scan
  have H := HR.self
  have HW := HR.canR
  have wy : (sysW T (outW X)).Ax := HW.sysAx ax
  have nd := canCfgW_nodup ax H (RankR.thr n 10) RankR.mSeq (RankR.tieCR T X)
  have wins := fun j (h : j ∈ turnedX T X) =>
    CertM.live_turned_tower T (by decide) (by omega) (RankR.tieCR T) scan h (turnedX T X).length
  have corr : Corresponds T X E := by simpa only [List.take_length] using hE.1
  have rcfg := reverse_cfg T corr nd wins
  have lbl := o.mem_labels ax HW
  have root := root_read10 T ax HW o hb hf
  exact live_of_persistent T (by decide) hn scan hE (y := c) ⟨lbl,by
    intro γ ng sub z B side
    have cfg : (sysW T (outW X)).Cfg γ := ⟨ng,fun j hj => rcfg.2 j (sub j hj)⟩
    have sz := reserve γ cfg
    rw [SideSys.slen_eq wy lbl cfg side] at sz
    have be : B=b.length := (SideSys.root_eq wy lbl cfg side).symm.trans root
    rw [be]; omega⟩

end Window

section Stage

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

variable {A B A'' E B'' V L R : Wd m}

local notation "C" => RankR.ctxR T

local notation "W" => cZ T (RankR.tieCR T) dec A'' E B''

local notation "q" => off T (RankR.tieCR T) dec A'' E B'' + L.length

local notation "outW" X => RankR.canRw T (RankR.tieCR T) X

local notation "v" => V.length

set_option maxHeartbeats 12800000 in
theorem all_congruent10 (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k)
    (odd : n%2=1) (hn : 377 ≤ n) (hi : Inst T (RankR.tieCR T) dec A B A'' E B'')
    (hV : NonRoot T V) (h78 : R78 C V)
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L ++ GapMid.pw V 10 ++ R)
    {c d : ℕ} {u w : Wd m} (oc : OccAt C 53 W c u) (lc : q<c) (ec : c+u.length<q+10*v)
    (od : OccAt C 53 W d w) (ld : q<d) (ed : d+w.length<q+10*v) : d%v=c%v := by
  classical
  by_contra ne
  have hC := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have hv := hV.1.length_pos
  have hVR : V ∉ (C).Root := fun h => hV.2.2.2 ((RankR.mem_root T).1 h)
  have hn' : 36*10+17 ≤ n := hn
  obtain ⟨Pre,Post,hW,hq⟩ := window_split T dec hw
  rw [← hq] at lc ec ld ed
  have h2v : ∀ b z, OccAt C 53 W b z → Pre.length < b → b+z.length < Pre.length+10*v →
      z.length < 2*v := fun b z ob h1 h2 =>
    Cnt11.win_short T (by omega) (by decide) (by omega) hV h78 hW ob h1 h2

  obtain ⟨p,M,hp,hpv,pc,M9,MMid,hend,hex,hocc,su⟩ := nine_or_ten T hC hW hv h2v oc lc ec od ld ed ne
  obtain ⟨r,Mr,hr,hrv,rd,Mr9,Mr10,hrend,hrex,hrocc,sw⟩ :=
    nine_or_ten T hC hW hv h2v od ld ed oc lc ec (Ne.symm ne)
  have pr : p ≠ r := by rintro rfl; exact ne (rd.symm.trans pc)
  have prmod : p % v ≠ r % v := by rw [pc,rd]; exact Ne.symm ne
  obtain ⟨a,ha,fa,_⟩ := (hocc 0 (by omega)).root
  obtain ⟨b,hb,fb,_⟩ := (hrocc 0 (by omega)).root
  have F : Fam T W q (q+10*v) v p M u := ⟨hq ▸ hp,hq ▸ hend,hocc⟩
  obtain ⟨X,L₀,Mm,R₀,hI',hV',h78',hw',hX,hanc,hWX,hcZ,hl'⟩ :=
    Sh719.longWin_of T dec hT odd (by decide) hn' (d := 11*10+6) (by decide) (by omega)
      hi hV h78 hw (Sh719.longIn_of_fam T (by omega) F)

  have can : W ∈ (RankR.rankData T (RankR.tieCR T) dec).Can := ⟨_,rfl⟩
  have scan := N37.S.P719.Can_sub_lam_H T (RankR.tieCR T) dec
    (N37.hyp_tieCRB T (by omega) (by omega) odd hT) can
  have sc : W ∈ S47.SCan C ((n:ℚ)/2+31) := by convert scan using 2; ring
  have H := wordHyp_Z T (by decide) (show ((n:ℚ)/2+31)+((7*10+4:ℕ):ℚ) ≤ n by
    have nn : (377:ℚ) ≤ n := by exact_mod_cast hn
    push_cast; linarith) sc
  have sc' := GapMid.scan_winv_ctxR T (by omega) (by decide) (by omega) scan
  have hsc' : winv (C).inv W ∈ S47.SCan C ((n:ℚ)/2+31) := by convert sc' using 2; ring
  have len : (W).length = Pre.length+10*v+Post.length := by
    rw [hW]; simp only [List.length_append, length_pw]
  have hP : (winv (C).inv Post).length = Post.length := winv_length _ _
  have hY : (winv (C).inv V).length = v := winv_length _ _
  have mw := mirror_window T hW
  have mprim := primitive_winv hC.inv_inv hV.1
  have mnr := notRoot_winv T hC hVR

  have mir (s M₀ : ℕ) (z : Wd m) (hs : Pre.length < s)
      (hend₀ : s+(M₀-1)*v+z.length < Pre.length+10*v)
      (oz : ∀ j, j<M₀ → OccAt C 53 W (s+j*v) z) :
      ∀ j, j<M₀ → OccAt C 53 (winv (C).inv W)
        ((W).length-(s+(M₀-1)*v+z.length)+j*(winv (C).inv V).length) (winv (C).inv z) := by
    intro j hj
    have o := occAt_winv T hC (oz (M₀-1-j) (by omega))
    have sp : (M₀-1)*v = (M₀-1-j)*v + j*v := by rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
    rw [hY]
    convert o using 1
    omega
  obtain ⟨p',hp'⟩ : ∃ x, x = (W).length-(p+(M-1)*v+u.length) := ⟨_,rfl⟩
  obtain ⟨r',hr'⟩ : ∃ x, x = (W).length-(r+(Mr-1)*v+w.length) := ⟨_,rfl⟩
  have p'e : p'+(p+(M-1)*v+u.length) = (W).length := by omega
  have r'e : r'+(r+(Mr-1)*v+w.length) = (W).length := by omega
  have Mv : M*v = (M-1)*v+v := by
    conv_lhs => rw [show M = (M-1)+1 by omega]
    rw [Nat.add_mul, Nat.one_mul]
  have Mrv : Mr*v = (Mr-1)*v+v := by
    conv_lhs => rw [show Mr = (Mr-1)+1 by omega]
    rw [Nat.add_mul, Nat.one_mul]
  have occP' := mir p M u hp hend hocc
  have occR' := mir r Mr w hr hrend hrocc
  rw [hY, ← hp'] at occP'
  rw [hY, ← hr'] at occR'

  have Z := Cnt15.zoneCountNTX4P T dec hk hT odd (by decide) hn' (d := 11*10+6) le_rfl
    (by omega) (Cnt3.zoneImgF2_holds T dec hk hT odd (by decide) hn' le_rfl (by omega))
    (New6.newShift6_of T (by decide) hn' (New6.earlyRes T (by decide) hn'))
    (Cnt15.allShiftNT4P_holds T) (Cnt15.nonshiftNT4_holds T dec hk hT odd (by decide) hn' le_rfl (by omega))
  obtain ⟨eA',eB',hZA',hZB',hcnt,hcnt2⟩ :=
    Z A B A'' E B'' hI' V hV' 10 L R hw' X L₀ Mm R₀ hX hanc hWX h78' hcZ hl' p M u (by omega) F
  rw [← hq] at hZA' hZB'
  have three : p+2*v ≤ eA' ∨ p'+2*v ≤ eB' := by
    by_contra! h
    obtain ⟨cutL,cutR⟩ := h
    have s2 : (M-1)*v = (M-3)*v + 2*v := by rw [← Nat.add_mul]; congr 1; omega
    have rev2 : (W).length-(p+(M-3)*v+u.length) = p'+2*v := by omega
    by_cases l : p ≤ eA'
    · by_cases rr : p' ≤ eB'
      · have bnd := hcnt2 l (by omega) 2 (M-3) (by omega) (by omega) cutL (by rwa [rev2])
        omega
      · have bnd := hcnt 2 (M-1) (by omega) (by omega) cutL (by omega)
        omega
    · have bnd := hcnt 0 (M-3) (by omega) (by omega) (by simpa using Nat.lt_of_not_ge l) (by rwa [rev2])
      omega

  have resAll : ∀ (s M₀ : ℕ) (z c₀ : Wd m), Pre.length < s → s ≤ Pre.length+v → 9 ≤ M₀ →
      (∀ j, j<M₀ → OccAt C 53 W (s+j*v) z) → s+(M₀-1)*v+z.length < Pre.length+10*v →
      Pre.length+10*v ≤ s+M₀*v+z.length → c₀ ∈ (C).Root → FracPower c₀ z →
      ∀ i, 1 ≤ i → i+1 < M₀ → ∀ γ, (sysW T W).Cfg γ → 53*c₀.length < (sysW T W).slen (s+i*v) γ := by
    intro s M₀ z c₀ hs sv hM₀ oz hzend hzex hc₀ fc₀
    rcases three with L3 | R3
    · exact reserve_family_left T hn hW hv sc (hZA' (by omega)) hp hpv (by omega) hocc hend L3
        hs sv (by omega) oz hzend hc₀ fc₀
    · intro i i1 iM γ cfg
      have zone := hZB' (by omega)
      rw [show (W).length-(Pre.length+10*v)=(winv (C).inv Post).length by omega] at zone
      obtain ⟨s',hs'⟩ : ∃ x, x = (W).length-(s+(M₀-1)*v+z.length) := ⟨_,rfl⟩
      have s'e : s'+(s+(M₀-1)*v+z.length) = (W).length := by omega
      have M₀v : M₀*v = (M₀-1)*v+v := by
        conv_lhs => rw [show M₀ = (M₀-1)+1 by omega]
        rw [Nat.add_mul, Nat.one_mul]
      have occS' := mir s M₀ z hs hzend oz
      rw [hY, ← hs'] at occS'
      have rr := reserve_family_left T hn mw (by rw [hY]; exact hv) hsc' zone (p := p') (M := M)
        (r := s') (Mr := M₀) (by rw [hP]; omega) (by rw [hP,hY]; omega) (by omega)
        (by rw [hY]; exact occP') (by rw [hP,hY,winv_length]; omega) (by rw [hY]; omega)
        (by rw [hP]; omega) (by rw [hP,hY]; omega) (by omega) (by rw [hY]; exact occS')
        (by rw [hP,hY,winv_length]; omega) (hC.root_inv c₀ hc₀) (fracPower_winv _ fc₀)
      have pz := rr (M₀-1-i) (by omega) (by omega)
      rw [winv_length, hY] at pz
      have eql : s'+(M₀-1-i)*v=(W).length-(s+i*v+z.length) := by
        have := Nat.mul_le_mul_right v (show i ≤ M₀-1 by omega)
        have sp : (M₀-1)*v = (M₀-1-i)*v + i*v := by rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
        omega
      rw [eql] at pz
      exact mirror_reserve10 T hn hC H (oz i (by omega)) pz γ cfg
  have resP := resAll p M u a hp hpv M9 hocc hend hex ha fa
  have resR := resAll r Mr w b hr hrv Mr9 hrocc hrend hrex hb fb

  obtain ⟨Ef,eA,eB,hE,hZA,hZB,q6,_,_,_,hQ4,_,_⟩ := ShiftZone.zoneImgF3_holds T dec hk hT odd (by decide)
    hn' (d := 11*10+6) (by decide) (by omega) A B A'' E B'' hi V hV 10 L R hw X L₀ Mm R₀ hX hanc hcZ
    p M u F
  rw [← hq] at hZA hZB

  have repR : ∃ g, p < g ∧ g < p+v ∧ OccAt C 53 W g w := by
    rcases Nat.lt_or_gt_of_ne pr with h | h
    · exact ⟨r,h,by omega,by simpa using hrocc 0 (by omega)⟩
    · exact ⟨r+v,by omega,by omega,by simpa using hrocc 1 (by omega)⟩
  have repP : ∃ g, r < g ∧ g < r+v ∧ OccAt C 53 W g u := by
    rcases Nat.lt_or_gt_of_ne pr with h | h
    · exact ⟨p+v,by omega,by omega,by simpa using hocc 1 (by omega)⟩
    · exact ⟨p,h,by omega,by simpa using hocc 0 (by omega)⟩

  have hpr' : p' ≠ r' := by
    intro e
    have o1 := occP' 0 (by omega)
    have o2 := occR' 0 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero] at o1 o2
    rw [e] at o1
    have ul := congrArg List.length (o1.unique o2)
    rw [winv_length, winv_length] at ul
    apply prmod
    have : p+(M-1)*v = r+(Mr-1)*v := by omega
    calc p % v = (p+(M-1)*v) % v := by rw [Nat.add_mul_mod_self_right]
      _ = (r+(Mr-1)*v) % v := by rw [this]
      _ = r % v := by rw [Nat.add_mul_mod_self_right]
  have repR' : ∃ g, p' < g ∧ g < p'+v ∧ OccAt C 53 (winv (C).inv W) g (winv (C).inv w) := by
    rcases Nat.lt_or_gt_of_ne hpr' with h | h
    · exact ⟨r',h,by omega,by simpa using occR' 0 (by omega)⟩
    · refine ⟨r'+v,by omega,?_,by simpa using occR' 1 (by omega)⟩
      omega
  have repP' : ∃ g, r' < g ∧ g < r'+v ∧ OccAt C 53 (winv (C).inv W) g (winv (C).inv u) := by
    rcases Nat.lt_or_gt_of_ne hpr' with h | h
    · refine ⟨p'+v,by omega,?_,by simpa using occP' 1 (by omega)⟩
      omega
    · exact ⟨p',h,by omega,by simpa using occP' 0 (by omega)⟩

  have cutAP : eA < p+3*v := by
    obtain ⟨g,g1,g2,og⟩ := repR
    exact mixed_cut10 T hn hW hV.1 hVR (by omega) hp hend hocc og ⟨g1,g2⟩ (fun _ => hZA (by omega))
  have cutAR : eA < r+3*v := by
    obtain ⟨g,g1,g2,og⟩ := repP
    exact mixed_cut10 T hn hW hV.1 hVR (by omega) hr hrend hrocc og ⟨g1,g2⟩ (fun _ => hZA (by omega))
  have cutBP : eB < p'+3*v := by
    obtain ⟨g,g1,g2,og⟩ := repR'
    have := mixed_cut10 T hn mw mprim mnr (p := p') (M := M) (u := winv (C).inv u) (w := winv (C).inv w) (by omega) (by rw [hP]; omega)
      (by rw [hP,hY,winv_length]; omega) (by rw [hY]; exact occP') og
      (by rw [hY]; exact ⟨g1,g2⟩) (e := eB) (fun h => by
        have z := hZB (by rw [hY] at h; omega)
        rwa [show (W).length-(Pre.length+10*v)=(winv (C).inv Post).length by omega] at z)
    rwa [hY] at this
  have cutBR : eB < r'+3*v := by
    obtain ⟨g,g1,g2,og⟩ := repP'
    have := mixed_cut10 T hn mw mprim mnr (p := r') (M := Mr) (u := winv (C).inv w) (w := winv (C).inv u) (by omega) (by rw [hP]; omega)
      (by rw [hP,hY,winv_length]; omega) (by rw [hY]; exact occR') og
      (by rw [hY]; exact ⟨g1,g2⟩) (e := eB) (fun h => by
        have z := hZB (by rw [hY] at h; omega)
        rwa [show (W).length-(Pre.length+10*v)=(winv (C).inv Post).length by omega] at z)
    rwa [hY] at this

  dsimp only [Cw] at hcZ
  rw [hcZ] at hocc hrocc
  have wlen : (RankR.canRw T (RankR.tieCR T) X).length = (W).length := by rw [hcZ]
  have resP' : ∀ i, 1 ≤ i → i+1 < M → ∀ γ, (sysW T (outW X)).Cfg γ →
      53*a.length < (sysW T (outW X)).slen (p+i*v) γ := by rw [← hcZ]; exact resP
  have resR' : ∀ i, 1 ≤ i → i+1 < Mr → ∀ γ, (sysW T (outW X)).Cfg γ →
      53*b.length < (sysW T (outW X)).slen (r+i*v) γ := by rw [← hcZ]; exact resR
  have liveP (i) (i1 : 1 ≤ i) (iM : i+1 < M) : CertM.LiveT T X (Ef.symm (p+i*v)) := by
    obtain ⟨x,lx,ex⟩ := live_of_reserve T hn hX hE (hocc i (by omega)) ha fa (resP' i i1 iM)
    rw [← ex, Equiv.symm_apply_apply]; exact lx
  have liveR (i) (i1 : 1 ≤ i) (iM : i+1 < Mr) : CertM.LiveT T X (Ef.symm (r+i*v)) := by
    obtain ⟨x,lx,ex⟩ := live_of_reserve T hn hX hE (hrocc i (by omega)) hb fb (resR' i i1 iM)
    rw [← ex, Equiv.symm_apply_apply]; exact lx
  let lo := if p ≤ eA then 3 else 1
  let hp₀ := if p' ≤ eB then M-3 else M-1
  let hr₀ := if p' ≤ eB then Mr-3 else Mr-1
  have lo1 : 1 ≤ lo := by dsimp [lo]; split <;> omega
  have lo3 : lo ≤ 3 := by dsimp [lo]; split <;> omega
  let sP := (Finset.Ico lo hp₀).image (fun i => Ef.symm (p+i*v))
  let sR := (Finset.Ico lo hr₀).image (fun i => Ef.symm (r+i*v))
  have injP : Function.Injective (fun i => Ef.symm (p+i*v)) := fun i j h => by
    have := Ef.symm.injective h
    exact Nat.eq_of_mul_eq_mul_right hv (by omega)
  have injR : Function.Injective (fun i => Ef.symm (r+i*v)) := fun i j h => by
    have := Ef.symm.injective h
    exact Nat.eq_of_mul_eq_mul_right hv (by omega)
  have disj : Disjoint sP sR := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hy
    have := Ef.symm.injective hj
    apply prmod
    calc p % v = (p+i*v) % v := by rw [Nat.add_mul_mod_self_right]
      _ = (r+j*v) % v := by rw [this]
      _ = r % v := by rw [Nat.add_mul_mod_self_right]
  have cardS : (sP ∪ sR).card = (hp₀-lo) + (hr₀-lo) := by
    rw [Finset.card_union_of_disjoint disj, Finset.card_image_of_injective _ injP,
      Finset.card_image_of_injective _ injR, Nat.card_Ico, Nat.card_Ico]

  have inside (s M₀ : ℕ) (z : Wd m) (hs : Pre.length < s) (hM₀ : 9 ≤ M₀)
      (hzend : s+(M₀-1)*v+z.length < Pre.length+10*v)
      (cA : eA < s+3*v) (cB : eB < (W).length-(s+(M₀-1)*v+z.length)+3*v)
      (Ms : (W).length-(s+(M₀-1)*v+z.length) ≤ Post.length+v → True)
      (sv : Pre.length < s) (i : ℕ) (il : lo ≤ i)
      (ih : i < if p' ≤ eB then M₀-3 else M₀-1)
      (s'lo : Post.length < (W).length-(s+(M₀-1)*v+z.length)) :
      eA < s+i*v ∧ s+i*v+z.length < (W).length-eB := by
    constructor
    · by_cases la : p ≤ eA
      · have : 3 ≤ i := by simp only [lo,la,↓reduceIte] at il; exact il
        have := Nat.mul_le_mul_right v this
        omega
      · have : 1 ≤ i := by omega
        have := Nat.mul_le_mul_right v this
        omega
    · have sp : (M₀-1)*v = (M₀-1-i)*v + i*v := by
        rw [← Nat.add_mul,Nat.sub_add_cancel (by split at ih <;> omega)]
      by_cases ra : p' ≤ eB
      · simp only [ra,↓reduceIte] at ih
        have := Nat.mul_le_mul_right v (show 3 ≤ M₀-1-i by omega)
        omega
      · simp only [ra,↓reduceIte] at ih
        have := Nat.mul_le_mul_right v (show 1 ≤ M₀-1-i by omega)
        omega
  have props : ∀ x ∈ sP ∪ sR, CertM.LiveT T X x ∧ eA < Ef x ∧
      ∃ w', OccAt C (5*10+3) (RankR.canRw T (RankR.tieCR T) X) (Ef x) w' ∧
        Ef x + w'.length < (RankR.canRw T (RankR.tieCR T) X).length - eB := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp h
      obtain ⟨il,ih⟩ := Finset.mem_Ico.mp hi'
      have iM : i+1 < M := by dsimp [hp₀] at ih; split at ih <;> omega
      obtain ⟨c1,c2⟩ := inside p M u hp M9 hend cutAP (by omega) (fun _ => trivial) hp i il
        (by dsimp [hp₀] at ih; exact ih) (by omega)
      simp only [Equiv.apply_symm_apply]
      exact ⟨liveP i (by omega) iM,c1,u,hocc i (by omega),by rw [wlen]; exact c2⟩
    · obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp h
      obtain ⟨il,ih⟩ := Finset.mem_Ico.mp hi'
      have iM : i+1 < Mr := by dsimp [hr₀] at ih; split at ih <;> omega
      obtain ⟨c1,c2⟩ := inside r Mr w hr Mr9 hrend cutAR (by omega) (fun _ => trivial) hr i il
        (by dsimp [hr₀] at ih; exact ih) (by omega)
      simp only [Equiv.apply_symm_apply]
      exact ⟨liveR i (by omega) iM,c1,w,hrocc i (by omega),by rw [wlen]; exact c2⟩
  by_cases la : p ≤ eA
  · by_cases ra : p' ≤ eB
    · have cap := (hQ4 la (by rw [← hp']; exact ra)).1 _ props
      simp only [lo,hp₀,hr₀,la,ra,↓reduceIte] at cardS
      omega
    · have cap := q6 _ props
      simp only [lo,hp₀,hr₀,la,ra,↓reduceIte] at cardS
      omega
  · have cap := q6 _ props
    by_cases ra : p' ≤ eB
    · simp only [lo,hp₀,hr₀,la,ra,↓reduceIte] at cardS
      omega
    · simp only [lo,hp₀,hr₀,la,ra,↓reduceIte] at cardS
      omega

end Stage

end BurnsideOdd.ShiftCount
