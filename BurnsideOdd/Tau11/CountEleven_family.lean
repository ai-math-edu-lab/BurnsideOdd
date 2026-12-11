import BurnsideOdd.Tau11.CountEleven_periodic

namespace BurnsideOdd.CountEleven
open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls Shifts12 LemF12
section Mirror
variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))
local notation "C" => RankR.ctxR T

theorem mirror_reserve (hn : 413≤n) {W u : Wd m} {p b : ℕ} (ax : (C).Axioms)
    (H : (C).WordHyp 58 W) (o : OccAt C 58 W p u)
    (rev : ∀ γ, (sysW T (winv (C).inv W)).Cfg γ → 80*b <
      (sysW T (winv (C).inv W)).slen (W.length-(p+u.length)) γ) :
    ∀ γ, (sysW T W).Cfg γ → 80*b < (sysW T W).slen p γ := by
  intro γ cfg
  have HW := L510.wordHyp_winv ax (RankR.ctxR_can_winv T) H
  have xy : (sysW T W).Ax := H.sysAx ax
  have wy : (sysW T (winv (C).inv W)).Ax := HW.sysAx ax
  have lbl := o.mem_labels ax H
  have lbl' := CertM.mirLab_mem ax H HW lbl
  have cfg' : (sysW T (winv (C).inv W)).Cfg (γ.map (RankR.mirLab C 58 W)) := by
    refine ⟨cfg.1.map_on (fun a ha c hc eq => ?_),?_⟩
    · rw [← CertM.mirLab_inv ax H (cfg.2 a ha),← CertM.mirLab_inv ax H (cfg.2 c hc),eq]
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
      exact CertM.mirLab_mem ax H HW (cfg.2 i hi)
  obtain ⟨z,B,hz⟩ := xy.exists_side lbl cfg.1
  have hs := (CertM.side_mirror T (by decide) (by omega) H cfg.2 lbl (winv (C).inv z) B).mpr ⟨z,hz,rfl⟩
  obtain ⟨P,S,oc,hp⟩ := o
  have eq : RankR.mirLab C 58 W p=W.length-(p+u.length) := by
    rw [← hp,RankR.mirLab_eq oc,oc.1]; simp; omega
  have v := rev _ cfg'
  rw [←eq,SideSys.slen_eq wy lbl' cfg' hs,winv_length] at v
  rwa [SideSys.slen_eq xy lbl cfg hz]

end Mirror
section Stage
variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)
variable {A B A'' E B'' V L R : Wd m}
local notation "C" => RankR.ctxR T
local notation "W" => cZ T (RankR.tieCR T) dec A'' E B''
local notation "q" => off T (RankR.tieCR T) dec A'' E B'' + L.length
local notation "v" => V.length

theorem family_reserve (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (odd : n % 2 = 1)
    (hn : 413 ≤ n) (hi : Inst T (RankR.tieCR T) dec A B A'' E B'')
    (hV : NonRoot T V) (h78 : R78 C V)
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L ++ GapMid.pw V 11 ++ R)
    {p M : ℕ} {u a : Wd m} (hM : 1≤M) (hp : q<p) (hpv : p≤q+v)
    (hend : p+(M-1)*v+u.length<q+11*v) (hex : q+11*v≤p+M*v+u.length)
    (hocc : ∀ j, j<M → OccAt C 58 W (p+j*v) u)
    (ha : a ∈ (C).Root) (hf : FracPower a u)
    (hall : ∀ d w, OccAt C 58 W d w → q < d → d+w.length < q+11*v → d%v=p%v) :
    ∀ j, 1≤j → j+1<M → ∀ γ, (sysW T W).Cfg γ → 80*a.length < (sysW T W).slen (p+j*v) γ := by
  have hC := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have hv := hV.1.length_pos
  have hVR : V ∉ (C).Root := fun h => hV.2.2.2 ((RankR.mem_root T).1 h)
  obtain ⟨Pre,Post,hW,hq⟩ := window_split T dec hw
  rw [← hq] at hp hpv hend hex
  have F : Fam T W q (q+11*v) v p M u := ⟨hq ▸ hp,hq ▸ hend,hocc⟩
  have hn' : 36*11+17 ≤ n := hn
  obtain ⟨X,L₀,Mm,R₀,hI',hV',h78',hw',hX,hanc,hWX,hcZ,hl'⟩ :=
    Sh719.longWin_of T dec hT odd (by decide) hn' (d := 11*11+6) (by decide) (by omega)
      hi hV h78 hw (Sh719.longIn_of_fam T hM F)
  have Z := Cnt15.zoneCountNTX4P T dec hk hT odd (by decide) hn' (d := 11*11+6) le_rfl
    (by omega) (Cnt3.zoneImgF2_holds T dec hk hT odd (by decide) hn' le_rfl (by omega))
    (New6.newShift6_of T (by decide) hn' (New6.earlyRes T (by decide) hn'))
    (Cnt15.allShiftNT4P_holds T) (Cnt15.nonshiftNT4_holds T dec hk hT odd (by decide) hn' le_rfl (by omega))
  obtain ⟨eA,eB,hZA,hZB,hcnt,hcnt2⟩ :=
    Z A B A'' E B'' hI' V hV' 11 L R hw' X L₀ Mm R₀ hX hanc hWX h78' hcZ hl' p M u hM F
  rw [← hq] at hZA hZB hall
  have o0 : OccAt C 58 W p u := by simpa using hocc 0 hM
  have hu := Cnt11.win_short T (by omega) (by decide) (by omega) hV h78 hW o0 hp
    (by have := Nat.zero_le ((M-1)*v); omega)
  have nine := strict_count hv hM hpv hu hex
  obtain ⟨all,word⟩ := allSh_of_mod T hC hW hv hp hpv hex o0
    hall
  have can : W ∈ (RankR.rankData T (RankR.tieCR T) dec).Can := ⟨_,rfl⟩
  have scan := N37.S.P719.Can_sub_lam_H T (RankR.tieCR T) dec
    (N37.hyp_tieCRB T (by omega) (by omega) odd hT) can
  have sc : W ∈ S47.SCan C ((n:ℚ)/2+34) := by convert scan using 2; ring
  have len : (W).length = Pre.length+11*v+Post.length := by rw [hW]; simp only [List.length_append, length_pw]
  let p' := (W).length-(p+(M-1)*v+u.length)
  have hP : (winv (C).inv Post).length = Post.length := winv_length _ _
  have hY : (winv (C).inv V).length = v := winv_length _ _
  have hU : (winv (C).inv u).length = u.length := winv_length _ _
  have hA : (winv (C).inv a).length = a.length := winv_length _ _
  have H := wordHyp_Z T (by decide) (show ((n:ℚ)/2+34)+((7*11+4:ℕ):ℚ) ≤ n by
    have nn : (413:ℚ) ≤ n := by exact_mod_cast hn
    push_cast; linarith) sc
  intro t t1 tM γ cfg
  by_contra no
  have cutL : eA < p+2*v := by
    by_contra! hl
    apply no
    apply propagate_reserve T hC H hV.1 hW hp hend hocc all _ t t1 tM γ cfg
    exact first_reserve T hk hn hW hV.1 hVR sc hp hend (by omega) hocc ha hf all
      (hZA (by omega)) hl
  have splitM (j : ℕ) (hj : j<M) : (M-1)*v = (M-1-j)*v + j*v := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have occInv : ∀ j, j<M → OccAt C 58 (winv (C).inv W) (p'+j*(winv (C).inv V).length) (winv (C).inv u) := by
    intro j hj
    have z := occAt_winv T hC (hocc (M-1-j) (by omega))
    rw [hY]
    have := splitM j hj
    have eq : p'+j*v = (W).length-(p+(M-1-j)*v)-u.length := by dsimp [p']; omega
    rwa [eq]
  have allInv : AllSh T (winv (C).inv W) (winv (C).inv Post).length 11 (winv (C).inv V).length p' M := by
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
  have cutR : eB < p'+2*v := by
    by_contra! hr
    have sc' := GapMid.scan_winv_ctxR T (by omega) (by decide) (by omega) scan
    have hsc' : winv (C).inv W ∈ S47.SCan C ((n:ℚ)/2+34) := by convert sc' using 2; ring
    have z := hZB (show p' ≤ eB by omega)
    rw [show (W).length-(Pre.length+11*v)=(winv (C).inv Post).length by omega] at z
    have rr := first_reserve T hk hn (mirror_window T hW) (primitive_winv hC.inv_inv hV.1)
      (notRoot_winv T hC hVR) hsc' (p := p') (by dsimp [p']; omega)
      (by rw [hU,hY,hP]; dsimp [p']; omega) (by omega) occInv (hC.root_inv a ha)
      (fracPower_winv _ hf) allInv z (by rwa [hY])
    have HW := L510.wordHyp_winv hC (RankR.ctxR_can_winv T) H
    have pz := propagate_reserve T hC HW (primitive_winv hC.inv_inv hV.1) (mirror_window T hW)
      (p := p') (by dsimp [p']; omega) (by rw [hU,hY,hP]; dsimp [p']; omega) occInv allInv rr
      (M-1-t) (by omega) (by omega)
    have ord := splitM t (by omega)
    have op := hocc t (by omega)
    have bound := Nat.mul_le_mul_right v (show t≤M-1 by omega)
    have eql : p'+(M-1-t)*(winv (C).inv V).length=(W).length-(p+t*v+u.length) := by
      rw [hY]; dsimp [p']; omega
    rw [eql,hA] at pz
    exact no (mirror_reserve T hn hC H op pz γ cfg)
  have s2 := splitM 2 (by omega)
  rw [show M-1-2=M-3 by omega] at s2
  have rev2 : (W).length-(p+(M-3)*v+u.length) = p'+2*v := by dsimp [p']; omega
  by_cases l : p ≤ eA
  · by_cases r : p' ≤ eB
    · have b := hcnt2 l r 2 (M-3) (by omega) (by omega) cutL (by rwa [rev2])
      omega
    · have b := hcnt 2 (M-1) (by omega) (by omega) cutL (by change eB < p'; omega)
      omega
  · have b := hcnt 0 (M-3) (by omega) (by omega) (by simpa using Nat.lt_of_not_ge l) (by rwa [rev2])
    omega

end Stage
end BurnsideOdd.CountEleven
