import BurnsideOdd.Tau10.ShiftCount_family
import BurnsideOdd.Tau10.ShiftCount_sources
import BurnsideOdd.Tau10.CountBounds_pair
import BurnsideOdd.Tau10.CountBounds_guard

namespace BurnsideOdd.ShiftCount

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp Cnt7 CntMid Flank Cnt8 Seam3 Six Cnt6 RunCls Shifts12 LemH12X

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

local notation "C" => RankR.ctxR T

local notation "outW" X => RankR.canRw T (RankR.tieCR T) X

local notation "τ" => (10:ℕ)

theorem mirror_pos10 {W u : Wd m} {p : ℕ} (o : OccAt C 53 W p u) :
    RankR.mirLab C 53 W p=W.length-(p+u.length) := by
  obtain ⟨P,S,oc,hp⟩ := o
  rw [←hp,RankR.mirLab_eq oc,oc.1]; simp; omega

set_option maxHeartbeats 3200000 in
theorem central_zone10 (hk : 1≤k) (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (hn : 377≤n)
    {A B A'' E B'' V L₁ R₁ : Wd m} (hI : Inst T (RankR.tieCR T) dec A B A'' E B'')
    (hV : NonRoot T V) (h78 : R78 C V)
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B''=L₁++ GapMid.pw V 10++R₁)
    {p M : ℕ} {u a : Wd m} (hM : 1≤M)
    (hF : Fam T (cZ T (RankR.tieCR T) dec A'' E B'') (off T (RankR.tieCR T) dec A'' E B''+L₁.length)
      (off T (RankR.tieCR T) dec A'' E B''+L₁.length+10*V.length) V.length p M u)
    (hall : AllSh T (cZ T (RankR.tieCR T) dec A'' E B'') (off T (RankR.tieCR T) dec A'' E B''+L₁.length)
      10 V.length p M)
    (ha : a ∈ (C).Root) (hf : FracPower a u) (big : 74*a.length < u.length)
    (reserve : ∀ j, 1≤j → j+1<M → ∀ γ, (sysW T (cZ T (RankR.tieCR T) dec A'' E B'')).Cfg γ →
      73*a.length < (sysW T (cZ T (RankR.tieCR T) dec A'' E B'')).slen (p+j*V.length) γ)
    {j : ℕ} (jl : 3≤j) (jr : j+5≤M) :
    let W := cZ T (RankR.tieCR T) dec A'' E B''
    let q := off T (RankR.tieCR T) dec A'' E B''+L₁.length
    ZoneSide T W q (p+j*V.length) ∨ ZoneSide T (winv (C).inv W) (W.length-(q+10*V.length))
      (W.length-(p+(j+1)*V.length+u.length)) := by
  classical
  dsimp only
  have hτ : 5≤τ := by decide
  obtain ⟨X,L₀,Mm,R₀,_,_,_,_,hX',hanc,_,hcZ,_⟩ :=
    Sh719.longWin_of T dec hT hodd hτ hn (d := 116) (by decide) (by omega) hI hV h78 hw
      (Sh719.longIn_of_fam T hM hF)
  have hanc0 := hanc
  have HM : MirrorExtraHypT T := FloorWide.W.N37.W.N37.S.CorrT.mirrorExtraT_holds T hT hodd hτ hn
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hκ : ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ) := by
    push_cast; linarith
  have hθ1 : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3 := by rw [RankR.ctxR_τ]; omega
  obtain ⟨hFp, hFend, hocc⟩ := hF
  obtain ⟨q₀, Bk, Ef, hAD, hS, -, HTT, hCorr, hPos, hTrE, -, hCi, hliveiff, Em, hCorr0, hEm,
    hTrB⟩ := FloorWide.W.N37.W.N37.S.CertM.transportE_mirror T hτ hn hT hodd X hX'
  obtain ⟨q₀', Bk', hAD', hpre', hstart'⟩ := HM X Ef Em hX' HTT hCorr0 hEm
  have hmonoB := hCorr0.mono

  have hdec := P719.decomp (cZ T (RankR.tieCR T) dec A'' E B'') A'' B''
  have hmid : P719.dM (cZ T (RankR.tieCR T) dec A'' E B'') A'' B'' = L₁ ++ GapMid.pw V 10 ++ R₁ := hw
  have hpwl : (GapMid.pw V 10).length = 10 * V.length := length_pw _ _
  have hCl := congrArg List.length hdec
  rw [hmid] at hCl
  simp only [List.length_append, hpwl] at hCl
  have hoff : off T (RankR.tieCR T) dec A'' E B'' =
      (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'').length := rfl

  have can : cZ T (RankR.tieCR T) dec A'' E B'' ∈ (RankR.rankData T (RankR.tieCR T) dec).Can := ⟨_,rfl⟩
  have scanW0 := N37.S.P719.Can_sub_lam_H T (RankR.tieCR T) dec
    (N37.hyp_tieCRB T (by omega) (by omega) hodd hT) can
  have scanW : (outW X) ∈ S47.SCan C ((n:ℚ)/2+31) := by rw [← hcZ]; convert scanW0 using 2; ring

  obtain ⟨hXe, hL, hR, hbr⟩ := hanc
  obtain ⟨⟨hAc, hBc, hA''A, hB''B, hFree, -⟩, -, -⟩ := id hI
  obtain ⟨R', hR'⟩ := hL.trans hA''A
  have hAc' : L₀ ++ R' ∈ (RankR.rankData T (RankR.tieCR T) dec).Can := by rw [hR']; exact hAc
  have hXe' : X = L₀ ++ (Mm ++ R₀) := by rw [hXe, List.append_assoc]
  subst hXe'
  have hX3 : L₀ ++ (Mm ++ R₀) = L₀ ++ Mm ++ R₀ := (List.append_assoc _ _ _).symm
  have HX := wordHyp_Z T hτ hκ hX'
  have hXl : (L₀ ++ (Mm ++ R₀)).length = L₀.length + Mm.length + R₀.length := by
    simp only [List.length_append]; omega

  have hstA : ∀ Y : Wd m, Y <+: L₀ → Y <+: RankR.canRw T (RankR.tieCR T) (L₀ ++ (Mm ++ R₀)) →
      Y.length ≤ off T (RankR.tieCR T) dec A'' E B'' + L₁.length := by
    intro Y hY hYC
    rw [← hcZ] at hYC
    have := le_off_of_prefix T dec hL hY hYC
    omega
  have hv := hV.1.length_pos
  have liveT_of := fun x (h : CertM.LiveAT T (L₀ ++ (Mm ++ R₀)) x) => CorrT.liveAT_live T hC HX h

  obtain ⟨hpreB0, hBi⟩ := FloorWide.W.N37.W.N37.S.GapMid.suffix_can_winv T dec hT hodd hτ hn hBc (hR.trans hB''B)
  obtain ⟨R'', hR''⟩ := hpreB0
  have hBi' : winv (RankR.ctxR T).inv R₀ ++ R'' ∈ (RankR.rankData T (RankR.tieCR T) dec).Can := by
    rw [hR'']; exact hBi
  have hYe : winv (RankR.ctxR T).inv (L₀ ++ (Mm ++ R₀)) =
      winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm) := by
    rw [← List.append_assoc, winv_append]
  have hXi := scan_winv_ctxR T (by omega) (by omega) (by omega) hX'
  have hinv := hC.inv_inv
  generalize hYg : winv (RankR.ctxR T).inv (L₀ ++ (Mm ++ R₀)) = Y at hXi hAD' hpre' hstart' hTrB hmonoB hliveiff hCi hEm hCorr0
  have hYY : Y = winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm) := by
    rw [← hYg, hYe]
  subst hYY
  have hstB : ∀ Y' : Wd m, Y' <+: winv (RankR.ctxR T).inv R₀ →
      Y' <+: RankR.canRw T (RankR.tieCR T)
        (winv (RankR.ctxR T).inv R₀ ++ winv (RankR.ctxR T).inv (L₀ ++ Mm)) →
      Y'.length ≤ (cZ T (RankR.tieCR T) dec A'' E B'').length -
        (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + 10 * V.length) := by
    intro Y' hY1 hY2
    rw [hCi, ← hcZ] at hY2
    obtain ⟨t, ht⟩ := hY2
    obtain ⟨t', ht'⟩ := hY1
    have s1 : winv (RankR.ctxR T).inv Y' <:+ cZ T (RankR.tieCR T) dec A'' E B'' := by
      refine ⟨winv (RankR.ctxR T).inv t, ?_⟩
      have := congrArg (winv (RankR.ctxR T).inv) ht
      rw [winv_append, winv_winv hinv] at this
      exact this
    have s2 : winv (RankR.ctxR T).inv Y' <:+ B'' := by
      refine List.IsSuffix.trans ⟨winv (RankR.ctxR T).inv t', ?_⟩ hR
      have := congrArg (winv (RankR.ctxR T).inv) ht'
      rw [winv_append, winv_winv hinv] at this
      exact this
    have hM0 : 0 < (P719.dM (cZ T (RankR.tieCR T) dec A'' E B'') A'' B'').length := by
      rw [hmid]; simp only [List.length_append, hpwl]; omega
    have := suffix_le_dQ s1 s2 hM0
    rw [winv_length] at this
    omega
  let X := L₀++(Mm++R₀)
  let Y := winv (C).inv R₀ ++ winv (C).inv (L₀++Mm)
  let W := cZ T (RankR.tieCR T) dec A'' E B''
  let q := off T (RankR.tieCR T) dec A'' E B''+L₁.length
  let f (i : ℕ) := p+i*V.length
  have fo : StrictMono f := fun _ _ h => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h hv) _
  have oc (i) (ii : i<M) : OccAt C 53 (outW X) (f i) u := hcZ ▸ hocc i ii

  have HWo : (C).WordHyp 53 (outW X) := wordHyp_Z T hτ (show ((n:ℚ)/2+31)+((7*10+4:ℕ):ℚ) ≤ n by
    have nn : (377:ℚ) ≤ n := by exact_mod_cast hn
    push_cast; linarith) scanW
  have allX : AllSh T (outW X) q 10 V.length p M := hcZ ▸ hall
  have su (i) (h : i+1<M) : succOf (p+i*V.length) (sysW T (outW X)).labels = some (p+(i+1)*V.length) := by
    have ad := adj_of_allSh T hC (by decide) hv (fun i hi => oc i hi) hFp hFend allX (i := i) h
    obtain ⟨y,sy,le⟩ := LemFR.succ_le_of_lt (TState.ofWord_sorted hC HWo) ((oc i (by omega)).mem_labels hC HWo)
      ((oc (i+1) h).mem_labels hC HWo) (fo (by omega : i < i+1))
    have as := LemH12X.succ_adj T hC HWo sy
    rwa [Adj.right_unique T as ad] at sy
  have resX (i) (il : 1 ≤ i) (ir : i+1 < M) : ∀ γ, (sysW T (outW X)).Cfg γ →
      73*a.length < (sysW T (outW X)).slen (p+i*V.length) γ := hcZ ▸ reserve i il ir
  have src74 := fun (i : ℕ) (il : 2 ≤ i) (ir : i+2 < M) =>
    source74 T dec hk hn hodd hT hI hanc0 hX' scanW HTT oc su ha hf big il ir (resX i (by omega) (by omega))
  have src := fun (i : ℕ) (il : 1 ≤ i) (ir : i+1 < M) =>
    recovered_source10 T hn hX' HTT (oc i (by omega)) ha hf (resX i il ir)
  obtain ⟨x,w,b,xa,xt,ex,ox,hb,fb,eb,bigx⟩ := src74 j (by omega) (by omega)
  obtain ⟨y,z,c,ya,yt,ey,oy,hc,fc,ec,bigy⟩ := src74 (j+1) (by omega) (by omega)
  have order (i l) (li : CertM.LiveT T X i) (ll : CertM.LiveT T X l) (o : Ef i<Ef l) : i<l := by
    by_contra! e
    rcases e.lt_or_eq with lt | rfl
    · exact (Nat.not_lt_of_ge o.le) (hCorr.mono l i ll li lt)
    · omega
  have xy := order x y xt yt (by rw [ex,ey]; exact fo (by omega))
  have seam : x+53*b.length ≤ L₀.length ∨ L₀.length+Mm.length+53*c.length ≤ y+z.length := by
    rcases hbr with ⟨_,_,eq,_⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,form⟩
    · exact CountBounds.free_pair T hC hX3 (fun a ha h => E_noPow T hk (by omega) hC hFree ha (eq ▸ h))
        ox oy xy hb fb fc (ec.trans eb.symm) bigx bigy
    · exact CountBounds.structured_pair T hC hX3 form ox oy xy hb hc fb fc (ec.trans eb.symm) bigx bigy
  rcases seam with left | right
  · left
    obtain ⟨l,_,_,_,lt,el,_,_,_,_,_⟩ := src 1 (by omega) (by omega)
    have occ0 : OccAt C 53 (outW X) p u := by simpa [f] using oc 0 hM
    have result := CountGuard.visible_zone T dec hT hodd hn hX' hAc' hAD hCorr.toCorr0
      (fun i li lq => img_prefix_all T hC HX hAD hCorr li lq)
      (fun i wi => liveT_of _ (CorrT.liveAT_turned T (by omega) (by omega) hX' wi))
      (fun ht => by
        have mem := CertP.getD_mem (σ := turnedX T X) ht
        obtain ⟨_,_,le,_⟩ := hPos 0 ht (liveT_of _ (CorrT.liveAT_turned T (by omega) (by omega) hX' mem))
        exact le)
      (transportG_of_E T hTrE) hstA occ0 hFp lt xt
      (by rw [el]; dsimp [f]; omega) (by rw [el,ex]; exact fo (by omega))
      ox hb fb (by omega) left
    rw [ex,←hcZ] at result
    exact result
  · right
    obtain ⟨l,wl,bl,la,lt,el,ol,_,_,_,_⟩ := src (M-2) (by omega) (by omega)
    let mir := RankR.mirLab C 53 X
    have lm (i) (hi : CertM.LiveAT T X i) : CertM.LiveAT T Y (mir i) := (hliveiff i hi.1).mpr hi
    have em (i h) (hi : CertM.LiveAT T X i) (e : Ef i=f h) (hh : h<M) :
        Em (mir i)=(outW X).length-(f h+u.length) := by
      rw [hEm i hi,e,mirror_pos10 T (oc h hh)]
    have el' := em l _ la el (by omega)
    have es' := em y _ ya ey (by omega)
    have last := occAt_winv T hC (oc (M-1) (by omega))
    have os' := occAt_winv T hC oy
    have ep := mirror_pos10 T oy
    change mir y=X.length-(y+z.length) at ep
    have inp : OccAt C 53 Y (mir y) (winv (C).inv z) := by
      dsimp only [Y]; rw [ep,←hYg,Nat.sub_add_eq]; exact os'
    have ofirst : OccAt C 53 (outW Y) ((outW X).length-(f (M-1)+u.length)) (winv (C).inv u) := by
      dsimp only [Y]; rw [hCi,Nat.sub_add_eq]; exact last
    have len : (outW X).length=W.length := congrArg List.length hcZ.symm
    have fend : f (M-1)+u.length<q+10*V.length := hFend
    have mh : q+10*V.length≤W.length := by dsimp [q,W]; omega
    have o1 := fo (show j+1<M-2 by omega)
    have o2 := fo (show M-2<M-1 by omega)
    have endy := oy.end_le
    have result := CountGuard.visible_zone T dec hT hodd hn hXi hBi' hAD' hCorr0 hpre'
      (fun i hi => CorrT.liveAT_turned T (by omega) (by omega) hXi hi)
      hstart' (transportG_of_EA T hTrB) hstB ofirst (by change W.length-(q+10*V.length)<_; omega)
      (lm l la) (lm y ya) (by omega) (by omega) inp (hC.root_inv c hc) (fracPower_winv _ fc)
      (by rw [winv_length,winv_length]; omega)
      (by rw [ep,winv_length,winv_length]; dsimp only [X] at hXl endy ⊢; omega)
    rw [es',hCi,←hcZ] at result
    exact result

end BurnsideOdd.ShiftCount
