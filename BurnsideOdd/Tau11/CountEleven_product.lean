import BurnsideOdd.Tau11.CountEleven_zone
import BurnsideOdd.Tau11.CountEleven_sources
import BurnsideOdd.Tau11.CountEleven_family

namespace BurnsideOdd.CountEleven
open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp Cnt7 CntMid Flank Cnt8 Seam3 Six Cnt6 RunCls Shifts12 LemH12X
variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)
local notation "C" => RankR.ctxR T
local notation "outW" X => RankR.canRw T (RankR.tieCR T) X
local notation "τ" => (11:ℕ)

theorem mirror_pos {W u : Wd m} {p : ℕ} (o : OccAt C 58 W p u) :
    RankR.mirLab C 58 W p=W.length-(p+u.length) := by
  obtain ⟨P,S,oc,hp⟩ := o
  rw [←hp,RankR.mirLab_eq oc,oc.1]; simp; omega

set_option maxHeartbeats 2400000 in
theorem central_zone (hk : 1≤k) (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (hn : 413≤n)
    {A B A'' E B'' V L₁ R₁ : Wd m} (hI : Inst T (RankR.tieCR T) dec A B A'' E B'')
    (hV : NonRoot T V) (h78 : R78 C V)
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B''=L₁++ GapMid.pw V 11++R₁)
    {p M : ℕ} {u a : Wd m} (hM : 1≤M)
    (hF : Fam T (cZ T (RankR.tieCR T) dec A'' E B'') (off T (RankR.tieCR T) dec A'' E B''+L₁.length)
      (off T (RankR.tieCR T) dec A'' E B''+L₁.length+11*V.length) V.length p M u)
    (ha : a ∈ (C).Root) (hf : FracPower a u)
    (reserve : ∀ j, 1≤j → j+1<M → ∀ γ, (sysW T (cZ T (RankR.tieCR T) dec A'' E B'')).Cfg γ →
      80*a.length < (sysW T (cZ T (RankR.tieCR T) dec A'' E B'')).slen (p+j*V.length) γ)
    {j : ℕ} (jl : 3≤j) (jr : j+5<M) :
    let W := cZ T (RankR.tieCR T) dec A'' E B''
    let q := off T (RankR.tieCR T) dec A'' E B''+L₁.length
    ZoneSide T W q (p+j*V.length) ∨ ZoneSide T (winv (C).inv W) (W.length-(q+11*V.length))
      (W.length-(p+(j+2)*V.length+u.length)) := by
  classical
  dsimp only
  have hτ : 5≤τ := by decide
  obtain ⟨X,L₀,Mm,R₀,_,_,_,_,hX',hanc,_,hcZ,_⟩ :=
    Sh719.longWin_of T dec hT hodd hτ hn (d := 127) (by decide) (by omega) hI hV h78 hw
      (Sh719.longIn_of_fam T hM hF)
  have HM : MirrorExtraHypT T := FloorWide.W.N37.W.N37.S.CorrT.mirrorExtraT_holds T hT hodd hτ hn
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hκ : ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ) := by
    push_cast; linarith
  have hκ0 : ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) ≤ (n : ℚ) - (9 * (τ : ℚ) + 5) := by
    push_cast; linarith
  have hθ : 2 * ((RankR.ctxR T).τ + 1) ≤ 5 * τ + 3 := by rw [RankR.ctxR_τ]; omega
  have hθ1 : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3 := by rw [RankR.ctxR_τ]; omega
  obtain ⟨hFp, hFend, hocc⟩ := hF
  obtain ⟨q₀, Bk, Ef, hAD, hS, -, HTT, hCorr, hPos, hTrE, -, hCi, hliveiff, Em, hCorr0, hEm,
    hTrB⟩ := FloorWide.W.N37.W.N37.S.CertM.transportE_mirror T hτ hn hT hodd X hX'
  obtain ⟨q₀', Bk', hAD', hpre', hstart'⟩ := HM X Ef Em hX' HTT hCorr0 hEm
  have hmonoB := hCorr0.mono
  have hdec := P719.decomp (cZ T (RankR.tieCR T) dec A'' E B'') A'' B''
  have hmid : P719.dM (cZ T (RankR.tieCR T) dec A'' E B'') A'' B'' = L₁ ++ GapMid.pw V 11 ++ R₁ := hw
  have hpwl : (GapMid.pw V 11).length = 11 * V.length := length_pw _ _
  have hCl := congrArg List.length hdec
  rw [hmid] at hCl
  simp only [List.length_append, hpwl] at hCl
  have hoff : off T (RankR.tieCR T) dec A'' E B'' =
      (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'').length := rfl
  obtain ⟨hXe, hL, hR, hbr⟩ := hanc
  obtain ⟨⟨hAc, hBc, hA''A, hB''B, hFree, -⟩, -, -⟩ := hI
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
        (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + 11 * V.length) := by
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
  have oc (i) (ii : i<M) : OccAt C 58 (outW X) (f i) u := hcZ ▸ hocc i ii
  have source := fun (i : ℕ) (il : 1 ≤ i) (ir : i+1 < M) => recovered_source T hn hX' HTT (oc i (by omega)) ha hf
    (hcZ ▸ reserve i il ir)
  obtain ⟨x,w,b,xa,xt,ex,ox,hb,fb,eb,bigx⟩ := source j (by omega) (by omega)
  obtain ⟨y,z,c,ya,yt,ey,oy,hc,fc,ec,bigy⟩ := source (j+1) (by omega) (by omega)
  obtain ⟨s,t,d,sa,st,es,os,hd,fd,ed,bigs⟩ := source (j+2) (by omega) (by omega)
  have order (i l) (li : CertM.LiveT T X i) (ll : CertM.LiveT T X l) (o : Ef i<Ef l) : i<l := by
    by_contra! e
    rcases e.lt_or_eq with lt | rfl
    · exact (Nat.not_lt_of_ge o.le) (hCorr.mono l i ll li lt)
    · omega
  have xy := order x y xt yt (by rw [ex,ey]; exact fo (by omega))
  have ys := order y s yt st (by rw [ey,es]; exact fo (by omega))
  have form : (∀ c ∈ (C).Root, ¬ (List.replicate 11 c).flatten <:+: Mm) ∨ P719a.MidForm C Mm := by
    rcases hbr with ⟨_,_,eq,_⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,form⟩
    · exact Or.inl (fun a ha h => E_noPow T hk (by omega) hC hFree ha (eq ▸ h))
    · exact Or.inr form
  have seam := first_or_last_visible T hC hX3 form ox oy os xy ys hc hd fc fd (ed.trans ec.symm)
    (by rwa [ed,←eb]) bigs
  rcases seam with left | right
  · left
    obtain ⟨l,_,_,_,lt,el,_,_,_,_,_⟩ := source 1 (by omega) (by omega)
    have occ0 : OccAt C 58 (outW X) p u := by simpa [f] using oc 0 hM
    have result := visible_zone T dec hT hodd hn hX' hAc' hAD hCorr.toCorr0
      (fun i li lq => img_prefix_all T hC HX hAD hCorr li lq)
      (fun i wi => liveT_of _ (CorrT.liveAT_turned T (by omega) (by omega) hX' wi))
      (fun ht => by
        have mem := CertP.getD_mem (σ := turnedX T X) ht
        obtain ⟨_,_,le,_⟩ := hPos 0 ht (liveT_of _ (CorrT.liveAT_turned T (by omega) (by omega) hX' mem))
        exact le)
      (transportG_of_E T hTrE) hstA occ0 hFp lt xt
      (by rw [el]; dsimp [f]; omega) (by rw [el,ex]; exact fo (by omega))
      ox hb fb (by omega) (by rwa [eb,←ed])
    rw [ex,←hcZ] at result
    exact result
  · right
    obtain ⟨l,wl,bl,la,lt,el,ol,_,_,_,_⟩ := source (M-2) (by omega) (by omega)
    let mir := RankR.mirLab C 58 X
    have lm (i) (hi : CertM.LiveAT T X i) : CertM.LiveAT T Y (mir i) := (hliveiff i hi.1).mpr hi
    have em (i h) (hi : CertM.LiveAT T X i) (e : Ef i=f h) (hh : h<M) :
        Em (mir i)=(outW X).length-(f h+u.length) := by
      rw [hEm i hi,e,mirror_pos T (oc h hh)]
    have el' := em l _ la el (by omega)
    have es' := em s _ sa es (by omega)
    have last := occAt_winv T hC (oc (M-1) (by omega))
    have os' := occAt_winv T hC os
    have ep := mirror_pos T os
    change mir s=X.length-(s+t.length) at ep
    have inp : OccAt C 58 Y (mir s) (winv (C).inv t) := by
      dsimp only [Y]; rw [ep,←hYg,Nat.sub_add_eq]; exact os'
    have ofirst : OccAt C 58 (outW Y) ((outW X).length-(f (M-1)+u.length)) (winv (C).inv u) := by
      dsimp only [Y]; rw [hCi,Nat.sub_add_eq]; exact last
    have len : (outW X).length=W.length := congrArg List.length hcZ.symm
    have fend : f (M-1)+u.length<q+11*V.length := hFend
    have mh : q+11*V.length≤W.length := by dsimp [q,W]; omega
    have o1 := fo (show j+2<M-2 by omega)
    have o2 := fo (show M-2<M-1 by omega)
    have result := visible_zone T dec hT hodd hn hXi hBi' hAD' hCorr0 hpre'
      (fun i hi => CorrT.liveAT_turned T (by omega) (by omega) hXi hi)
      hstart' (transportG_of_EA T hTrB) hstB ofirst (by change W.length-(q+11*V.length)<_; omega)
      (lm l la) (lm s sa) (by omega) (by omega) inp (hC.root_inv d hd) (fracPower_winv _ fd)
      (by rw [winv_length,winv_length]; omega) (by rw [ep,winv_length,winv_length]; exact right)
    rw [es',hCi,←hcZ] at result
    exact result

end BurnsideOdd.CountEleven
