import BurnsideOdd.LemH12XF

namespace BurnsideOdd.LemH12X

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls Shifts12

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 2200000 in
theorem stage_struct (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 12 ≤ τ) (hn : 36*τ+17 ≤ n) (HF : LemmaF T) : HighStruct T dec := by
  intro A B A'' E B'' V L₁ R₁ hI hV h78 hw hl
  dsimp only [Cw,q0] at hl ⊢
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨Pre, Post, eC, hPrel⟩ := window_split T dec hw
  have hVl := hV.1.length_pos
  have hVR : V ∉ (RankR.ctxR T).Root := fun h => hV.2.2.2 ((RankR.mem_root T).1 h)
  obtain ⟨X, L₀, Mm, R₀, hI', hV', h78', hw', hX, hanc, hWX, hcZ, hl'⟩ :=
    Sh719.longWin_of T dec hT hodd (by omega) hn (d := 11 * τ + 6) (by omega) (by omega) hI hV h78 hw hl
  obtain ⟨L, u, R, a, hCe, hmax, ha, hfrac, hmeas, h1, h2⟩ := hl
  have ho : OccAt (RankR.ctxR T) (5 * τ + 3) (cZ T (RankR.tieCR T) dec A'' E B'') L.length u :=
    ⟨L, R, ⟨hCe, hmax, a, ha, hfrac, hmeas⟩, rfl⟩
  rw [← hPrel] at h1 h2
  obtain ⟨p, M, hqp, hpv, -, -, hM1, hend, hex, hocc⟩ := family_exact T eC hVl ho h1 h2
  have h2v : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (cZ T (RankR.tieCR T) dec A'' E B'') c w →
      Pre.length < c → c + w.length < Pre.length + τ * V.length → w.length < 2 * V.length :=
    fun c w hc g1 g2 => Cnt11.win_short T (by omega) (by omega) (by omega) hV h78 eC hc g1 g2
  have o0 := hocc 0 hM1
  rw [Nat.zero_mul, Nat.add_zero] at o0
  have h2u : u.length < 2 * V.length :=
    h2v p u o0 hqp (by have := Nat.zero_le ((M - 1) * V.length); omega)
  have hMlo : τ ≤ M + 2 := strict_count hVl hM1 hpv h2u hex
  have hF : Fam T (cZ T (RankR.tieCR T) dec A'' E B'')
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length)
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + τ * V.length) V.length p M u :=
    ⟨by rw [← hPrel]; exact hqp, by rw [← hPrel]; exact hend, hocc⟩
  have hpu : p + u.length < Pre.length + τ * V.length := by
    have := Nat.zero_le ((M - 1) * V.length)
    omega
  have Z := Cnt15.zoneCountNTX4P T dec hk hT hodd (by omega) hn (d := 11*τ+6) le_rfl (by omega)
    (Cnt3.zoneImgF2_holds T dec hk hT hodd (by omega) hn le_rfl (by omega))
    (New6.newShift6_of T (by omega) hn (New6.earlyRes T (by omega) hn))
    (Cnt15.allShiftNT4P_holds T) (Cnt15.nonshiftNT4_holds T dec hk hT hodd (by omega) hn le_rfl (by omega))
  have hall : ∀ c w, OccAt (RankR.ctxR T) (5*τ+3) (cZ T (RankR.tieCR T) dec A'' E B'') c w →
      Pre.length<c → c+w.length<Pre.length+τ*V.length → c%V.length=p%V.length := by
    intro c w ho g1 g2
    rw [hPrel] at g1 g2 hqp hpu
    exact all_congruent_of T dec hT hodd (by omega) hn Z (by omega) hI hV h78 hw ho g1 g2 o0 hqp hpu
  obtain ⟨F,eA,eB,HT,left,right,_,hQS,_,_,hNT⟩ :=
    Cnt3.zoneImgF2_holds T dec hk hT hodd (by omega) hn le_rfl (by omega)
      A B A'' E B'' hI V hV τ L₁ R₁ hw X L₀ Mm R₀ hX hanc hcZ p M u hF
  have hCan : cZ T (RankR.tieCR T) dec A'' E B'' ∈ (RankR.rankData T (RankR.tieCR T) dec).Can := ⟨_,rfl⟩
  have hscan := N37.S.P719.Can_sub_lam_H T (RankR.tieCR T) dec
    (N37.hyp_tieCRB T (by omega) (by omega) hodd hT) hCan
  dsimp only [Cw] at hcZ
  rw [hcZ] at hscan hall hocc eC o0 left right hNT ⊢
  rw [← hPrel] at left right hQS ⊢
  obtain ⟨_,words⟩ := allSh_of_mod T hC eC hVl hqp hpv hex o0 hall
  refine ⟨_,_,eA,eB,struct_of_cuts T hτ hn HF hX HT eC hV.1 hVR hscan h2u hM1 hqp hpv hend hex
    hocc hall left right ?_⟩
  intro s hs
  have res := Seam3.resW_of_all T (E := F) (fun c w ho g1 g2 => ⟨hall c w ho g1 g2,words c w ho g1 g2⟩) s
  have cnt := hQS s hs res
  refine ⟨cnt.1,fun a b => ?_⟩
  obtain ⟨_,lh,rh⟩ := hNT a b
  exact cnt.2.2.2 lh rh

end BurnsideOdd.LemH12X

namespace BurnsideOdd.Shifts12

theorem highStructAt_proved {m n τ : ℕ} (hτ : 12 ≤ τ) (odd : n % 2 = 1)
    (hn : 36*τ+17 ≤ n) : HighStructAt m n τ :=
  fun k s => LemH12X.stage_struct s.val (s.val.dec (k+1)) (by omega) s.prop.1 odd hτ hn
    (lemmaFAt_proved (by omega) hn k s)

theorem highStructAt_12_proved {m n : ℕ} (odd : n % 2 = 1) (hn : 449 ≤ n) :
    HighStructAt m n 12 :=
  highStructAt_proved (by decide) odd (by omega)

theorem burnside_infinite_449_of_LH {m n : ℕ} (hm : 2 ≤ m) (odd : n % 2 = 1) (hn : 449 ≤ n)
    (space : R557.Space718 m n 12) : Infinite (Burnside m n) :=
  burnside_infinite_449_of_LF2 hm odd hn (highStructAt_12_proved odd hn) space

end BurnsideOdd.Shifts12
