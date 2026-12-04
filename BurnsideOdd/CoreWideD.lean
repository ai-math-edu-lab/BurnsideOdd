import BurnsideOdd.CoreWideC

namespace BurnsideOdd.CoreWide

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem thick_setup (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (hτ : 5 ≤ τ)
    (hn : 36*τ+17 ≤ n)
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R S₀ S₁ : Wd m} {kr mm s₀ s₁ s₂ s₃ pp qq : ℕ}
    (fw : FreeWin T dec (11*τ+5) A B A' E B' V a₀ a₁ G kr mm τ L₁ R₁ Z L M R)
    (bad : A' ++ E ++ B' ∉ S47.SCan (ctxR T) ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ)))
    (thick : τ+1 ≤ mm)
    (stE : Align.StretchE T (tieCR T) Z L M (Cw T dec A' E B') s₀ s₃ pp qq S₀ S₁)
    (cut₁ : s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)))
    (cut₂ : s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq)) :
    ¬ Pat (V.rotate kr) (w0 a₀ a₁ mm) 5 <:+: S71d.seg (Cw T dec A' E B')
        (min (max s₀ (q0 T dec A' E B' L₁)) (q0 T dec A' E B' L₁ + τ*V.length))
        (min (max s₁ (q0 T dec A' E B' L₁)) (q0 T dec A' E B' L₁ + τ*V.length)) ∧
      ¬ Pat (V.rotate kr) (w0 a₀ a₁ mm) 5 <:+: S71d.seg (Cw T dec A' E B')
        (min (max s₂ (q0 T dec A' E B' L₁)) (q0 T dec A' E B' L₁ + τ*V.length))
        (min (max s₃ (q0 T dec A' E B' L₁)) (q0 T dec A' E B' L₁ + τ*V.length)) ∧
      ¬ Pat (V.rotate kr) (w0 a₀ a₁ mm) 2 <:+: M ∧
      (2*τ+1 ≤ mm → ¬ Pat (V.rotate kr) (w0 a₀ a₁ mm) 1 <:+: M) ∧
      S71d.seg (Cw T dec A' E B') s₁ s₂ <:+: M := by
  have hd : 7*τ+4 ≤ 11*τ+5 := by omega
  have st := stE.1
  obtain ⟨g₀,g₁,h₀,h₁,Xp,e0,hg₁,hgT,mid,e1,hXp,hh₀,hhT⟩ :=
    WinLow.assembleSpace3 T (tieCR T) fw.2.2.2.2.2.1.1 st.1 st.2.1 st.2.2.1 st.2.2.2.1
      st.2.2.2.2.1 st.2.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.2 cut₁ cut₂
  have lay : RunCls.Layout T Z L M (Cw T dec A' E B') s₀ s₁ s₂ s₃ g₀ g₁ h₀ h₁ S₀ Xp S₁ :=
    ⟨e0,st.2.2.2.2.2.1,hg₁,hgT,mid,e1,st.2.2.2.2.2.2.1,hXp,hh₀,hhT⟩
  obtain ⟨form, _⟩ := mid_data T dec bad fw st cut₁ cut₂
  have ax := (ctxR_std T (by omega) (by omega)).ax
  obtain ⟨left,_,right⟩ := Sp718.Floor.RouteB36.W.RouteB36.S.RunCls.side_factsS
    T dec hk hT hodd (by omega) hn hd thick fw lay
  exact ⟨left, right, SpBroad.mid_no_three_thick T ax (by omega) form fw.2.1 fw.2.2.1 thick,
    fun big => ThickWider.mid_no_two_thick T ax (by omega) form fw.2.1 fw.2.2.1 big, mid⟩

end BurnsideOdd.CoreWide
