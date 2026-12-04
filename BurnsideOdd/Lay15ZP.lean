import BurnsideOdd.Lay15ZO

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide
  BurnsideOdd.FinWide S47h BurnsideOdd.LayLarge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def ThickNoGapEarlyIn15AtR : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq : ℕ} {S₀ S₁ U W : Wd m},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W →
    SeamZR T A' B' Z L M R → τ+1 ≤ mm → G = [] →
    s₀ ≤ q0 T dec A' E B' L₁ → s₃ < q0 T dec A' E B' L₁ + τ*V.length → False

def ThickNoGapLateIn15AtR : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq J₀ : ℕ} {S₀ S₁ U W : Wd m},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W →
    SeamZR T A' B' Z L M R → τ+1 ≤ mm → G = [] →
    q0 T dec A' E B' L₁ < s₀ → s₃ < q0 T dec A' E B' L₁ + τ*V.length →
    s₀ ≤ U.length + J₀*V.length →
    U.length + (J₀+10)*V.length + (w0 a₀ a₁ mm).length ≤ s₃ → J₀ + 11 ≤ τ - 1 → False

def Residual15XN : Prop :=
  Product15At T dec ∧ TightEarlyPastLargeAtR T dec ∧ ThickEarlyPast15At T dec ∧
  TightEarlyInLargeAtR T dec ∧ ThickGapEarlyIn15AtR T dec ∧ ThickNoGapEarlyIn15AtR T dec ∧
  TightLatePastLargeAtR T dec ∧ ThickGapLatePast15AtR T dec ∧ ThickNoGapLatePast15At T dec ∧
  TightLateIn15AtR T dec ∧ ThickGapLateIn15AtR T dec ∧ ThickNoGapLateIn15AtR T dec

set_option maxHeartbeats 1600000 in
theorem exclude_window15XN (alt : CoreBroad.AltLeftSides m n τ) (hk : 1 ≤ k)
    (hT : T.toTower.RelSpecUpTo k)
    (h : τ = 15) (hodd : n%2=1) (hn : 36*τ+17 ≤ n) (res : Residual15XN T dec)
    {A B A' E B' V a₀ a₁ G L R : Wd m} {kr mm : ℕ}
    (pre : Pre T (tieCR T) dec A B A' E B' V a₀ a₁ G kr mm τ L R)
    (choice : τ+1 ≤ mm ∨ Tight T V) : False := by
  obtain ⟨prod, rTEP, rKEP, rTEI, rGEI, rNEI, rTLP, rGLP, rNLP, rTLI, rGLI, rNLI⟩ := res
  have bad := prod pre choice
  obtain ⟨inst,nr,data,word,noLong⟩ := pre
  have hd : 7*τ+4 ≤ 11*τ+5 := by omega
  obtain ⟨Z,F,M,J,scan,can,anc,sR⟩ :=
    seamDataZR_holds T dec (by omega) hn hodd hT A B A' E B' inst bad
  have sx := seamZ_of_R T sR
  have fw : FreeWin T dec (11*τ+5) A B A' E B' V a₀ a₁ G kr mm τ L R Z F M J :=
    ⟨inst,nr,data,word,scan,anc,can,noLong⟩
  obtain ⟨s₀,s₃,J₀,J₁,pp,qq,S₀,S₁,_,hJ1,hJ3,hin,rightBound,rightFrac,leftFl,leftFrac,rightS,stE⟩ :=
    CoreWider.cWider_stretchBounds_holds T (tieCR T) dec alt
      (κ := (n : ℚ) - ((11*τ+5 : ℕ) : ℚ)) (by omega) (by omega)
      (by linarith) A B A' E B' V a₀ a₁ G kr mm τ L R Z F M J inst nr data word
      (by omega) scan anc.1 anc.2.1 anc.2.2.1 can (noRemHitW_of_noLong T (tieCR T) noLong)
  have rightS' : RightS T Z F M pp qq := rightS
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have eqY : V.rotate kr = w0 a₀ a₁ mm ++ G := data.2.2.2.1
  obtain ⟨wp, wy, vp⟩ := core_len T dec (by omega) hn fw
  have word' : P719.mid (rankData T (tieCR T) dec) A' E B' = L ++ GapMid.pw V (τ-1+1) ++ R := by
    rw [Nat.sub_add_cancel (by omega)]; exact word
  obtain ⟨U,W₀,frame,offset⟩ := block_of_midWide T dec kr nr.1.length_pos word'
  have op : U.length = q0 T dec A' E B' L + kr%V.length := offset
  have rm := Nat.mod_lt kr nr.1.length_pos
  have frameTop : Cw T dec A' E B' =
      U ++ GapMid.pw (V.rotate kr) 14 ++ (V.drop (kr % V.length) ++ W₀) := by
    have eTop : τ - 1 = 14 := by rw [h]
    rw [← eTop]; exact frame
  have leftFl' : s₀ ≤ q0 T dec A' E B' L + 2*V.length := leftFl
  have rightBound' : q0 T dec A' E B' L + τ*V.length ≤ s₃ + 2*V.length := rightBound
  have tv : τ*V.length = 15*V.length := by rw [h]
  have win : WinLarge T dec A B A' E B' V a₀ a₁ G L R Z F M J kr mm s₀ s₃ pp qq S₀ S₁ U
      (V.drop (kr % V.length) ++ W₀) :=
    ⟨fw, bad, stE, rightS', sx, frame, op, leftFl', rightBound', rightFrac, leftFrac⟩
  by_cases early : s₀ ≤ q0 T dec A' E B' L
  · by_cases past : q0 T dec A' E B' L + τ*V.length ≤ s₃
    · by_cases thick : τ+1 ≤ mm
      · by_cases big : 2*τ+1 ≤ mm
        ·
          obtain ⟨SUpper, wUpper⟩ := pat_of_frame frameTop eqY (by norm_num : 13+1 ≤ 14)
          have lUpper := length_pat (V.rotate kr) (w0 a₀ a₁ mm) 13
          have p0 : min (max s₀ (q0 T dec A' E B' L)) (q0 T dec A' E B' L + τ*V.length) ≤
              U.length := by omega
          have p3 : U.length + (Pat (V.rotate kr) (w0 a₀ a₁ mm) 13).length ≤
              min (max s₃ (q0 T dec A' E B' L)) (q0 T dec A' E B' L + τ*V.length) := by omega
          exact thick_cross T dec hk hT hodd (by omega) hn fw bad thick stE (K := 13)
            (Or.inr ⟨le_rfl, big⟩) wUpper p0 p3
        · exact rKEP win thick (by omega) early past
      · have tight := choice.resolve_left thick
        have same := tight_mm T tight data
        subst mm
        exact rTEP win sR tight early past
    · have inW : s₃ < q0 T dec A' E B' L + τ*V.length := by omega
      by_cases thick : τ+1 ≤ mm
      · by_cases hG : G = []
        · exact rNEI win sR thick hG early inW
        · exact rGEI win sR thick hG early inW
      · have tight := choice.resolve_left thick
        have same := tight_mm T tight data
        subst mm
        exact rTEI win sR tight early inW
  have late : q0 T dec A' E B' L < s₀ := by omega
  by_cases inW : s₃ < q0 T dec A' E B' L + τ*V.length
  ·
    have idx : J₀+10 < J₁ := by omega
    have start := (hin J₀ le_rfl (by omega)).1
    have stop := (hin (J₀+10) (Nat.le_add_right _ _) idx).2
    change s₀ ≤ q0 T dec A' E B' L + kr%V.length + J₀*V.length at start
    change q0 T dec A' E B' L + kr%V.length + (J₀+10)*V.length + (w0 a₀ a₁ mm).length ≤ s₃
      at stop
    have st' : s₀ ≤ U.length + J₀*V.length := by omega
    have sp' : U.length + (J₀+10)*V.length + (w0 a₀ a₁ mm).length ≤ s₃ := by omega
    have jb : J₀ + 11 ≤ τ - 1 := by omega
    by_cases thick : τ+1 ≤ mm
    · by_cases hG : G = []
      · exact rNLI win sR thick hG late inW st' sp' jb
      · exact rGLI win sR thick hG late inW st' sp' jb
    · have tight := choice.resolve_left thick
      have same := tight_mm T tight data
      subst mm
      exact rTLI win sR tight late inW st' sp' jb
  ·
    have past : q0 T dec A' E B' L + τ*V.length ≤ s₃ := by omega
    by_cases thick : τ+1 ≤ mm
    · by_cases hG : G = []
      · exact rNLP win thick hG late past
      · exact rGLP win sR thick hG late past
    · have tight := choice.resolve_left thick
      have same := tight_mm T tight data
      subst mm
      exact rTLP win sR tight late past

def Residual15N4R : Prop :=
  ThickNoGapEarlyPast15At T dec ∧ ThickNoGapEarlyIn15AtR T dec ∧ ThickNoGapLatePast15At T dec ∧
  ThickNoGapLateIn15AtR T dec

theorem residual15XN_of_N4R (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) (res : Residual15N4R T dec) : Residual15XN T dec := by
  obtain ⟨rNEP, rNEI, rNLP, rNLI⟩ := res
  have rL5 : FiveMarkL15 T dec := fiveMarkL15_holds T dec hT hodd h hn
  have rS6 : SixMarkR15 T dec := sixMarkR15_holds T dec hT hodd h hn
  have rR5 : FiveMarkR15 T dec := fiveMarkR15_holds T dec hT hodd h hn
  have rF4 : FourMarkR15S T dec := fourMarkR15S_holds T dec hT hodd h hn
  exact ⟨product15_ofE T dec hk hT h hodd hn (prodEq15_holds T dec hk hT hodd h hn),
    tightEarlyPast15R_ofC T dec hT hodd h hn
      (tightEarlyPast15C_ofD T dec hT hodd h hn (tightEarlyPast15D_holds T dec hT hodd h hn)),
    thickEarlyPast15_of T dec (thickGapEarlyPast15_holds T dec hT hodd h hn) rNEP,
    tightEarlyIn15R_ofC T dec hT hodd h hn
      (tightEarlyIn15C_ofI2 T dec hT hodd h hn (tightEarlyIn15I2_holds T dec hT hodd h hn)),
    thickGapEarlyIn15R_ofS T dec hk hT hodd h hn rL5 rS6 rR5 rF4, rNEI,
    tightLatePast15R_ofC T dec hT hodd h hn
      (tightLatePast15C_ofD T dec hT hodd h hn
        (tightLatePast15D_ofE T dec hT hodd h hn (tightLatePast15E_holds T dec hT hodd h hn))),
    thickGapLatePast15R_ofS T dec hk hT hodd h hn rL5 rS6 rR5 rF4, rNLP,
    tightLateIn15R_of T dec hT hodd h hn (c46_holds T dec hT hodd h hn),
    thickGapLateIn15R_ofS T dec hk hT hodd h hn rL5 rS6 rR5 rF4, rNLI⟩

theorem space718_15_ofN4R {m n : ℕ} (hodd : n % 2 = 1) (hn : 36*15+17 ≤ n)
    (res : ∀ (k : ℕ) (s : Final5.Stage3 m n 15 (k+1)), Residual15N4R s.val (s.val.dec (k+1))) :
    R557.Space718 m n 15 := by
  intro k s A B A' E B' V a₀ a₁ G L R kr mm T dec pre choice
  exact (exclude_window15XN s.val _ (CoreBroad.altLeftSides m n 15) (by omega) s.property.1 rfl hodd
    hn (residual15XN_of_N4R s.val _ (by omega) s.property.1 hodd rfl hn (res k s)) pre choice).elim

theorem burnside_infinite_15_ofN4R {m n : ℕ} (hm : 2 ≤ m) (hodd : n % 2 = 1) (hn : 557 ≤ n)
    (res : ∀ (k : ℕ) (s : Final5.Stage3 m n 15 (k+1)), Residual15N4R s.val (s.val.dec (k+1))) :
    Infinite (Burnside m n) :=
  R557.burnside_infinite_557_of hm hodd (by omega) (by omega) (space718_15_ofN4R hodd (by omega) res)
    (Cnt15.shifts719_15 hodd hn)

end BurnsideOdd.Lay15
