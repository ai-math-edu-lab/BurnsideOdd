import BurnsideOdd.Tau11.LayoutAssembly_ord
import BurnsideOdd.Tau11.LayoutPrepared_threemarks
import BurnsideOdd.Tau11.LayoutProtected_main
import BurnsideOdd.Tau11.LayoutKernel_joint
import BurnsideOdd.Tau11.LayoutKernel_final
import BurnsideOdd.Tau11.LayoutBlock_main
import BurnsideOdd.Tau11.LayoutProtected_final
import BurnsideOdd.Tau11.LayoutSaturated_high
import BurnsideOdd.Tau11.LayoutPassing_main
import BurnsideOdd.Tau11.LayoutUnprepared_main
import BurnsideOdd.Tau11.LayoutChains_rankTwo

namespace BurnsideOdd.LayoutAssembly
open RankR RankCtx Ind Final GapMid RunCls Sp12C S71 S47h AssemblyGeometry

theorem space718_final {m n : ℕ} (odd : n%2=1) (floor : 413≤n)
    (prefixGeometry : PrefixGeometry m n) (rankTwoCover : RankTwoCover m n)
    (passingGeometry : PassingGeometry m n) (unpreparedGeometry : UnpreparedGeometry m n)
    (preparedGeometry : CLPREP.PreparedGeometryWith m n (CLPREP.strongSat'' m n)) :
    R557.Space718 m n 11 := by
  apply Sp12C.space718_of_lowFalse
  intro k s A B a E b V a₀ a₁ G L R kr mm pre choice
  let w : AssemblyGeometry.Window s := ⟨A,B,a,E,b,V,a₀,a₁,G,L,R,kr,mm,pre,choice⟩
  have vp : 0 < w.V.length := w.pre.2.1.1.length_pos
  by_cases pref : w.prefix
  · have hr := pref.1
    have np : ¬w.prepared := by
      change ¬ Prep s.val a E b
      change b=[] at hr
      subst b
      exact fun bad => bad (Sp12C.prefix_scan s.val _ (by decide) odd (by omega)
        (by omega) s.property.1 pre.1)
    rcases prefixGeometry k s w pref np with h | ⟨i,_,h⟩
    · exact AssemblyGeometry.noMarkGrid floor w h
    · exact AssemblyGeometry.noGrid vp le_rfl h
  obtain ⟨cuts⟩ := AssemblyGeometry.hasCuts odd floor w pref
  cases k with
  | zero =>
    exact AssemblyGeometry.rankTwoConflict floor w cuts rankTwoCover
  | succ k =>
    by_cases pass : w.passing
    · obtain ⟨i,_,h⟩ := passingGeometry k s w cuts pass
      exact AssemblyGeometry.noGrid vp le_rfl h
    have tight : Tight s.val w.V := w.choice.resolve_left
      (fun h => pass (AssemblyGeometry.thick_passing s.val floor w.pre.2.1 w.pre.2.2.1 h))
    by_cases prep : w.prepared
    · rcases preparedGeometry k s w ⟨cuts⟩ tight pass prep with grid | ⟨g,b,_,_,_,one,two,eq⟩
      · exact AssemblyGeometry.noMarkGrid floor w grid
      by_cases few : b.arms≤1
      · obtain ⟨c,p,f⟩ := one few
        exact AssemblyGeometry.few_arms b few c p f
      have ak := b.armMax
      have a2 : b.arms=2 := by omega
      obtain ⟨ends,ss,jj,cap⟩ := AssemblyGeometry.saturated b a2 (two a2)
      rcases eq a2 ends ss jj cap with ⟨A,B,ord⟩ | three
      · rcases ordinaryComparison'' odd floor k s w g A B tight pass prep ord with left | right
        · exact AssemblyGeometry.end_conflict s odd floor left
        · exact AssemblyGeometry.end_conflict s odd floor right
      · exact CLPREP.noThree' floor w g three
    · rcases unpreparedGeometry k s w ⟨cuts⟩ tight pass prep with grid | ⟨_,b,_,_,_,hs,hp,hm⟩
      · exact AssemblyGeometry.noMarkGrid floor w grid
      have := b.demand
      have := b.ends
      have := b.armMax
      omega

end BurnsideOdd.LayoutAssembly
