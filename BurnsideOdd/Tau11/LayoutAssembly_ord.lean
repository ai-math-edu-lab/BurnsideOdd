import BurnsideOdd.Tau11.LayoutOrdinary_main
import BurnsideOdd.Tau11.LayoutOrdinary_near
import BurnsideOdd.Tau11.LayoutClip_final

namespace BurnsideOdd.LayoutAssembly
open AssemblyGeometry RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls LayoutCuts LayoutOrdinary

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)} {w : AssemblyGeometry.Window s}
  {g : ProductCuts w} {A B : Wd m}

theorem rest_of_c (odd : n%2=1) (floor : 413 ≤ n) (tight : Tight s.val w.V)
    (c : LayoutCuts.Seam g A B) (pl : Placed c) (chL : LayoutClip.ChargeL c) (chR : LayoutClip.ChargeR c)
    (fL : FactorTurn s A c.P c.x c.b)
    (fR : FactorTurn s (inverseWord s B) (inverseWord s c.S) (inverseWord s c.y) c.reflectedRoot) :
    LeftRest' c fL ∨ RightRest' c fR := by
  have pos := pl.positioned
  obtain ⟨H, hH⟩ : ∃ H, H = (n+79)/2 := ⟨_, rfl⟩
  have h2H : 2 * H = n + 79 := by omega
  have f413 := Nat.mul_le_mul_right c.b.length floor
  have eH : 2 * (H * c.b.length) = n * c.b.length + 79 * c.b.length := by
    rw [← Nat.mul_assoc, h2H, Nat.add_mul]
  obtain ⟨canA,canB,_⟩ := c.selected
  rcases shorter_end odd floor tight c pl fL fR with L | R
  · left
    obtain ⟨i', j', c₀, ⟨mx, hj, hij, hc₀, fc₀, lc⟩, idd, iLD, jM, jp, pref, hWW, long, short⟩ := L
    rw [← hH] at short
    intro j₁ pa₁ hraw₁ hend₁ P u S D S' on side tail len pA occ
    have bd := bounded_of_seam odd floor fL canA mx hj hij hc₀ fc₀ lc iLD jM hWW (by omega)
    refine ⟨bd, fun fl => ?_, fun nfl => LayoutClip.clipL'' odd floor tight c pl chL pa₁ hend₁ fL on len nfl⟩
    have HW := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-116+81≤n; linarith)
      (⟨factor_W_can fL floor, bd⟩ : fL.W ∈ S47.SCan (ctxR s.val) ((n:ℚ)-116))
    obtain ⟨near, str⟩ := left_near floor tight c pa₁ hraw₁ hc₀ fc₀ jp idd pref
    have wpos := left_wpos odd floor tight c pos pa₁ hraw₁ fl fL on side tail len occ bd
    obtain ⟨lo,_⟩ := pa₁
    have hP : P.length < i' := by omega
    have res := what_of_seam s.val floor (N₀ := (n+79)/2) HW occ mx hj hij hc₀ fc₀
      (by rw [lc]; omega) hP wpos near.le str (by rw [lc, ← hH]; exact short)
    exact res
  · right
    obtain ⟨i', j', c₀, ⟨mx, hj, hij, hc₀, fc₀, lc⟩, ipp, iLD, jM, jd, pref, hWW, long, short⟩ := R
    rw [← hH] at short
    intro j₁ pa₁ hraw₁ hend₁ P u S S' on qq bit suf occ
    have bd := bounded_of_seam odd floor fR (inverse_canonical odd floor canB) mx hj hij hc₀ fc₀
      (by rw [lc]; simp [LayoutCuts.Seam.reflectedRoot, inverseWord, winv_length]) iLD jM hWW
      (by simp only [LayoutCuts.Seam.reflectedRoot, inverseWord, winv_length, List.length_rotate]; omega)
    refine ⟨bd, fun fl => ?_, fun nfl => LayoutClip.clipR'' odd floor tight c pl chR pa₁ hraw₁ fR on qq nfl⟩
    have HW := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-116+81≤n; linarith)
      (⟨factor_W_can fR floor, bd⟩ : fR.W ∈ S47.SCan (ctxR s.val) ((n:ℚ)-116))
    obtain ⟨near, str⟩ := right_near floor tight c pa₁ hc₀ fc₀ jd ipp pref
    have wpos := right_wpos odd floor tight c pos pa₁ hend₁ fl fR on qq bit occ bd
    have hPX := congrArg List.length on.1.1
    simp only [List.length_append] at hPX
    obtain ⟨_,_,_,stop,_,_,_,_,_,sp4⟩ := pa₁
    obtain ⟨pq,qX,_,_⟩ := raw_coordinates g
    have hP : (inverseWord s S).length < i' := by
      rw [inverseWord, winv_length]
      simp only [rawCut] at sp4
      omega
    have res := what_of_seam s.val floor (N₀ := (n+79)/2) (u := inverseWord s u) HW occ mx hj hij
      hc₀ fc₀ (by rw [lc]; omega) hP wpos near.le str (by rw [lc, ← hH]; exact short)
    exact res

def OrdinaryComparison'' (m n : ℕ) : Prop :=
  ∀ k (s : Final5.Stage3 m n 11 (k+1+1)) (w : AssemblyGeometry.Window s) (g : ProductCuts w) (A B : Wd m),
    Tight s.val w.V → ¬w.passing → w.prepared → CLPREP.OrdinaryPlacement'' w g A B →
    let inv := winv (ctxR s.val).inv
    (AnchoredData s g.X A ∨ ClippedData s g.X A) ∨
      (AnchoredData s (inv g.X) (inv B) ∨ ClippedData s (inv g.X) (inv B))

theorem ordinaryComparison'' {m n : ℕ} (odd : n%2=1) (floor : 413 ≤ n) :
    OrdinaryComparison'' m n := by
  intro k s w g A B tight pass prep ord
  obtain ⟨c, pl, chL, chR⟩ := LayoutClip.from_placement'' ord
  obtain ⟨⟨fL⟩, ⟨fR⟩⟩ := c.both_factor_turns odd floor tight pl.positioned
  rcases rest_of_c odd floor tight c pl chL chR fL fR with hl | hr
  · exact Or.inl (left_data' odd floor tight c pl fL hl)
  · exact Or.inr (right_data' odd floor tight c pl fR hr)

end BurnsideOdd.LayoutAssembly
