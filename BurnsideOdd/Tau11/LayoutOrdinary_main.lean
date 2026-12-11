import BurnsideOdd.Tau11.LayoutOrdinary_wsucc

namespace BurnsideOdd.LayoutOrdinary
open AssemblyGeometry RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls LayoutCuts

variable {m n k : ℕ}

def ClipRest (s : Final5.Stage3 m n 11 (k+1)) (Xo W Co P : Wd m) : Prop :=
  ∃ U F d : Wd m, U ++ F ++ GapMid.pw d 11 <+: Co ∧ (ctxR s.val).Sep F ∧
    d ∈ (ctxR s.val).Root ∧ P.length < (U ++ F ++ GapMid.pw d 11).length ∧
    (∀ i v, OccAt (ctxR s.val) 58 Xo i v → i < (U ++ F ++ GapMid.pw d 11).length →
      i + v.length ≤ U.length) ∧
    (∀ i v, OccAt (ctxR s.val) 58 W i v → i < (U ++ F ++ GapMid.pw d 11).length →
      i + v.length ≤ U.length)

variable {s : Final5.Stage3 m n 11 (k+1)} {w : AssemblyGeometry.Window s} {g : ProductCuts w} {A B : Wd m}

def LeftRest' (c : LayoutCuts.Seam g A B) (f : FactorTurn s A c.P c.x c.b) : Prop :=
  ∀ j, PosAt c j → g.raw ≤ markStart w j → markStart w (j+4) + w.mark.length ≤ g.rawEnd →
  ∀ P u S D S' : Wd m, Turned s.val (tieCR s.val) g.X P u S → (ctxR s.val).Side D →
    S = D ++ g.X.drop g.pp → P.length+u.length+D.length = g.pp → P ++ u <+: A →
    (ctxR s.val).LongOcc 58 f.W P u S' →
    S47.Bounded (ctxR s.val) ((n:ℚ)-116) f.W ∧
    (w.q < g.s₀ → WHat s f.W P) ∧
    (¬ w.q < g.s₀ → ClipRest s g.X f.W (commonL c) P)

def RightRest' (c : LayoutCuts.Seam g A B)
    (f : FactorTurn s (inverseWord s B) (inverseWord s c.S) (inverseWord s c.y) c.reflectedRoot) :
    Prop :=
  ∀ j, PosAt c j → g.raw ≤ markStart w j → markStart w (j+4) + w.mark.length ≤ g.rawEnd →
  ∀ P u S S' : Wd m, Turned s.val (tieCR s.val) g.X P u S → g.qq ≤ P.length →
    SideBit s.val (seg g.X g.qq P.length) → u ++ S <:+ B →
    (ctxR s.val).LongOcc 58 f.W (inverseWord s S) (inverseWord s u) S' →
    S47.Bounded (ctxR s.val) ((n:ℚ)-116) f.W ∧
    (g.s₃ < w.q + 11*w.V.length → WHat s f.W (inverseWord s S)) ∧
    (¬ g.s₃ < w.q + 11*w.V.length →
      ClipRest s (inverseWord s g.X) f.W (commonR c) (inverseWord s S))

theorem left_data' (odd : n%2=1) (floor : 413 ≤ n) (tight : Tight s.val w.V)
    (c : LayoutCuts.Seam g A B) (pl : Placed c) (f : FactorTurn s A c.P c.x c.b)
    (rest : LeftRest' c f) : AnchoredData s g.X A ∨ ClippedData s g.X A := by
  have pos := pl.positioned
  obtain ⟨_,_,_,_,j,pa,hraw,hend⟩ := pl
  obtain ⟨P,u,S,D,S',on,side,tail,len,pA,occ⟩ := guard_in_W c odd floor tight pos f
  obtain ⟨r,hW⟩ := left_common c odd floor tight pos f
  obtain ⟨canA,_⟩ := c.selected
  obtain ⟨Wb, anch, clip⟩ := rest j pa hraw hend P u S D S' on side tail len pA occ
  have er : EndRest s g.X f.W (commonL c) P u S' := by
    by_cases fl : w.q < g.s₀
    · exact left_anchored odd floor tight c pos pa hraw fl f on side tail len occ Wb
        (left_wsucc odd floor tight c pos pa hraw fl f on side tail len occ Wb (anch fl))
    · exact ⟨Wb, Or.inr (clip fl)⟩
  exact data_of_rest (scanX g) canA (turnStep_of f (x_ne_nil c floor tight pos))
    (factor_W_can f floor) (commonL_X c) hW on pA occ er

theorem right_data' (odd : n%2=1) (floor : 413 ≤ n) (tight : Tight s.val w.V)
    (c : LayoutCuts.Seam g A B) (pl : Placed c)
    (f : FactorTurn s (inverseWord s B) (inverseWord s c.S) (inverseWord s c.y) c.reflectedRoot)
    (rest : RightRest' c f) :
    AnchoredData s (inverseWord s g.X) (inverseWord s B) ∨
      ClippedData s (inverseWord s g.X) (inverseWord s B) := by
  have pos := pl.positioned
  obtain ⟨_,_,_,_,j,pa,hraw,hend⟩ := pl
  obtain ⟨P,u,S,S',on,qq,bit,suf,onI,pre,occ⟩ := right_guard_in_W c odd floor tight pos f
  obtain ⟨r,hW⟩ := right_common c odd floor tight pos f
  obtain ⟨_,canB,_⟩ := c.selected
  obtain ⟨Wb, anch, clip⟩ := rest j pa hraw hend P u S S' on qq bit suf occ
  have er : EndRest s (inverseWord s g.X) f.W (commonR c) (inverseWord s S) (inverseWord s u) S' := by
    by_cases fl : g.s₃ < w.q + 11*w.V.length
    · exact right_anchored odd floor tight c pos pa hend fl f on qq bit occ Wb
        (right_wsucc odd floor tight c pos pa hend fl f on qq bit occ Wb (anch fl))
    · exact ⟨Wb, Or.inr (clip fl)⟩
  exact data_of_rest (GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) (scanX g))
    (inverse_canonical odd floor canB) (turnStep_of f (y_ne_nil c floor tight pos))
    (factor_W_can f floor) (commonR_X c) hW onI pre occ er

end BurnsideOdd.LayoutOrdinary
