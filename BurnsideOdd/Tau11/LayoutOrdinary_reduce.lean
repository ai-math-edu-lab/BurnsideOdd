import BurnsideOdd.Tau11.LayoutOrdinary_right

namespace BurnsideOdd.LayoutOrdinary
open AssemblyGeometry RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls LayoutCuts

variable {m n k : ℕ}

def EndRest (s : Final5.Stage3 m n 11 (k+1)) (Xo W Co P u S' : Wd m) : Prop :=
  S47.Bounded (ctxR s.val) ((n:ℚ)-116) W ∧
  (((∃ I U V : List ℕ, Sp12U.SharedEnd ((TState.ofWord (ctxR s.val) 58 Xo).sys (ctxR s.val))
        ((TState.ofWord (ctxR s.val) 58 W).sys (ctxR s.val)) I U V P.length) ∧
      (∀ q, succOf P.length (TState.ofWord (ctxR s.val) 58 Xo).labels = some q →
        ¬ (TState.ofWord (ctxR s.val) 58 Xo).EssNonIso (ctxR s.val) P.length q) ∧
      (∀ q, succOf P.length (TState.ofWord (ctxR s.val) 58 W).labels = some q →
        ∃ Q l j r T c M : Wd m, (TState.ofWord (ctxR s.val) 58 W).Occ (ctxR s.val) q Q l j r T c ∧
          (ctxR s.val).Sep M ∧ S' = M ++ ((l ++ j ++ r) ++ T) ∧
          (l ++ j ++ r).length < ((n+79)/2)*c.length)) ∨
    (∃ U F d : Wd m, U ++ F ++ GapMid.pw d 11 <+: Co ∧ (ctxR s.val).Sep F ∧
      d ∈ (ctxR s.val).Root ∧ P.length < (U ++ F ++ GapMid.pw d 11).length ∧
      (∀ i v, OccAt (ctxR s.val) 58 Xo i v → i < (U ++ F ++ GapMid.pw d 11).length →
        i + v.length ≤ U.length) ∧
      (∀ i v, OccAt (ctxR s.val) 58 W i v → i < (U ++ F ++ GapMid.pw d 11).length →
        i + v.length ≤ U.length)))

theorem data_of_rest {s : Final5.Stage3 m n 11 (k+1)} {Xo Ao W Co rX rW P u S S' : Wd m}
    (scanXo : Xo ∈ S47.SCan (ctxR s.val) ((n:ℚ)-126)) (canAo : Ao ∈ (DF s.val).Can)
    (step : P719a.TurnStep (ctxR s.val) Ao W) (Wcan : W ∈ (ctxR s.val).Can)
    (hX : Xo = Co ++ rX) (hW : W = Co ++ rW)
    (on : Turned s.val (tieCR s.val) Xo P u S) (common : P ++ u <+: Ao)
    (occ : (ctxR s.val).LongOcc 58 W P u S') (rest : EndRest s Xo W Co P u S') :
    AnchoredData s Xo Ao ∨ ClippedData s Xo Ao := by
  obtain ⟨bd, anch | clip⟩ := rest
  · obtain ⟨⟨I,U,V,sh⟩,iso,near⟩ := anch
    exact Or.inl ⟨W,P,u,S,S',I,U,V,scanXo,⟨Wcan,bd⟩,canAo,step,common,on,occ,sh,iso,near⟩
  · obtain ⟨U,F,d,⟨t,ht⟩,sep,hd,lt,c₁,c₂⟩ := clip
    subst hX
    subst hW
    subst ht
    refine Or.inr ⟨U++F++GapMid.pw d 11,U,F,d,t++rX,t++rW,P,u,S,by simp only [List.append_assoc],
      rfl,sep,hd,?_,?_,canAo,?_,common,?_,lt,?_,?_⟩
    · simpa only [List.append_assoc] using scanXo
    · have sc : (U ++ F ++ GapMid.pw d 11 ++ t) ++ rW ∈ S47.SCan (ctxR s.val) ((n:ℚ)-116) :=
        ⟨Wcan,bd⟩
      rw [List.append_assoc (U ++ F ++ GapMid.pw d 11)] at sc
      exact sc
    · simpa only [List.append_assoc] using step
    · simpa only [List.append_assoc] using on
    · simpa only [List.append_assoc] using c₁
    · simpa only [List.append_assoc] using c₂

variable {s : Final5.Stage3 m n 11 (k+1)} {w : AssemblyGeometry.Window s} {g : ProductCuts w} {A B : Wd m}

end BurnsideOdd.LayoutOrdinary
