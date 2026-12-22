import BurnsideOdd.Tau10.EqualityRows_original
import BurnsideOdd.Tau10.EqualityRows_successor
import BurnsideOdd.Tau10.EqualityRows_near
import BurnsideOdd.Tau10.EqualityRows_clear
import BurnsideOdd.Tau10.EqualityRows_scan

namespace BurnsideOdd.TenRows.EqualityRows

open WindowBranches RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {A B : Wd m}

theorem conflict_of_rest (odd : n%2=1) (floor : 377≤n) {s : Final5.Stage3 m n 10 (k+1)} {Xo Ao W Co rX rW P u S S' : Wd m}
    (scanXo : Xo ∈ S47.SCan (ctxR s.val) ((n:ℚ)-115)) (canAo : Ao ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can)
    (step : P719a.TurnStep (ctxR s.val) Ao W) (Wcan : W ∈ (ctxR s.val).Can)
    (hX : Xo = Co ++ rX) (hW : W = Co ++ rW)
    (on : Turned s.val (tieCR s.val) Xo P u S) (common : P ++ u <+: Ao)
    (occ : (ctxR s.val).LongOcc 53 W P u S') (rest : EndRest s Xo W Co P u S') :
    False := by
  obtain ⟨bd, anch | clip⟩ := rest
  · obtain ⟨⟨I,U,V,sh⟩,iso,near⟩ := anch
    exact WindowGuard.anchored_stage_conflict s odd floor scanXo ⟨Wcan,bd⟩ canAo step common on occ sh iso near
  · obtain ⟨U,F,d,⟨t,ht⟩,sep,hd,lt,c₁,c₂⟩ := clip
    subst hX
    subst hW
    subst ht
    refine WindowGuard.clipped_stage_conflict s odd floor (R:=t++rX) (R':=t++rW) (P:=P)
      (S:=S) rfl sep hd ?_ ?_ canAo ?_ common ?_ lt ?_ ?_
    · simpa only [List.append_assoc] using scanXo
    · have sc : (U ++ F ++ GapMid.pw d 10 ++ t) ++ rW ∈ S47.SCan (ctxR s.val) ((n:ℚ)-106) :=
        ⟨Wcan,bd⟩
      rw [List.append_assoc (U ++ F ++ GapMid.pw d 10)] at sc
      exact sc
    · simpa only [List.append_assoc] using step
    · simpa only [List.append_assoc] using on
    · simpa only [List.append_assoc] using c₁
    · simpa only [List.append_assoc] using c₂

theorem five_conflict (odd : n%2=1) (floor : 377≤n)
    (tight : Tight s.val w.V) (c : Ordinary g A B) (pos : c.Positioned) (orig : twoOriginal g)
    (bad : ¬(ctxR s.val).IsFrac (seg g.X g.pp g.qq))
    {j₁ : ℕ} (pa₁ : PosAt c j₁) (hraw₁ : g.raw ≤ start w j₁)
    (hend₁ : start w (j₁+4)+w.mark.length ≤ g.rawEnd)
    (cl : ∀ (f : FactorTurn s A c.P c.x c.b) (P u S D : Wd m), Turned s.val (tieCR s.val) g.X P u S →
      P.length+u.length+D.length=g.pp → ¬ w.q≤g.raw → ClipRest s g.X f.W (commonL c) P)
    (cr : ∀ (f : FactorTurn s (inverseWord s B) (inverseWord s c.S) (inverseWord s c.y) c.reflectedRoot)
      (P u S : Wd m), Turned s.val (tieCR s.val) g.X P u S → g.qq≤P.length → ¬g.rawEnd≤stop w →
      ClipRest s (inverseWord s g.X) f.W (commonR c) (inverseWord s S)) : False := by
  obtain ⟨⟨fL⟩,⟨fR⟩⟩ := c.both_factor_turns odd floor tight pos
  obtain ⟨H, hH⟩ : ∃ H, H = (n+73)/2 := ⟨_, rfl⟩
  have h2H : 2 * H = n + 73 := by omega
  have f413 := Nat.mul_le_mul_right c.b.length floor
  have eH : 2 * (H * c.b.length) = n * c.b.length + 73 * c.b.length := by
    rw [← Nat.mul_assoc, h2H, Nat.add_mul]
  obtain ⟨canA,canB,_⟩ := c.selected
  rcases shorter_end odd floor tight c pos ⟨j₁,pa₁,hraw₁,hend₁⟩ fL fR with L | R
  · obtain ⟨i', j', c₀, ⟨mx, hj, hij, hc₀, fc₀, lc⟩, idd, iLD, jM, jp, pref, hWW, long, short⟩ := L
    rw [← hH] at short
    obtain ⟨P,u,S,D,S',on,side,tail,len,pA,occ⟩ := original_guard_L c odd floor tight pos orig pa₁.1 pa₁.2.1 fL
    have bd := bounded_of_seam odd floor fL canA mx hj hij hc₀ fc₀ lc iLD jM hWW (by omega)
    obtain ⟨z,hz⟩ := left_common c odd floor tight pos fL
    apply conflict_of_rest odd floor (scanX g) canA (turnStep_of fL (x_ne_nil c floor tight pos))
      (factor_W_can fL floor) (commonL_X c) hz on pA occ
    by_cases fl : w.q ≤ g.raw
    · apply left_anchored odd floor tight c pos pa₁ hraw₁ fl fL on side tail len occ bd
      apply left_wsucc odd floor tight c pos pa₁ hraw₁ fl fL on side tail len occ bd
      have HW := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-106+74≤n; linarith)
        (⟨factor_W_can fL floor, bd⟩ : fL.W ∈ S47.SCan (ctxR s.val) ((n:ℚ)-106))
      obtain ⟨near, str⟩ := left_near floor tight c pa₁ hraw₁ hc₀ fc₀ jp idd pref
      have wpos := left_wpos odd floor tight c pos pa₁ hraw₁ fl fL on side tail len occ bd
      obtain ⟨lo,_⟩ := pa₁
      have hP : P.length < i' := by omega
      have res := what_of_seam s.val floor (N₀ := (n+73)/2) HW occ mx hj hij hc₀ fc₀
        (by rw [lc]; omega) hP wpos near.le str (by rw [lc, ← hH]; exact short)
      exact res
    · exact ⟨bd,Or.inr (cl fL P u S D on len fl)⟩
  · obtain ⟨i', j', c₀, ⟨mx, hj, hij, hc₀, fc₀, lc⟩, ipp, iLD, jM, jd, pref, hWW, long, short⟩ := R
    rw [← hH] at short
    obtain ⟨P,u,S,S',on,qq,bit,suf,onI,common,occ⟩ := original_guard_R c odd floor tight pos orig pa₁.1 pa₁.2.1 bad fR
    have bd := bounded_of_seam odd floor fR (ordinary_inverse_can odd floor canB) mx hj hij hc₀ fc₀
      (by rw [lc]; simp [Ordinary.reflectedRoot, inverseWord, winv_length]) iLD jM hWW
      (by simp only [Ordinary.reflectedRoot, inverseWord, winv_length, List.length_rotate]; omega)
    obtain ⟨z,hz⟩ := right_common c odd floor tight pos fR
    have sc := GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) (scanX g)
    apply conflict_of_rest odd floor sc (ordinary_inverse_can odd floor canB)
      (turnStep_of fR (y_ne_nil c floor tight pos)) (factor_W_can fR floor) (commonR_X c) hz onI common occ
    by_cases fl : g.rawEnd ≤ stop w
    · apply right_anchored odd floor tight c pos pa₁ hend₁ fl fR on qq bit occ bd
      apply right_wsucc odd floor tight c pos pa₁ hend₁ fl fR on qq bit occ bd
      have HW := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-106+74≤n; linarith)
        (⟨factor_W_can fR floor, bd⟩ : fR.W ∈ S47.SCan (ctxR s.val) ((n:ℚ)-106))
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
      have res := what_of_seam s.val floor (N₀ := (n+73)/2) (u := inverseWord s u) HW occ mx hj hij
        hc₀ fc₀ (by rw [lc]; omega) hP wpos near.le str (by rw [lc, ← hH]; exact short)
      exact res
    · exact ⟨bd,Or.inr (cr fR P u S on qq fl)⟩

end BurnsideOdd.TenRows.EqualityRows
